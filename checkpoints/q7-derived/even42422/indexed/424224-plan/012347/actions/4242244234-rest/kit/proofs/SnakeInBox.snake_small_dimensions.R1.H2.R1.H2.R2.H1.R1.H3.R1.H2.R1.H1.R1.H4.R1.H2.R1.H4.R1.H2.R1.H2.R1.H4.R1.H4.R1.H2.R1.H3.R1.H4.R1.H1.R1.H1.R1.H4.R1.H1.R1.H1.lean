import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30302 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215361) (lf 3589) (lf 3589)) (node (lf 31048683143) (lf 7471889128649752) (lf 31048683143) (lf 31048683143)) (node (lf 34275686071) (lf 58781792) (lf 34275686071) (lf 34275686071)) (node (lf 114383) (lf 32795846706) (lf 114383) (lf 114383))) (node (node (lf 22720877189) (lf 221561) (lf 22720877189) (lf 22720877189)) (node (lf 25412589221) (lf 25811255326) (lf 25412589221) (lf 25412589221)) (node (lf 5912387943877872708) (lf 16795923703876) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12673603213496360) (lf 16792281999416) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 4464137) (lf 15419385626688) (lf 4464137) (lf 4464137)) (node (lf 10840917301282836) (lf 7473266202549292) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 10892384785) (lf 31708993548) (lf 10892384785) (lf 10892384785)) (lf 6669628066400871474)) (node (node (lf 81563) (lf 7189588442373136) (lf 81563) (lf 81563)) (node (lf 5660817894048293930) (lf 8952248134058038) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126687) (lf 32792176676) (lf 126687) (lf 126687)) (lf 17347441217))) (node (node (node (lf 99987) (lf 215375) (lf 99987) (lf 99987)) (node (lf 7661177353) (lf 7473263518194712) (lf 7661177353) (lf 7661177353)) (node (lf 17071673) (lf 16246155302932) (lf 17071673) (lf 17071673)) (node (lf 124645) (lf 31993158716) (lf 124645) (lf 124645))) (node (node (lf 11278859) (lf 15419373043728) (lf 11278859) (lf 11278859)) (node (lf 14910508559) (lf 8952244912832542) (lf 14910508559) (lf 14910508559)) (node (lf 8177645701663880) (lf 25268615176) (lf 8177645701663880) (lf 8177645701663880)) (lf 62248651)) (node (node (lf 47000211) (lf 54101582) (lf 47000211) (lf 47000211)) (node (lf 33201943223) (lf 12530330135598) (lf 33201943223) (lf 33201943223)) (node (lf 30253882057) (lf 6625951826855956) (lf 30253882057) (lf 30253882057)) (lf 126583)) (node (node (lf 57768084) (lf 25807585296) (lf 57768084) (lf 57768084)) (node (lf 6697975103968410) (lf 7191381591232576) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 59093717) (lf 8598065532402724) (lf 59093717) (lf 59093717)) (lf 208137))) (node (node (node (lf 69127) (lf 211297) (lf 69127) (lf 69127)) (node (lf 15967659052196) (lf 8948396622106654) (lf 15967659052196) (lf 15967659052196)) (node (lf 104131) (lf 55399466) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 32004693096) (lf 30724709) (lf 30724709))) (node (node (lf 73231) (lf 14594742986782) (lf 73231) (lf 73231)) (node (lf 16380782791822) (lf 7895065817026600) (lf 16380782791822) (lf 16380782791822)) (node (lf 14649952781) (lf 19897788428) (lf 14649952781) (lf 14649952781)) (lf 62245581)) (node (node (lf 77335) (lf 6062176698642448) (lf 77335) (lf 77335)) (node (lf 14970393) (lf 26889195566) (lf 14970393) (lf 14970393)) (node (lf 109141) (lf 6486176410133524) (lf 109141) (lf 109141)) (lf 17345860153)) (node (node (lf 25461279) (lf 37810192) (lf 25461279) (lf 25461279)) (node (lf 97855) (lf 8951424842508352) (lf 97855) (lf 97855)) (node (lf 63003) (lf 6486178826052646) (lf 63003) (lf 63003)) (lf 198949))) (node (node (node (lf 5509489161) (lf 209257) (lf 5509489161) (lf 5509489161)) (node (lf 6556273527833738) (lf 7893827524258846) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5876288089845695494) (lf 16246163167282) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 118375) (lf 12943185967154) (lf 118375) (lf 118375))) (node (node (lf 23529856651) (lf 14044991363118) (lf 23529856651) (lf 23529856651)) (node (lf 16016933) (lf 7893829403307052) (lf 16016933) (lf 16016933)) (node (lf 6020685853485732878) (lf 49313804) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 62758575)) (node (node (lf 6564361) (lf 7892176377756688) (lf 6564361) (lf 6564361)) (node (lf 24878338713) (lf 8949636793922614) (lf 24878338713) (lf 24878338713)) (node (lf 8600133718083732) (lf 22323153956) (lf 8600133718083732) (lf 8600133718083732)) (lf 130687)) (node (node (lf 23264053893) (lf 22588444696) (lf 23264053893) (lf 23264053893)) (node (lf 17062196767) (lf 27702369356) (lf 17062196767) (lf 17062196767)) (node (lf 8811378329097370) (lf 44630058) (lf 8811378329097370) (lf 8811378329097370)) (lf 202035)))) (node (node (node (node (lf 69253) (lf 200005) (lf 69253) (lf 69253)) (node (lf 6415535501558918) (lf 7190826466705432) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25683648159) (lf 58527752) (lf 25683648159) (lf 25683648159)) (node (lf 33866321) (lf 26354944056) (lf 33866321) (lf 33866321))) (node (node (lf 22722978441) (lf 210303) (lf 22722978441) (lf 22722978441)) (node (lf 25278370980) (lf 7895064474849310) (lf 25278370980) (lf 25278370980)) (node (lf 31325523653) (lf 32807649396) (lf 31325523653) (lf 31325523653)) (node (lf 61198025) (lf 14318917689404) (lf 61198025) (lf 61198025))) (node (node (lf 21242381) (lf 17480969944128) (lf 21242381) (lf 21242381)) (node (lf 93751) (lf 14591646017580) (lf 93751) (lf 93751)) (node (lf 13040392777) (lf 24733315086) (lf 13040392777) (lf 13040392777)) (lf 64874163)) (node (node (lf 41760403) (lf 7893825645210640) (lf 41760403) (lf 41760403)) (node (lf 25685227187) (lf 25818595386) (lf 25685227187) (lf 25685227187)) (node (lf 126615) (lf 6697284791723044) (lf 126615) (lf 126615)) (lf 197891))) (node (node (node (lf 9703941) (lf 211285) (lf 9703941) (lf 9703941)) (node (lf 10421728490834952) (lf 28494047256) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 11267803901884472) (lf 58542116) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 124647) (lf 31725246526) (lf 124647) (lf 124647))) (node (node (lf 53288587) (lf 17480957361168) (lf 53288587) (lf 53288587)) (node (lf 23533014671) (lf 23397948456) (lf 23533014671) (lf 23533014671)) (node (lf 54368971) (lf 31711090696) (lf 54368971) (lf 54368971)) (lf 62772907)) (node (node (lf 76309) (lf 58769443) (lf 76309) (lf 76309)) (node (lf 25683650199) (lf 7894104549651502) (lf 25683650199) (lf 25683650199)) (node (lf 30253882001) (lf 11289891981332) (lf 30253882001) (lf 30253882001)) (lf 66973427)) (node (node (lf 25677346447) (lf 13763254194192) (lf 25677346447) (lf 25677346447)) (node (lf 8809037429298330) (lf 26893914176) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 59093657) (lf 16789597644836) (lf 59093657) (lf 59093657)) (lf 208141))) (node (node (node (lf 10231303) (lf 218465) (lf 10231303) (lf 10231303)) (node (lf 87595) (lf 7259821627168798) (lf 87595) (lf 87595)) (node (lf 5840189336398889988) (lf 58552376) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625477) (lf 32811051116) (lf 28625477) (lf 28625477))) (node (node (lf 6316367371) (lf 51199006) (lf 6316367371) (lf 6316367371)) (node (lf 5516420955310408722) (lf 27692932136) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 31863445189) (lf 12941289080844) (lf 31863445189) (lf 31863445189)) (lf 16317982808236)) (node (node (lf 40185491) (lf 7891764060893200) (lf 40185491) (lf 40185491)) (node (lf 7664849433) (lf 7895478939196462) (lf 7664849433) (lf 7664849433)) (node (lf 6128983214411523092) (lf 6627326216400916) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 6777925770117427256)) (node (node (lf 25461265) (lf 6414433812757528) (lf 25461265) (lf 25461265)) (node (lf 17062723131) (lf 34141699136) (lf 17062723131) (lf 17062723131)) (node (lf 113355) (lf 7331290957248550) (lf 113355) (lf 113355)) (lf 197927))) (node (node (node (lf 4757210232804084740) (lf 209261) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8245948290253962) (lf 7190414955148318) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 60661447) (lf 16797529598002) (lf 60661447) (lf 60661447)) (node (lf 29150759) (lf 8599304362041394) (lf 29150759) (lf 29150759))) (node (node (lf 27829018247) (lf 15419380908078) (lf 27829018247) (lf 27829018247)) (node (lf 30696997) (lf 7894104281216044) (lf 30696997) (lf 30696997)) (node (lf 28105870991) (lf 61921292) (lf 28105870991) (lf 28105870991)) (lf 8953285932850350)) (node (node (lf 24870465173) (lf 7892863572529168) (lf 24870465173) (lf 24870465173)) (node (lf 25818393752) (lf 25817546806) (lf 25818393752) (lf 25818393752)) (node (lf 45591) (lf 6626366291203108) (lf 45591) (lf 45591)) (lf 6886012574026480702)) (node (node (lf 8033879178167428) (lf 7259820821862424) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17062190623) (lf 8952251086848076) (lf 17062190623) (lf 17062190623)) (node (lf 24422989) (lf 8597654020845610) (lf 24422989) (lf 24422989)) (lf 220469)))) (node (node (node (node (lf 99973) (lf 211273) (lf 99973) (lf 99973)) (node (lf 8104935922943110) (lf 25809682456) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 6768549873409182) (lf 108044) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 30257297624) (lf 31992110136) (lf 30257297624) (lf 30257297624))) (node (node (lf 5921439234722948) (lf 217471) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16243074880676) (lf 7262020650440734) (lf 16243074880676) (lf 16243074880676)) (node (lf 28104297097) (lf 22047377416) (lf 28104297097) (lf 28104297097)) (node (lf 61182633) (lf 15968453578814) (lf 61182633) (lf 61182633))) (node (node (lf 27955371144) (lf 52528712) (lf 27955371144) (lf 27955371144)) (node (lf 5588619561984091158) (lf 45150252) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 28105874121) (lf 32786409486) (lf 28105874121) (lf 28105874121)) (lf 31779413)) (node (node (lf 49100427) (lf 7471888054907920) (lf 49100427) (lf 49100427)) (node (lf 25416263323) (lf 7895343110854714) (lf 25416263323) (lf 25416263323)) (node (lf 23374409) (lf 12254112146468) (lf 23374409) (lf 23374409)) (lf 206083))) (node (node (node (lf 18106885) (lf 221525) (lf 18106885) (lf 18106885)) (node (lf 24874667657) (lf 39907352) (lf 24874667657) (lf 24874667657)) (node (lf 25953925304) (lf 15349182394404) (lf 25953925304) (lf 25953925304)) (node (lf 120515) (lf 31726819396) (lf 120515) (lf 120515))) (node (node (lf 10339228171) (lf 13424765463576) (lf 10339228171) (lf 10339228171)) (node (lf 32123999887) (lf 24471694376) (lf 32123999887) (lf 32123999887)) (node (lf 54367883) (lf 12937548822536) (lf 54367883) (lf 54367883)) (lf 121453)) (node (node (lf 40184467) (lf 17484863044704) (lf 40184467) (lf 40184467)) (node (lf 8668436978558118) (lf 7472304398303278) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 54891153) (lf 22855832596) (lf 54891153) (lf 54891153)) (lf 64868023)) (node (node (lf 15281266963598) (lf 27418204176) (lf 15281266963598) (lf 15281266963598)) (node (lf 16021037) (lf 27430787136) (lf 16021037) (lf 16021037)) (node (lf 47691) (lf 24739606566) (lf 47691) (lf 47691)) (lf 214297))) (node (node (node (lf 43848327) (lf 200035) (lf 43848327) (lf 43848327)) (node (lf 5372024291182269986) (lf 6415534129699870) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 28641168005) (lf 64071284) (lf 28641168005) (lf 28641168005)) (node (lf 61196997) (lf 64028788) (lf 61196997) (lf 61196997))) (node (node (lf 23526186635) (lf 14044990838828) (lf 23526186635) (lf 23526186635)) (node (lf 16655125669538) (lf 44101672) (lf 16655125669538) (lf 16655125669538)) (node (lf 15146256012484) (lf 12941557517324) (lf 15146256012484) (lf 15146256012484)) (lf 66969323)) (node (node (lf 41758355) (lf 6062589015505936) (lf 41758355) (lf 41758355)) (node (lf 17068569) (lf 30110433326) (lf 17068569) (lf 17068569)) (node (lf 32940337813) (lf 12664281526292) (lf 32940337813) (lf 32940337813)) (lf 128635)) (node (node (lf 26147) (lf 7258858749180952) (lf 26147) (lf 26147)) (node (lf 8740691487) (lf 27701320776) (lf 8740691487) (lf 8740691487)) (node (lf 128735) (lf 24740655146) (lf 128735) (lf 128735)) (lf 208167))) (node (node (node (lf 4758337233298133508) (lf 218023) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14641550885) (lf 25005945886) (lf 14641550885) (lf 14641550885)) (node (lf 14112034373) (lf 14318369022008) (lf 14112034373) (lf 14112034373)) (node (lf 61197991) (lf 8597930777802808) (lf 61197991) (lf 61197991))) (node (node (lf 7259957204161670) (lf 47793718) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 30702137) (lf 7191378906877996) (lf 30702137) (lf 30702137)) (node (lf 8389164252632262) (lf 12943168136204) (lf 8389164252632262) (lf 8389164252632262)) (lf 62247633)) (node (node (lf 29173822089) (lf 6415394811697168) (lf 29173822089) (lf 29173822089)) (node (lf 95803) (lf 26891292726) (lf 95803) (lf 95803)) (node (lf 111315) (lf 24739082276) (lf 111315) (lf 111315)) (lf 34291441343)) (node (node (lf 7394316839) (lf 23393754136) (lf 7394316839) (lf 7394316839)) (node (lf 34276212411) (lf 30118821966) (lf 34276212411) (lf 34276212411)) (node (lf 58043085) (lf 13079551179818) (lf 58043085) (lf 58043085)) (lf 217399)))) (node (node (node (node (lf 99975) (lf 212301) (lf 99975) (lf 99975)) (node (lf 14103629349) (lf 13764327936024) (lf 14103629349) (lf 14103629349)) (node (lf 8950050333482142) (lf 15346492262414) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 54885) (lf 26355992636) (lf 54885) (lf 54885))) (node (node (lf 7048439728771718) (lf 13420736819216) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6319525391) (lf 7895889108576286) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701663940) (lf 22852686856) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628523) (lf 16795503224912) (lf 28628523) (lf 28628523))) (node (node (lf 13380115) (lf 15420594372684) (lf 13380115) (lf 13380115)) (node (lf 24878343831) (lf 6767929756511278) (lf 24878343831) (lf 24878343831)) (node (lf 54894281) (lf 5992633124538388) (lf 54894281) (lf 54894281)) (lf 64349396)) (node (node (lf 57750676) (lf 7190825392963600) (lf 57750676) (lf 57750676)) (node (lf 25684698795) (lf 30113579066) (lf 25684698795) (lf 25684698795)) (node (lf 31769177) (lf 12666429009956) (lf 31769177) (lf 31769177)) (lf 198921))) (node (node (node (lf 43330181) (lf 218455) (lf 43330181) (lf 43330181)) (node (lf 31321313957) (lf 7048440515153950) (lf 31321313957) (lf 31321313957)) (node (lf 35395) (lf 28362997796) (lf 35395) (lf 35395)) (node (lf 100003) (lf 31998401616) (lf 100003) (lf 100003))) (node (node (lf 4830535838627795972) (lf 42807320) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 32128196239) (lf 7894516061208616) (lf 32128196239) (lf 32128196239)) (node (lf 10891859525) (lf 37231628) (lf 10891859525) (lf 10891859525)) (lf 12814616116631596)) (node (node (lf 55915157) (lf 66668158) (lf 55915157) (lf 55915157)) (node (lf 8668436843023510) (lf 7261747920015406) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 109267) (lf 26345506836) (lf 109267) (lf 109267)) (lf 17345866345)) (node (node (lf 17055257) (lf 28491950096) (lf 17055257) (lf 17055257)) (node (lf 50690747) (lf 27699223616) (lf 50690747) (lf 50690747)) (node (lf 63059) (lf 31182082086) (lf 63059) (lf 63059)) (lf 215327))) (node (node (node (lf 52240007) (lf 199017) (lf 52240007) (lf 52240007)) (node (lf 23533541003) (lf 8948808938970142) (lf 23533541003) (lf 23533541003)) (node (lf 8036082504795268) (lf 15349186064434) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245541) (lf 8316180115779634) (lf 62245541) (lf 62245541))) (node (node (lf 27821153927) (lf 12805219316782) (lf 27821153927) (lf 27821153927)) (node (lf 16020019) (lf 7049404466883628) (lf 16020019) (lf 16020019)) (node (lf 16247379040964) (lf 16240641856524) (lf 16247379040964) (lf 16247379040964)) (lf 62770895)) (node (node (lf 48049799) (lf 6766276462525456) (lf 48049799) (lf 48049799)) (node (lf 31748633) (lf 6768205708162102) (lf 31748633) (lf 31748633)) (node (lf 8600134121530564) (lf 8598475701782548) (lf 8600134121530564) (lf 8600134121530564)) (lf 66975419)) (node (node (lf 91811) (lf 8947708622027800) (lf 91811) (lf 91811)) (node (lf 8471211551) (lf 8952250549977160) (lf 8471211551) (lf 8471211551)) (node (lf 108187) (lf 27961892906) (lf 108187) (lf 108187)) (lf 207147))) (node (node (node (lf 22722974343) (lf 213369) (lf 22722974343) (lf 22722974343)) (node (lf 8199096845) (lf 7261196016713758) (lf 8199096845) (lf 8199096845)) (node (lf 14114132549) (lf 29978853432) (lf 14114132549) (lf 14114132549)) (node (lf 8671741968485542) (lf 14318380818488) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 74257) (lf 25007288378) (lf 74257) (lf 74257)) (node (lf 16009749) (lf 7262022529488940) (lf 16009749) (lf 16009749)) (node (lf 8389164117101710) (lf 24729645068) (lf 8389164117101710) (lf 8389164117101710)) (lf 62509264)) (node (node (lf 14868143221896) (lf 23123220496) (lf 14868143221896) (lf 14868143221896)) (node (lf 8202774043) (lf 27696602166) (lf 8202774043) (lf 8202774043)) (node (lf 111255) (lf 27960320036) (lf 111255) (lf 111255)) (lf 17557083503806)) (node (node (lf 23532490375) (lf 12527377345560) (lf 23532490375) (lf 23532490375)) (node (lf 25954180767) (lf 30120394836) (lf 25954180767) (lf 25954180767)) (node (lf 48719) (lf 27963990066) (lf 48719) (lf 48719)) (lf 208189))))) (node (node (node (node (node (lf 5637) (lf 219457) (lf 5637) (lf 5637)) (node (lf 24607805063) (lf 7894101596861464) (lf 24607805063) (lf 24607805063)) (node (lf 25684696735) (lf 17484844953696) (lf 25684696735) (lf 25684696735)) (node (lf 130783) (lf 46727218) (lf 130783) (lf 130783))) (node (node (lf 27015844485) (lf 199555) (lf 27015844485) (lf 27015844485)) (node (lf 31855040165) (lf 8950045889560606) (lf 31855040165) (lf 31855040165)) (node (lf 5911824443228325896) (lf 16799283079276) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6489412817325690920) (lf 13081967098940) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10876100105) (lf 26222850112) (lf 10876100105) (lf 10876100105)) (node (lf 10844766130430996) (lf 7895478670761004) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 13040393801) (lf 22048950286) (lf 13040393801) (lf 13040393801)) (lf 64875251)) (node (node (lf 79507) (lf 23391656976) (lf 79507) (lf 79507)) (node (lf 5660817894048293914) (lf 47771702) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114327) (lf 43057188) (lf 114327) (lf 114327)) (lf 17347428929))) (node (node (node (lf 6836920372497540) (lf 216399) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14107824677) (lf 27688737816) (lf 14107824677) (lf 14107824677)) (node (lf 17070649) (lf 16787447004692) (lf 17070649) (lf 17070649)) (node (lf 117443) (lf 32798468156) (lf 117443) (lf 117443))) (node (node (lf 11279883) (lf 26210267152) (lf 11279883) (lf 11279883)) (node (lf 10633247847109646) (lf 41480222) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 8177645701662856) (lf 25537051656) (lf 8177645701662856) (lf 8177645701662856)) (lf 62248619)) (node (node (lf 47001235) (lf 55658068) (lf 47001235) (lf 47001235)) (node (lf 24878337687) (lf 24473267246) (lf 24878337687) (lf 24878337687)) (node (lf 54893257) (lf 6696320571557908) (lf 54893257) (lf 54893257)) (lf 33354359)) (node (node (lf 81439) (lf 8950044010512400) (lf 81439) (lf 81439)) (node (lf 8809175004832938) (lf 7261750335934528) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 56994505) (lf 13078745873444) (lf 56994505) (lf 56994505)) (lf 198925))) (node (node (node (lf 3936775) (lf 213345) (lf 3936775) (lf 3936775)) (node (lf 15965644998792) (lf 6415396690745374) (lf 15965644998792) (lf 15965644998792)) (node (lf 100933) (lf 58545194) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 32810002536) (lf 27576901) (lf 27576901))) (node (node (lf 6316368399) (lf 15419376713758) (lf 6316368399) (lf 6316368399)) (node (lf 91699) (lf 26887622696) (lf 91699) (lf 91699)) (node (lf 5984586550283113540) (lf 11704333781004) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 62245549)) (node (node (lf 8139287) (lf 6765864145661968) (lf 8139287) (lf 8139287)) (node (lf 31748663) (lf 7262022797924398) (lf 31748663) (lf 31748663)) (node (lf 15725791765) (lf 6697282644239380) (lf 15725791765) (lf 15725791765)) (lf 17345851961)) (node (node (lf 17052177) (lf 34129116176) (lf 17052177) (lf 17052177)) (node (lf 8740697655) (lf 15418964099136) (lf 8740697655) (lf 8740697655)) (node (lf 6237280849675981850) (lf 12254380581926) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 202021))) (node (node (node (lf 9804456457) (lf 199021) (lf 9804456457) (lf 9804456457)) (node (lf 8245948290520738) (lf 24469072926) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 54366919) (lf 16247773780018) (lf 54366919) (lf 54366919)) (node (lf 29151847) (lf 8598067411450930) (lf 29151847) (lf 29151847))) (node (node (lf 27824823947) (lf 14179608861742) (lf 27824823947) (lf 27824823947)) (node (lf 16016917) (lf 12530061700140) (lf 16016917) (lf 16016917)) (node (lf 6020685853485730830) (lf 49839116) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 34288293551)) (node (node (lf 14955017) (lf 10877036149776) (lf 14955017) (lf 14955017)) (node (lf 25952604825) (lf 7472305472045110) (lf 25952604825) (lf 25952604825)) (node (lf 48729) (lf 6485353923890212) (lf 48729) (lf 48729)) (lf 17347436095)) (node (node (lf 30781297317) (lf 6415395885439000) (lf 30781297317) (lf 30781297317)) (node (lf 8470158879) (lf 28507678796) (lf 8470158879) (lf 8470158879)) (node (lf 113245) (lf 6626916852327466) (lf 113245) (lf 113245)) (lf 211253)))) (node (node (node (node (lf 71301) (lf 202053) (lf 71301) (lf 71301)) (node (lf 8104935923207842) (lf 7261195211407384) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 34275684015) (lf 13487292844040) (lf 34275684015) (lf 34275684015)) (node (lf 6345578553394901072) (lf 27965562936) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 27017945737) (lf 211867) (lf 27017945737) (lf 27017945737)) (node (lf 16243074880676) (lf 13765133242398) (lf 16243074880676) (lf 16243074880676)) (node (lf 27030030985) (lf 35657736) (lf 27030030985) (lf 27030030985)) (node (lf 61197993) (lf 8600954971672636) (lf 61197993) (lf 61197993))) (node (node (lf 28089589385) (lf 14045667956808) (lf 28089589385) (lf 28089589385)) (node (lf 8470160935) (lf 28499290156) (lf 8470160935) (lf 8470160935)) (node (lf 10891858449) (lf 25270188046) (lf 10891858449) (lf 10891858449)) (lf 65922739)) (node (node (lf 41760395) (lf 24465402896) (lf 41760395) (lf 41760395)) (node (lf 25685227179) (lf 8950049647657018) (lf 25685227179) (lf 25685227179)) (node (lf 8670640303869078) (lf 6908391025828900) (lf 8670640303869078) (lf 8670640303869078)) (lf 199939))) (node (node (node (lf 18092549) (lf 212309) (lf 18092549) (lf 18092549)) (node (lf 24874667685) (lf 15413595389976) (lf 24874667685) (lf 24874667685)) (node (lf 25954187961) (lf 14523743364132) (lf 25954187961) (lf 25954187961)) (node (lf 118467) (lf 32798992446) (lf 118467) (lf 118467))) (node (node (lf 44906123) (lf 13421544225816) (lf 44906123) (lf 44906123)) (node (lf 32123999911) (lf 6767928951204904) (lf 32123999911) (lf 32123999911)) (node (lf 61709003) (lf 32784836616) (lf 61709003) (lf 61709003)) (lf 65918635)) (node (node (lf 22293011) (lf 58803808) (lf 22293011) (lf 22293011)) (node (lf 24608853655) (lf 25010140206) (lf 24608853655) (lf 24608853655)) (node (lf 54893201) (lf 22318959636) (lf 54893201) (lf 54893201)) (lf 64874167)) (node (node (lf 25677344399) (lf 26881331216) (lf 25677344399) (lf 25677344399)) (node (lf 8809174868251802) (lf 7262025213843520) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 56988313) (lf 22860551206) (lf 56988313) (lf 56988313)) (lf 212243))) (node (node (node (lf 18619911) (lf 220075) (lf 18619911) (lf 18619911)) (node (lf 7931189803) (lf 7893140329486366) (lf 7931189803) (lf 7931189803)) (node (lf 28642218693) (lf 55408700) (lf 28642218693) (lf 28642218693)) (node (lf 26511909) (lf 61931628) (lf 26511909) (lf 26511909))) (node (node (lf 10611334667) (lf 11979780283432) (lf 10611334667) (lf 10611334667)) (node (lf 32664022707) (lf 28498241576) (lf 32664022707) (lf 32664022707)) (node (lf 31864494789) (lf 16239836547084) (lf 31864494789) (lf 31864494789)) (lf 122479)) (node (node (lf 41759383) (lf 10464719286288) (lf 41759383) (lf 41759383)) (node (lf 16255315497) (lf 27694505006) (lf 16255315497) (lf 16255315497)) (node (lf 6128982939130169364) (lf 6697694961102868) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 6777679273082794040)) (node (node (lf 18979) (lf 6766277536267288) (lf 18979) (lf 18979)) (node (lf 8740695599) (lf 14045648296008) (lf 8740695599) (lf 8740695599)) (node (lf 128733) (lf 13079014308902) (lf 128733) (lf 128733)) (lf 200999))) (node (node (node (lf 4758337232222555140) (lf 197999) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 88621) (lf 7471889933956126) (lf 88621) (lf 88621)) (node (lf 8106588688450694) (lf 28366667826) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62771943) (lf 8600953629495346) (lf 62771943) (lf 62771943))) (node (node (lf 27829026447) (lf 45696558) (lf 27829026447) (lf 27829026447)) (node (lf 30696981) (lf 12804939609132) (lf 30696981) (lf 30696981)) (node (lf 32132931215) (lf 62446604) (lf 32132931215) (lf 32132931215)) (lf 62773993)) (node (node (lf 24870464137) (lf 22586347536) (lf 24870464137) (lf 24870464137)) (node (lf 24878076056) (lf 8950049110786102) (lf 24878076056) (lf 24878076056)) (node (lf 60999) (lf 8315216164049956) (lf 60999) (lf 60999)) (lf 6886012573489609790)) (node (node (lf 15690632610948) (lf 7470927055968280) (lf 15690632610948) (lf 15690632610948)) (node (lf 25954186935) (lf 53538892) (lf 25954186935) (lf 25954186935)) (node (lf 59095765) (lf 12667234316330) (lf 59095765) (lf 59095765)) (lf 210231)))) (node (node (node (node (lf 71303) (lf 213321) (lf 71303) (lf 71303)) (node (lf 86569) (lf 7191376222523416) (lf 86569) (lf 86569)) (node (lf 8950050334534830) (lf 114188) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 30257297616) (lf 32797419576) (lf 30257297616) (lf 30257297616))) (node (node (lf 7047339141565572) (lf 219519) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31724755620) (lf 7895339352758302) (lf 31724755620) (lf 31724755620)) (node (lf 31325522569) (lf 6625950216243208) (lf 31325522569) (lf 31325522569)) (node (lf 16042568028328) (lf 16243331487806) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 54600334) (lf 17481633430600) (lf 54600334) (lf 54600334)) (node (lf 5588619561984085014) (lf 17477865631788) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 30253883085) (lf 37289998) (lf 30253883085) (lf 30253883085)) (lf 30722645)) (node (node (lf 49624725) (lf 25002275856) (lf 49624725) (lf 49624725)) (node (lf 33738290867) (lf 27429214266) (lf 33738290867) (lf 33738290867)) (node (lf 31765077) (lf 6627328363884580) (lf 31765077) (lf 31765077)) (lf 209815))) (node (node (node (lf 39129733) (lf 210263) (lf 39129733) (lf 39129733)) (node (lf 31321313959) (lf 34131213336) (lf 31321313959) (lf 31321313959)) (node (lf 50691260) (lf 15349987703844) (lf 50691260) (lf 50691260)) (node (lf 120483) (lf 32800565316) (lf 120483) (lf 120483))) (node (node (lf 10346570253) (lf 14044985595928) (lf 10346570253) (lf 10346570253)) (node (lf 25681546895) (lf 6768203829113896) (lf 25681546895) (lf 25681546895)) (node (lf 61707915) (lf 8598474091169800) (lf 61707915) (lf 61707915)) (lf 25028547102764)) (node (node (lf 28628560531) (lf 83576) (lf 28628560531) (lf 28628560531)) (node (lf 8668436978558102) (lf 25815449646) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 59089553) (lf 8315214016566292) (lf 59089553) (lf 59089553)) (lf 17487962426550)) (node (node (lf 15281266961550) (lf 14175571057680) (lf 15281266961550) (lf 15281266961550)) (node (lf 17070637) (lf 7473268886903872) (lf 17070637) (lf 17070637)) (node (lf 63069) (lf 25276479526) (lf 63069) (lf 63069)) (lf 218393))) (node (node (node (lf 52236935) (lf 202083) (lf 52236935) (lf 52236935)) (node (lf 5372023466279846922) (lf 6556271619103774) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 28642216581) (lf 108160) (lf 28642216581) (lf 28642216581)) (node (lf 61196965) (lf 6627330242932786) (lf 61196965) (lf 61196965))) (node (node (lf 27821153931) (lf 45172268) (lf 27821153931) (lf 27821153931)) (node (lf 16654588003474) (lf 34135407656) (lf 16654588003474) (lf 16654588003474)) (node (lf 16245767640260) (lf 44585996) (lf 16245767640260) (lf 16245767640260)) (lf 62772943)) (node (node (lf 48049811) (lf 6132957760207888) (lf 48049811) (lf 48049811)) (node (lf 31752761) (lf 8952247060316206) (lf 31752761) (lf 31752761)) (node (lf 32941386437) (lf 8597925945964564) (lf 32941386437) (lf 32941386437)) (lf 33355323)) (node (node (lf 84643) (lf 7892177451498520) (lf 84643) (lf 84643)) (node (lf 17062723119) (lf 7895894745720904) (lf 17062723119) (lf 17062723119)) (node (lf 114331) (lf 25277528106) (lf 114331) (lf 114331)) (lf 216361))) (node (node (node (lf 20573393543) (lf 212339) (lf 20573393543) (lf 20573393543)) (node (lf 8199099917) (lf 8949633572697118) (lf 8199099917) (lf 8199099917)) (node (lf 9816541705) (lf 16795920558136) (lf 9816541705) (lf 9816541705)) (node (lf 62770855) (lf 8598068216757304) (lf 62770855) (lf 62770855))) (node (node (lf 7259959083474570) (lf 51211318) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14961173) (lf 7261747651579948) (lf 14961173) (lf 14961173)) (node (lf 7825252091006094) (lf 16241715602444) (lf 7825252091006094) (lf 7825252091006094)) (lf 62511336)) (node (node (lf 12664958429320) (lf 7259819748120592) (lf 12664958429320) (lf 12664958429320)) (node (lf 8471737907) (lf 7895342573983798) (lf 8471737907) (lf 8471737907)) (node (lf 114393) (lf 25275955236) (lf 114393) (lf 114393)) (lf 34290392767)) (node (node (lf 5299825134215644166) (lf 6767926803721240) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25954184879) (lf 54063182) (lf 25954184879) (lf 25954184879)) (node (lf 113365) (lf 13491868043306) (lf 113365) (lf 113365)) (lf 219447)))) (node (node (node (node (lf 75403) (lf 216397) (lf 75403) (lf 75403)) (node (lf 7661178377) (lf 26883428376) (lf 7661178377) (lf 7661178377)) (node (lf 8949980942916766) (lf 55385102) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 6381115388755739682) (lf 27966611516) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7048439728771716) (lf 13421542128656) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14910510631) (lf 28495620126) (lf 14910510631) (lf 14910510631)) (node (lf 7614145052117128) (lf 6626362533106696) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29152811) (lf 16798724450408) (lf 29152811) (lf 29152811))) (node (node (lf 4938833749578622995) (lf 53560908) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 33200369331) (lf 7049404735319086) (lf 33200369331) (lf 33200369331)) (node (lf 59089615) (lf 22050523156) (lf 59089615) (lf 59089615)) (lf 32946899156)) (node (node (lf 29577262228) (lf 7261194137665552) (lf 29577262228) (lf 29577262228)) (node (lf 25684694683) (lf 8952248670928954) (lf 25684694683) (lf 25684694683)) (node (lf 25473561) (lf 8316453114640420) (lf 25473561) (lf 25473561)) (lf 200969))) (node (node (node (lf 51718789) (lf 210267) (lf 51718789) (lf 51718789)) (node (lf 31317117577) (lf 7470652983365662) (lf 31317117577) (lf 31317117577)) (node (lf 36419) (lf 29973610532) (lf 36419) (lf 36419)) (node (lf 8530729332999330) (lf 32803711056) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 9434640309819914) (lf 51195928) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 16380782793894) (lf 13216719601704) (lf 16380782793894) (lf 16380782793894)) (node (lf 14651005509) (lf 12663457324044) (lf 14651005509) (lf 14651005509)) (lf 25028545517612)) (node (node (lf 28628560517) (lf 66684542) (lf 28628560517) (lf 28628560517)) (node (lf 94777) (lf 7472854154121262) (lf 94777) (lf 94777)) (node (lf 108227) (lf 31714236436) (lf 108227) (lf 108227)) (lf 17345866329)) (node (node (lf 25443865) (lf 15412521648144) (lf 25443865) (lf 25443865)) (node (lf 49641133) (lf 7895893671979072) (lf 49641133) (lf 49641133)) (node (lf 42523) (lf 31718955046) (lf 42523) (lf 42523)) (lf 217375))) (node (node (node (lf 43855495) (lf 201065) (lf 43855495) (lf 43855495)) (node (lf 31587130027) (lf 6556821374921758) (lf 31587130027) (lf 31587130027)) (node (lf 8036632260609156) (lf 14526162962482) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342725) (lf 8597655094587442) (lf 64342725) (lf 64342725))) (node (node (lf 23529857679) (lf 13425308103726) (lf 23529857679) (lf 23529857679)) (node (lf 14968357) (lf 7190141956287532) (lf 14968357) (lf 14968357)) (node (lf 14918913551) (lf 22850589708) (lf 14918913551) (lf 14918913551)) (lf 62770863)) (node (node (lf 6414433838244998) (lf 7047751441333264) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16257413657) (lf 7471893155181622) (lf 16257413657) (lf 16257413657)) (node (lf 7755433910044820) (lf 8599300335509524) (lf 7755433910044820) (lf 7755433910044820)) (lf 65922747)) (node (node (lf 84517) (lf 6766964731039768) (lf 84517) (lf 84517)) (node (lf 17062196791) (lf 52490312) (lf 17062196791) (lf 17062196791)) (node (lf 128715) (lf 31183130666) (lf 128715) (lf 128715)) (lf 208171))) (node (node (node (lf 27017941639) (lf 214393) (lf 27017941639) (lf 27017941639)) (node (lf 14645746213) (lf 7472302250819614) (lf 14645746213) (lf 14645746213)) (node (lf 10890807817) (lf 15972899016766) (lf 10890807817) (lf 10890807817)) (node (lf 119401) (lf 8600954434801720) (lf 119401) (lf 119401))) (node (node (lf 2285640201) (lf 48842298) (lf 2285640201) (lf 2285640201)) (node (lf 30702117) (lf 14041890199596) (lf 30702117) (lf 30702117)) (node (lf 107089) (lf 16243057784844) (lf 107089) (lf 107089)) (lf 61984976)) (node (node (lf 14868143220872) (lf 6415532250651664) (lf 14868143220872) (lf 14868143220872)) (node (lf 16524801587) (lf 28501911606) (lf 16524801587) (lf 16524801587)) (node (lf 108231) (lf 31181557796) (lf 108231) (lf 108231)) (lf 17556546632894)) (node (node (lf 31050257063) (lf 24467500056) (lf 31050257063) (lf 31050257063)) (node (lf 34276212399) (lf 8952252160589908) (lf 34276212399) (lf 34276212399)) (node (lf 65119) (lf 31185227826) (lf 65119) (lf 65119)) (lf 209815))))) (node (node (node (node (node (lf 5639) (lf 220481) (lf 5639) (lf 5639)) (node (lf 31052357287) (lf 12802255254552) (lf 31052357287) (lf 31052357287)) (node (lf 34275686063) (lf 34150087776) (lf 34275686063) (lf 34275686063)) (node (lf 114335) (lf 25281198136) (lf 114335) (lf 114335))) (node (node (lf 22722974341) (lf 201607) (lf 22722974341) (lf 22722974341)) (node (lf 31859235499) (lf 7191377027829790) (lf 31859235499) (lf 31859235499)) (node (lf 5912387943877872648) (lf 32002343022) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12674634408824872) (lf 8598481070491708) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 4463113) (lf 50415168) (lf 4463113) (lf 4463113)) (node (lf 10844765591980052) (lf 14179329154092) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 10892382737) (lf 22317386766) (lf 10892382737) (lf 10892382737)) (lf 65923827)) (node (node (lf 79499) (lf 8948807059921936) (lf 79499) (lf 79499)) (node (lf 5660817894048289818) (lf 34139077686) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126663) (lf 6486178557617188) (lf 126663) (lf 126663)) (lf 17345856065))) (node (node (node (lf 68101) (lf 218447) (lf 68101) (lf 68101)) (node (lf 14103628297) (lf 7895888303269912) (lf 14103628297) (lf 14103628297)) (node (lf 33849917) (lf 29969416212) (lf 33849917) (lf 33849917)) (node (lf 117411) (lf 49348668) (lf 117411) (lf 117411))) (node (node (lf 40705675) (lf 42803216) (lf 40705675) (lf 40705675)) (node (lf 5444222897720151054) (lf 34132786206) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 104011) (lf 27952979976) (lf 104011) (lf 104011)) (lf 65920747)) (node (node (lf 47003283) (lf 55674452) (lf 47003283) (lf 47003283)) (node (lf 33200369319) (lf 8949360842271790) (lf 33200369319) (lf 33200369319)) (node (lf 28105347729) (lf 8174064210298900) (lf 28105347729) (lf 28105347729)) (lf 31780407)) (node (node (lf 16530959) (lf 7191375148781584) (lf 16530959) (lf 16530959)) (node (lf 8809175004832922) (lf 7895069038252096) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 56994457) (lf 14315696463908) (lf 56994457) (lf 56994457)) (lf 203021))) (node (node (node (lf 10228231) (lf 215393) (lf 10228231) (lf 10228231)) (node (lf 15967659052168) (lf 7048715393062942) (lf 15967659052168) (lf 15967659052168)) (node (lf 11428729413) (lf 58549298) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 60883048) (lf 27576869) (lf 27576869))) (node (node (lf 10611335695) (lf 26213937182) (lf 10611335695) (lf 10611335695)) (node (lf 15494707) (lf 7895340694935592) (lf 15494707) (lf 15494707)) (node (lf 5984022775292528652) (lf 43010060) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 62233261)) (node (node (lf 14430743) (lf 7047339124469776) (lf 14430743) (lf 14430743)) (node (lf 8739122729) (lf 7895341500241966) (lf 8739122729) (lf 8739122729)) (node (lf 6128983214411523140) (lf 8597238751192084) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 6777925770117435480)) (node (node (lf 25440785) (lf 5921852599843864) (lf 25440785) (lf 25440785)) (node (lf 8740697647) (lf 30115151936) (lf 8740697647) (lf 8740697647)) (node (lf 114397) (lf 6697697377021990) (lf 114397) (lf 114397)) (lf 207141))) (node (node (node (lf 9808650761) (lf 203117) (lf 9808650761) (lf 9808650761)) (node (lf 8245123388097674) (lf 8949358694788126) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 60658375) (lf 16795918985266) (lf 60658375) (lf 60658375)) (node (lf 27577927) (lf 13080624921650) (lf 27577927) (lf 27577927))) (node (node (lf 23529856647) (lf 14182430317614) (lf 23529856647) (lf 23529856647)) (node (lf 30702131) (lf 24472742956) (lf 30702131) (lf 30702131)) (node (lf 6020685853350202382) (lf 51415052) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 34288291503)) (node (node (lf 5047131659050690568) (lf 21244165136) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 13219017609368) (lf 7894517940256822) (lf 13219017609368) (lf 13219017609368)) (node (lf 45639) (lf 22860026916) (lf 45639) (lf 45639)) (lf 6886012574028586078)) (node (node (lf 11842341913732) (lf 6556133374842904) (lf 11842341913732) (lf 11842341913732)) (node (lf 17062194735) (lf 15420574711884) (lf 17062194735) (lf 17062194735)) (node (lf 25475669) (lf 6697285597029418) (lf 25475669) (lf 25475669)) (lf 212277)))) (node (node (node (node (lf 75397) (lf 209221) (lf 75397) (lf 75397)) (node (lf 8104385361822854) (lf 7894513913724952) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34275683999) (lf 28358748172) (lf 34275683999) (lf 34275683999)) (node (lf 15491736383696) (lf 31186800696) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 27022140041) (lf 213375) (lf 27022140041) (lf 27022140041)) (node (lf 31720821924) (lf 26885001246) (lf 31720821924) (lf 31720821924)) (node (lf 28104298121) (lf 12937530972168) (lf 28104298121) (lf 28104298121)) (node (lf 61197001) (lf 15968185143356) (lf 61197001) (lf 61197001))) (node (node (lf 38083720) (lf 14183106911304) (lf 38083720) (lf 38083720)) (node (lf 5586648824694721558) (lf 15416279744556) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 13040392721) (lf 25538624526) (lf 13040392721) (lf 13040392721)) (lf 8813030826419378)) (node (node (lf 49102491) (lf 8949356815739920) (lf 49102491) (lf 49102491)) (node (lf 33738816187) (lf 7895068232945722) (lf 33738816187) (lf 33738816187)) (node (lf 111193) (lf 8315765919867940) (lf 111193) (lf 111193)) (lf 201987))) (node (node (node (lf 9705989) (lf 217429) (lf 9705989) (lf 9705989)) (node (lf 22726658697) (lf 30104666136) (lf 22726658697) (lf 22726658697)) (node (lf 25953925304) (lf 15348377084964) (lf 25953925304) (lf 25953925304)) (node (lf 118435) (lf 49872958) (lf 118435) (lf 118435))) (node (node (lf 53302923) (lf 11977602123288) (lf 53302923) (lf 53302923)) (node (lf 25681548943) (lf 7893828866436136) (lf 25681548943) (lf 25681548943)) (node (lf 53843595) (lf 35717128) (lf 53843595) (lf 53843595)) (lf 61707947)) (node (node (lf 22295061) (lf 58769475) (lf 22295061) (lf 22295061)) (node (lf 25683644055) (lf 8949635720180782) (lf 25683644055) (lf 25683644055)) (node (lf 59089609) (lf 8596414117465108) (lf 59089609) (lf 59089609)) (lf 66973415)) (node (node (lf 15277104901262) (lf 8950593766330384) (lf 15277104901262) (lf 15277104901262)) (node (lf 96829) (lf 7895343916161088) (lf 96829) (lf 96829)) (node (lf 15422343712920) (lf 6274522836128806) (lf 15422343712920) (lf 15422343712920)) (lf 211225))) (node (node (node (lf 37556871) (lf 221537) (lf 37556871) (lf 37556871)) (node (lf 6320051723) (lf 11840987879454) (lf 6320051723) (lf 6320051723)) (node (lf 30789702341) (lf 58555454) (lf 30789702341) (lf 30789702341)) (node (lf 62247653) (lf 32811575406) (lf 62247653) (lf 62247653))) (node (node (lf 10615537167) (lf 13423695911976) (lf 10615537167) (lf 10615537167)) (node (lf 32662972051) (lf 30108860456) (lf 32662972051) (lf 32662972051)) (node (lf 31867642573) (lf 22045280268) (lf 31867642573) (lf 31867642573)) (lf 17074789935)) (node (node (lf 40185479) (lf 20438855696) (lf 40185479) (lf 40185479)) (node (lf 16255315481) (lf 28499814446) (lf 16255315481) (lf 16255315481)) (node (lf 32940337861) (lf 8316176089247764) (lf 32940337861) (lf 32940337861)) (lf 6777925770114281528)) (node (node (lf 20003) (lf 7047752515075096) (lf 20003) (lf 20003)) (node (lf 8740695583) (lf 27432884296) (lf 8740695583) (lf 8740695583)) (node (lf 113307) (lf 16789866080294) (lf 113307) (lf 113307)) (lf 202023))) (node (node (node (lf 4758337233296296964) (lf 201071) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8199099941) (lf 7894102402167838) (lf 8199099941) (lf 8199099941)) (node (lf 102985) (lf 29977280562) (lf 102985) (lf 102985)) (node (lf 64869095) (lf 16241720875058) (lf 64869095) (lf 64869095))) (node (node (lf 6132957785691270) (lf 51207214) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16020005) (lf 25009615916) (lf 16020005) (lf 16020005)) (node (lf 27836386959) (lf 64022540) (lf 27836386959) (lf 27836386959)) (lf 62773969)) (node (node (lf 29165431433) (lf 8948394743058448) (lf 29165431433) (lf 29165431433)) (node (lf 13219017609368) (lf 7895067696074806) (lf 13219017609368) (lf 13219017609368)) (node (lf 60951) (lf 11704356328484) (lf 60951) (lf 60951)) (lf 6885977045520137278)) (node (node (lf 15691169481860) (lf 11840182573080) (lf 15691169481860) (lf 15691169481860)) (node (lf 25954186927) (lf 34144844876) (lf 25954186927) (lf 25954186927)) (node (lf 59095757) (lf 8316453919946794) (lf 59095757) (lf 59095757)) (lf 213303)))) (node (node (node (node (lf 75399) (lf 214345) (lf 75399) (lf 75399)) (node (lf 7661178405) (lf 7472851201331224) (lf 7661178405) (lf 7661178405)) (node (lf 8950050334534814) (lf 28366627852) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 30257295568) (lf 48300088) (lf 30257295568) (lf 30257295568))) (node (node (lf 7048438653193348) (lf 221567) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 89647) (lf 27421874206) (lf 89647) (lf 89647)) (node (lf 29180138121) (lf 22315813896) (lf 29180138121) (lf 29180138121)) (node (lf 120427) (lf 16793087305790) (lf 120427) (lf 120427))) (node (node (lf 27955371144) (lf 14183643782220) (lf 27955371144) (lf 27955371144)) (node (lf 25684176563) (lf 34136456236) (lf 25684176563) (lf 25684176563)) (node (lf 54894285) (lf 7331012858114062) (lf 54894285) (lf 54894285)) (lf 32946899156)) (node (node (lf 58030741) (lf 8949631693648912) (lf 58030741) (lf 58030741)) (node (lf 25416259227) (lf 7895892866672698) (lf 25416259227) (lf 25416259227)) (node (lf 23374361) (lf 8316178236731428) (lf 23374361) (lf 23374361)) (lf 220075))) (node (node (node (lf 43324037) (lf 214359) (lf 43324037) (lf 43324037)) (node (lf 31317118601) (lf 6555859302240286) (lf 31317118601) (lf 31317118601)) (node (lf 50691256) (lf 16795915315236) (lf 50691256) (lf 50691256)) (node (lf 124611) (lf 51445828) (lf 124611) (lf 124611))) (node (node (lf 9432437527680004) (lf 15419375140888) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 32128196263) (lf 7894103744345128) (lf 32128196263) (lf 32128196263)) (node (lf 8247326714725514) (lf 15961205821448) (lf 8247326714725514) (lf 8247326714725514)) (lf 12814616116631596)) (node (node (lf 55913107) (lf 99960) (lf 55913107) (lf 55913107)) (node (lf 8668024526163094) (lf 8950048037044270) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 7895689420968080) (lf 23929578516) (lf 7895689420968080) (lf 7895689420968080)) (lf 17345867381)) (node (node (lf 7824008685366414) (lf 27686640656) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 21723960603692) (lf 7895481355115584) (lf 21723960603692) (lf 21723960603692)) (node (lf 47643) (lf 26350225446) (lf 47643) (lf 47643)) (lf 220441))) (node (node (node (lf 39657095) (lf 207203) (lf 39657095) (lf 39657095)) (node (lf 5372024290913567754) (lf 6767377853209630) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8036632798268098) (lf 114304) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64346853) (lf 7331017689952306) (lf 64346853) (lf 64346853))) (node (node (lf 21378702983) (lf 51206188) (lf 21378702983) (lf 21378702983)) (node (lf 16655124874386) (lf 7259960945171500) (lf 16655124874386) (lf 16655124874386)) (node (lf 16247379040970) (lf 12254897001484) (lf 16247379040970) (lf 16247379040970)) (lf 62772911)) (node (node (lf 41758343) (lf 6414432739015696) (lf 41758343) (lf 41758343)) (node (lf 14963225) (lf 45674542) (lf 14963225) (lf 14963225)) (node (lf 32941386389) (lf 8598063384919060) (lf 32941386389) (lf 32941386389)) (lf 66975475)) (node (node (lf 85667) (lf 10878109891608) (lf 85667) (lf 85667)) (node (lf 17062723103) (lf 28506630216) (lf 17062723103) (lf 17062723103)) (node (lf 108235) (lf 25545964586) (lf 108235) (lf 108235)) (lf 197931))) (node (node (node (lf 22720877191) (lf 203659) (lf 22720877191) (lf 22720877191)) (node (lf 14645746219) (lf 7050089782607902) (lf 14645746219) (lf 14645746219)) (node (lf 14114132551) (lf 16797531170872) (lf 14114132551) (lf 14114132551)) (node (lf 64868007) (lf 13081430228024) (lf 64868007) (lf 64868007))) (node (node (lf 7259959083474566) (lf 13426116558906) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 30700069) (lf 13767012290604) (lf 30700069) (lf 30700069)) (node (lf 8389164252632206) (lf 23924335628) (lf 8389164252632206) (lf 8389164252632206)) (lf 32005804240)) (node (node (lf 14863981684872) (lf 7893138450438160) (lf 14863981684872) (lf 14863981684872)) (node (lf 8471737899) (lf 27428165686) (lf 8471737899) (lf 8471737899)) (node (lf 111303) (lf 25544391716) (lf 111303) (lf 111303)) (lf 17557085609182)) (node (node (lf 5299825683971458054) (lf 7190139271932952) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25954184863) (lf 34145369166) (lf 25954184863) (lf 25954184863)) (node (lf 113357) (lf 16240647133226) (lf 113357) (lf 113357)) (lf 220471)))) (node (node (node (node (lf 83595) (lf 210255) (lf 83595) (lf 83595)) (node (lf 14107824679) (lf 8950594840072216) (lf 14107824679) (lf 14107824679)) (node (lf 98881) (lf 55388180) (lf 98881) (lf 98881)) (node (lf 118501) (lf 31187849276) (lf 118501) (lf 118501))) (node (node (lf 71179) (lf 13426105548816) (lf 71179) (lf 71179)) (node (lf 14914706987) (lf 15414400696350) (lf 14914706987) (lf 14914706987)) (node (lf 8177095005538440) (lf 11700598232072) (lf 8177095005538440) (lf 8177095005538440)) (lf 62773995)) (node (node (lf 39660179) (lf 53577292) (lf 39660179) (lf 39660179)) (node (lf 25684176551) (lf 7260510969424942) (lf 25684176551) (lf 25684176551)) (node (lf 30253883025) (lf 6274108103346196) (lf 30253883025) (lf 30253883025)) (lf 32946899156)) (node (node (lf 57768090) (lf 7894512839983120) (lf 57768090) (lf 57768090)) (node (lf 33738815147) (lf 48820282) (lf 33738815147) (lf 33738815147)) (node (lf 31765065) (lf 8597928093448228) (lf 31765065) (lf 31765065)) (lf 201993))) (node (node (node (lf 51726981) (lf 212315) (lf 51726981) (lf 51726981)) (node (lf 31321313929) (lf 7892865451577374) (lf 31321313929) (lf 31321313929)) (node (lf 101059) (lf 58543142) (lf 101059) (lf 101059)) (node (lf 117349) (lf 54591568) (lf 117349) (lf 117349))) (node (node (lf 9434640309031940) (lf 17480959458328) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 16378768215182) (lf 25813876776) (lf 16378768215182) (lf 16378768215182)) (node (lf 10891856397) (lf 38807564) (lf 10891856397) (lf 10891856397)) (lf 62248653)) (node (node (lf 55913093) (lf 5569595485728784) (lf 55913093) (lf 55913093)) (node (lf 17068599) (lf 7895066622332974) (lf 17068599) (lf 17068599)) (node (lf 124627) (lf 32787982356) (lf 124627) (lf 124627)) (lf 17345866297)) (node (node (lf 17055249) (lf 30102568976) (lf 17055249) (lf 17055249)) (node (lf 50690733) (lf 14594330372160) (lf 50690733) (lf 50690733)) (node (lf 63051) (lf 32792700966) (lf 63051) (lf 63051)) (lf 218399))) (node (node (node (lf 52252295) (lf 202089) (lf 52252295) (lf 52252295)) (node (lf 25144153739) (lf 6767927609027614) (lf 25144153739) (lf 25144153739)) (node (lf 8036632797480068) (lf 15971285258290) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342693) (lf 12668308058162) (lf 64342693) (lf 64342693))) (node (node (lf 27824824975) (lf 13767291998254) (lf 27824824975) (lf 27824824975)) (node (lf 14968341) (lf 7260510700989484) (lf 14968341) (lf 14968341)) (node (lf 6020685853485732934) (lf 46687244) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 66969295)) (node (node (lf 78361) (lf 7188488930737168) (lf 78361) (lf 78361)) (node (lf 25952612009) (lf 7894105623393334) (lf 25952612009) (lf 25952612009)) (node (lf 8600134121530516) (lf 16237694343188) (lf 8600134121530516) (lf 8600134121530516)) (lf 65918651)) (node (node (lf 11817509) (lf 7892864646271000) (lf 11817509) (lf 11817509)) (node (lf 8471207455) (lf 17481623728200) (lf 8471207455) (lf 8471207455)) (node (lf 104091) (lf 31720003626) (lf 104091) (lf 104091)) (lf 216367))) (node (node (node (lf 27022135943) (lf 215971) (lf 27022135943) (lf 27022135943)) (node (lf 14641547789) (lf 7894514719031326) (lf 14641547789) (lf 14641547789)) (node (lf 14112033289) (lf 16797532743742) (lf 14112033289) (lf 14112033289)) (node (lf 16267907625) (lf 8601229312710712) (lf 16267907625) (lf 16267907625))) (node (node (lf 4464141) (lf 51213370) (lf 4464141) (lf 4464141)) (node (lf 30702101) (lf 27425544236) (lf 30702101) (lf 30702101)) (node (lf 10892384841) (lf 25534954508) (lf 10892384841) (lf 10892384841)) (lf 124531)) (node (node (lf 79387) (lf 6556269740055568) (lf 79387) (lf 79387)) (node (lf 8471209515) (lf 15417621921846) (lf 8471209515) (lf 8471209515)) (node (lf 126675) (lf 31718430756) (lf 126675) (lf 126675)) (lf 8989227831901374)) (node (node (lf 24606232199) (lf 8949357889481752) (lf 24606232199) (lf 24606232199)) (node (lf 34276212383) (lf 55636052) (lf 34276212383) (lf 34276212383)) (node (lf 48671) (lf 31722100786) (lf 48671) (lf 48671)) (lf 211265))))) (node (node (node (node (node (lf 4650039322884967428) (lf 222127) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31052353159) (lf 25004373016) (lf 31052353159) (lf 31052353159)) (node (lf 34275686047) (lf 66649208) (lf 34275686047) (lf 34275686047)) (node (lf 115297) (lf 25549634616) (lf 115297) (lf 115297))) (node (node (lf 27017941637) (lf 213919) (lf 27017941637) (lf 27017941637)) (node (lf 31859235493) (lf 7261745772531742) (lf 31859235493) (lf 31859235493)) (node (lf 5912387943877871624) (lf 32804503668) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12674634408300584) (lf 13494283962428) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 10876099081) (lf 51216448) (lf 10876099081) (lf 10876099081)) (node (lf 10844766130423828) (lf 27693980716) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 13040393745) (lf 11426525629454) (lf 13040393745) (lf 13040393745)) (lf 64349875)) (node (node (lf 95899) (lf 6556819495873552) (lf 95899) (lf 95899)) (node (lf 5660817893911712794) (lf 7190831030108218) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 102039) (lf 6626916047021092) (lf 102039) (lf 102039)) (lf 26405626232896))) (node (node (node (lf 3412485) (lf 221519) (lf 3412485) (lf 3412485)) (node (lf 14107824649) (lf 14588961663000) (lf 14107824649) (lf 14107824649)) (node (lf 33849913) (lf 55396388) (lf 33849913) (lf 33849913)) (node (lf 120551) (lf 31188373566) (lf 120551) (lf 120551))) (node (node (lf 44899979) (lf 51191824) (lf 44899979) (lf 44899979)) (node (lf 25681548967) (lf 23129511976) (lf 25681548967) (lf 25681548967)) (node (lf 20748875) (lf 31174217736) (lf 20748875) (lf 20748875)) (lf 62772939)) (node (node (lf 7400970914441363) (lf 30115950688) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25683650215) (lf 6768204634420270) (lf 25683650215) (lf 25683650215)) (node (lf 59089613) (lf 8596276678510612) (lf 59089613) (lf 59089613)) (lf 33353271)) (node (node (lf 5155429569463331854) (lf 7261743893483536) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004828826) (lf 13769696645184) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 59093705) (lf 16239841826852) (lf 59093705) (lf 59093705)) (lf 206093))) (node (node (node (lf 18616839) (lf 217441) (lf 18616839) (lf 18616839)) (node (lf 15967659051144) (lf 7189452882466846) (lf 15967659051144) (lf 15967659051144)) (node (lf 5840188786643076100) (lf 55406648) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30726757) (lf 32005741676) (lf 30726757) (lf 30726757))) (node (node (lf 10615529999) (lf 42810398) (lf 10615529999) (lf 10615529999)) (node (lf 30174771) (lf 27424495656) (lf 30174771) (lf 30174771)) (node (lf 31864494795) (lf 12254091692044) (lf 31864494795) (lf 31864494795)) (lf 31869737645)) (node (node (lf 14433815) (lf 7188076613873680) (lf 14433815) (lf 14433815)) (node (lf 16257413687) (lf 27426068526) (lf 16257413687) (lf 16257413687)) (node (lf 6128138514200037396) (lf 12251964662804) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 6777925770117435448)) (node (node (lf 25461273) (lf 6062590089247768) (lf 25461273) (lf 25461273)) (node (lf 8740697631) (lf 50393152) (lf 8740697631) (lf 8740697631)) (node (lf 113363) (lf 8597653483974694) (lf 113363) (lf 113363)) (lf 208165))) (node (node (node (lf 9808654857) (lf 207213) (lf 9808654857) (lf 9808654857)) (node (lf 8245948021818506) (lf 6768202486936606) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 52792967) (lf 16791473536562) (lf 52792967) (lf 52792967)) (node (lf 27577895) (lf 8598479728314418) (lf 27577895) (lf 27577895))) (node (node (lf 27824823943) (lf 15416559452206) (lf 27824823943) (lf 27824823943)) (node (lf 13388309) (lf 7190416834196524) (lf 13388309) (lf 13388309)) (node (lf 28105873039) (lf 60870668) (lf 28105873039) (lf 28105873039)) (lf 34288279215)) (node (node (lf 20574972553) (lf 8947707548285968) (lf 20574972553) (lf 20574972553)) (node (lf 25818393768) (lf 13218598649910) (lf 25818393768) (lf 25818393768)) (node (lf 61017) (lf 6274522567693348) (lf 61017) (lf 61017)) (lf 6886012574028577854)) (node (node (lf 15691170269858) (lf 7048714587756568) (lf 15691170269858) (lf 15691170269858)) (node (lf 17062194719) (lf 30118297676) (lf 17062194719) (lf 17062194719)) (node (lf 25475661) (lf 12254917452842) (lf 25475661) (lf 25475661)) (lf 219445)))) (node (node (node (node (lf 83589) (lf 197959) (lf 83589) (lf 83589)) (node (lf 8104935117636742) (lf 13214572118040) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34275679903) (lf 29973563404) (lf 34275679903) (lf 34275679903)) (node (lf 15491736383696) (lf 31723673656) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 27022144137) (lf 215423) (lf 27022144137) (lf 27022144137)) (node (lf 31724755626) (lf 8950595645378590) (lf 31724755626) (lf 31724755626)) (node (lf 31327621829) (lf 19094576136) (lf 31327621829) (lf 31327621829)) (node (lf 61196969) (lf 16792818870332) (lf 61196969) (lf 61196969))) (node (node (lf 27955371144) (lf 52512328) (lf 27955371144) (lf 27955371144)) (node (lf 5588619561984091174) (lf 30109909036) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 13040390673) (lf 31712663566) (lf 13040390673) (lf 13040390673)) (lf 125557)) (node (node (lf 49100435) (lf 6768200607888400) (lf 49100435) (lf 49100435)) (node (lf 25416263339) (lf 26892341306) (lf 25416263339) (lf 25416263339)) (node (lf 25473621) (lf 8597240898675748) (lf 25473621) (lf 25473621)) (lf 203659))) (node (node (node (lf 18094597) (lf 218453) (lf 18094597) (lf 18094597)) (node (lf 31317118629) (lf 8952244107526168) (lf 31317118629) (lf 31317118629)) (node (lf 25953925304) (lf 14524548673572) (lf 25953925304) (lf 25953925304)) (node (lf 124651) (lf 31189946436) (lf 124651) (lf 124651))) (node (node (lf 13904191757451) (lf 13423691717656) (lf 13904191757451) (lf 13904191757451)) (node (lf 32128196267) (lf 12529524829224) (lf 32128196267) (lf 32128196267)) (node (lf 61710027) (lf 8597237140579336) (lf 61710027) (lf 61710027)) (lf 8812479994762410)) (node (node (lf 22292997) (lf 58820192) (lf 22292997) (lf 22292997)) (node (lf 6697699689188502) (lf 7261198164197422) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 30253879953) (lf 11427330935828) (lf 30253879953) (lf 30253879953)) (lf 66973367)) (node (node (lf 15281266963606) (lf 7262018771392528) (lf 15281266963606) (lf 15281266963606)) (node (lf 17070651) (lf 14044574554176) (lf 17070651) (lf 17070651)) (node (lf 48733) (lf 23934297126) (lf 48733) (lf 48733)) (lf 213273))) (node (node (node (lf 39654023) (lf 197987) (lf 39654023) (lf 39654023)) (node (lf 14373640747) (lf 23126890526) (lf 14373640747) (lf 14373640747)) (node (lf 30791799493) (lf 60931688) (lf 30791799493) (lf 30791799493)) (node (lf 64344805) (lf 62455918) (lf 64344805) (lf 64344805))) (node (node (lf 21378702987) (lf 51204136) (lf 21378702987) (lf 21378702987)) (node (lf 12806297306258) (lf 8952246255009832) (lf 12806297306258) (lf 12806297306258)) (node (lf 31867640517) (lf 43535372) (lf 31867640517) (lf 31867640517)) (lf 12886153764588590)) (node (node (lf 48050839) (lf 5921851526102032) (lf 48050839) (lf 48050839)) (node (lf 17068585) (lf 15416548180014) (lf 17068585) (lf 17068585)) (node (lf 29181184661) (lf 8597651068055572) (lf 29181184661) (lf 29181184661)) (lf 6777925769845846072)) (node (node (lf 22051) (lf 7188490004479000) (lf 22051) (lf 22051)) (node (lf 17062723127) (lf 7895482428857416) (lf 17062723127) (lf 17062723127)) (node (lf 114379) (lf 23935345706) (lf 114379) (lf 114379)) (lf 207143))) (node (node (node (lf 4758337233298133510) (lf 209263) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 6051088909) (lf 12803060560926) (lf 6051088909) (lf 6051088909)) (node (lf 10890808901) (lf 15349992946744) (lf 10890808901) (lf 10890808901)) (node (lf 61198023) (lf 16791476693042) (lf 61198023) (lf 61198023))) (node (node (lf 7258857692533894) (lf 15419383005238) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16019989) (lf 25814925356) (lf 16019989) (lf 16019989)) (node (lf 32132404879) (lf 65548) (lf 32132404879) (lf 32132404879)) (lf 62771921)) (node (node (lf 29173822101) (lf 6133919832889360) (lf 29173822101) (lf 29173822101)) (node (lf 25818386584) (lf 13768354467894) (lf 25818386584) (lf 25818386584)) (node (lf 6165082517612825622) (lf 23933772836) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34291445439)) (node (node (lf 85543) (lf 23125317656) (lf 85543) (lf 85543)) (node (lf 25954186911) (lf 15420843147342) (lf 25954186911) (lf 25954186911)) (node (lf 115421) (lf 12942112225322) (lf 115421) (lf 115421)) (lf 214327)))) (node (node (node (node (lf 83591) (lf 216393) (lf 83591) (lf 83591)) (node (lf 5513169417) (lf 7895063669542936) (lf 5513169417) (lf 5513169417)) (node (lf 8950050334530718) (lf 32804497420) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 52837) (lf 25550683196) (lf 52837) (lf 52837))) (node (node (lf 7048439726935172) (lf 209281) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8468059687) (lf 27690310686) (lf 8468059687) (lf 8468059687)) (node (lf 31327621769) (lf 6626087655197704) (lf 31327621769) (lf 31327621769)) (node (lf 29153899) (lf 16793892612164) (lf 29153899) (lf 29153899))) (node (node (lf 54600328) (lf 14595960645708) (lf 54600328) (lf 54600328)) (node (lf 24878343847) (lf 6556823522405422) (lf 24878343847) (lf 24878343847)) (node (lf 28105874065) (lf 8316175283941390) (lf 28105874065) (lf 28105874065)) (lf 64349412)) (node (node (lf 49362068) (lf 7050087903559696) (lf 49362068) (lf 49362068)) (node (lf 33738290859) (lf 28502960186) (lf 33738290859) (lf 33738290859)) (node (lf 25473609) (lf 8597653215539236) (lf 25473609) (lf 25473609)) (lf 222127))) (node (node (node (lf 51712645) (lf 217431) (lf 51712645) (lf 51712645)) (node (lf 24874666633) (lf 6766965536346142) (lf 24874666633) (lf 24874666633)) (node (lf 50690232) (lf 16797525927972) (lf 50690232) (lf 50690232)) (node (lf 124579) (lf 31193092176) (lf 124579) (lf 124579))) (node (node (lf 9434636550935556) (lf 26212364312) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32123997839) (lf 25008567336) (lf 32123997839) (lf 32123997839)) (node (lf 105037) (lf 16785839548424) (lf 105037) (lf 105037)) (lf 25028547090476)) (node (node (lf 40184453) (lf 34142485624) (lf 40184453) (lf 40184453)) (node (lf 8668436978551958) (lf 7191379175313454) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 43603) (lf 24734887956) (lf 43603) (lf 43603)) (lf 17345867321)) (node (node (lf 8139281) (lf 7895887229528080) (lf 8139281) (lf 8139281)) (node (lf 25953662637) (lf 14182013508672) (lf 25953662637) (lf 25953662637)) (node (lf 42571) (lf 27960844326) (lf 42571) (lf 42571)) (lf 210207))) (node (node (node (lf 43851399) (lf 209251) (lf 43851399) (lf 43851399)) (node (lf 25144679083) (lf 23395327006) (lf 25144679083) (lf 25144679083)) (node (lf 7473132551373956) (lf 14524552343602) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245573) (lf 8175442626375730) (lf 62245573) (lf 62245573))) (node (node (lf 23526186631) (lf 13424771230766) (lf 23526186631) (lf 23526186631)) (node (lf 8527424342803602) (lf 23398997036) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16247378252996) (lf 12942094390284) (lf 16247378252996) (lf 16247378252996)) (lf 66969319)) (node (node (lf 48053911) (lf 6555170228419600) (lf 48053911) (lf 48053911)) (node (lf 31748649) (lf 34136980526) (lf 31748649) (lf 31748649)) (node (lf 32939281045) (lf 13076598389780) (lf 32939281045) (lf 32939281045)) (lf 66975467)) (node (node (lf 87715) (lf 21246262296) (lf 87715) (lf 87715)) (node (lf 8471211567) (lf 30117249096) (lf 8471211567) (lf 8471211567)) (node (lf 128723) (lf 26351274026) (lf 128723) (lf 128723)) (lf 203051))) (node (node (node (lf 27015844487) (lf 211321) (lf 27015844487) (lf 27015844487)) (node (lf 14641550861) (lf 7190827272011806) (lf 14641550861) (lf 14641550861)) (node (lf 14112034313) (lf 28368240696) (lf 14112034313) (lf 14112034313)) (node (lf 60657319) (lf 8598480533620792) (lf 60657319) (lf 60657319))) (node (node (lf 7259959083209862) (lf 15419384053818) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 30700053) (lf 26888671276) (lf 30700053) (lf 30700053)) (node (lf 8389164252630158) (lf 16792278822924) (lf 8389164252630158) (lf 8389164252630158)) (lf 62511312)) (node (node (lf 14868143221908) (lf 11839108831248) (lf 14868143221908) (lf 14868143221908)) (node (lf 8202774059) (lf 7895480012938294) (lf 8202774059) (lf 8202774059)) (node (lf 126681) (lf 26349701156) (lf 126681) (lf 126681)) (lf 17557085600958)) (node (node (lf 24607806119) (lf 7893826718952472) (lf 24607806119) (lf 24607806119)) (node (lf 34276212407) (lf 15421648453716) (lf 34276212407) (lf 34276212407)) (node (lf 49759) (lf 24742752306) (lf 49759) (lf 49759)) (lf 212283)))) (node (node (node (node (lf 99979) (lf 213327) (lf 99979) (lf 99979)) (node (lf 14103629321) (lf 27420301336) (lf 14103629321) (lf 14103629321)) (node (lf 17071677) (lf 14526155098132) (lf 17071677) (lf 17071677)) (node (lf 120549) (lf 31724722236) (lf 120549) (lf 120549))) (node (node (lf 3938827) (lf 14044983498768) (lf 3938827) (lf 3938827)) (node (lf 14910510607) (lf 30106239006) (lf 14910510607) (lf 14910510607)) (node (lf 8177644761352328) (lf 24731742216) (lf 8177644761352328) (lf 8177644761352328)) (lf 65919723)) (node (node (lf 40708755) (lf 54085198) (lf 40708755) (lf 40708755)) (node (lf 25684176535) (lf 7893829671742510) (lf 25684176535) (lf 25684176535)) (node (lf 54894225) (lf 6485214337452052) (lf 54894225) (lf 54894225)) (lf 64342228)) (node (node (lf 29577262228) (lf 13213498376208) (lf 29577262228) (lf 29577262228)) (node (lf 33737762475) (lf 34140126266) (lf 33737762475) (lf 33737762475)) (node (lf 31765017) (lf 12941306918948) (lf 31765017) (lf 31765017)) (lf 206089))) (node (node (node (lf 13491068014725) (lf 207763) (lf 13491068014725) (lf 13491068014725)) (node (lf 12667110115464) (lf 22590017566) (lf 12667110115464) (lf 12667110115464)) (node (lf 102083) (lf 29974134822) (lf 102083) (lf 102083)) (node (lf 28627557) (lf 31736256616) (lf 28627557) (lf 28627557))) (node (node (lf 9434640309819908) (lf 13426109218846) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 16380782793870) (lf 8950047231737896) (lf 16380782793870) (lf 16380782793870)) (node (lf 14651005453) (lf 12664262633484) (lf 14651005453) (lf 14651005453)) (lf 62248621)) (node (node (lf 14588969297028) (lf 5921439209238544) (lf 14588969297028) (lf 14588969297028)) (node (lf 14970409) (lf 13767280726062) (lf 14970409) (lf 14970409)) (node (lf 108179) (lf 38862868) (lf 108179) (lf 108179)) (lf 16271069753)) (node (node (lf 25443857) (lf 8952243033784336) (lf 25443857) (lf 25443857)) (node (lf 25819444396) (lf 28504533056) (lf 25819444396) (lf 25819444396)) (node (lf 38427) (lf 43581478) (lf 38427) (lf 38427)) (lf 220447))) (node (node (node (lf 70153) (lf 207209) (lf 70153) (lf 70153)) (node (lf 31587128971) (lf 7471615056047134) (lf 31587128971) (lf 31587128971)) (node (lf 20746823) (lf 15972895871026) (lf 20746823) (lf 20746823)) (node (lf 60132005) (lf 8597929972496434) (lf 60132005) (lf 60132005))) (node (node (lf 27829019279) (lf 13770113454126) (lf 27829019279) (lf 27829019279)) (node (lf 30700083) (lf 7471616935095340) (lf 30700083) (lf 30700083)) (node (lf 6020121941324106766) (lf 48263180) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 66969263)) (node (node (lf 6565397) (lf 7469963909544976) (lf 6565397) (lf 6565397)) (node (lf 25952611993) (lf 25012237366) (lf 25952611993) (lf 25952611993)) (node (lf 8599858840176788) (lf 16787450161172) (lf 8599858840176788) (lf 8599858840176788)) (lf 17488499299514)) (node (node (lf 5263725831013024772) (lf 11565304664088) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062196783) (lf 34143796296) (lf 17062196783) (lf 17062196783)) (node (lf 128667) (lf 32793749546) (lf 128667) (lf 128667)) (lf 220463))) (node (node (node (lf 20573393541) (lf 219513) (lf 20573393541) (lf 20573393541)) (node (lf 14645746189) (lf 13215377424414) (lf 14645746189) (lf 14645746189)) (node (lf 14114132489) (lf 29980426302) (lf 14114132489) (lf 14114132489)) (node (lf 12674634408839208) (lf 16242526181432) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10876100109) (lf 15418975371328) (lf 10876100109) (lf 10876100109)) (node (lf 30689813) (lf 8950872402335788) (lf 30689813) (lf 30689813)) (node (lf 13040393805) (lf 16799258171404) (lf 13040393805) (lf 13040393805)) (lf 30729779)) (node (node (lf 15482395) (lf 6767375974161424) (lf 15482395) (lf 15482395)) (node (lf 5658706694147429402) (lf 30112530486) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108183) (lf 31986867236) (lf 108183) (lf 108183)) (lf 17347441249)) (node (node (lf 31052354215) (lf 7260782894543896) (lf 31052354215) (lf 31052354215)) (node (lf 25684700831) (lf 34146942036) (lf 25684700831) (lf 25684700831)) (node (lf 115423) (lf 31990537266) (lf 115423) (lf 115423)) (lf 213313))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda46632548bc1197c65e2c486617fbc2720a78b4a0bb5feb2e58b9a1d25f073029f057b6c8027b65fe727581e57f8c1820865f332e68b8a7cc5fdf0459d997e5cbfe7e55fdb34290f17f5dd9e0cc5fd303f80e60115fcf1a988517f2c6a67f1ce223a45fc30bf9fc1783ca727835fc31889fbf1c18fda3fbd10e3fb5fbb29b888a2a25d4375086213f5d1163f55fb72f78c0a2d48c21371cdc67ea5fb33a49d437508fd57ebdf1e43b506744590662b75fab3948e5a31d5fa73019f5a1fe8b123bb5e0b29c9e097e8cbfe2968b4e306500b40390097e7cb522ff8bde2998c1d7e6d122411d0e24115d6739286867595f972998c257e4cc0a2039d6d7e3c7d61dc88597cdc3027cd5f8b29e8bc17e1c1c20115f8328f89ed7decc0a7de5f7f2c08b127dec7de75b4f7f4038f7d7ddcbda2948c1d7dcc2160bc5f6f17d9b217dac6223f7d0fa3f74f6343e8f617d9d1163f586217bcdef24445f6336e89e17d7cc061fe8eee2ef835d7d6cc061fe9d517d5ceae3aa8c757d4ca7a3aa8e197d3c53e7105f4b3018eb22038ef92aeca722ae5f472fa8a2e25489a12acca722ac5093425909104dcc062078dbe3bd413304c801204d5f433718dca31d5f3f3688dae31d5f3b1a086217cdcc0a1fa9f330ab835d7cbc3020ce5dbf0aa9dbd7cac31606783593fad00e3fa5f2735184c97c8d0827c7d1164445f1b2fd8e4e1e78ecd7c5cbf639387ce3b35f1309b82620115f0f16286057c2c90e415d056409d10e4095f071ff82ae75b4f5f415910e3d75f030a582ed7bfccd63ba4f7b4258f797bece927bdd09242590fd7bcd1163fe5eef0a78e5e1995eeb0a59d6d3dbcbfe3db5ee70c5835d0efc0620ef5ee32d18be62ad4f932f888962ad4f330358f924418f317b7ccee33a8b157b6ceb27b5ce5e3bb4c833208e7233f5e730ea8cee79c5eaf0ea86ce1928b1633b9ead7b4cc5e319824a16a4f674258f652abccb62ab5ecf3148e2d7b2cc5e38b5ec7142877d7aecce27ae5ec332a8d917afc1562f05e233398d5278884217aec0ae10850d30ec90d1051cd3614f81461295eb702a8b157acc242167c3b21675eaf02e84197aac27e7a9cbe60ce5ea37938f817a7c3b231085a57a6cc427a5cc5e3645e9332a8e2d7a3cc9e38b4ec73b18d9d7a2ccda31d5e8723380457a0c14205e5e7f0ec802a1695e7b3279e3979dcb462c54aaf2ab8e3d79cc0ba1075da701d9da542ed0ea42e431f0c8831e0115d4344590ed3c4cf120034fc315480ae1328c4e1084f173c5800d3dacd562f0499f0e99d41264c99e2648bc13cbcf2e3da4faf3f090ea3eb43d70e98ca60f55e6f32c9e6b0e983d5799c0b22c548bb21e88b9798c0ba2c55df334c839e050898277c5e5f02b8419796c412105802631384d1795ccba0f3c3a60f35df377c84a5794c05e0508d732608d7177ac3a677a50d30909e053c9cf264345e4f4418f913e6c3a601e8cbe0f54f1f3c78f9942bcc363c990ad792cd3e3508bc1791c1520529e430ca8bc178fc03612e85a978ece0e38b43db0e980160f65e370e983d978ccfaa3d15def0e99ded78bc87a01e8cbe22c5e2b21e807a32f88b5789c3a632983cd3ead1063ea5e2300984c926ccaf219b49a726c8b922695e1f21e88ba0118bea786c95a26a5e1700a88ce09f8b562504d7335c817a784d0ce3d3d07e3d35e0f2d19e0b2f98ab9405cf4a43a9015781ce0e16a5e0305084ee05e43cb0e983c977fc3a601e8cbe0f44f8743a8f8577ecd5a05684cd77dcd4636450a73eb8d363c790a630d5df335a8faa44190c577bc71277ac59e168801a31083d93dbcbd62d08c1d07ad1163db41e7079802607a5de73838e35778c3b20c1830e16a5ddf0228cce0f95ddb0ec9d9e01182420cc5dd72b98ae2774c30a773c15a2f05dcb2b98ae20529dc70548bc1770c14e35184d1400d0f643e900140bd0e240b4a5f2ff8b4e2978c1d76fc1aa76d5dbb09f833176dc3020d65db33009d9176bceba3ad8c7576add760da89470c5804524ec9462ba8939769c87a2ab8cb622e4d4f0e98cbe0f64d4b3538d4a2f05da33818e2d767c3060c28045766cb560bc4d0f4218d0b443905530bcd0e30b8d09765c316057498b2538989412c96227c4edf3018b163b78bc13cacf2a4125d9323189ed763ceb23bc5d8b3ac8e1616a5d8764a993e10e994d760cd521345d7f397882d75ec4c2132830e35582f73568bc10b9c2f62bc82e51d1c72a05584cd1d0c7462ef8741359cd323595d770a883120da5d7315b842175bc31a0d75d6b19e8786759c58a1885d630a2825a0b25d5f2c28aee047893d756c58a1d78605755cb3e1a68e91753c2ea0bb81121b354ff53f9d4e54e837a4dd5d4f0e083924b154ff53f97860df933d2d7cb5e53f97860dd941d2d7dd4e54e83725154ac729b8ac62d78a91754c3020d753f34fc86a21a096cd4fcd41e19e93f1753c38e0e093a9752cbce2fb8a1a2cd8c15751cc6630f9d4301c83d974fc2421695d3b0e583bd) (ReplayFast.packedGroup 6 0x22f9e1d421cbca2c78a122229085854c1b20115f472fa9f46254a14f22d8cae26a614b07081ca011614702b900d809ccfa80961432faa0ad84fc1120b9613b0a59f2a76f9f1184dc596386613332f88b984bc29676d612b2e38335849cb120bc508f411908d848c2960bc60930a6a091847c0a2120611b2c289f1845c81a0d75f0b2228bd27c28a8d844dff62a4610f0a286820b2610b36f8ef9841c1ce76d61032f7833983fcd0a2a460fb2c4835d83dc2ae397881a19960f32ed89ad83bc80e83aceb23bb60e74118f75838cb36096a021837cb7a3b2490b2b7902e2424da72578da62785faf7c59fae75560db0198125415d0562a260d73c48f8140cd0322a260d37ea8ee9833cea63918efe3b34d4b35289de25a60cb25689a1831c8be26f60c301b88ad297cbde2975d5b0ac9d59343cd0e2a260bf2fa9fd582edf9a26e49872228a8e261a0b740d9059808cbca388a02182cc9c67e68ed1421ca8e34290863054c1f2f4888a3078a8d82bc3020cc60ab0a88045810c35a0c6882580fccb622c602b7f68a8938fc9522784e3338f8c4238c60233058d0e2a460030c09f832f983317d8c2a20934b8733984211bdc6f62e15e5b3c8906d78fcea63b35e233978eed353c07a3535e1f25389b9785c07622c5df30fb865d263c98e2f05ddf32888a9003c00e3d25dab04b9d7b019806e2ad5d730ac9d630298b152afc0722af5d5b0a9804544bc07678742672d28265445e02280a510f0049e15442cc0a76a51070eb9d7943ecb5680f50f7393a0013b1ccc63b150eb13b9df1439c67a75650e32ca9d61437c5fa81050d728c9f61430cc027e043bf32583bd42ac3ae7964fc30eb8fc1428c3ae788509f00e9e3d425c43e777500f0ea9d71164c3a216443e70e683e5129c39e12944ab0e784a9128c39e128488f21c888d224c8722244a9729b8a9526fcbf226f4a9329b8a912a2ca6e2a24c172fb8c153b3cbf63b3434f2fe834d3b4cbf63b44ecb2fd8ec93b6cbf63b649cb2fc89c9271cbf227149bb2fc89b9270cbf22704fd34038fd13c6d0963c6400f43a800d3ced0ea3ce506b44290693c5d10a3c55013442901140dd0e240d4fa74388fa53d5d0fa3d5507f43e90f5380d10e380501f443901d08dd10e08d4fcb4438fc92e1d1162e14ff73fd912d41ecff643750773fd90c1406cff64064f3f41f8f3d30dd10630d48c344188c13c4d1063c4507344190d5380d0e63804c374278c3541bd0aa30d506b4288c352e1d0762e1501f41e8b852b7d06e2b74f5741a8add3c6d0722b748c340788c108dcf5608d400f3c6800d829ccce0fac39a0fa60a31cc84c631784c2827c03616a609b0c0a0970a5835d3b5cbf63b55d573929d557bfcc067bf5f772ff9f7580dcb5680d603328ca0317b9cc0a7b95ee329c9ee17aec3aa7ae41470e78145797c3aa7975dbf3029dbd76dcc0a76d5dc30eb9dc1781c3b27815d8f3019d8d412cc024125d8b0ec9d89760c3ae76048ab21e88a922dc87a22d4e1b29e8e191d1c3ae1d1424f29f824d0f4c3a60f4441f0ea841d108c3aa10844c30eb84c1309cbfe3094c1b2ff8c19106c3aa10644170ea8415104c3aa1044ac329c8ac12adca722ad4abf29c8abd25ac88225a48af21e88ad22cc87a22c49e730089e530acbfe30a48d721f88d5134c3ae13444c70eb84c5133c3ae13344cb0eb84c927acc0227a49e330089e127bcc0227b49f330089f13becc063be4eeb3018ee93bccc063bc45ab0ec85a916bc3b216b45a70ec85a5168c3b21685d3f0ec9d3d0d9cc0a0d9435b30283590d7cc0a0d74eef3018eed3bdcc063bd4a432d38a417fcc7fe7fc5f533949f5177ec3ae77e5d773029d75824c0467c482920ba608f2f79f95822cbde7e8608701b89a1820c2520cc607f0c0a07b0ab88120dacc0a0da5d533029d5181dcb960cd6073094a06f2fa833181ac06604ba06700a827d818e01e241605f06d831a20183633028361816dfae3a46053301a051815c81a7cc60530ab881a7545eff3969efd813cbe609e8331812cb120bb604730088c62c5604317b85fe6c942670bb82f20999fd17cacc0a7ca50332218935290cbfe290502722f898a241902640c4c1f415890106ac19e06a8045290cbda2908c1d80fca6204582ea2c38941400d002214603b402885140ad0fa40a60370a581160ba60333709d91444d1162fd91123b3602f3a98bf61ed8e4e3b3602b3018dba3ba8ef22c28e5e20881be7e060271a58e4a3a65ed7302881a7b560233028dba06e8eea2c29f81807d03a4085d9330281d67644a8f29b8a8d308cbfe3084f23003907e3c8601b0458a6208a60172988df17b6cc067b660130b9a00f0ba829e1b35f632319f61802cb0e0ba505f425905d801c0b2078503b44590397c9c3ae7c960031f286253e4ca723e45fff33e8b3a03288be28289097bac80e3019ee975bcc0a75b5d876dc844e7614fbf4038fbd189c3e21895ffb28c9db13eed0e23ee5ff77f68e917fccc0a0ab831a)) (q (ReplayFast.packedGroup 6 0x9486767da8b264298a425af973e503828a3888bf684488ee2f4a22a5c74a4329090a73928e465c24a438838e222c9a1123a48b6643b90f23f59f1e3428a962218a420c090a65c2954a162828a1ec8621429cece80b87c2531414738c86ba87f9eb21b1825219d842642b81462b190a63929f6a5cfa2ba5cc414710986ba1b1825287f9eb238c90ae19d81460c08ac67daa2826028e223a9a1dd8a0cbca8a050af3808ac619da28a5bf945a60297f20a28ea68898e223f690ae3428bc62a4628b2b18bee3bf97fe519970a388828a392858a23b8c120e297be7348a624e14e035cf8efe5cc41473808146501d4e250383765cc414705193f65c294065bf41472b1a28a05197f18a2cefe519a2670dd9549051ce2229b8e4a516980a54f828a1ed8145380e2923808e4a8994e03380a28a5cb62678a4a2667daa28a54f62937da96fe8a2cbca8a262670a387b28a48b668af911e3b3a2658afcfde75962af6ef9bc239c9bb5819e0668ab9ba613c99a58abc4da13799c1819dae666284e66b25faf71199da1399bbd5cac01281956b701c94bf32e9e35512c01600d827d501cb32391837652f50a75b08e465ad4e0389f944a5ae94065ca94da5cd8e228ab9fad2b1cb3251248ef29b8ac6414906234290663cb90f20b288ee3a541470bf8ea62fd9d661628fda3f98fd63f78e023f28fee3de8f1a43b911e513860a1c3834e21d8e963b681460e58c8a33290a552fd4c252fa2ba53256b75ae96b65b0a2bb388a2358ade2aa7c361c701d88b93d6c1be08a4ac729b8ac62a5a2b60b28f5a3cb9066440a1c58adc8e623e906643b8e95512cb262cf94497c3cbd22a44cdb3378cda2c5544f1d89f0d2cdd44e2cd97ed8acccba38d62af2d9a11188dcefe54e5f6f88da2ae7db9cc18abc5ca1749b3d88ddb5288d9d1d444d11230553134fb94c20db93118aacfea41862a73028c0620d553b2f2a1114ddd53a4dd62a3090827d8a7cb268a6ce222f4a1118a5c88a2a3624f4dca24e514625b0db938587fc6761ae86c6094a25a87f830e1dc833a2f18bde21987de88fa2938a297f28a3d4520dd95358a2cb268a0e28a392a2818a2cb265c28e22391a1118a1ce927bddef630553fb3918e4a4fe6283388a11189fce46392970189ed45a0df93ad87fc7721ae87e23aca1fe74fa2773848eed54ed53a4ea837e515553b0e2836e54e53774a592c60dd937589cce1274f626f3839d3d89ad7fa2f29801899d7fe2f29809896e25a898c772219625f00584c9896c6c609486ba1f787e28928bc62f7a23e89694665528376602625b2fd8e463bf97f251696fe54f8a6e2c98e220a28a920db90524188d0a4de90663cb90f2843a19602f88ee08b8a625eb6257516836e54f625328d8c25893c36e54d624b0c3a2471dc8339890d462551836e4e0623f600946288ec37655162371709cdd733cbea0ce58cf3fa9129290ca6e2c9a1de5c294665cf8e4a0a29d56162a11243b90fe6339cce2f28bd24198f6660297da8438a4223997bd877cb26391a1123a48bca2f490ee43c90fe7c78d0a3d98ece2a59f1e2fd8a6e883a1de80ba10e0a2a22a41988e65c761df1e08bf65af96fe5ba87c229094c65b8835e0a0a1de0b262334178fcd438d452519940e4fd8efe162945a7338c267e88a4e50d888a50f50af0a28a6e2cf86763bf90e22a48a962da8bd242b97325c9a22f2938c2542bc8722fd8e4a19d858a1eda2267318fda3f98fd63f788563f28fee3808f1a43b911e72f860a1c38e963b687620e58c9634d8cca0ef90ae3e3622b5cc8a425c950e32fd8e4a0a28a6e2cf90524188d0a3f590663cb90f24388e9623ba2265cc9fa25c762271ed9d65805cd228056223031838a5ed9fa26004e778868e76887ce225bd621b388945139de21a39d8e225ff87b65cb621b38897fe4dc8efe7e597f139dc28a39d8e225ff972e3bf9d665fc8fe67e88f665ea80c684360772efa075885cc222158af20d7620f4fd9462519940e3928b26388a20d7dad4525bd97fe5fe972e0a28e4a80b87b61629f6a44762132ef8b960cc620f816a02d882c8566ab62072318a32250620304786c20a79d9987fc30e1d248a3228827a7b861fb36f8ef587dcdbe3bc51134449081521c69a52161f342389c587bca5608861eb0058125261cb2226161e705380453f0c14e3f061e31f5885d30dccc630d61df2399065876cd5215584c9839e0e627161d73a987be3b361d316e8705873c8822f061cb36f9d8d871c8e23a561c322189a186fcdba27861bb1fd8dce3bd61b77d58ee986cce463a461af0fb84811d2ceb21d261ab1fb9f563bb61a74068f8d868dc6a2a19a7d867cb52863619b32b88b1865ce4a1a18e950c5c3160718359864c8d62c5618f2f78c21862c18a83160b72f4898a82d8a897f6ca8a7f68e89861c95a26b61833828e2d85fc6863a4617b3ac8ef985dc8c627861730a782f185bc29a0ba616b04582e5859ca5626a61632bba15f2c482e9856cbba26a6157) (ReplayFast.packedGroup 6 0x4f893ae7548b1204d48c31ae86c688b82362b18a428888e32025808e2308e424fe88e38848eed230ce221b186ba19d8e9243b8fd64fda10e5009cde88e859d025e242290a22e38886c608d8ac619d80961f787e2230825a0dd9f6a55248c302587e288b8a4238886c6890887638c9ca1025e242290a22e1b182362b186ba19da236025a20e21dcefe519409719d86ba08da24288b86c62b18a4288d87fa1fd80964fd42573178e35025cbca38893ae0258a924148fd65004097109809650341970468e75025c28e095825e3928bca3888a6e2fb932288a8fda3f98fd63428f1a43b8a8a21d80968658c862388cca34090b2230819a065915a3c462371e0a2361fe83765318e222f2825a2a490523f5828a75994e188dce220969f6a2f28a9234290f24148fd65c2828a7559d663805f6b391a235290c6c688ba2421ae8a427da87fa8a35f6b5ff86763bf9f6a1f7a28d8a4c28e633e02e633a225290e24202386c61ae94520dd838a54d93720c0a23a0d881b6067832e1de877258584c21678a4188be22e5fe623b0c482a20d7622f023a216890808e1b186ba5189706096a23a0c0973a162a22e215835e0d882a21679a860e287ae4e081b65aa624308da24260052534948331890c23689097f18a2ca6208b62831f8886589ac7de2196243890825a388808e38c9a797d8c3127d862431b1823651662337549cc60a8859d88ac7b288a622f0c0832d88ac28e4c882fe3f98f7a0d36223023a2170c387720cb43370c0833587fe2aa4c861df13e9a75843d3f6162940d839cf3e42f5f7f3ac9f7e3bb60d702b842182ac94e27053b33bf93b1805c3c67ea5fbf2ed8ef1657c2aa82a58471f7973f1db88652f6c1b60d846232f68621500d402503544f16287b27ef932150acb262ce9429510c7f206d8365509d2523088aee2bc9f5d496c5267708511494cb9a2e587fa83e8a531fe8eed289cdbe379490b2f6a22d239cbf222f8909221d02e2b746232948c25181c1d60d842371ae86c6023823622186224948b2639288e62f7860a19d8e221628a26096828a38c984618188ee3f18fd675987b27e89519289ce224948b262398a262f4925a2228a8a4148fd6500d3ae4c8c28e8054a272f78c262c98a6e239932239293ae50f8bfa0a387b22899d665118fe622f8f194c8dfa288b9425496cbde7e89435494c8e62f7860a82394e2503836e4c946232f79f961884f670c1859d188c08e23995362f7808e18286c6188932250046232f782360a3888639286c619d858a0bf87b21888fe63de834e4dc836e062a2525104a971d688561c18ea23bb48871b1808e2214a8f839834d221c8e62f78885181da8a181859e1d683060cd42370238236239cbde0c0a2160cd460b0c387720cd42372f786c61ae94c64fd836e7e59315023d73e2a386ba02394c61ae86c602381465bf41931de8525051c3764fd408f1b188e62b18a8e0518e321aea1fe7ac825219d995e02397f20dd9451023c6c619d842629b828e2fe8e4a8779252516925a5cc8e2216282fe1ec9d667318fda3f987f63f28d0a08d8f663de8f1a5a8944e1828a96843834e06483be015808e83561df2f2828e3888a924148fd60dd940e805c7b2759595f2b195366579fa754f93ae734c38a4b2595f392953e53893ae3888bee162828a23b953a5468c122989cd14c8c36e4c8573f1b18bde3088b1a7e88a8e2398e325ca86ba87f9eb20948676823a0da5cf995e50393f6886a1dd657d95e0db9315657d95e6f2c36e4dc595f39282862fe8e2223b836e4d5573f53194e254693ae4b2953616280c6388995d5cbdfa62e59f2d2a3c6c687f81461fe83020d89f5a2c482a209f80722a38af22398e3251286ba7ac825219d9fa62e58eae7cb8c22133875a2b1972e6f2973e3888bca5bfa1de5cc5bcb5858bca587572f5cb95ca58595da1628e22655ca9288c86055cbd72e5cfc136290572f3888a924188fd218390e367684de6ef4a435cb96f65a6858a2904f873e18f492a3c77a14485260ce9dc22e585623be48e705186c651286ba87f9eb25ce9706518858a23998020dd95461fe83020d89fa62e58eae7cb877a58884ce29096aa06d838a4e04a431eb84966f248e71b181462f78c222bb8af27d788877e5a241051e1fe09486c61ae8676051973a60397fa5c1946216287b62fd8a6e2ca8e4e0a286223f68fe63428f663c682ca290a2224e09f9602f97fa89a8a8e22188e65ed8e773488a6224e4a4305186ba1b1a1fe6039706393973a3a987b6518828a19d858a1888fde4478eda36597fa2ca82523f98f660b28a6e2fd8f1a3f68d0a2f18bde2a39802239838a5eda0164e041471b181462f78a423088b4e1aea1fe0948e7638c972a438973e5b8a08e4c5a0da03199555cfc6ba1b1a1fe38c81462908bde0948e7619d8c222c68b4e5cf9eb2877c58a70050e32f78c222d39eb2438807688b88ad5cfd0a65af973e503971e5cb828a2fd88ed290c1463038e321aea1fe7ac86c6))) (q (q (ReplayFast.packedGroup 6 0x6a785b6693640f298926d902c3b666484f666564071cd8bc1900c4e270763f31f9886548adb36145521b397a3f1485d21627f8a12486521748a8a064855ad32d29ad149bc87a21f81162d58935484ca3e8ff52074818f0a3c1926d481d2063bf92118ffc88221fa1bd8feca62048592b64a994e6bd842e6dc63f72f98ab58fcc29e2c563ef0dd916d44ec37e44e63eb0ab866d8f9c71216a5a831629a818f8c1a625889e556acb1e30552e73658cf637947032f58ab51bfc7022e086fd4b7d2de56a81864b952df066818a4b7630b0538d528c263df28597498f6c37e4a163d736d8daa31d63d34ca87b24c663cf004801607b63cb47591da31d63c75e295020dd94218f0d62a366960d8d8e36256963bf15a84898eece1a31d63b73578c75425c39a42563b302881218ebcb062b982e98eacc4e13263a70eb84ce31880458e8c3824fb639f18e88318e4cce210550b311aa39141cd07242c589f1f98859604d852604844a627639b028809a15e63478d195058e5c7c25ac587b624985210a987943acc9243a6393338a38f028841d8e2cd321295717302a33e5c587d21ef94cd5c5cc0630295061ee97158e1d6a252b83764f86383599979236697718dfcce6105637702b84118cfe33e8dd637b1f49715597d87a604842e61452ff597818a4bf63773018c0a8dd965a1ea94a58ddcc06302878e1e494b18dcc0a2106636f02884118dacce21066367614989e10c98798d8d5a23bf95991bdc1f602180d11bcc6f21bd635f1ea879e1e494b58d6cf8605a63573d381698d4c7c255f54831e494818d3c7ce1ed94cd8d2cc06302964e52a87c259a63471ec97158d0cce6106633f3018c0a1e987a21e294e58cec08a0fa63373c298098cac5568ca63333008c0a8cbc09a07b632b3008c063548ce637463270539d818c8cd024b4d0763e8529f02681dd49fd27e51e938a0e2929d49fd2d20dd837e49f52d34ee836e4b4631f3399e5d2b6c0ae07b461f17785e66ce461b1878ada186631b112993d8c5c14e15484c905bc05e223901605b63130169d398c3c92278b630b15884c98c1d01a3d063031fc8bd97ddcb527dd62ff3668ed172cc8be28189bd196cb123ba8eee339856a19684216cac5e616e9add6c6db2a17985ba6c65b2b6ca85ce72c42cf02782ce66a4db336c88d227849272498ca201b88b508fcb2e2818c15052c23e05280452b2ce4a33e8e9526ed122449904642489ba2b28c158b4cb4a03f82760ba5bdb09c9f816f1d9c26b984fa70f5b3714984c56b5c06e328892622c5ad309c8ab564adad2112843264a5ad38b4992167ddb0613c99dd678db0213c99d9136dc3a6bd84da6ed59b370e99ce13c9af566bcdba29a8df566ac06604b598f66399ae6f184f266a59af13684de678598f6b39b0e139998d664d9b267d99ae138999167dc4ee6b459b367d9b361379bd9665d99613984f26b5599766c84da66562fb10c9ae58bdc5561055ad313e9ad18bcc08e1b5540b162868250262ef7019c2a16f85ba16d9ca269f96b66c14fd34188fd218362eb1259ac98b9c5d26af62e335484c56b1c3e26b162df04280f201162d310f9ac16a2c2fe4c887b28b45a8319f9b0968eda826a29b1e17b9a396a2c5ea1799a896a0dcb66a085fe6c262db66e84de6b762d732c83cd8b4cfda3fb86fd851cce685162cf2f58b4230862cb3bc8ef63969f558b1c3028139dbe06a885642b5e3f3919e3d8b0cbce30562bf3128c6e38b62bb1fe81a98aacbce2848c152dbcb6e3d5628f07381c6011627737d89d6379626301c8ac1890c07201e8ab588dcbe62ac623336e8a3e37c622f2f98609888cf764118f722fe818a22f8f562db89bd883c30e0ce61973839e917e1c5a2385a2750aae23a8009d520c0836209e82aa7e160bb38b8cb62ad5ab72e58b9a1d35a5b36f8ef63bc8aee3968b962ad8aba32d9f553facfea41349ef27b89ea2c38bba0da4f932d18f91500cd4225a48eb23a90654fec4ca3548d4637b52531f292510d0cbe609e8341494cd9a22f894e82e8ed9456cbe67cb41ab88e81a90b0d9320b09a6142bdd9e7a941ab06a894788e83660d882aa251500f7ea8ef53c6c1a206b80453c4c30a0c18e7704080ea011432f0cb8b9a0d04dc73bb8dc63bc4e3728c8dba37c4ccb1f8a2612a5c11a8a24a4331085a123fca3e06e822523bd0763e348c3108848508dcea644440970c68361023e22288b8a4238888c2096867689083761b182362b18bca2a48d0a43c80962fb808e1ae842638c838a2a588fe3929d5623b8c126ad8cca4b28a625464ccb6aa9d520c0a23a2c482aa0d8859e6a290ae1858ef66968dae40348ff2b18e222f2825a2a490623cb86760dd8d0a2a582ca02f90f25319d5288e8af22c3859e332a0e23a789f633d88fe25096e1332c30249490ad2a5c2820a29d5253148c388880968908a4288b8e221b186ba38c88c23bf94664fd940e8438866332a23273194024eb85a23f682fe3848fee2a54ccb1eb87b2) (ReplayFast.packedGroup 6 0x2b09d563879e0e54d4ac32988b3225b90ee43f9f1e424a2c227f8b823a749b71a68e4a2b09e0e3879d5643f909226d4ac353292bd07ac89e2cc837607a8ac28b08a1250d4ac31a18e4a420908a3f5907e4c89056503a22e51441eb2cc896e9518a6238da17e43b90fe3f590928b089fe4c88ac250394661828b9207a4ac37bd8a622b04e373879e0e8864ac32b08cca4ff495f4358e362ed895e346a0d1752c7e27634e9f538a02e5524b8354b8ac336e90d694c8e3526ddd4a4b241eb1f3828e39281ea7c7a4727c58ed62e08d960d3a17626d9445227ce9e4eb8e9e2278b322f3896e53186b25468a122fb8c16420908a40e9f1e41fa11e885953655294e22f98e468758e923a694ae3878cf633e8ac251f9e2e1aea1ad885e22e54d611f1fb8e5e3bd8d9636ea15654b60e31259bc13a7c89e2cc8bce0dd93f63a78be618294362848c164209f1e503a0e29569465838d40e45c91761fb9a5a811e55e4f85efb847848d7bdc77a0cb4e9f50d94522fbcb322f3a51d227cbee4eb8bee531a04629c88a22d19e0e7b8887a227a0e27be8a621ac8e1e2cc8bce38b954a3a78e4654b8e9227f9ef57bee0467839ee221e889e8388e1e1ac8b324b2954a7528e467be60e39548e2d811e04654d86b25328e4655260471fb8e5e3bd953636ea0e227f952d2fbe54e29881460dd8bee29c88a22d19e0e7b8a22e21e889e8118b322f3940e38b94661f08ea63a78e4644489fe51160471fb8e5e3bda55245c9f3d3a7ce5631ba0452fbe216952946625cce462cc8bce2fb940e514a21a0bf87c23a9a53a444911a34289723a7654b3b0a21a952655f1ee9c59956c7c294e65570968e227c365533958c6e314a1a9953c376951654b38c946650387ee3979d2a87e87ba4f865470df929925cc9722a2654335f8c7526ccaee26c611f847812566bd9ae37952bf0e292bd94fcece3a994e194ecece0dd8ea650365371f09e3d218c7ee21865333468dee2578d9194bc7e283a652b1f8885d949ca1a444652384ea035947ce22343651b06e9db5871ccae871617f392a17d945c0a204a4d0f284888a3438c158f8cbe68d76047231a0468f89d59944ccba38b490f33e890d943c2720cb650b392a29e094832d941de2e2b065032d2a48593fce222a464fb03b894193dc6ba7e364f309ca4be93bdd7a0ba635f0c387760ce56c31e6878e5b053a78d793a653950db0048016076506b41a90d993ac26a09e8045939cd163479f55938cdbe2058581937ce225df64db54094220db9341935c30a0ce64d31338c3e78d64cf21f8a762c5602b2c9a029932dc8a3789c95931d536930c3825fc64bf6b48b4a80fa485824caf28245d4f2bb8b123979d4d92edb0272484e26ef4fd33f49f0d92dd9da2a1997992cdc6213b9bad812cc3e3138d25093c292093600f2bba049802cb56045a00e85a4f5b28f8f59560d5825678e467fd5c2f0ec83aa19a48472baa009210dc2a2119c4920fc83e211884270b483f703883e70253a71e393a592bc80a36fa17992acb560ba82ee04786cd7f1dfc6929c3820e492c97f1d53e54cc37a4de536f4db837a0e495314dbd2be0e0936d415cb267f150332d59ad209c89220ba501f4468fee1c14e9f29b8bd240749034158901038cb26388a29a3a4825243c82ea3428b0e40c40df03780020384e8f3a38ace3a764a339186a62c98e227fd8e925c7a49f43ba49b7c7a46582aced67e6a0a980ae02a3a762d36b4a4868b4a03d925c6c20bc64934639192011648f0a680f60ba648b09c83317fdcb3a2f4888a3889ff5921c27278264832019d6d91fd73263396fd095cc3e095647b3978e5216954cb2cf825a8a6532b4eb837a4a6479f532932a1e7930d91dc2ae2049d514a0d2820de938d91ccbf67c790662dc8ecd91bca3a3068aea2bc89e62ee83598a5cbd28a554cb1e187924c653a71e1879253252934e9837a0e092914e9d3a60e492798d3c1ae03a82192b2c6962b2540b1a194097dacb327da5a8b1629a89513c2fe5134d4b2e48d49808cb328085f0b2c89f09307cb22307634b1e7a34d5c5d7168d2631b111a3190a8c2a20d6461f17b861d7dfc80e7df4b372b18b35859cbea85964673c0a46556acbca56a571714a97158bdcce68bd465b02d865950acb3e50a60cb2faa0c9845c2ae84550d730190d50efc3960ef50a315590a191ac2967de47032d08701919cea61e48ecf3918ecd918ce5a3949f567cf8ef179dca7279d5ff77fd8a89917ca722f9a45b2f08d4b0548d49915c31a0d6641f21e8c6a3118be690764532539cb1913d20e3c292692f6c3022f6644b0c0a301911cb960ce64431de886d90fce22492643b311887a6b48c6a38e887a6b4924a49a887a388a40e488a43648e888a719643721e88822fa8a5626864330b5886d90bcc6a3118e396b4cbe66b44bd72d08bd62ac642b21e8c6a3118b422f5a41d909c7f621a642321e8c6a3118b4a907ce2e2ac641b3af8bc108dce4608d641729289a1904da3a)) (q (ReplayFast.packedGroup 6 0x5ae5f1736e9f1595ccaf2907650b30f8d861348519933dde20cc5ecf30e9ecd906dd5a93e629b73885f26cb41b351683725e241a7069a19e06c5f6710888d233989f17c2dede1074e673158c6a399a4cd7aecc6a31888829065d4322089627c45d0b11f9eba1234863061a229171c0ca2858cfa7c241b306c8e3295c81a617197f2388886219d86be94296fd218dd0221886865bf5ab32c9a111171e57206c97f26028e4617182528a7867621b45c795c81b238c97f23889d1e39181a66af9ab217785c61af90565bf90ee0a387ce7d95ab339181b238c97f295c81a66ac8b563918e222c982e604782ee56682820a786ae5bf90568a69ce21f39d416acd7f23888e3225ba55e5eb888a7fd9d0a1779ab195ec29e19b5d431719d4195dc09a076657306c81a61dc8e3295c86be21597f25cc96fe38887b274a657306c8e32069896e5fc8e2274086ae1a1959a5bfa2025eb888a74b88ae09b810a0b9628b19b865e39585a977fc1168a2503f228a48e2f9903d06cc96e06981b25669ad209c9ef65879dfe0ee9b057f5d87661285ce636503f38b8c6e7f541b309c9ad21b182e6047806e92f41a7069903e06c613301ea131957c8ae01d832d896cd461345bcb3918e35532c8ae22a9e2e01b8ca2123503f532a08e40f596b3768ee940fcbde514929a822a2522c98bd2309943651189f6222894e06288be26f903e3428e222a254cb823a57219d996a8968e465329bc965ae08e95c8bde3088aee0239fa2309a55e65a8e9e8bc596b023813219d8b3e1d6877a2158ef63779bca65a95ee0ee8e220968fd165accfa033996995ce08e1ac8e32740836e95bce224dc656b01c9e69959c55a770656301c8971957c36e4b5655b30f8c423af655309085a9952deda5cc6547104841602d9edd94fc36e4f0653b2489d7a22c65330db92f1947cb3e0a182c9941c15a13464fb2339e7593dddfa2f0647f35184cd91cc0ea0fe847d8f4c3a60eb8511892e24a1f087b25c0624b5cd87ce5ae62174af9459882cbbe0ce44071018671875cbde89249cf2738bc1854c07209f5c2f2bb8af219949b72bc8aee19a9c2e26d611f3828ebd7b2cc3e7b241a70d1a2ce069610f2f7a0e31dea20d834c18a26f60bb3828ebe30fa1815e9e3d21f087ce4c353bb1ac86ae4ee42a7197866e0a985a93d6ce5e3bd4e9b2b98bc108ace0e94441b30d181b107acb262ce97a5069c1ea06c953e4eb81a608a8e4a3a64ecb25389fe36689ba3b5422b1849eb208a94e1069c1a6332954a3918e9b3b2830e1dc9ea5069dcd23a68e460698ecb38d9535069ce9a5318b322f381a630590827c7903a391918e46494e294f8ea687587823b294ae365a0ba08b8f5a0868a6254b8182914951982ee04616082260fb840629899a9811c09a068a4e9069c9f628489fe4639192546952e08b822603b81a53a6d4c63a68e9e5524e9b1de94e2552949e39787ee3bda1fa8b8a0e252b470735184c506cc1ea06c87063a6877209483760c38e4a1a1a29e7a994513a6c1ea06c8e9a1c15f8f27fa2c13a6c6120dd9eb2184a10e701470751681ea06c87060c387721a68e4a094a29e82e470706c81ea1849eb21c1497332c9e351c1d73208ac58a70141b31c183764fd81ea1c1837608a825225c8e461dc9f8e19d86ba8a7a5462cc8bce45d91724f0945209e90ae06c8c16422907e3a68cf633e94362988b46233a4f906cc9f628489fe06c49737b6946508ac37625c41b350d944606c80ee08a497350389721fb8e5e87ea04525cd17245d940e2cc8bce519a54639189721f08ea644489f627f822e089944602681a7069a4e96a5c1a6854589f06f82251c1d45a07a87061dca28207a87060c387726028e466a5989e19d94ca82edea65fc5a975bf8e461f5a4f67e386765a8959a53287d25fc8be609ea35e58783ca0ee9ae9696c30e7a947071c196fe1fb8e5e87e97325bf96a21fba55d1c1c7064af565332e9e691c1c7065949731627d89e5bf56535bf980a1f987c271647075cc870609482fe0a18b3e60296a21ac8e46875911e4498f623de82ca0d380be060819a08a8a3e5f847071c187c21f496511c1d7361ee96a507ac1ea54f870607a9a966965f1728f89e9782cbe6783a505755ccaa38a5a97516869a39294ca88b97f1257cdba2575a5b5cc9ef669687625875a5b0a38612696a47e5cc961e6029a8a1fd84965a85a5b0a386125cc87b21629a5a91f9809696df86732470707a870654f53ff2f98bc11c1c1ea51681ea1c196fd4afc36e4de47071c187ee3979eda87e973295796a11c1def60cb8b3e1d68772587980a5cc86b23918ea60bf87c23b3911a4478fee41f87061c28e9212585d65a8a20a1f99a95435cdc206f89e93a7c7ee2194e371ac94c92e0cbe62b0e0ba78249b70fe8045227c14e16041eb22781ea4eb8e4a2cc8bce1a6828a26d94ca8858ac230590823f59f1e463919253895363a79d661e087ae69694ad2b0ca1254649b71a68e4a26d9ef6532a216) (ReplayFast.packedGroup 6 0x7678bc1666dada6d384ee66666331d89711985ce2285f64ff2f2a4fd753c30e753660b2548a2a26a4ab7102857524ccd2224c46633008661229c8a62ad65d30669369962d01242d4d8f2fa8d8e149a4f332f89ad288c952288a175151c7ba1515f8b31d9dae7e2648739787ee3bd4547125854586fc95228aa1bd918ca3e86f4a8b2318a89881cf1a086470b1c29119849cbba0cc4ecb2f38ec93a2c94e3a2610b09c82e583fdf527cf605b2bba12580fce1e86c5fdb9188eed7d1c3ee11f470b3fb87094edc6b21ab93b5441d10605584c958bc79a58b56c30fe81ed562ccbe22d510f41e8fa1440cab680f8ab943fc0e256250fb3e6852543cc0720f24a2f28b9f453a3ce2283f428339282824c84e8b086822e06089f626f48eb1ea96c1237ce46816a465226c072594421f440a58a508821e7f69789087d10208796d2392828e3a2977e2c98a6e2fe8bca2269752937a10a85f88de8a188ea43b4a8b06f8dc2430489b440821e5b48e4a3a2977e2c9a58a508a4de84290fa0949539087d10296294227e7a58a44094223a2978a5df8bca2c9821e5d4a4de2fb97622958bea984957a97490fe4248a8a08f89525dc421f5df8bca0a78b26482920e0458b562989fde0ba8676937825209b82622a4a0227da8d0a5e490f23018e8e33d894224ea2064438af62329e865dc9d9e27f821e5d881522fa889a9854e8b96291025088e8a3039fdb7dd80e25d84e8b9629102508978a2d2920a4838be685ba48640fa4f25d88e1e5d4a3960a78bce284867698296d1237cb2629b8e8a7f690ee43f906642488de305662f362852598ac8be27e8905989c57615f80ae10746270a387c6189662332b8caa2ac658b44083765e282ba962661f3bb8eea36f882159ac7ba59a661b0dd9411985df562f06607044a5ed870c30e981505f0ee9b2d2a2d0924178c162a289f68706613044822d974c6ae974660f3518745982ce4a8a166071dc9ccd821cbea2eea08676766031fb886997fcbba0ce65fb3e689ad97dd9be13b9ba17adc0b27ad65f3089822e068809a01160272cea02597bca5608b65eb0a1828e4fd65e712b8511978d3724d5888a4d8614f85389a15a5d6960629305977cc46011562f1e8962d96fca5696f65db2958225975c4ba95d65bf81b8f1208b65bb02b81d980ac88a80aa071931e25236ea42328d8b922e589e2855cb0a3ba607327ea1557f1c3ee397881619b5103440a4220d186a696ea5be0e09fc6602925649797ce85b8e461eaa4c696b8b2641590ee7c7a4663b3a0725cc65d333e8e8d96fe5ba0e0a1130dc945981ccb660c3a07284451030dc838290883461a9a5ba7f1925649797ce516a16e96b97f22c9a5be5bf8e4a1e6828e3a490ee4408fd64029d6a5cc830e733875a21465bf0e0a5ba0d19fc6495925e90897ce0dc945a85ba5ae38c86a620e9eda96fa5cf1d7973185bdbda2d282726b4830a0c188a60119fd285b65cb29589a5971caf62f040ef2258b467a180ee24d65c386786d196fcbea295a5be961a5c6966895297065c72959ce20cb82d608b65c32958bea9668226256a32e08b65bf2958bea2ed8bbe9669ccd96ec90a0dc837a908a08e867928d922cbe2922641b228a41a93a659b1dfa59736289a98a1cb328a1658736fa595930ca6237d64a312b8519908c38203863976b4a4be09c806e0b9627f1f3a39580ae57e80a610b1a196d106cc94e96840e3038a19e06c40e3038837a961602b2c98bd22a2600b677995a07d9a25753c7760cf40e303893795aec30e0cc558332b88a940fcb5609c88a29239ad221e903d0a0cfd696641a71ab9571038c0e296181a677f81b1069c96e06c81a609b827222b8e3296b97f25eb888a74b41a706c81a643e81a606c896e0a0a5ae5fc86a65ae96fe56097ae2f4888a80a95995aece4a7fd97ad0a0dd4e1a99ad22f98b4a921a2d292f9bda78b8e1e7b382820a7829a75e82fa2ef830e0b996ba1b3821a060834e3dc907e3a38cf61218422159a10943ee00a34890f9560c6c284f503f7679bd9038c1b20d1958296186a65eb937a0458a6240f8b569318bd20388e46602503f6b48be62d28272921a42232d903d560c1b296186a6928958289f9ff65fc97320c39bd9560c6a6236829e9308e3296b9d021b097f22368bd2222958280accfa80a64c325ba5a9928c8da06981b20d1896e1b8878e928a4c26b48b4a09ca48696a9e2e32d8e2e0a78e0e96dc82a96cdcca6ab85ce6d164a31b888da928980996bce225fc65ab2f98b4a93c659b43b90557f6cb267f641b3069a59a06c65a70fb8485966e59a0d1a58a823932925acd5a25a498b2808989968ca0226f618b285894e862659f18c8b15872c80a8725e8721f9e85966c372962659739788163be6593397881687e64e30fba4e1963ce5e3ba658b0d1a08e9365dcf2998f6d441ddce4414e93392868e3a44f33425808a3cc56bb1e396b9961c1a65e26583760a5060c28bc195fd04641641b306981b15aec79a)))) (q (q (q (ReplayFast.packedGroup 6 0x40e904642091223058b663b34b632cc8e462de8b6244443372f982722d283359dcce1e940a56d968ddb6302803200f8e6691d81e195fc94e95fa5a19dbc3023028a769ad871a7ae611b414903a81c5fbf7efa1199dac06a0b967673c187a63b249bb2f389fe26e646f2faa46d9d8e0920bc675f2fa830284e83319d6e16e40fa4bd9d5c7be3668ea63b667532faa35d9d3cbea97f89ad9d2c3b20ea865d99acc8699a474f0c68eb2203874d4b4c20a05a400b3348d3614d80092dbc3e64b48cfd272cf764118f722fe88be0668b6e2726747852855a88e674302b855210461070a6a1059cfce221ac9ab178cddfa3519ebe133417b34c814205e9e32129673b29e85a99cdc95a7c467330a583597f4dfd2881672f207a09990fe43e49a562f05481e152dd5463889535528d62e9cb94b61e294a19cbc7861e594a5405d01605e672b08081fa645672723e816d486cc0648667230a69d6158bc78e58b671f260816d9c6c4ee6b2656f95b93819c5e4de5e3671324680a6235591f647820a65c6457388969958cd64e52a87b258c629b0a7829620849cf0d489cd745deda9a3a2e23ba5ca703896896c9c7de1fa85ad6a4da923a08e7a7455a937478e7e74650df6a490de8a65b0b17d9b09172c5ca16c5b0f6c985be17a9b0d6c9db261749ca58cec24274f87d616a5eef1fb8e5e7bb9d8a3bb5ea3014a33a7a89d397abe5461919ead815c71e16a5f5f0a5a455052c7fa0a5a0960d99f5e2bb8149407c58a407a02d801c85670a49bb366894e26ea2fd7b9cad62724f7f27d8c252ddcbfa410904e3d58f7e2dd5a572d482ae2ff8e5e206a1168159a567b98bb23068b16274a0059c3c0ba106670b15c8df1270c9c242047ff1ffa0999c1c2ae75440f70a680f67666703512972a0785a8b1d89a899bfcd8231d66fb3ac877d9bdc4ca1f684cd9bcc5523389e5d8edca7629e8baa2eba3b530acb5230a5e732bc864679c44ab0508d3212a66ef36289a579cde7210780b62c566eb913925d9b9d6aa5a88f0a599604381088318f7e3de4ce66e3009801604a66df0b5832d4ecd3b2895d37a3bf93854ece2560df838a4ec599700980160485987664999613f84ea661400b0f9800a12966db2ef836927bc81e37381d627b5e8736e9faa86d4a4b2d59e8601180f624d40ef29288a23e48896832826a03ba4e991bc77a7cb46071fc860528eca3a91b62d32d2903e85ba2d19b5c272800622f09ca22d9b4c8561b452a318a859d4a0d2820e183724a863db8f685e61739cb98f6daa216d9a8d506c42e6df53974a493968f694199b3d96223e9d0d9b2c8ca24f66c700a803607866c3391a29d604e5461058ce260466bf05384d18c1c48e12080a210840df32188fa037a30622366bb00f803a00990ad9a7de6e14783c9977c2967d6414b0bc82ee026806605265970e9a5de79a64ef01a83d5912c14e1305d972d2827693b5ce338385a172fc2fe0a387b20d35cb72fa895228aa5956cee1c22f98a72302830276f9f2e912a06e93a877a067895a765a68e2f05b1f6c7852695985116c7c07279b9e6a1478c3e053855a13444f313ca69d227c4c622784cd170cd5613345b316c9b1e72f85da72d45b316c9b3a16d9ce116cc5b21709b2d98dc2e60bc826e2bf8b060a6a6359adcc0a0c0a1cd6e0c67e0f8858a6e05a830ee9a819acc76216283ba6c366af09b832d270d03a7c789c19aac6be7fb66a72f7a2450cde09a0cd88567c066a3009841905cc13e05c5bc7028845a04b5a3f68f85d66cb44f70c0836113cc4f667484f26f144f713d84fa670669f6be998a13f9bc59a6dede864669700c802e00a80120748f1a29a669320e86a64fc668f35584c59a2dabe74085e66d4668729c8a7a38e668320e8f02087667f392869618962470c0a245837ce5e3be49c327189c22b5a0dd99ededa39784d23558ee991bc1ba91b8b922e689e62c3cb0e0d666773268d252ddcb760d35f9b3b59f9a2725a570a583653e7ceb23ba4f973279ece3494f1717c85f61709a566dea26e6d7416321c8f963e790123c58f3e2238162035667300680161c785021338c5e16a666f0c39ea999ac8fa22366671cc9d81923c50625c633f02a80b22c582de1b45a9f16785a200a8c521085a936a49a9e17d9a3d8bccd5a132553b1a19539151c18615153a78bc86d123ac8ea4e94acb2ce8ac9352cbba35261f71fda1f584dce5684d41eb2cc81e98a5cb228a557172d5a48d0c4e33e5c542a30c482a1941cd5a9416223282a221494ce4e49450af0d090ad54ecb2654e61ab397a1a9409c9fa409611b8468ef5998cdf22658de5255c956357665f3628a4626a665b5d48f065ef580f5e38f06603617b202a179995c51e79b8511994c042008827d854c242854664f329899d971cf1a0884e3f300895228aa5c638f64ff2cca4fd992c6b21a193e5346cd1a99256b32bc86711eec7ba5ac664b3448c75991ca569666643256815d873ca76873663f1399bc198eca065836637) (ReplayFast.packedGroup 6 0x57b960e2d89621272e19e58791aa46989ca3a1962a3a2949e0a5a05e9d787fe94695ae57e95ca5838e4e9d94e8b86783825874e87272a19e5879eea4b849cb20e9f9e587877e46991aa0e0949e84e832d271c1b620949070a5a481188c81e2f6414b188814a1a6e08a57b4623188814a2f7a2525834623052a19e1a686224f7469b0528bde3df4623272836e03188be1a68b3a188904240a8906052a2ce271888a58549c7052890a57e462322f949e0528bde3088af276d818226f89c6253869a188814a3a5890a57f8f0236695de97095ad39be62a02f8e891a6c6229ee814a82295ea4a0814a3a58e6e577a5c256b890a57d86225898a161a68af27de95d63a98bde7cda25257192525824e6f052949a39ba2ce5844e6f9ec92ee052a19e2f7a18e4f6a08a8948c262c6890a57a960a27d95f603188be862888a81846230528622282e08e4bc46230528622577a19e2824a8f2068f59282c3864f7462318889cb9ec92f1188c1f29ed89ca3a18dbe05294261888e6e2a38b3a56b81e6282836e4f74a0b365814a3a594924e388be282818e03189c668a90422938dda40a948e68b9976260a6293a1c14a509949e9219d4a2a3a7b62728e6e2ce814a5098e86062836e4f193ca8458e4a8889cbd3a1c36e4f44e6f05294269eda08a522836e4f34a8f052a19e9ec92ee0529426526836e4f649cb36e94c91a6e18e052462318889ca92195c69f08149188ce969ef89ca9ed8e8639ba486752814a509a08a5218bfa53286222a3828e1a6819a4f393ca72f88be3dc8f5629b93d5188c14a8228e7a3a093c656c95ba4b786227e5a2ce56d8bc624095bd532c14a908a2512a3d5ba1a693d1272cd9636e814a36f95ae2a38e8639e8e6e3a094263a5a2ce21aa08a24287821f887ee27295e657c960256e888a1a686964f4954e30a94ca3779c5d272e02a578948e56d95ce066828e2729cbd80ae02a527819a0a395ee22f8b7681c602b56ca02a56f4a8f05294263a5949a582819a21aa08a24287821f887ee57a95f657595c622f89fa0bf828e2a367c31a0a19e4f667bf90995ad9ede19e05253d78b393d54b7d2de52167b382381499ebe24252f548752694864e3465b196a69b798a6999e8c84e70249032c8888a27e88be240679f33e84510bdc2f61d5666b9c88129052c14a9eb65c31fc88693f2cfca3f661573f59d69806cc5239885aa1995f1784e9f01052d61e9e8814a4f78e9621a87fa9ec414b80695ca46991aa3a5814a52796220df92f221aa4261f895ae576a22a060819a7c5960d806ce96980561b0df949d581c37e4bc55d3015a669357cda235755c31fb8f5a36ba1a9525db6668585326e952eb2ef835d409c88a40952e30e0949d3d7c63a8df48af019827d01dc07622b42ab1fc82a93a5d5d29e78e964b8a5c2553961a3d795c257495ae806949699f8fe63de92ea581601b9708f5e574a7b6581d2e29eb4e974b8a7ae97095d23d78e969ed949d3a5d6225748cca5768e969e795ad3a5ce96970954e33e95ee3d795ca99f8fe60df83763de92f24f79cbe060a019574cf5e97086cd3a5cf5e97086ce9e792e23d7a5c255386769eb95ca56b961e5888b32392a7b6527a67e3f590ee3a58e1e0dd93de9408e2258552eb4ba9cbe33295d14bac182061819a4ba96067c5cdba7c590c22eda1559edc3021fea0961b567ab0b782d22c5679f4b88f5e9eb95ca1fd962287da1fa87288663a88bbe2c495da1d6835e513949d94cca3285d61174f1828e4e35a573148d254b8cf5e970a19e1b552df0db92e14a0e08e4bb4f5f4a095de1af93de4b79a550b2cf5e0b252df82392dd695d2825779f3694c949d4b7d28257786be9eb8e5e1fb8eee2ef961e4f7a1169ec52839e7a7ba4b7881a823a19e4a052df970a7ba96495ae3978f5a3bb8dba2e59a5652787a27e581e64b79a19695ce5e3bb8b96964883a7e59a561b765c3970a7aa9eda70652767bb58a8f0258867b79ea86ba1b095de0dc93dd9eae7b6867a7a97f0c58a7f067b79eaa2ce4e967ab587a79e57786c64f7a7aa9ecc37652767ab1b193de02391a646aa2c60e292f1970e5c21b1a0e69eaa7af588961e3bf96299eac7fa587949e0dd93dd970e7a297095de1b096223c093de577837258a881a52767a72f78c259e8d5de9e7d61e3c29621839e2ce023408702188fa035a0e630b679b1c485a19e5c9e63744b6f333843a02485322db657b816a5799e4cb4a2ac64bf10fa32333388fa324a32242543eb0228cce10f83e9406cbe28984f43248a4be04940db4068f42036678f3338b6d9e2c2d61b764cf954a4cd866c06e86667873178caa1df8e3a2f9830e792534b25e820e4d267837b28d919dfe562782677b1c98e1616a64bf92f88ad869cc96224a1a60ef60db8368331846e11a8a5626301ea2619ddd95e2c5673703980fe2fa8a5682fa73685360b37bf8d253a2c8be3a25ee7044821972cc8be28289c53b3cd9a82c4b7b2de9ee52d8cefe2cc8a062d89cb2)) (q (ReplayFast.packedGroup 6 0x24c52e30ab83654b7c81a7b582ae9b64d0f2c78d0d4a0d176031922149bc38a45d51b346c9a3a16f85d268f525321e88822faa415271dd522719db5485e40a66151974659ae946ac29646a51d716c91d66c29b0d475c5b21789b0d474c32679051ab00f803246a51cf10d9b7d472cea649d51c70ab803e00ca4760789db5470c386450502f40ba6292ffcbfe2f7830e87351bf0c3882946dcc0a0c6a1cd46cda3a90485ba1739b2d46bc47693b51ab8269db61fc81e1469c9f649b9215468cbae2e88b15466c10608b519767184de6ea515f351a315448d1226039805448e3365e4506789083d5408d02239c8e7a70650237218e827094fcb361a5413dfc5021c7a4d13dbc46e5944ecb2c9a6150b2cb220b2a2953a2cbde8944267180a19e180a2ce09987f20c08bde863a2522bc9db69c0833139bc0760cc49bf22f888a253a62a80789bd221c8be221a629180c6021fc87de59546031808e6e0cd87ea1fc87fa1e089ca5aaa4563a29e3e5ab4e8b2cc911e41fa17e59146031fc860239bc7f25a84c2b2fc8a09099c2661fca08e5a84adf42b808d282c8be29b888a4198ade408904639b426709987f2180d3e21fe87f25ab87f21f7860230a8782282965530ac7f21fe89cb5aa8efe5ab46031fa87f259142671fc87de5958e8a0a587ea1fc87fa1e08266592964246b9db6946a5227ed818258e96362d8963d099c7f25aa87f21fe96ae3a982961f79db609988561b186026c79ef5099ce4a30a8b261e082662728bca3bf91113a2c7f24754c2b1fc83365a649cb0a587f276da43a27291ce84ea13e7bd8601272cb527dc8c29099c2967f787f23a289ca09991ce474967a5a489fa9d79689099c2961fc9fde3a289f61fa826608b81123b28a0618096393b2c7f21fa860258d4e8b0a5a519272c9f630a426727d82967f79f2a1f787f208981ba09989ca3b28e8a47491be7dd89fa4704ecb1fc8c2a4734e8b27d822e7c582da7bd4e873628ded272c1ba1fc8c2a5a4426727d822e03f9fde2728e8647196720998a125a18d8a3a289a53a1c9f608b80fe7f78e8628191ba0998e8b562a50a22d4e8727d89fe281a6ee59b4a432909e69272d1be28191c91a4c30273346031f787f20a0869218083b20e9919646ca6b20e983b22159a811a4c7f21f787fa0a08c4600f804231a8c62008919a0f484c26c9a43a457869227288569dba5f690d8d920ca9b1a6a649cb1fc87de46d804231a9b269ac460318487f276f83021f787fa18082969d7a13a9489f2a94689ca011824e1688c423148c5e3648dd23498de5272e6ae03f88560b946030c087de1fc87820a08e863938e8a81396564f895525a68762162868227283ba0968fca1804e8b1fc87de59587f20a083ca3a288564f895521a083ba6b84e8b0f283021fc82827a98e8a4f895525a687620ee825a6904e8b0c09ea60f286121fc87de0a0944a7ac84c2162998d3a1c7f21fe96ad2dcc77289a4b3b3f7858a1864a3b08f88be87c4a2f1ed8a0b3938a2d252c7ca3b2490f10a9c191a6c0e2468428324395ca0a093de282949e1a6961e0e39f36577469b588869a236890e5728a0a5279f0657682ae0a093de05283027cda4768148bde7549db657795ae58a87820608386391a4664bc91229469046583a3c222fa0727e68a6657e894a3dba06e853806608b4a0b0a08a0a4f7490f0a093de243949e282c3760db8a0a587490f243961e5888e4a1a68b3a0a093de0a291aa469814a3a195de0e192f20c08a3a5838bf222f8e8a43b8fd67c7906675a8a6e2dc95da5859f1a813962a20381a93a2d6222ce814a9859dce5854e87243961e58882824f7828a052942658a98ce9a995d9243c2824f791aa469814a0e3838a57783024bc890e58aa2ba81396160968f7d243c3028c095ae0a093de0528e4e1f2890e5768a2f80b911e3f789cb0a2858a7ce490f0c0a30256b814a87087de02595fa06e8eca5834283052a19e587890e2c789ca527829628b95ca0a095de91a95da7d6962a80b911e41fa61658842830a092f286783925874a2f867961e0a092f228b83925774a2f2729f3652749cb867961e0a09605243c2824bca19e587961a9b596150a0c9ca5778282572890e9aa9615243c9ca577828257286be867961e3a295ee2cb814a28b95fa284888a42195aa094962242282e684f902a02f890e5534a2f2a089ca577828257286be3a295ee867961e05296223a182e6094826e8088a2e98e4e872a08e8a46a91a69cd428358886123a295ee3a1949e27295de867961e46a91a60528282585a22e9d6a50285b95da9ab9ce28e587b2162885673242831a1814a2fb828257ea1c25764e8b3a2825227295de2d581163a595ca867961e469814a40f96163dfd6223d5ce2239295393a5c6be85c4e8b0458e8652789ca57791a605282e619d86be58895ca40f832e58587720a095d93a1c29627295de3a19f5a58a4e8727295de91a95da0a5944256b87be867961e46a91a676da5229468182) (ReplayFast.packedGroup 6 0x1379ba11d2c31a1d2522f5a581869745213099a099224c8fa22452072c49e7147ed4a258c40df01580dd1bdc04e1bd51ef1408c55240cbd22404d5f3ab8d5d018c06286951eb3979d1503bd25203b4d0f2f38d0d3dfe6723df4f5f15a8f5d479c62a9e651df01a9bc5476ce067a351cb157a665352cbaa3524f6f01a8f6d471c50a983496b0568969470c15a8bc51b78ff812546ad21204951a7354a581261cbd226151931a993b545fcbba922517b1eaa27d45ad1ae08b51678a9842202d9e61458ceb684d515769884de65e51532fa8be622e514315ba31d44fc7220929e0544ec5ce1759b51229cbe222951378689ca144cdb6e6bc843271b490f06da44910ec43a7619b6210ec43a64f843e706443b10e84366534447111890e6b8843a6bd44476b09b621119b71243c43224351133028bc22bf835d426cd467b04ea30eb801600f814e2514c570f383ca30f80161334bff1de8bfe3158ea291283ae07581260aa808e21a4ea31de8c5605384ce3518c4e30f8bfe88ea44a072a3a68c283ae075812621a8de63a89f360aa93a53a8c296349810f2d5810e0ba4c5713d8bff1de82661fc87ea2158706131a44a130a2e230f8c5e005803616b8bfe78d8bd92ffcbfe31584fa66799d61509971315db7672385426874bff052a3d92f6dac26bf85426814b53158a325282c2ae8a249bb2078dce0759fbd24cd25e3bf9275049c9320498bda1dc8022010a66e0cb412790e89ba0498a0a4534a5f0389231282c37e49749bb8758bd924cd20e24c925e2f6812649a8bfe3ac8a0a087837a453493349aa44e049821e0e09139049c12647e893249789ba464a42a0c680220108bde76e4a0b3c0927526ed19230282962828a5e3158b5226e4c5724c925d297d1927ba8a0b24c812686791ed24cd19224c8a5e04991fa1f79f060088c6a0108c46315a42e16993a6994885a1db8a09315e5727de4bdb04991f924cc12646491fa24c920d26edf06399493324c887a6b4928124ccbf226e926a2cc8c0e4908c6231a8c563118bda46d8ea24268e46483924a2f289328f287a6444913e283a436453509b2fc92752f6cbf249d926a4908e462f6920e9d989324764bdb2fa923924cc8062f6a09a24c508f36687a63b54a7729d9f4926ed26a0498f0a26e91ea4818bf383b8a772c49f9126ec12647e926a3bf9f7e49d4603180917d1a6c9fe2f38ace2b58c164239e1d180c38e4554127049926907ac6be98041971fea095049c1261b8860206581ea26ea42a2428022010869a09f832d1a6cc6a3118e2a0088c6200f877a1338d9290f9e3692e814a1a64a0b78d91b126ed25e07ac196180837645d41971808126490804206589ba07aa43a29d915107ac1ea4538b3221e9ad290da40e4798bf2392828e48e924a282922126ec196049a19e1809242010818a26e926229da22a4774a771af9eed26ec37e18041971808196453837e07ae19e4974197867887a6b4860290da40e07a925e3bf91a694d9f2206546034648126490909a44d9f360c08c0a1b88a7618089ba7ae8be64e9913126edf367d687fa2bc886a90793a5180d72e7cd830230286e229d9eba2fa89ba180886526ed1ca479925e48e92761ed8efe26e513f497923a26e927544dc1260c08c0a1b88a762f794267ae513331a8c4638a86e201085ae008877a78da65246c509b0498a5f90e91a924cc38e42641978b095aa48b412745981264839242065893229791c644d509b0e49131297e40e2cc8f0a0e3838244f91567e3a052420a49a45e49330498a5e24c4bd74709169297c196049920e822a40e450837a4719185065c126483819624c8b56822a40e45092f200f803230282968269db62f58e6524cd25e2978931065d166049920e49093c6065838e45846f32d1a235065c7861a38b323c286e20108c6a16b8bf221e838e0e491320658a6244f86da2538bce27f9f8e72a98e2420909a1bca0394f1c126483803e00c8b5690391360c08296826835a9688bd720781e124cc87a008887e00c8b4e24c8a5a2f5516f2d59219459d20e459924e04993c6493a40e451c3924515167459a19e45b516748381262979165460db4e68084de6fa41274838126823a19e45d838645351670e1914544fe4364594127488925e44f92429ba8b2e7e3908240ea452060920e04991824bba12e4f1c38e45b51832cb9f8e420903a9148182460a12e4a0c38e45d51832cb9f8e420903a91481820e383824558bee21e9ad284b821e4604127497913e490a6ea25b920e29a8b2e7e3908240ea4527c7894e28188be0088032453926a834818e919919247692769cb81264a0994944fd25e48393c64f3839244f53cf49793c64f3803e00c81e248386e20e3839244d84f644c83028a683594f3d20e49793c64f3838e0e491369cb91314f3c6e23188bea31a8ebe9ad91370e0839244d53cb06da12d4f1e43648e538f295a6ed4bcc37a46152ef0e091892f5c12224d47031c096b62f5493321e887e2d38a5a))) (q (q (ReplayFast.packedGroup 6 0x20e821d2ddce0e57143230c8895a7e247972dd88a51e1c7861e592f91c0cd4e1c05ef3394a61d7bbc81e3715e1b2959e19437cdba28f8f9e4378ded229c94e22955ef7ea996927cc87e22089f1371d5ee3715ebb22589a57a9e2ce4dc4917806a37104ac91604a5ea30ac83fa19a5e8f378822d7a2c12628f9541229c9fa831427709d88a575dc5563745b8b9b19d7506cd03a06c469b366869a9d9568f5a396ea0f8958d6cddb361454abf3538abd26fcb2227e89bd3c6c1263c6508f0f89b892dec7a6366908e2dea2fd79cc1ba7d75e432149ef24235e1f0098421773c29a03982f176ecb167b7a70d761cdba7fe5d7f30e8d1e8c14c1f22f89fa3075d6b13280160f455f702695f574edd761695957397881a8fa594b14287053f1caee2bc8fc54fbda167d39ba54f3c80e0c687554c3dd822d499494bac67a4fb50e722093cd3f1d2ea3bb4ad34c3878a4bd4acf16290e66558fc62b48ace8555d1769f9eb270141cf0c581ce01150d728f90d5578c08e217494b393894937ad5e27f649272958dea08b82d63628a564e3a0362494deb3628296295938e7f78927745822e08989262d48de9745de2a1465cc32958d8a4e39cbb2498df572ac81a5789ed5723cd7a9bf5bdf4e38f9a98b45df17785fa86c49f327c81256f1d7fa3c2977d6e6cdbe2078ef16d3c96a4a04a0b7c18a096cac64a191a6996c6c06a9a75a13111843a567c06a79b53bf568959e6c645336e89a1214c9b61430c5d66fb4b0f46486a21a793bd27ac1ba28f89ea4308bba2c35b2746493f16c6d57655c8efe55f559f3c28f0256759e36789c4557fd5fe72e9b2217a9cdd6c3c5fe7005a573109a556c2c6c684f55ff57f9b321749d016bee2da6e759ff8dda36e08659e76339afa679991666799ca6739a428c859e767f85d66795afb13b9bfa1759c916a9d8ce69840870158085675c8826755aa36938575110db06656844270a554321f88822788125536e24a53094da1ed95416a0c46e21b49e7278a30a37091c22795a6f05382254f1cbd24f159d721f99d604959f767d9c49693cdc2049a3d5690d916667843e6735a3f3298cb289d5a3b31b8e56011859a3865a2f0f29a2b01a8219687c3ba8ba59d728f89e5664c06a25c598f8528945592d64a6b859870a79df20fb99778a2866e090a00d65cc4c2912994b0558359638da6a69e85be69b58cf65e84ee69d58c72678c4295443db13184c230f83d9622c9724f7585759ea67278d581f9eb8ab1603db066f084de6775613584980e13ea719603d98a13899a55cbd72e603981d576e3da5769a51603d89216d98895cbd89261485b613e98c5336ccda349569b5a6972e69b85ce6fb572f17985b669a569b6b89b2a68d569716f98555a4e68a5a1d68617a85ee69456876a885fe6cc567b30f8c4282784cd59cc06a0f2566f168859e3178036133564b9009ba1372cdca396a17951cc0c651c56478b3a19e09f56432ee8b9a97e563b01ca5523109e69282e23a0ab8366282a01a79756332e5a20958ac0fe0b9562770684426bd4ecf0638ecd588c1aa587c302813561b1b1a2de0b956170a582e9099c26682556136be9bba13799d157fc5b616f9b514e5d39657f96120e2836e53e56134e5838657f54a31c591fb1d1a4f51eed4a247e87ba1eb87c653347bb1ee94b9581d606583d60e70085b66c0560f17a85be6b7560b66e85be67656077099ae21749bed580ce0e47955ff4e595fe0e383724b055ff4ce83764ac474b203874957ec56202689d608595f705381e157ccc8a1129d39129cd3614d84a5515c43e14d8f330138f31472c3ae472a3b92cdccb2143899d2b1cb362b18b1e2ca9455145c516664814957bceaa3ab9f4240355eb172a55216c55df74195de73055e70ea83ae15d55e33aa8eae7cf900d577c6fa6f755db6cc85ba6c853cf21f812646a93ce36e89f1575c6ba7f14ca39888de63288c9e2ac55cf2cc8b1e5fe55cb2c28ef541cd072367556b144a066052555b556858a55a55c72d28ac156fc0720f555bb650843e70e55b729fa73956cc55a91255af248a0c13d7c4563d7558b0099d81553c63a159a37554ecce615a8421532c45a8dc507b41e8d9d3eccfb23d392d1527e3563ec549b29e8a728ac40df26080dd340e58a340549311c83d5523c4628ec548b3338d01521cbb284a512329c8a7e22bc2d622b45e344885e26039785510cbb22e383394ffca7a29fa3e53a6cae23a644e713993fe66984ea67053ff13f84ee6e944e76749bba1399c3d4f7e5f670753db32aa6854f5ca724ff53d36e69d3610f996d4f3c03200f81d9448d1221788efe5e253c72c89fb94d2cbea85351d72c28ee627850df3968e523f249db23d9349187cc022bd89da2f045e34488f063c09801176c822963882d172d0de176861e69085ea6a945b31729b0e16c45cb17291d5176d0de18785da1789a4d4edccd27a852f375f88214a0c73a90152633959e89494c64e1599a9d490e4b6672523366f9ae2) (ReplayFast.packedGroup 6 0x25dc55e158885e685846e65081f6670484f25d8609081c206685460b36f85e10bcc17e712884e182a18a6cd82f28eca27d6cde03689f42f30bca18a18299ae89f8da28908cbe32e83c61bc84c6023a5290bcc60a36e812636885163479faa94b82f26cd460b145897637da18a80e886621b8a3e02386ba0498be68b1860980ec976805e25637da27e8aea3d5275c1fa67049770bca189213d896712851605fa03a25d8df6862884e7118cba805a4c289f8a5636b8dba82c89d62e68be6044806a9c48b5a87c832d805e1d6862a27e36e8da2805a3d7670a3c307e9a15213dc3a39c98025e3a3c237d9c3a9308a565ed9e2e70c884e23e9c0a11b99418f0c392875497770f8dde3489c3686284766508976472a27d25dde2e70c897623d979980ec5e271245170e983ae1455b371458d526cd5b4f25a9b4e80e63bf12e995d8eededa2d463b321b846e08688668d6c7e22d4635713584c58cfcd4e9d352834a091a58cdcc0a9dd63276579db58c8ce16168631f55c837e51b60373688dbe2fa88661f8a035472c3a62fa8df626989aa3298bb62ee895a0cf8aae47262ff34b85154c0d3024ae62bb7f98b722d4624336e812636b8da236f83a67eaa1aa82ca52e2f99d8200d8e32167a0fd472cdba0498dae3689faa4728de987ccdba0498da230183a67ea8b1608e9ea9275cda236e8dbe87c8df6086812630183a62d4a30a05389d60cb9eda8838bf20f1848a2e381ee7eaa33d87ccdde08b60b336e812636b8dbe301a0b1875e1f24d060b37d29f5637a8a7a82c61cf47a90a1196cdba0498dae3688c067d29faa7d58a7a19660b36d391a5805c1260e9a30a8059ee3079a0ee2d45d1b219a2b237d8a3e89fa2a6354855e7465d7734ba27d182c836182a35e2679d46746cc3a37453b38ef885d3b7ccd67464e2b2d48d52941a795356d3d638c4d2f1578865293d3b24dd489b1208ce68c145af1cf8e1616b46b73548ce675d443701aa3b10f9e2ba5d8417f05fa1ce379a2b20bcc47221b417f3798dee70f9c4234b9c4a87382f22938a2a295a2fe0498bea3299c4262583a6109847611799426d985e20228ec237aa4e605f8d9e3ba852a1509ba62bb8b122c29faa6858d5a07983023b742f38738de671282f211c83e686786dd0f9cca611ca56a71285e29ba83e632984720e98d127d5a58e1b343e781da0b10bccdee0bc8a5a78b9c328679c0a70f99c226097625f586b650f42f370282f23798ca637b85e29ba83e63498ce26d991ae65084361a2e1d655e43e732983a6344891e7d58eea9638e520f99c462269ee238a43e739e978e568868a5c142f33799c3e11d99423489e2e70c9c0a0e985e29baa4e63ba8aee2c482f267082c62138982504417f33483e505dc07a26b400705d800605f5e6705381de8909e658c5cafa2eb8ee98c0ceb23ab9f5640383fe0fd88218bfcf9a9d360b382c85e18bccefe5525f430a39f41035c04e03562df115886d8b6c8163d662c32ba8aee86dccf286d61a3053a1a18aed7ce3c197d98acd5be0cb62a795a832d89fc51e1398149895e2564e0624b867a08a04c624302a81dd272c9ca5a862233948ee9875e1d6568400b3ea8009882e1823ba61f34e08f0a4de61d73c29599873e18a71261b31538865869c46221b48b323688b1868c55296e618b13c85260525e837a08f868c45e830169e81855c4d60f255f30b599a9275cce635489d62d4a1467b68dd1014c0528d695f1853c64a2c561371358d4d405ccb23518506364488f0179016223548b10f948984ac0720cb61171358971834cb9297f60ab23c897a321816d7f3cc7e260a725746cca634957372368a694bae5ae60046a31a892e930acb2230a570329882255a9cc3e95a558b919912a4029fcd54ed58a54e539b2e68b96207939951ce6ce746539b83e8eed4e2cd569af535f06d82254cdd7365c087ae5a940c3030939a0329389030c0c251c52ff4d792fe061819a4cd535f4ac94f206394a943fd0fe56853034c0819a4d7607354fa072600609754fa07303897cd4a3d296038928d818cd46941a03b7af84d180de4d6134602b7b48bc1807d51a2229535806c0e25e1600f504836e4cc5fdb1e492ad3dae5063da5fc73558ebd7f0cea291f5fbb5e3821e5405fb7019a5ed7e6dd7a1215f9759c83ca01c82e52afde562af83c97e2cb4a353a7ae9e44b7788694612aecb4a2dd8ab97dfcd9a280818e82a5f7b13e9c957dde3720885f7320ea54a1785f5f178a1ca5cc5f4f6509c3623d9c31443dc061739b052b4c12606e99d51e1c7862b44d9f34d808a33485360f9c3e64438d9d114ccfa0328451400c0167d3461b0f886193a4c3f66a8468f1a390023a45f4f256a14d407cea64074b0f20e8b0d224cc8622452072bf92054f3ceb24f355f301495f1426c50a42642772d28275352cb9e3525f4b36b8da236e812631d416301381617d0c7b27f049cf30089cd407c7b64075f3f90da5bd7ceccaa9e05f230eba7457c5c25a9cf52fb)) (q (ReplayFast.packedGroup 6 0x24814e2b78d862464093150842604f82560c68d460eb89f23508df22328a560248d8658c40930528d9202499b1232c13e09583ae351831a27c8d421218df23e18d863629faa3ba88ca7d54f870eb8d4627c8d42109814a246815666c8f86024ccaa0248e726784f877338d91350cc9a75d454304f8542361831a0958ade27c83ae35196312b7e6ea274cd460eb9faa8b28f9e959454304f82560c6891a05385421a2a15a3788225246df26872a47d150c13e1a2a1d685699c237881ff68581fe70d409366c8c7a6d99c426858092150431b04f8256274891a0c68df229590150c6c9d237c825604f891a1418cb23518d9228a899a1418cb2923899e00480167c9a47e2b781de0c6833d2b7c5821cd833d288c02687a491b27482560eb891a12184822889e8a03a8ade1784a23274891a288848533cc01a1674a2389585e2095813e21999c28f0814e1569dc21f7a575246c9d2234e15a8d848cb33c891a23441736b988ca6859c3201683be3e1817125dc8ca25d9c35274c13e37889d22888d8a6b599c270d9c3225e8c125f34a2317889d27b8813e37885e20958a2269b8d4141cc7d61f984c5350cd467874a2304f8d4217889d20958bea7cb8a2290c832d288cd4666581329bd9f26288929e1604d4304f8c9a77d8255274c13e378820e08ba255232dc3225e9c35095c13e55a8cb209588ca21b846e8a948cb2748ec235084262324d4341c9569274d56a27481f25d28d4237c82162988a5678b99c26d99ba6710994270ea036515507304f8d9f32ca2a5350c9d204f956a32c9e8e11da2a5274c25655a89d26a09c3e89549d355a89d28d89b1a34ad5ba6d949d304f956a378a25646b820f65099c20839c35095d56a1788ec2890842687682562748df208588c9274c4263b08476232cd9e6d94257876a2421788ec204f956a9baa1d664b8df20958cb20e98d8a35f9faa86d8eea2749f562328a69095c13e55a85e23b0a242876a1d664ba6ea1098c0632c83a6757806a0269d9e733814a8628d9234a8d4234f93d60959fae6d99c4270e8cd241c8c81757c13e55a85e2890a18a9b9a6ea32c83a63b0a1d664ba2c21229d5e35e9faa3baa56281d5d5f8b6814a04f8cb23648c5e34f8d4e2679eca2e093a63ba9fae757a7164c0a036650592f10984763788d9e64b6243178813e55a8cb20e9a6ea87ca241897cc1227e624355aa2d604f61f335f96337ea96323ba574b525857a27249fb5d289fa5da61db525857a9b961b77eaa1b5367dba67108d9e6505d777ea9d75862db666e98536710615b6d9a2fa70e60f318e886554ec54e54e5a93381a5113b7da923b760b315f8b6d5abd6ae752a48642a56af15596ad113dc3a702844e650444b6b999421129c3980ec46621b40876509a167029c3270e8e82021603770c88fa70e42070819941805dd628755feb9bc89f233883aa7d58dea963854e8e44d778eea14535bcce69a8a1d930ccd6e30c8d757b8c47a21b5e1f9bd886575de4e63ba5d63758994170fdc3e65049573ba89567ea5d6b1788dbe9b942070819c35758c2026854543150a78d027c09e7585d1b01a965170fc20a67040d702280d56e4c3ce0f28c3e8975b372e5a0f1668cb9a856592f668992e0839b91599e20e5995a9333a9e1e13056af339a2f610680267b69d815a3dfea88356679359d8157ecdc617853b36a493f14c0d7b63c297ad472c14222346db0b586d945ac62a20946ab4648b0e1aa941d3d7c4161048c3a00483d123bccce3228cfe23ba3113d6c41210580268ea4edf3ba8f9e9a34a53763a68e3bc45af2948ef200d85ad38ae1621b44cd759996a23c196ad2dbe3163018f5a3bd8aee95148d32348a69294e1ca1708ef1275c5369b94977895979a28797cd231e66a04c485f1578dc5213d3424e08f024e1451742e8f4905fc982223416f99697ad04fdc4a05f813e75d816d0bcdc0a2178e8215a8b6e6d9413f05b82f270f817e712a18a04f886621ba2b29308f5e37d9b662959e2e70c85161fb99c2260968d145dd1a862413f712a27e05f9c4a05b884e8058df6862a2ba6709a1604f89d680d9c3e70e8c7e712851605f99ae236a71e70c8cbe84c8be682c484f712817e05ba18a3298dde33585162138da246d9faa7d58a5289f8dba0799a1670d9c3e67091ca25f81fe4c0484f05f8dde71282f205ba18a3b78ca6335a25689f9c363549d6a37499c2231820e07f8e2a6509a162dca5d505bdc4a05f860a0bc9c3e05f9c4a862884e07c916a70e8df69308a5678b9c3289f868a31f89766709a16260813e05b8cfa5f5516b8628dde45a884f862884e70e8df61788dba875a27e1a2a6e66708976685818e07d97e66508e8239c9c0a3db9c4525dd14257e9b6610f9941213e27e3779c368628ca61458d5267085e29baa1d636e9faa07f9ee268542f370f817e71282f214a860a2139c3a37da2fe4ec9b6625d886e9308a5611b9e2e650a4be70c497789f860a8bf8dbe25da2554ecc45a11593b1) (ReplayFast.packedGroup 6 0x2182f2040809205ca3728db8ce633b82b69b985e24fba31699e999645ba6e10adc09202182f205ca372339a36e040a4868f5a25505cc10205ca3d68754173021a1a6024408775881020bc81722468086024a1d64c196ae4fb420730e8d2905cc0860bc810202483aa04f8ce68df841a00c8dd605c8dda08192d6875844a32c95c105ce2563768205021c2f204080920ea813e758808627ca1d689593069219d4a30193ee153a5063518ede1348df23618d8a141802600d8dea7ea848e7d984221fe86c60238a6a33b82b679d408775881028759d620bc8102024813e8958086052a1ce05c408736e81263758ce634e9d6210983aa3618fca37a9faa5708a7a1f8916654e9a9e55aa0fe1158e322a68085153cce2117842255a8026896443775493950bcc0920ea81020bca1d6224852a75880a29ba85e275a8c06964a3161078c3a33a8dea3ba854e2ed8bbe55a815e10d806a011a5160a48b567c242f302482f222489f92a9c64685342f322482f204080920ea813e758a2564b58dbe1fd844a27c8cb237a49fb46789f924bcd8635f892d224c0920bc83ee224852a75a85e22a984621168df29ba81020ea813e55a8d46153900e7ef8caa3608a6a04793b27024aa7040a01524bc3aa8c095ed224c092869809204083aa224891b758a255224cdbe87d87f627c8ef68b28b96578846b2bb8ca107fc1fe13688fa70c42f3040809204f8dd637882f2875820642ca2da17842f304f8dd60bc8c9a0248ce20408d2611a892e895446b7fa87f682c42f3040809204f846a0bc8de2081a1d50bce03a02441030bc8102024813e2468aa637c8a562248b72367956a47a8f59367ccb23d78d9234fa58d246c2f227c810202483aa04f88929648b722468dea153956a0f4801201a841e87b8d2b3138d91246cc3a32c841e55a80262464b730bc809204f8d8627c83aa87c88931788092040889221ba0f267f4aa73388de27dd48932248102024813e8b589f9224c102024813e22489fb86c9569224c50655a9a2a9a745af36795690bcc102024813e3398dda088a372155959e55a41ff0bc9919040c1fe04080910c6c9fa28489fe5d141ff0c6814a07f809204f886e224845a11aa06637c8d462958d9232a85e216b91ea75f45af0fb854e16b85b1224c13e10981f2088a1ee3788a621239e2e021431b07f99d602483aa04f8d8635f886e58c85e1083c05622441ff277813d076e2de02441738b7a065040c462086409304081da0248dba36f820e0c6956a57d813e024831a55a81020768dda36f8d3a07f8172131a2828754173024813e375831a856956a37681fe2dc83ae04081da46d8dae36e8dbe3018d3a1358d8636298967d59faa37a9b4e875956a0eb91b637a848207fa15a36fa52e02381727608aa600d92a283f431b04081da04f809237691b636e8dbe0e98cb237a831a07987fa87599c20849c35232ca0228697690c6c13e0248dda07f831a076420f04f80923768dd60838d2a23284862dcc1024b548cb04f809237681da04088ca08383a637691b632c8dea36f8dba07987fa87548cb076809204f8dda083831b0408dbe0c6930623294950c6c5065259305040cf86076809236e8dbe2dc809a040831a55a41033e18102467d59e04f4103076809236e8dbe04f8dd62dc8102121956a03a831b2d4814e2fc81ed040c31a04f8f86046810211b897204f80929e881da36e8dda36297628979c353e1c13e0248d2f376822d0c6c1da04f809237683192dcc13e02489df376822524bc1fe24b9d61274ca7a3aa88d23bb485f37381260eb885d0c6c31a55a88668d68225234cc063b892811cec3ae251a0428ef88251cdc246167417305c99c10bcd9361379925076c8d204f85e20248dda07682f20c6c86e11b822d0bcc13e02485e20c688d20bc8d8a375848614484821588b52053808e219a3321cd873a91741db04f809217888d2376a2560839a820bc813e0248dda178831a895820e02685121588b5205381d90bcc8d2109813e0c68d8a13585e20248dda37581fe89599c2088811a8668172141846e52589ca6859c3a6e99c3232182f107fc1fe67041db2dc81d925dc06a79a48d304f831a3618092375a3628a9a1590c6c13e0c69992052813e0248dda819a30a08985e2234813e0248dd6120808e1b1814a819831a3768d3a25d8be227491c213289a22258a21274c0920528d2e81949773648cae32a99c21bc8975234c13e0248dd6234431b178813e0248dda3758d3a0c68cb20838d92274848a895808e87b9e363538be289889a27b389de374852a7d38d2a6d999c270e8f3265049d304f809234e831a32c8d923768dd60838d2a97b92d50c6c09204f8dd61218d2a8d842570c091bd024c25604f8d460c680927528f861418d864a789d2770812655087f686e8de22bba15a467a41e578529f04f8256351831a0249d4a3e18d860eb89f258c4f8722787f61314093095813e02485060c688cb2468543005a48d024c31a095813e))))) (q (q (ReplayFast.packedGroup 6 0x3f0c3924d64fbf28397553cbc4d660387063b7db067de99dd2b7c7922b74e8766d84fa6b64dcf298919916bddb616b84f52ffcbfe0e38dcd2ffcbfe5084a874c181d64da49bf69d9c622a19c91254c3ae87991090d7c9520d7481720589be0494e6f206a099043c2967d8810e0734dcf0e29341367ca563a14d3b554a0265a04d2b5b896f222996e9309c38e4eb4bff0e492992d0d45a0e193792cfd78a540837e4d04b2b2878a1a5d045470319395141c81e83e81350d7cdba0d791d63e7442b125a2ea6e8842a6d5446b36f87f65798dbe87d87f687e8dc62e584690d7cdba572a1bd04fcfc22ff40c7141877a0a0813e931a08e9e989f68b3a08a867890a1d680c695b835e4e040c704fa4c6141a18e2bc877a1dca08a867854604fa4c68238506509a2ce822a19e242836e0314a531b48b725924a371b4a69259249bf373a2d9141e2ce823850505ce19e05c450714181db867a4da86781d9141c13e9318bde867a18e1418af276da70282b414b677814a72540c74eb92ca54695460318edd23ae2e2294456f03289bd159cdda8b89611141c81e4e68fc630843537fc9d39052c98271a413f82383524e08352242875a04fa19e2f7a08a1de8c268b389f6141814a823a56e894835f4dc942a4d8929a97893560d79369141e2ce8678352242a08e4dc9386391936238d92990d7c94e82d825a1ac898613e8fd104fc3520d7850686783522428c0e823810204f9341141e08e86383022d3890a2f78b4239b835238c884e95ba5e274b435f823884d0d4e2ce0d785060d4454f12599a5141e19e24297d651897fa2f7a08a1de8b2a30997b60a080c6059854e28d97e50d7e19e14197fe0d4856614194662f7a08a1ac825a15b97be41880c60d78f2e9479549141c35207c890a23a85065148bde822877a89497aa05280c60d7836e3b7450723a85660d48b262f7a08a1de8c2605289f605985060db9436886a252222a0b651145070d48b3e14193ad2cfc5660d4877a05281668228bde2c9835e546a252031854e54b435f07c9f36288835d23ac3522cfa18e2bc81f223aa24d2cfc56630380e21598e460d4a18e2bc88ea38d93ad23adf367548d2a8014567159890a0db943d159c90a0d4952a141c1f27cd8d9e0d7d3a634a84490d4e19e8b38352242835e5dea08a5d3941e2ca80c62f78566894976d0d7c352508835e0d4a2ce24297622f79fa22cf9142031850607ea25242c45075df8bde153a2525dc435f8b383525e483525df8e4607c88ea0d48e362428c0e5f6970e391850686383022bc8b420d797c61e09e3e447907e34e905523ac3525088bde0d4a2ce9c58e320c3890a8228e6e0db81f25d8977e5d49502031888a28899650d4c38651888ea242a2ce82286a65198e460d4454750994364eb94465188282503818a88a93f69218d9672c9042413902a3ef9ffe15193c257593e123ad4663c09461205c816371489323a8891450d7525ef8f025ed50b35df97525dc89be5d845070ae8505409cb52146500f81b900e2ee80124d24d9f2f78d9d04bc0a204b500f81b8bba821801e4d24f8713e9ae93d7d822137984d3b7d2ca54d951a54a952e2c981661534d9f8228a2135dd88a48c4a230c08a2200ca0d9288c3028368a22004802e026a32534fc0668a84d2b1ac8d2934ec6b25d74d2f4eb80e250f4d2b1a193f52dce64a4fc4b6f9ca991d2b7c7c21ef94a9141d75e14194ed2b6c14e1548ad90b2c0ce0b24a9b51ba35255949fb671820a651470b3a98709224c8928d196d5136c4da4ac489345e889127cc36e51f492f0db9461025e30a025491b88e998d224e34a52e47fb1ea9fd916bc2ae209456f2cfa555159d75e5d3977a15381fa26f454f2f49025141c0e280344db1f0931d113dc6626099d9112d93e08299bd0d4d4365149ff650f42f30a7a495076c1ee07641ff299822d07bc3864ca41db4b283724a6417305c83860de93a905cd2960dc92c504fc3724b241034a39279014c14201440937128087024808604f8102076817256781ed076c092021810245080ae07fa36a8dd81da0bc8b6e18e844e1a242f307685e107fc092021810204f855216b41db0248086040817321b954e2194103024808604f8102116846221b81ed040c092021813e05c81ee07681720408092021813e55a9dc289aa1a1076c1720408086024813e07681ef55a915e36185e235d8add076d56a02b915e770814e61181ee28f81da11986ba8518df1076e1e2742417305c81da70fa1d505cc092117813e32c810202180ae07685e29ba817237c8a5607f8d923138d3e963842107fc3aa32c8dea35f892e7ea8352911996905ccd2e04f4103021809215481720248086159856e15483aa04f81020bc846611585e29ba8ef63718aee2c28cae32a8d8624f814a13681fe711930239c974d0bcc086024856e15981020ea813e0bc848e3268de255095f90bcc0920ea813e32c82b7178a6ea37a4103024810202141731169569040c5662194087) (ReplayFast.packedGroup 6 0x21987f6301808e2f98a727338d8a2ee8bbe149a74e147928211ca661030c77a19d8426030a08e7bd82520628e9e0649bde061954654f954a54d952a39191d68a7418719d80c28239ef60948426061818a1de8e9e0649bde08084ae0a183765fc97ce0b288665eb9b1e5c04203518945a1fe943e514a6c251941931de94427bd84ae2f983429ae833a9958ba62ef8406064a3f2818418b03084261b581871de9ef610984ae0b5919e21940c303095464e0892e867837e60040c3061842606292ca5528bf63918202475953e2f7a252822a19e2428c228b3952e54680c24eb952a2c69536171a01e29b82be221420339192ca109877a08093ae43e952a38d9536189a2ce54f420339184ae5388ea61de86be4bd90fa5318b3254a87b6063cbce949418b061877a12b818e114886614f836e08087fa5168bde894a08a242a2ce511943650f9452062856d080c2fe1e086761afa19e20d837e5bf980a162932288a8ea63f68fe206082020628fee3e997e21c38dc21249ffa15e97ae0f7a79d14fce02867836e503445306384261de853e1af90fa114453f06384264c744530df836e34b418f2fe8186109877a4e18e46063a2562f7a252822a19e2428c22892a2ce4da93564a693622c6a5e295780ce0a19816221418f12b9326109877a8a493161af90fa4a693620dd80e1061c77a12b86763a788661e087f606395465ce93825c196aa0f8818672f8b3a3dc418f1de88661fd87823a7842612b853e53886d64b294ae53183e246390e63018426162861a3f88fa6114951a2d5895e54b81e606398369519a0914fc53e1de88661fd90e63a78ec210984ae135883a2b290821da837e1b5a19e5a888625bf476b1da8ff20df8ff63c34acb3ca931645293263f98fd63de90ee72f922e931895e4de93560dd8aca9dc929914fc77a21987f63a7842612b92e64af970614f96a94b9c42652b853e53152bf12b877a3a788661fd92be10992e64c7c37e1b592f71dea19e43ea0954b9cf2a4c58fe63f58f7a43b9cbe809818248b9d864d552bf10996be595853f0f8853d420c0862f7a25289281e675848a309c88a242050fb36290fa9d352b328b95494aad6ea5c98a2e5f652977289b7e0f8a21d4a3d47e56683764f0440709a86ba3e6965295aa59658ea23630f82b22bb84d21f9840543fdb2a64a4d3b43f862634e50ff89e929943dd40e45d90ab88a8e767f850835c59d9d409c37e95b4f170df94e133ccf166d78a4333c8a413eecea63939f411bbdcca1bb9be13cad3064c5a67e4e04e433889b7914fdb7e42aa37e8dd9bc2727853e689476f0f89b7912be10e12b4697656941a6c1454b7eaa0e912bc696409876e12b973e1f587e28388bea15290261db8e420cb4f173c59ac1390ce42399e3622df4e4354f980a390825219d86d688b96fe5f398025fc828e43da5ae2c9a2b5390d69e2729ca5366c4161048c5279f4d3b4af953d2dfd0fe51e454b1db902615284af12b87da6ad9d4e9958072144454b15286977cda46a1a5454b0c3876e19d854a2df95467b6954a4758e467339ef68d7952a0948be68a795352dfc37615286be19d94629d4943e7b694661fe8e467bda35e0948be68a79451152c54a0ae869740986d5189c376734454b19d854a4fda22e5c196f6887928e5c29f6a0949ef5152c67633292967bda35e0948be6152954a54d94b67da9545152c28e8d78b8e2e2876e8f49ef6409867634ea3621fe89ca9ab9dfe0b482d60b782621f183e2995822e0868e6612484ba27d8a3e06080461a580b22c58e421898fe63f88f7a3ca8fba0d3854a2df8d9a83197bd34ee35e2f99ef6094902634e95a23d5959534ed0261b5a35e2f995ce2f18b8e2e2876e8f49ef640986769ab9dfe0b482d60b7a65608b821a39984ba27d9f1230580b2420908a2c58fd641f8e421898d3a5aa529733292aa47592aa33292954aaccca19d92aa4b293ae552a22e39395469d4953652d952a2f28a1a8a152ab40992b219d86d688b95ce4aa837e4e0a56e4299fb299f52b30df92d54aac37e4c1529f0dd91d51f4d2f61f492a94a5c37e895528f1dba28148ae36e60452072f9a245409e3e20234f4316985b1367cd8a295938e367a5da9848f9a40946973d097e9114c6960f88451475e2f255151bf1118689307e11a4b98c1d46dce025ce491b1fc8919467db1e086519b2bb8e522b0517b5c28efe5c14f433bf97e521dc67680f47fb21d9461025c80e025474f3619229025ca76025874d07bc1f207b44db1fe84d923bc43223b48d315788d11aac4261aa406f01b8f4145be53a56b4b739a48b71459c556873515f8b6a67935bc55635b51432c19205442c0c60cb4323135a2ed00ec03a0c84acf1d78acd3aec6c266142f73ae82f542cd3da9e1506331a9a39413c4266844f3310f8f3110bc42e4ed50430758126852502b819a47e13c461b1a586193f1cb128a68eed3b6ca124cb49eb1ef8ea63b6a75636589ea5f84e3f2fa8e3d373ca62373a5f1)) (q (ReplayFast.packedGroup 1 0x4b5947e0df959a867a53d064c1921b1a0e67e9a0e61b1a2161b1a54d064c0c21de92d651f837e566a19e3a786d5062cc3e0f1874d061c77a) (ReplayFast.packedGroup 0 0xafe54e8854203))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(2,7017952859361398823),(3,4848197706489269252),(14,1107159247668910194521739),(20,1893062915775273481),(24,2960444330364965),(27,7367579018531462),(29,14595962014357),(33,30114120252),(35,28504847017),(36,58816572),(37,17548748609695),(39,8670640303837831),(48,13287734721577),(49,115389),(53,4758337235311401481),(54,5857215542374697988),(55,1007241494334344796681),(56,8812358572575),(59,14664815953041),(61,27026076295),(64,1884419528420239618064),(67,979387260800707376523407),(73,105667),(74,3591808188923841668),(75,7048441744134788),(76,13766483845257),(77,34290097823),(79,913163305602328305674383),(81,12527371316255),(82,31726829645),(88,713739135548108042061222406),(91,8952250567295560),(92,15483126476865),(93,8318657665518213),(94,1966246616825076228),(95,1967092831817308682),(97,8986128327989929),(98,8070165480168105),(99,605636479971046827785233),(100,8985302617373840),(101,17549412349081),(105,4041992226702655545),(106,6838846670840452),(108,14536584864473614),(115,1912738515754624294532),(118,30249401488),(121,14179607584911),(122,34276208281),(123,21246280209),(127,59056776),(128,22590070824),(129,31870261420),(131,22279225379337),(135,13213634720287),(138,64317093),(141,605636461217432907840571),(143,12393708111568457),(147,12252776573075),(149,17480567057563),(153,13284240077358),(157,28642194053),(160,88108),(168,41756302),(169,4440069733091471014),(170,7507628783387807),(173,8037455818736769),(175,30104690719),(176,11702210941977),(179,13766483585673),(185,24736245896),(188,14868013200008),(189,2171499380148477453466),(196,15350261963839),(197,27824827531),(198,4042487016460687936),(199,6838640511356036),(200,24742789165),(203,96404),(205,28639051417),(208,55933061),(211,10066995192540174),(212,8527699891797646),(214,21381065870),(215,17551438224059),(216,25543128206),(217,25543126158),(218,13078081645710),(239,20075359784997),(242,23129574020),(243,30646816933),(244,15691170269828),(245,31316855428),(246,12805221734053),(249,8952251104166476),(250,20217633197577),(260,12530342776454),(261,15829952975015),(262,15828877659782),(263,15829951401606),(264,15829952974470),(266,1700168754411582806569),(267,2003120388528949769),(269,7894519028722832),(270,15967658250281),(272,12666431143977),(273,15967658264617),(274,24731742225),(275,16793889462861),(282,17552105898671),(296,10492234943715371),(297,10492576661261834),(298,10492441101620749),(299,25953137325),(304,12805221734026),(305,16105367754923),(306,16103756617354),(307,16105367230090),(308,16105367754378),(310,3465319684067065360),(313,31724753965),(316,31724750893),(317,49888910),(321,34271477402),(325,185101),(332,6485629092786223),(336,31854512779),(337,13219548180624),(338,4601920457115530914),(339,11690242234892),(345,4312807582754490413),(356,10774259678340626),(359,25012299410),(360,32529542323),(361,32528492178),(362,32529540754),(363,8950049660288654),(364,16792833582244),(368,17273598334602),(370,16792833575060),(374,4511986727751605406),(375,6777926182829586965),(376,34150121601),(384,6874167943152158),(385,14250881662618),(386,16454070132353),(390,5588725114964827689),(391,8811239142405263),(392,34271477393),(406,4602096381931376290),(407,13081444705446),(408,8811239547181722),(418,15418976698920),(419,1182775450380275316791),(420,53835935),(421,11429480562729),(422,2310318100881637935),(424,7893826718958137),(426,25809678889),(429,17486879217319),(438,6768137015995017),(443,3429010234540587579),(444,32805065412),(445,9291426235685385),(447,11052161512006698),(448,30254913701),(449,16311526185131),(450,6903987313062990874),(461,25012299415),(462,615052229634093928970787972),(464,13081982624938),(465,16105769883291),(466,17548748612767),(475,8596409806511657),(481,3357093655017192976),(485,285722791715617888622357518),(487,4582214040906137104),(494,6768205737049151),(500,1681793785091675941904),(510,17475182051864),(511,25146769049),(517,17554116271778),(527,25550745665),(528,25281232961),(529,26749511816),(531,17480554709520),(535,17555604463275),(541,6782046741043409496),(547,1804118820301838858),(548,8950049662385215),(550,4313616686947848868),(551,4295673070035752614),(552,7508109950531225),(553,22962928652814),(554,15696548434117),(555,14593398482057),(556,15695472822345),(557,15696547383940),(558,15696548432516),(560,2143972039743123820678),(561,1163753641890677151306372),(562,4042486451805650961),(564,4602095831370792619),(565,15833181032070),(567,1182883714620425795128),(568,34290105492),(569,558200063828146558086152),(570,8985096593430699),(571,4229346111539725),(575,54345361),(576,4088545417140809),(577,25144671897),(578,115405),(579,6556135951508111),(581,460271872022596196981351561),(582,6839054574894724),(585,3826278085372490385),(588,17484863046265),(590,15970888681608),(593,6838846670838916),(594,2310318100881632815),(596,1792762938340823075972),(597,1206513591887025899394210),(599,17551302427810),(602,27702433451),(604,31854774916),(605,30645766793),(609,1948551218563944980),(610,5984022706571452940),(611,2310120247737570400922),(612,4511953607518947994),(615,30646815381),(617,31730014916),(620,14937676148390),(621,1026546182058183462818948),(622,34279874207),(623,8601230931712085),(624,6363595015633018382),(625,4582425427141536913),(626,17484857541166),(627,2309813579994122501775),(628,2356399977687253867691),(629,4041992640097179175),(630,3681984076846471689),(631,32140239502),(632,16383207118022),(633,7332601490135211),(634,1806012901192300138362415),(635,17551438208671),(636,11566088991249),(638,25537051665),(642,6697699688140959),(648,7754327135428745),(649,34287505583),(651,8813154168345),(653,2180180980471630430765),(654,1182576623770496963086),(656,12806297309349),(658,984109663875323186975876),(659,8952244919672961),(660,2180180980471630430253),(663,4042416295539687455),(669,34288006815),(673,5604229980380176),(674,27835850385),(675,34288004767),(676,11970670340647444),(677,52777617),(678,2346201817734237421096),(681,4006810751190003367),(683,64326293),(684,16797136956100),(685,8389780305698474),(686,15146920260244),(687,14872040525989),(688,16659698002580),(689,30120423513),(691,1071571476084353429012),(692,51199633),(694,14179207298191),(695,6767377869733435),(707,22588457529),(714,3681987377532010513),(717,31859231381),(719,15418974085184),(720,15413601681473),(724,32126883471),(727,15418974089336),(728,2292092596138572814),(731,37294097),(732,25817591865),(733,28494064152),(734,3529349439518312521230),(735,4042414444142182440),(736,32537422484),(737,16448428265094),(757,7894720084754497),(758,8385310039236132),(763,4511927725496905),(764,66942623),(767,25809723489),(773,12393708111573072),(774,30256771280),(775,8309363591909908),(776,59095256),(777,10878103880222),(778,2616245391560315414),(779,24755145314344),(780,48883865644),(781,3589949276530274239522),(789,12804953034917),(800,12675254495530024),(808,16386029105365),(818,66945723),(821,8952249488835118),(822,2153160793249573589142),(828,3357093245652067366),(832,11442150190387240),(834,213845),(835,4511584128113225),(838,8530729728574626),(842,6024071128481819662),(846,30106267792),(847,14592593963657),(848,2356255651051090825890),(850,32131618447),(851,51730597),(854,17212810826906),(855,17555203658922),(857,25028545501227),(859,16447085301927),(860,1007260601443937424388),(861,6485767065989165),(867,15764327856301),(870,12531015438503),(871,14112502657681),(873,31595798214),(876,31058927306),(881,8987709011484322),(882,34286171823),(883,7085413898986641),(890,17554119163042),(896,8952248671728186),(902,17212950832818),(906,8703758923540616),(908,125652),(911,17211867372186),(912,16789864229414),(921,4583552562119622696),(923,34273574553),(925,3500750621911618697),(929,5992630457752106),(930,115407),(931,14680210588871188),(932,2236225394091615670946),(933,14869359047304),(934,17209454072986),(935,34276210871),(936,25546276491),(942,6697837127357081),(945,6597816280586419758),(946,25855734884919),(947,605636478632801317969425),(948,13449243308645438),(949,13449243307596862),(950,1848138245111037591568),(951,31718441005),(954,34291182830),(955,34291182782),(956,34291178686),(957,34290130110),(958,17557085609150),(964,6837403560780425),(965,12803054531601),(966,3717134510257938052),(967,203559),(968,7298155903778819076),(969,208749),(971,12805219614765),(972,1894048284620626441),(974,203529),(975,207625),(976,4404040798364584082),(979,207629),(981,4511927725485588),(982,6415536039481511),(983,28362955307),(984,215833),(985,25012299419),(986,2171499380147937171098),(987,32931924617),(991,13012050987658),(993,6696315337071117),(996,28642218644),(997,32944525480),(998,51728549),(999,34290130107),(1002,199467),(1003,157483),(1004,10523152658993668),(1006,4472546357440031),(1007,1903696338964140032017),(1008,4582704008367738945),(1009,4602480932089836183),(1010,8530935482505890),(1012,1071499419315083429908),(1015,215863),(1018,171831),(1019,213819),(1024,7755158359740555),(1026,222017),(1027,3826384947791865993),(1028,201541),(1029,31863166629),(1030,16796194523781),(1031,4512335069474330),(1032,16798739137145),(1033,14587887141407),(1034,6627466903884845),(1035,7659221030466258952),(1036,14665352819350),(1037,217933),(1038,211791),(1039,28641150105),(1040,6168419049741956),(1041,217935),(1042,16383070510219),(1043,16317702818857),(1045,13238136269744696),(1047,4401998446356093481),(1048,4512201337591106692),(1049,8213106028531877),(1050,6615302569379005474),(1051,7281835314229838882),(1052,8246431611443371),(1053,208745),(1054,14328713020230702),(1055,215929),(1057,4510276845343252),(1059,1755761181202057027113),(1060,220001),(1061,20217631100425),(1062,16868134976171),(1063,16654183782027),(1064,16448427742887),(1065,34139075191),(1066,469862794767564476181671455),(1067,14663336150150),(1068,4421882509931936428),(1070,203625),(1072,12668305174549),(1076,32932193941),(1077,27836112529),(1078,11978433175173),(1079,4600968141662930065),(1080,16790399769125),(1082,7499696068109),(1084,23129574037),(1085,230666230662068463692618153496),(1087,287739874149903562418114596905),(1088,3970782161138690180),(1089,2310066204542032763051),(1090,115348),(1091,23933812757),(1092,8811238468959898),(1093,8989222585332881),(1096,28368513673),(1099,1116585245166032083297414),(1100,8177090298945577),(1101,16793897861205),(1102,16789597611541),(1103,32932980379),(1104,15830354054807),(1105,13419656823361),(1108,30659676804),(1109,11702187084308),(1110,55933087),(1111,17555458446986),(1112,32812922551),(1113,17555589781159),(1114,4582425771282622126),(1115,4115038293533493897),(1118,17479208583734),(1119,28642219673),(1120,8315216169326637),(1124,13216728019513),(1125,13079560617005),(1126,17556676127380),(1127,1765057322163310502536),(1128,17281662946454),(1129,2310156276534583319723),(1130,66946705),(1131,61164169),(1132,16792295131284),(1133,17484860686906),(1135,2143864305882848905345),(1136,27291900075),(1137,31859234459),(1138,1804118820301854221),(1139,11424627970569),(1140,8811376984816277),(1141,17475987358238),(1142,64875241),(1143,13766353039497),(1145,16655798596275),(1146,17548074113195),(1147,13012990513317),(1150,1182753896725522791618731),(1153,28639065759),(1156,25945780782),(1157,16243074091053),(1158,8986886527348377),(1162,1996037799183124351017),(1164,12667243753517),(1168,16793897839116),(1172,13150431563407),(1174,6627467174693007),(1176,4457805617201508002),(1179,26212352529),(1183,7892865466310696),(1187,15415752863784),(1188,7892177464099352),(1189,2254328244456940396073),(1191,17475987358233),(1192,13150433142418),(1194,4582847639598438425),(1196,4581225156224760857),(1204,9432437124239876),(1207,34273574542),(1208,25549422222),(1210,30120405600),(1211,13421535871553),(1212,8703759729908894),(1214,9981535748639),(1215,3717733470827479055),(1216,15420040187969),(1219,8421870150696598),(1220,4041639699960348726),(1224,21319293627935),(1229,2346778279450777272383),(1239,27963244177),(1243,7895889121159233),(1245,15414409109624),(1250,17273598858895),(1253,15418974089360),(1257,28502748312),(1262,7892864652853305),(1263,8952249487262248),(1265,23380213668425),(1266,23529861777),(1267,17548612031647),(1268,4403687436358576169),(1269,17209721459866),(1270,64346835),(1271,16242537164845),(1278,14317050222218),(1279,28370107059),(1280,16314218419850),(1281,15418168782906),(1282,12802238737971),(1290,14595412521561),(1298,28494080651),(1299,4300816520080927),(1308,4186249528678060604),(1312,2345768479916733255710),(1313,55408788),(1314,12673602937703945),(1315,6520605427962500),(1316,31321311876),(1318,64333477),(1319,10523153062433796),(1320,1182753896725523060840619),(1325,28495637022),(1327,32928516740),(1330,15828877396617),(1334,4583551327048089663),(1343,15418974085240),(1356,15412515340831),(1366,4041782088851023400),(1376,16315023724741),(1378,2310319748266096699),(1386,24206461151824),(1388,13150429730447),(1389,55407795),(1391,31316855445),(1392,8987709012274850),(1393,16659697185428),(1395,55624281),(1396,22279223282185),(1398,12668317542528),(1399,3429362633671735355),(1401,31993716387),(1402,8601642184831140),(1404,7049610108670598),(1407,16792295131264),(1408,16861957026483),(1409,32797451428),(1410,32795816460),(1411,32795871289),(1412,31720032301),(1413,14864787777672),(1414,1792816911374168958090),(1415,55918213),(1416,7507628377325201),(1417,8175440747319817),(1418,12664957903493),(1419,7261954095783558),(1422,12805891771029),(1424,16245355268763),(1425,30238123140),(1428,32927468164),(1431,15346766516265),(1433,16453532212395),(1434,2346201392622937601567),(1435,12806297311403),(1436,23129574025),(1438,15761771681963),(1441,12666434289781),(1443,25550747314),(1444,16792291453056),(1445,7436156620010020),(1446,24742807700),(1449,31585290901),(1452,8670293209736358),(1453,32928516757),(1454,57767572),(1456,1903317408236109897354),(1482,28494080647),(1483,8318860999084077),(1485,7895689420939337),(1513,4582214040905596432),(1539,22860070957),(1543,7755433906362533),(1557,6662652217611941),(1566,15349182973993),(1575,27971640977),(1585,12805892819605),(1587,16237672551956),(1592,16792295122964),(1610,15965241806889),(1618,16311931985067),(1621,17548210687135),(1623,6836922120737924),(1626,17557085608657),(1628,6556273527832214),(1629,1755797851649368208022),(1638,8315216169294372),(1640,31730014875),(1642,7048439730082438),(1643,4601991104767824016),(1644,15968194580525),(1653,51192462),(1656,16792828307501),(1657,302629079972508250756276050475),(1661,25275990061),(1663,12530342776465),(1671,5992621180475945),(1675,11842341905038),(1679,30790208143),(1680,15965234418188),(1683,16662251265698),(1685,32676090024),(1686,55933115),(1698,4261370865669151),(1700,64875173),(1701,3735817411837107844),(1703,12806297312423),(1704,4367519556364225698),(1705,16240652343828),(1708,1182775522676794748948),(1713,1700096619026560340516),(1716,55937177),(1717,31326309001),(1726,12254926890029),(1730,13285581990033),(1731,16791456205333),(1735,3447377582350215823),(1737,13218611277881),(1741,33750620868),(1742,3844293036322930321),(1760,3320923559342923305),(1762,7261060746520208),(1764,11980319314085),(1766,34291146399),(1777,14594332738132),(1778,4512343263582745),(1782,55915673),(1803,14937676148402),(1827,8530935485400226),(1834,8987709009642655),(1837,54368941),(1838,16246305294985),(1840,14596089127561),(1843,53835930),(1848,32932195507),(1861,12806283879444),(1862,32927468169),(1871,32528492181),(1872,7297136859622022),(1873,31586339477),(1874,34288009915),(1875,29577009812),(1876,49888918),(1877,32946903764),(1878,6838365632402564),(1881,10915478741216790),(1883,25550470806),(1884,4439367835577029255),(1886,15147331818117),(1888,16448965138058),(1890,34291410578),(1891,34288008379),(1892,8388202044153503),(1893,15146913442949),(1894,13837351070856),(1895,13353362459780),(1896,64875236),(1897,32936921749),(1898,2033040466223837549190),(1899,8847113526539938),(1900,16383207117454),(1901,41757838),(1902,2272956331814239162006),(1903,41755271),(1904,16311526184591),(1905,4511425704485265035),(1906,17209454042763),(1907,14868143219335),(1908,8811378329081483),(1909,17209454057099),(1910,7753917499247748),(1911,16040145817797),(1912,63530651),(1913,32943220915),(1914,12806297311397),(1915,6733227524708517),(1916,6697699689193129),(1918,27295045803),(1919,52769425),(1920,9436912354597380),(1921,32932193938),(1922,16796194261652),(1923,32805065364),(1924,187149),(1925,15695473642133),(1926,16247378223755),(1928,34291154103),(1929,31317905573),(1930,28506688165),(1931,27432946341),(1932,2310120247737564354731),(1933,30646815364),(1934,64342195),(1935,13449243308358715),(1936,605636406539059761016879),(1937,4511425014470614667),(1938,8354875116201114),(1939,199463),(1940,1967305862195205645),(1941,32928518309),(1942,276136600307031751799606276),(1943,15828877659791),(1944,4439367835572841607),(1945,1163753641891089874493583),(1946,30645766788),(1947,31853726340),(1948,14250072158865),(1949,8670639898856598),(1950,64344755),(1952,1804116892665793037),(1953,4601920599122347170),(1956,64349421),(1957,16730702321836),(1958,32677140652),(1959,30783661714),(1960,8668024526164615),(1961,30236780560),(1962,6625265192346756),(1963,2051487104196962504871),(1964,25012299413),(1965,8670640303840903),(1966,16246439516873),(1967,4511425704497862283),(1968,16868142848172),(1969,16312335430827),(1970,125675),(1971,125671),(1972,31590016667),(1973,34291150495),(1974,66942647),(1975,8142874722520726),(1977,22722978446),(1978,34274623129),(1979,8987709007545503),(1980,4602484437591616670),(1981,50682516),(1982,2143431677812311924868),(1983,34291176167),(1984,14868144796308),(1985,49114783),(1987,11970669802986004),(1988,6836921314907270),(1989,4511930545908249),(1990,13449243308622391),(1991,211839),(1992,6837817086647940),(1993,16309915047562),(1994,21380014731),(1995,57768095),(1996,29712019103),(1997,50687647),(1998,32945576108),(1999,14110218070161),(2001,6486523661076616),(2002,17556010027170),(2004,34289608370),(2005,8989294401258658),(2006,34276195990),(2007,7894517009399866),(2008,23932512403),(2011,16792832002176),(2012,7893892351427130),(2015,1182883606523211701777),(2016,55915668),(2017,17549016788147),(2018,15146918431385),(2019,12393708110519885),(2020,34274623126),(2021,12667513293465),(2022,2143793094706740152453),(2023,59060881),(2026,8989020060222626),(2029,27553768069),(2030,13215384010816),(2032,8351777895306911),(2033,17488499274923),(2034,6777925770110085697),(2035,1967268540397655049),(2036,1792492405290978055300),(2037,15348377135232),(2039,13837351070865),(2041,8423450695245967),(2043,28636704409),(2048,55918228),(2050,19094634513),(2052,7613041099483272),(2054,4041989474563162143),(2056,4511927725498388),(2058,2310084218940549592243),(2059,26268053304887),(2060,27835850399),(2064,4582425770742852750),(2065,1968079205578614054537),(2066,31602348200),(2067,55915653),(2068,66940575),(2069,16655527532178),(2070,33200091784),(2071,25144671889),(2073,25277581357),(2074,7472853366680201),(2075,53818516),(2076,15420584689760),(2078,12599194104974),(2079,24607800974),(2080,57750549),(2081,3754221039612924550),(2082,115401),(2083,115345),(2084,3500503713500958852),(2085,7895339361170016),(2086,49888921),(2087,32529540747),(2088,13149490731179),(2089,10351428197436934),(2090,3699934612167178),(2094,34157226682),(2095,7226149638835332),(2096,14595962014345),(2098,27971127435),(2099,13449173777284155),(2100,104124),(2101,15829952974479),(2103,17557083487415),(2105,30249677481),(2106,34290105531),(2107,34290103967),(2109,17548210693279),(2111,4602273061315110050),(2112,59078810),(2113,27824829063),(2114,28636689032),(2116,15413589082655),(2117,31852922925),(2119,17488500085946),(2120,14868144796296),(2121,57775764),(2122,49367685),(2123,41759374),(2124,28507736741),(2125,51726893),(2126,6836922121267857),(2127,12667106699409),(2128,53821076),(2129,32125832847),(2132,14592597373077),(2133,22591899693),(2135,17002741966984),(2136,33191962760),(2137,31729226897),(2138,13837351069841),(2139,7508384828437137),(2140,14868151087752),(2141,16383207118025),(2142,17556546614959),(2143,13238136269221943),(2144,65923812),(2145,16247378249867),(2148,1163827537165161588665478),(2149,64346803),(2151,115353),(2154,4601779719627959970),(2155,8175443316134564),(2157,1206402839224251176275106),(2159,34279889606),(2160,53838523),(2161,16315023723157),(2162,66942639),(2164,2898338761752728318997),(2165,15418970407440),(2167,8313688345028621),(2169,3500820990655270020),(2173,34291155631),(2175,23449597406751),(2176,27025822361),(2177,3500961728144150660),(2178,17556548476132),(2179,57768123),(2180,128660),(2183,14592988473910),(2184,34291181294),(2185,10915898976923158),(2186,8322989964814),(2188,34286444177),(2189,32805857988),(2190,49888915),(2191,30106267768),(2194,30243102857),(2197,17484849676816),(2201,17475986571801),(2203,32931145365),(2204,33199580821),(2205,31736307343),(2209,1182775522677467684920),(2210,3429292678999256210),(2211,3735817413582200452),(2213,23376050819604),(2215,2310108438563418132),(2216,14592593963652),(2218,12393708110518857),(2219,16798735462954),(2223,125603),(2224,2356255474714766036130),(2225,3843905938436734609),(2227,115413),(2228,7507624616864913),(2229,31854776485),(2233,8595174465489428),(2240,617739681267327776698746014),(2241,4187445528637297316),(2243,14389802781321),(2244,10280714513697293),(2245,66968787),(2246,12662664876581),(2247,4041992231660310545),(2248,33737501875),(2249,6836922118378628),(2250,32136582823),(2251,7259959083209865),(2253,1163698193149439382459524),(2254,16656067552917),(2255,16245360515237),(2256,16447352950406),(2259,23532479111),(2261,16105367754285),(2263,57767597),(2264,17484855968296),(2265,15972892756009),(2266,16035036089990),(2268,15828877659785),(2269,12530342776463),(2270,2346201810574659575327),(2271,16448428265639),(2272,8951012538244672),(2273,15416558170158),(2274,10492439491008010),(2275,15829951401609),(2277,14664681484441),(2278,16378768200327),(2279,4582425771145514654),(2280,4041639275942919704),(2281,3356741605425482884),(2283,29970737288),(2285,4295746193206367394),(2289,15418974089280),(2290,8530729332988974),(2291,14179607584389),(2292,49371811),(2295,2069644981265318058560),(2299,13420730565151),(2301,29046966420),(2302,3772092912580758660),(2310,1163753587530411975191178),(2311,56732355),(2313,34276208815),(2314,59091651),(2320,50688173),(2326,2310156276534588028047),(2327,4512023976665494671),(2328,17551302691985),(2331,27565316767),(2332,6486522854449799),(2333,48062111),(2334,34290362002),(2335,16311525660298),(2336,25144671894),(2339,31854512772),(2340,5569182390880286),(2343,25924320133691),(2344,16242941188772),(2345,21244199489),(2346,7085277397200020),(2347,34290103983),(2348,8317003665267213),(2351,3842321375841801),(2352,31736304273),(2354,28085114984),(2355,32538457267),(2356,6556135953077380),(2359,14594330651200),(2360,17548074373774),(2361,8989294794986146),(2362,7507624615810182),(2364,8319278154880165),(2366,8670639898832007),(2367,23380887906836),(2368,64072345),(2369,27295046827),(2371,55933081),(2372,64349349),(2374,27824827537),(2375,5048292744135714824),(2380,31998186697),(2381,13449243308357151),(2385,4006810749039628455),(2388,32529540757),(2390,34157218490),(2392,31854774933),(2393,16312200418959),(2395,28491966992),(2398,6697699686036104),(2399,12003310074077710),(2401,34291150511),(2403,34291178679),(2404,66940591),(2406,3970500136135654074),(2407,2272956331817464852147),(2409,8175373521340552),(2410,14664681468566),(2411,15421648726624),(2412,6697284814307390),(2413,615042729561036085817049150),(2417,1921962345393937518724),(2418,31729223825),(2419,15418152485437),(2422,53813902),(2423,34276195993),(2425,12944406305444),(2426,24467488279),(2427,53813896),(2432,34276208823),(2433,27559015057),(2434,31733161677),(2436,27961668241),(2438,3681703153774919711),(2439,4602484643750046878),(2440,16317309628629),(2441,4295532332011312296),(2443,27564006052),(2444,13219120839213),(2445,1182624660796196881248904),(2447,11699506928141),(2448,14110350187659),(2449,3970394375517992081),(2451,31317904021),(2455,15145852572333),(2456,32004741829),(2459,6627532935079044),(2461,16317849112744),(2464,9981401530911),(2465,64342227),(2467,17273598859435),(2469,4042592845553278599),(2471,12942122764932),(2474,28639063705),(2475,49361541),(2477,33612203679),(2478,55933067),(2479,16105367754383),(2481,14179604701327),(2482,8178677567555720),(2484,13150835797144),(2485,55918233),(2487,25281507977),(2489,15418978271790),(2490,30115987585),(2493,8246431608559242),(2494,17557205645996),(2497,49901215),(2498,15970886049423),(2500,15833585258121),(2501,28504549952),(2504,4439367835569164935),(2507,34271477401),(2508,21381067406),(2512,12529940123279),(2514,25549696675),(2515,31729223868),(2518,7507624616862340),(2519,7226149641728657),(2520,1995749638349062213764),(2521,2291987043023356463),(2522,12666569828485),(2526,33738286738),(2527,8601301947603109),(2530,13219013929609),(2532,16797136160921),(2537,115408),(2538,4439367421650088597)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30302,get4 s30302 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30302 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26cc0c259b9dfa56da5520c9832a3178e162f084ce51286be62444fb00880c200782821ae83ee86b9f4626c9ad613e90d209080663aea2368a2944a75644fb8fd9de631185ea17f8bfa13e997d311d9da13e9c912fec5ea17f9a992fdc0c21f9a0a12f5cb8a2e983312b4d852474424b030967a59b824a090859a7e08e3a6c085ee68d4a5f29784fa72485d26fe4a5f67685d266e49732cda76a25c493342c9ec1249dbd673f84ee67c48bb4389b01220ddfa56c85c2444487f0089dbe7caa4e91bfc51a0a0401f00786031809209007cbd645c8bf600791f61d689321bf8c6e3198c5a31283820e4918e452887e8269f0624188fe1e091e28f2923e19e8e4e790401f1bf88822fd86021b8877e24c86fe297918e007825209c924622e9236421921e77f8ad122ec3ae0e98d8a146401f2fd86021df89321bf8c6e0e9801e31283b22fe92460e4914a2499dfe48d88ba4878d0e421888a17585fe6c54bfb2f995c52fdc9320e983b28af9f6d2f5c38e1bf4ad30e491492b2c29e19c4a5f0e086fd279c29609c917e92aa5a924cc6fe3c29265220c38e45c487f0eb83b24f392710eace5e0ea83b220682ae19c487b3c0875e56246ff1bf92551ddd13a8b99a511bfc0c60eb83a68f486fd180c0c20a08c6e0eb83a60ea8c4a0ec86021dd91966be887a18585d238b9b791ddc6021dd88560e9877603082820eb801e0ec87726be8d76162868647c487b0eb83a60ea83b24659afa1859ac1180c776180885631b83a631283b238b9605180d1e21dd80c69d286be7cd860249547770eb83a603086ff8198281180d1720dd918d125c022108802602ba325114ce4e114447f00883ae87942fb8b584e5099c08674141bb1dd8281049c022030892a0814043122a64e11f403f0089b0a044826209ba20500ce02e4468fee1ed80c20a0876216280321bf82fa125826500cc762407402300f803206e887a6b4a42a0088bd6480403f2fd803221f81ba049887a6b4a41e90a8af2946860100cc02221f81ba90a88822fd8a5d008c1ba907887a6b491762bc8126008804200f80320e2914e9468376924488306ea41e2bc8be63188c6a4819f5a3afa6b521fd26a27981ba049887a220887e24c925e918914e6b4926d06ec1263a281b9279ce8a04941bb279920e279a6ea4978aca2b481ba6754ad30e4914d06ec126008804200f803206e821e9244acb497914604999d606e92ed279d25e2b4924a49a80c20498c623118bf6364923a2798a322fb9221279c0c2049888221f89e62b24bf7049887a2208a2a2fa89a12b4c0c231a8c460088c620108c7200f8032497926a24c8efe2b49f4a3649d4a8e98ac9180c6022974bcf6f09c9e14e9c59180cbce08786012f3e3ee4624aa72a99c492f2c78278887b9297d24e29791852cec14a44d97c52cbcb2e8aa4ad3049887e86f92752b2c0c20a080223119e365844aa798f99dd139c4e6147c51e0a04a536b79b021759a351eadc4a6f084ea72547a72128085148c52248582811e8c7a2529965a1ea964d1e8c7a61e8a3791e9d4e61e994cd1a3c75e388868d28dc2ca08646070d0a7590aac30218181260aa42372cc823524bce467f245df3918b1e3a982fe1f0a536446911e3fb8d0a41fa4fe41585de874492b2fa8a5697b90020399f124034917031a1011c2c7c21c29e3d221ddbe42b48632f780c67cb483728d8a510d7ca2a0d747d302e8aa51f3df0616a47cb3988c5219b866a1c4a5511c3c29e245870d1efc4fe725477b0b2857d179c5e66c0476f353a5c91dac4ee6f0474f353981d1c3c29e65d865d041cad2041462738895a1186c06a10e45c72f8a791041e13a76f90ae512919e66a9b1e041a32515bd45a60296fe28b973114fd22a11142cb06f8f19064c1920b244af2f29f15114c7ca7df440740994b5030c0c291043e3031886d0f7cf6a134433716c9eb2172419306492a61f287d10b2d31a4b387c64c242bf2919eb9080d3361ed87be58f41931f387d1063c92a2d641872f3a285051cbce2f297c5030c77a0309f3605182022b4a3d28b193a5051c77a0308146456808d051c77a030a46e7cd84ae1b583027cda09a0cda19e484a12e06587821fc8e328dd8146063818656696fe96b876d063d706568858a0f88cf20244187573814642981864b5a362569958e3a9818d061ce32061917a4a5418716283e21868fde447a0ce39097fd051ce325ce956e3809295030c1920809ef61dea3d282384ae06180c202386ba9ae826a50182ca1ae9406051980249790aa5bf41471ae814688f837643d40c3064820282380c24a342031de86c60808865061c1927bd877a8f4a08e12b91aa3a788661e082be02386c60618be60d0a6ba09a833a39d82fa086822e0609a9629894060f795464eb94c654a952e546828a7598fea22943df97a834e3dc8f763f7904634a932288f42bf1de88663a786d6080def61de84ae0b5919d064c0c212b819208086ba1b1a0e60af94e20b2d3ae54f94c647592b1) (ReplayFast.packedGroup 6 0x823803e6029466899802207a803e5199272823980a6ce9f365ff90a612b41eb008a1c200f946649ca08e60280c20a08a56976a5ee026a08681b9fb61ac83764759b3a7cd890e4e98d75049d7da82397ce07a812682397ce3bf81ea3919f3612b92aa48197c507ac03e50f41270dd9529010ca6228f8a565eb97e230a97cd00fc0421b1803d010c042007802285b82e5010df9e049804277f81ea8d8959a56395865658bee56841eb0108126565a5de332803e77f86be049958e56195a2558947e55b862687f93c5010c0222d280c20a0801e2af86069409bda7ce9eca1d1961100fc86e008803e03980f6009824a007826e09c82620f2812603082827f4821a13080ae01090f2584892a07a403f008824a00782620f280c20a09f1210a803e77e89660549ee668b96123649ec231085aa581403f008824a007842a77f9f120c980c609b827209883ca04980c200f897231c81ea90982ca05784be4268d9259ea36257f41eb03089720a08f2e38c95a2159902100fc022092801e7c4826e0f280c20a0803e1319ee6053961207a899d131c24a09c82620f280c20a090f258484c630f8c5e16a8e3a581403f092801e10a9dfe09c825204990d600f958e5619592307959510ac022092801e09c82e777f8929092c0220cb962a007a75a0b980e682f80c26c29f9685a83ca0498e3246c95a210a967a092a0567a591b226c9a366b885ee6c0424b0308036130a47e13e824a6b8442b030828235d961222e85ea15985ee39f9a490f2c77221b41eb0088c4230e811284f826295483ca07aa17226da55a7b984e60ca9dc90f2c02284f826204480c20109ee6881a0d5049c1261af84260309f9610a8869093cc466c041270f280c20a08126093a0651ecd17a5bf4567081a675049c3ca049842603087720be43cb10980c209385669ab83c9159c24e0499f9e1598865160e21e5c1456710980c21f687e23d680c20a084f267d9f26272814e0ee82263768bd9093c772049c01e7e78426030828204987d6215a09a238856659b889e1ec8f2e00880c221584260a088ea1a582d603980fe767824e3b7847e277858123ac55235ba5da23a8ce23dd48eb8e38219227c02237a88ea30e8c3e36f889e133802610747b346d83ba1ec96fe536858a6c447b3475917a16287b26c4456723881261f58856030a09a0079f9e0a08c56465856646d94da34291d5159c022030828258488561098dea30e8c9a32b8caa6b488ba38d8c121598dbe989456710980c20a099fe64a91320b585668848ef13ccd1b668789c9342c7b245e4c5723880c26038281238c1261f58856030a09a7e784260a08d4e0f28c568b59e560f39e2629090f268b96726b480129728c3a68fa162238841e8f39a4214a8b3a92c91b66799bbe6ee8e3652d898245e9a8a5f547d710980c21f58c560be47d77e780c20a088661fb8cda1fd87d5336c0861d891b51fbc0c267d82811f5c2921c1a0650a4c0c23cc4127049842667f801e0a482e6086826e09882c90a4c42603081267e5a38e3149ece342412700880c21099f9611181262d5a04a2d2801e0a082925848c9a24a8d910a4c4267e584462d5a04a2d28e3259b84ce053821a0b691b1049c0c21099f96111987a007828277f81260a48a56378a3965848e3259b96050a4c02281280c20a0822608b81a203f9fd21338a7e0a496123268cd9049c0c21099f96007a04a13187d63268d267b3a50204947d703096120a0442b7e780c20a087d61f9a6aa3cb8e321f987ee1f580c20a089ca0ee9ae258186ae828864e10a97393ddc206379467f19f86ae5b3429b0cd85ca16c82420a6a66d3dacc5e31080c2364429b17285b274f82420cd8f6a008801e0a680463178c523108b0600e8c5e3108f76364403b0088bea00e4f7712e85113dac022007833617285b2090829a011852212e8f3313c82812bfc0222c18afe02a831e77180453cacade59a950514fc42614f4b0f4648b0e55d4e9f3a798f13c6ce327d44f0f6c19c2a16d9c053afcebe61798e617498ad3afcebe5a598693afc5b617a98c93aed8f261d85b66364e9f61d85ea6444e636d285ea74c4e436c19c2a17a9ca134bcd2e6384e3703192e9380d23222e960617b85ea74f9a3507ec1fa6884d2f17b90c134ad5b680a4cf30a0877e81947eb0308282603885648c961231c87ea00888560308282584801e1fb87e233ca4e63758eea39491da342c5a25814cf38c1889a0818a5637c47eb03187ea51686b260047eb1fe86820dd917a1fa91d531cc1129848de21234c6f4f79b9e13b960931acc6a6e785ba6984c6b63384ee16e99b9319e4b27149b766549c7e14b820a23e8f31312cc4a4f74c634f79bfa16e8881312dbfa16f9c912fdcafa47448836339a6504fc772030830213d9f363a888820ca813d13ec0c259b8bf659e84fa78e89b3030966e7cd82820ee967a77e80c631185ea17f8bfa95483260ca89b23178e163a682722ac84ce49f814e086916e0894bfb8779979)) (q (ReplayFast.packedGroup 6 0xee9ac5010c0429844c1f0de80c64dea6822c4c0c66004ab7007850a2ad8c5526be5ca84d8f75261e13626b496b7b284cd253c94e2618d62307496709e8a721898e7602c8e7d249ce1e940840521fce1e94094b520dcc7e52242f70bd910513ac0c213a886d1fae12626b476f6ef9c9213b99d91cedb9e6fe84ee66e44d769f9c061759ca10a0c0c62dc85e2249402300780220c09bda2f9812676f88fe302833221f86262bc8b120ab83561db82824f5871a1ce84d60aa877d1cec01e0088be60c0833221f835676f862623f81265879bda2bc8b120ab876e0a0815e30293d629880c212c873a142821a3b899aa1ac8de50a0ca6200786262f98bb625a89661fa8836030821a66a8e7a0a086fe8c391de2dc85326e899be70790ea7044f331788a269b94e7b03080c6376996a209857a1188b722afc5e270a48371d3851a58447eb2f9877206e851a1d388351dbc01e0088be60c0833221f8356089451b9888d85135d3d6057871a42041270c09dbe0078c0a2958bea81b84d60498626067895a05793d61cba599135ca5608b84d672e89a5135c30281b801e2af8a5608b806606aa2a297681b651280c6362a116456851a1fa877e4f385e2135451b0c0a06e0078abe295822e362a5da06d944a03184d6146877e2fc85e1146c01e0c0a06e295822e01981aa362a1162af944a97681b6456851a29280c67d687723cc95a1146ce3222e8e3639e8f0a48c88569c544d729591463f9980e3fc876d0a0c51a0a042fb13582f9463c4d6615489f135889d025c4d6025518b1359e99092c4d60924cf31358cf1159c4d615949331358931041c1060a0502b13590291dbc4d61db474f135874d461e65e0a0418b0628281460d25a0a04d9f367828145fc4d67e540c30308281081c4d6081517b928828135dc4d635d507313590711cec73a0a05167135916545dc4d67e251731359fc11c0c4d61c04deb37a8281456c4d67c9514f1359671451dcc20a0513b135967944dc4d6993511b13598c50f6c4d60f651071359105444c4d665c50fb135966d43dc4d647e50f313594a1439c4d678c50e313595b1437c4d691f4c573158281435c4d643c50c31359e2542cc4d69df50af1359f3942ac4d67b050a71359e55428c4d647a509f135a6f5421c4d69be45c313585c1420c4d69a3505772d8281411db1e0a0502713591c1408e62e0a0500f13594bd400dd4e0a04ff79798281363cd8e0a04ff3135a5611c1c4d61c14fef8d782813fac4d68b54fe713593f93f8c4d65ad4fdf135a0a1267c4d62674fdb13590a13f5d09e0a04fcb1359df93e9c4d677b4f871359de93dec4d6751450f14382810f0c3c20a04d931359e351d1c4d61d1450b1428281140c5020a044b712d828112cc4b20a043cf13583cd0f4c4d60f44d7f35f8281362cd8a0a04d871358d91133c4d613344cb13584c9149c5260a043c70f18281332cd860a0451314482811dfc4d61df44bb12e82811fdc7f6332451b1b2821a11b85193ddd9c63e19c513dccb261a34ecf00784bd1eaca027df8ad63b344eb11c808e13587020248f760cb84d65ada56201c8be613aa4d2055833913acf721eaa2ae39c84ea7244f771d897393dcdc7e13a9bb53d8c0c27f087f2652400b79380090bedb920be470b0bf87091fec7fa516495f03082822fe9a350b9cea65cc4127007895d02fc1260b980bd008c02258846070088605221c02222148a300888a13d6c0228a3491b0088919152c0221524dcf0088dcd254c022254410f008810d11ac02211a4d430088d413cbc02286d473b0088739255c0222554f13008a3013a1c0228b04e7f008a33539dc0228c94e470089eed38ec0227f44deb00890dd073c0220734dc7008a0fd35bc0227234d4f0089ca9346c0225864d0b0088de9332c0223714c770089261315c0223f24c470088e7530ac0225704bdb008a7612afc0229d74a4b008995d27ac0227c849df008a759272c02298d49b70088a4926cc0227a149730088d19257c0226ce4947008a2d124ac022971490f0088f1123ac02290648e3008a0451f8c02225747d7008a0911acc0229394627008a4e915bc022756431f008831d13ec02242b41ab00881a9138c02225144c7008a139130c02286a44bf0089f110f2c0227ea434f0089f550a2c022776425b0089d9d07ac02276b40ef0088c75011c02201140bf87080be18481ea391a08e00f80c20a0945a15b97320a28ea68898762513a5da3f7953e06d911e27a89c902fc1ea823a1c25bf97327cd953e1f0a1c25cc9f3654f82fe00f945a0a186b2976a5ee03b818202f97f20d3825a3dc8f6294742e704981ea3bf80c20a083ca0b9980d12bd18266684e23a142e70b980c2353a5ca10ac0c20078b367cfa2d50f2c0c28709dfa0f2a47e85943cb2faa1c20b983ca068a5d90f2c0c2130994a78642e787080c20a09cce0c2902a092c32e958a33d03bc02200780ee00f80c20a08a56976a5ee026a08681ba04e09a99aa11f86ba35d41eb) (ReplayFast.packedGroup 6 0x14ccca35f850e03180c20b98dda014806e46c95da068d17e178406f068806e0b98de214380c24679031443d10e69f503303086d2068c06e01482e601f850e030a16206ea21265a81a21dd878e0a78e3240ca5a91e3c89296d41a30b9805201ba162884996a464406f0b9805214391c257680c21e38776376850a8e681a201b9ad238c41a3085811206886cd1e3cdda3328d7e01f850a00780c6030939606e82161e381a21b251c301482e63768cca35f801e46483ca39e519303180c2178517f00783ca8824e7b8848ee9068ce7a15f40530b98de23768cca35f807e142850e00780c206e81a209c826209b91de28d91c245f84869698f12014517f45f9191477c2d6470ce3258141a306e82e63768cca35f807e142801e03180c2068a39a46a93961e3c21615f857a1e38f1220a51ab019a3fa66a41a30b9807e03180c20689395467e5a61b74053030882a2249aea65199c66ea9c4e27e8051284c0c609c8e321788a11464c0c638c84061789ca145fe5921b341a300780c6298821a9a581a212f8b29441c06657c82d68fe4f130f28f123ba460b07a87550b9c2e605b9c790b9c2e644180c6030860a37c51470b59395441cd7e05b80c24419c7a44acdd600780c644a8d42178512b0318689441cdd635f816e030842671e900b2a28f953b6c2721b74dc308993950b9c50e05b9af20b99c752cacb2a54093ae0e38dc13b4d47e0109579370c0c654f4b2b031804250883765e24a17397867127bc1ba28447771dd9b2227b9cdd284c89220a9d2a6d185d27324a0f2839b421759b11283c5fe1739cc5280da8669185d26aa49c774a9b4617f9aad01fc07e143801e03180c23328a0e3788e4606ea476738859e7ac873688e82a227192520758a6a92a80c628486ca2804a131b48481283ccca05b801e0308e46031810b1789c7901fca0e07581c2500850e00780c22848d7e3328e4601f810a06e8c0a91d86d22dc98ee285410b07081ca007829691d84be7d882ee0ba810a410407f07581c250081ca302801e2b88af2920a47628586d20b884be2d28b567d8958201f9041285d5da57fa11e4744a1300780c60308cca39185e1283c0c281fa12e1b480c213d881e03185e21438f0d280c5e25a449ef17f9a8d1a8daf271d85ea705410b04286cd0b9c5d26fc416f031816e0b98d8a5f3431b4108e750b9ca0e0e4816e283804227d8d8a1a8416f28380420c682e627d801e05b89ee2868a0276ca17676481d22e48bba0e3927a7508331280c9ee27f8a1a0c6936927bc31a3ee80c628097e205b8a0e01080c680c953d05bca0e010831a0b989f614280c60308a122ca8a1628095125e781ba27b81d65c6816e5ec857e84b881250b8a2e5b64b2b0c68a0e031937a284c04228689fe284934e4ad81d684b838e4a24a0f0c680c60308a0e2caa3de2868ed92caca0e03080c60b9831a35f89f62a28b2a4ce8a025daa03280694f92cac0c22869341283c0c2031831a362975a4cc8b2a283975680c837e53b431b37080420c689f60319105370c31a03180c25e24a8b00780c637c89721788eaa888431b3708a1227f89f64d780c60308ed22a2989e0c6837677f94152a2d4f22a294e93b4d35e010838e089822e06f950e04593a1370c9f64d780c23628dc253b838e4e79dfe089950a06f8a065484dc336280c201097610f9c3ca85e42e737080c236282e60f98ed227f97713b4d7620f9c9f601083e627f8a0e1a8d3624d795290f9d7c201089f6286936a4d7952d0b9c1ba36f8d8a36580c60308dd60b991465f842e727d80c61d690ea0f997d25c8975a0b987923b49c5a44aa70a204900a84b86a2214514703189f60308a025e280c60108fba441d35e54f50fb031947a010957143ac0c654980425d64fe74db937253d837e5dd44071018e3539fc71e43e4dcb7b384212c4e61a5d649af530838e4e4483b3f88331010c382010478f0fb8579010ce7e26b878e2c486a60de8fba1b8804220e801e03196fe0dc821e516829e3729dfe36789464c097ce5fc8e322229c567099c661b0863a8308f9a777992a1a24fbb031937939fc9ae1b8883a1df4e7b18e857926bc38203189ae6004dcb387a50238d49af031838226b9f724be953126bc04203183825bf480b09c95c50d1de4a32b8d85010c38201080c68444043031804206e973226b883a0318346566980288a837a0609ee68754347202804206e86120d1883a372a5022f982726b48cb6466a1829874dcb20e842619e861238d86ce307ce3270949af20e80c60de937a0879801202c04206e867a031875a2028fba0e09731202c0c60e09809010c382010479b6be88ba17585d268d404320e877e1b8804230780c66028dca202879a0d1801e6009f5e92ba0963948d6e26b9531010c0c6307837a4de883a1df830e602867a0a3980239283725169bda5fc8e7e01080c65a8861256686ce8df8e7939fc0c61df830e6f697f26008e4a30196a2184a3163e78aee010959a1b3a54639ed17e))) (q (q (ReplayFast.packedGroup 6 0xe5806202d8cf6228850e0308ed237c8a3e2989192301a31610986de1b382d60b790fd0efc062332850e00780c60308dc60acc5e23b4405b018850e03180c23b485e202d8c8a3628cca22883be2989e160ac8f8e41d8f8a3d3850e0188ed207c8cf635f850a00783ca3ba834e3308cfe320a2ae676814201681690efc0b633d8df10e5c0621439605088c68a57f40a33018e322a89ece4f68cd29b484220b49e61018c3be08886a22288d8a76980b63228396332850a03180c20ac8f827a4a18237e80623ba85e26f09c6a7278d3621c8c35018cc8a3629da60ac8f8e41d8e322a88a827b393da33d8cca35f8052143801e03180c23658dda10580a2129806230b9c6a3a085e2704865a1188939129c01e03188da19685e271a88f271e44173018c021788dd264240a3106841633587d202843bf14380b633d83be12080c603082221a28f0d0efc6a2228850e02d8cf632584860b58cca86083be38c9ece33593da03082d61b49d7233d8cca00780c606e91d2189815225884a6353996a37044a703086d235f805203185e23748df29c48b160ab863e1e29c590efc0c21b480523028b06301867206e882d0c4db9623b99f90acc3be8c499c9088c6a22288d8a76993da02d8cf6014850a14380c210984320889b6a111992a8d99b566678cd60b5806605086ca75c9106048913207ca0a9088c42603082223359eae48a8ba22e9863a1d58312626422310989d68c640b72288052142850e03084a60ac80b610982224f689b6275962665349d77b3a37126dc9b63359ead088c4260889c861749cae62f98ba2ba40b712982b202d89d61749c85275c4a60ac9bf5088c5b617a9cd502dc4a60ac822270685b66fd40a300780b6028848e3359ede76e8e0631542234f684a60ac88a2014850a00780c208889b627580ba02d84023158e062c58cd72a88e31275c4a633280522758dca334c01e18e8d09276e05237249d7030805212989da275863a06e8825276cd7e06ea11d275c0c2142805212982b226d93da228801e2759d5213d91d20ab815210886263149d55275c0c201484a60ac9c4e06e878926dcc0a3018ba22e9a39e1d5831263d42234f6805203089b60889ece10649b72bb8b027ab42233328e2e02880ae3629da635880c60308e0a088996a4efa4c9088cd8a088893a71b99ce71789da65342b32288cca3628d7e014850e00780c23788dd63388c560ac912a62a8f0e3b484664508f964768e3293e84190accce200780c610984161069e5e31d8012009802a02e82b22759da638289b63ba85e23c349b70078f9626d86dd275df524588e1a4689db620b89d61994aeb7ab89d70b786dd129c4a62ba89d5325ce320308eda2284aeb2ba8a8b1098dd627d88a235f850e0308c965818ed22a280c6178a6761b386de8c58cde0b79219325c42627d900a1098f0e9e286952bacdd62288d8a35f850a14380c244a9bc26df9c9e3b4800a7698f820ef9c69275c4a62288d8a1429bf66739bb617485b67219c1a7699c5e325897a7a0850e03084269e29929129c9d612999cd275c05214280c23788dd60319b6e6ec9c722759c79129c0521428d6203180c271b9b726ed8dda932814272085363348d361298cd63ed8ec241e4a0f6629aca0509aee6bd998a084a0a9278c48664a93bd228c8a2283a00238c48a32838e32030850e01488a237880c67a48e06332a18265a85e257689e22d28d8a06e8be66b4878e45b86c280449e300780c61b786d24e59f82243848628f830a5b08219228c0c214380c622885e244348a32838e32332a18203081ba36280520079f8227888a23f1a5a9278c0c22838e327e0830a2ee8be6014801e031939608b8226243a32e0268dba94c89e22ba9da92b7c0c630185e27f54a533758d41283c01e030850e1e88cca35f83ca3718e79280c8221ee8a011e8c0c617887751e2c7a23ca8ade1e2804252c45cf29485ce69a85d269e45cf1739b0d280ca0e2804f670c498fd1f3d1e688e87ce1694ed36c19ca21749c05398e71638d839295b4ab70829959191d5b62ad443718e864610d4ab76359872174990d151c0c2151499b0c4882e63f498f56d8ebd1c8c26e12fa7222f646a33819e9115fce12954457b7089ba214d9b61014cd8a014416f63698761749911042c99a263407f1c88f6501bc0c617840530148dda36f816e03180c2042405301b805214283f601f81ba7ac43f718b862a15d407f01483f63848e1601f80c215f8eea15e457f03080520fd8e123838e1601f850e0318efa17889c606e889115ec71220a43f701b8052332850a00780c231591e66a88ab60fd86cd01bc0523329e3a01b80523328d7e05b850a143801e03180c20b985e25a48e9e39882420198dda8e6804606ea5523858a7a7ac91d2054857e19385790b9c01e0b9406f014816e143806e37883e61a84e633989cf10f9ccca78e406f0148cca35f801e01b82e736f83ca0f9a5928c88ee901bc50e12380c603085e211080c201f8ed1) (ReplayFast.packedGroup 6 0x64c8cce57488fa3404163064a1360c4a4b221c83a2429840211c8456109900e01a804a3f888826ee99526dd9c7e08c814223e808a3338c860ef8f22058858e425849e41b44172bb96b105dd0a610081763f89f82023440310081924f7841340380161dc8969100c1924f78cba0e984021df87167b28549100c06e70a43978fd8e310c8c1760b0dbda38c419332e81922fa9eca361419320e8177403806a005801284d90a62e68bba2ef913e05d91c69448e0646289a265a8dda2958a2a0e580c60b0886a11586ba02385761d381e22bc8b6e0d9a2560649c590b0c0c6215844a895832105dd00e00680164298fe20e9839634683964038b9a2ee817644f8bbe01aa13642980c63f887727b29a921d193de11586ba11c88563bb84020c4873a92c82c2103cc666ee42c313b9b5626082c218593e9100dc5a0f9c7b246d858a1ce43bf4298426403806a84d83126549c626dd9c7e022a0a632188fa05843970c3877d0c4d00e01a99163f8997a0128016429a13667288726748c929448c5e37e8e0e66e83a216e823266f847211599ce66783120228cce14a84ca6698d321269e590d6c46e45343133dba136645a4be67241a30c982ae91d835a941938a474411b9408405028c6aa2c3407f01f85ea16d98d101fd86e16f9859014d8ea1749861002c00a865807e0028cca014850e00780c2068831206e80a294084027ac86c231c8d0a031878a178840674a40a306e8312068807e046800a3328d8a014850e00780c20f980c615fa55238580a210383bd028e5523859eb20ca857e56d80c6120848e195806634f80a21bc8ab27be8ae60e5840f65a878a1789c590efe5523859eb215f95b6031863218b848634f83be88d80a30289e150efc0c62b983bd100c01e0f9cd0a031878a17889c50c4c07e00281ba0c441a306e81a10c4dd52088c2ae1cd41a3030807e0028cca014850e0078d0a08881a10acdb460c49d21088c0c617882b210386dd068c0c67ac85e21b3969101fc00a03081a218a807e1b341537269bbe14d9b7901fc0520028712054801e3328d7e0f281a24798e1665a80c218a88221cd807e31492a226c835a9b1a6121b441a3014800a1c481ce046850e12081a1073c64e6a741a3002a196030811a014850e03181a2111868a39041a31938d99054c11a143800a03080521c4882618a864e12080c611193be20b8302302865256d8d8a0f981ce5a48e160ca91d20d6815291694022738df1046c00a01480c20468402068871245a41a3100801e0888c56046800a01480c201b9c5a10486d20308052046806e71681ba068441318c85967548789103c1a27164403002801e0888c56383811a14380c603085e239042b3282878a6d19cea17a9d29088c11a0028cca014850e0308c523458e2e06e81cf03185e295485a25a486de18a89c6068e09a1e2411b375800a3328d7e00783ca02e8eea2e58e1693340a30469395002c00a14380a26c140b70b482de7b740a3002850e662850a6b281422288d8a0688dd63769af66bc80a25819da66bb8c8623c897a22340a306880c603085e202d88a23328d7e014801e0f28d0a0288dc5068c00a143998a1429aca05080b62288cca35f805200780c26bf81a2073842611984626bd9922331804e46483ca3ba8f120d38402276820a6c0816a1458c81073d8526138ae9068c50e5818cca35f80c603081a102dc00a35f850e03080b6073912a6c141cf02d8de2002850e2a29af102dc00a02d850e6bd40bb0f28f9d02dc0b633d800a228850e03180c202e81ce0b586c264a868a6c141cf06e80c202d800a14380c6073a0521789b05073c0c208880ba14380b6002805207386420ac882d0efd3960e5d1d20ca832600780c604680ea0898152189a32e2d6861e2c542b3228822202e850e030800a6c18c0633d86de12191220318b5e4e58e7204680ea88c9b027b38cd686441cf0318a16073422314380c202e80b60028cca014801e03182ae18f81ba34281cf1e285e26d140bb02d8cf6002850e03180c211184821a29b3202e829e2c340bb228801e19a87ca3958c5502dccf600288a214380c6030805a01884821a280b638c9b3209c9b2502dc0c6030850e2288cf601680621208221018c6ce1b482d6121405b10984461b69929002c00a0e58062228805214380c603084160b482de01680b6104a342106864a18e8cee468a0de0ac40b7016839622884160b782d2018801e02e80b6192840e4688e1a31540b703086cd016c39622884160b483be0168062014850e00780c603086c202d801202b84022db8c568759f5281084e227b40b70e588a210586c2014842233a82de33b8ce60ef805a02d8cf6362850e00780c206e827212fa1c69b2826e09882d20b791a21b0801e0318df23ba8a6a28481ce4124417016839603180c210d86d10efc05a0e588a201982d6523800b01880b6322850a0ef84161749bbe6769c9a0029b79105cc8a6d79bfe66e9b9e002c4320028f828c4405b0ef805a)) (q (ReplayFast.packedGroup 6 0x2148ffa401903a7c790922de8ed64da8d96841831612f810e4d58b2e38f936108fc0321dc9341070c0321dc80424d040331d680ca0cf932600c82fe407931500cc33e4c592ca4c980ca07080324c980ca28b929900cc0321df41c3032932628b929a0309326032a02e44990921d6901e2da87b60cf8fba0078ec20a5a09a84b882614a81d607281c212fa4aa0e7936608f93510e7c1823ee8a862d893550cfd3260cf93423ee839e4dc8b1e107d38292785950e7c33e0e7a6d64d08fba0e8c38e4a6439f0cf84da4b28fba03280424cf8b3278f8376447928641fa50221d9fed0cfcfba7cd93264b2938217783764dca6aa4a640cb0328ec2213417f3548de5032cec289580ca4e0413b04e8a7284ca1362ea8b8e461413b04e817e01a833e403835a107433f04e88da29e8a7e2e384de526800a140988240085aa0cf83a20e78c9226091c9137c13a521417f2b88af624f817e34890c1107d88e60e85ee62843a3606982e17598290e7d84264185d6630433f640983e17598b505fc3a62b88af624f89363298b8e2ec813a0cf800a1408dde344a3b504ec3a62eb8baa29c8a7e2bd8b8e2b8807209f813a24f9492272413b29f8a7201c827e23683a62ec8b8e04782d604590d67469e6e79a833a03680c231e813a0e7990260b817e641439f29c8e61081c39e35180c20e8877242682064628d861c190de32c8c9a32b913a137885613c9fc61738016053803600980c60ca9dd688d808e09f88ae00f8e962db841e89592d695b93d113cc3ae030846a964808e22744df0e783a21dc80c23518d8644e8cb242696050e8c3a20e78d46030918a3618cb232a854221643a30e78d4603083a20238be63da851a2b9a20e29c80c21c190e611a9fc50e8c866030839e13790de0c2803600580261c18d463618c9a0cb83a20eb873a157891667d8df2021910628d86e1137c0c20e8839e3518d8632a99e232699b20cb830e137802605388661ce891667d8e7213c803e08691aa08944f334e892660044df0e784f221943a30e78d461a680c10e7c4de030842a14e439b0e6839e0e89b5914ec32e137c0c21dc918a1378cb22cd81623fa8d9242c801a02385aa143cd2e6389c0216e9c25137c0c2462850e22e84de14e858617f9a61161c7720309a3217585ee1e49acd14ec50e13780c222e918a1dca5526be85d26b244df03084de462877222e853a6bea55277885aa1689a360069f3617b875235d453b03088ba137984e0e787461618dfe1e696060ca83262159e4a0d191966038d866bb8c7a32688726bd8a0e6bc8dda6bf8d36331853a41a8ec51e4d23277885a21f387531af9f8213f44df030918a1dc84de1d4850e45585fe676475360887460ca83269549e4a6be850a17499d91d1d88661484de60945cb61c98762f045b3172824216c473f0219d1d1cec0c21f787f21c146e31b880c11c0d3a67cd84fd150c54217246e31d886db4c98f165cc45438ce85b113fd4b638d83762dd40f71018e3222e40db03d84bd015c8fa574805603644034098542261428775b8ea229240e32fa84a5033ccb201c83d1032c0c621ba2ce02380c68238862867a7a689280ce03880c20a180ca33e99426538de265484fe64542870238401038c0ce867886282294360db9519033c90a822a2ce023a08e2188e8a867942a9e989f64dc92d64d58c0e4d88cfa29b929a4da92ca03389020a180e239a88e51a8cd461a6ccb2361465b1c080c113ccd4613c45a746285a50f3e1560f3801a7a741fb07e99d9150c542456465702487be677464b378848d18fd5b62c546336938de5187cf061a646170539159177cefe17742373bf8235166ca824ba45973c0892d080c6e2080458f9a784e110dcc5a10d454b24c800914dc79221e43ab0ea8d4d0efce160ef452741c80c1145d18e140451358486fd143d0ae002450b42a800913cd09e03044e38198511132c63689c40ff03f80e6129c25a0ce449f0ec8e0e03b449b007912d07dce5227441ef19e8acd05cd05a40b905a40d905240e888a2f4898a07d88a5040c1023c08171040c102218a19e07b41038239ea60408372242810282388624ae9bca4b141038238862867890a303810105ce08e2188171123c4f2149446300783029cc944a39d44373148c3a3a4442b1398ff2819441336289a5100c9f24f043bf1cf9fc50e5d9da0849c750c8c09a11f431357a833616685b1083c31e1d44163083816219da1363f8822a38c83220c4841231890ae10a9ad2031a00234e432384d8fe238ca3f62b98be66b48cba8609eca08aa686083816219d9c2e43c8c6242b83221df830e7e0432319d8c620319f3610a8d39083c20e40380163df816219da1364298e327b284ce132871677c84120c4dad22dc420f35881623f8822a31a4163083a5123838161083c1761df90a610084560c8900e005a1363f88f7e1c5839610586d1064d0120834163429840211c84560648426403806a84d83121cea4b205884ee6d58c922609bb6) (ReplayFast.packedGroup 6 0x1f2c22e8cb82251e6d13e7e0469f56d869d13fc0c61e6415300280c64e581f21b780a213f81511efd4ca7978219106d65294480123148419054c15273e47b71c780521ed463f18f86711edc72e1c7902646c8ebe474479b14890ea010838e4e7477b23297590d1c9920d14757976a5ee2f89e1a8cb473b1df80091c8cbea81b8bba0c3a645146dfba2cf42eb387a5021c2412b0a78a7209c8be66b49fee2d289464869d961b082ea0298129145c30227993d510fded213440070018c31054d9ee6f4815273b436b17b876d0bfc61284d835a18a836a145851a13ba4b26d59bb664c843e0bf451b6679a4267399ca64582ff02282fe829451784d840d0fdc3f66a9851a13b8515146dbbe1759b9d064c192312440f10399d1145d9ba67685d665e419331b93de16f876d035e13613ba4b26ed84260d6845664c9b5608280d5059c71e14540d723e81660358e220648f35110ca9a010948251a431b1c78fca146415b69d9a7265e9a62054cd321ce40db054800a03080c606e832605685e230186fe0368c9e768a1820d8a50635640db0369605056c0da054800a3ae95fe3278aae9a1a18238c9ad247486fe09a827a06e80c2007a506056831a2ca40db054832a0c981ba00280c200780c67ac90d215fa55256d8e161108e9e036a5021bf856e068862623a939691c9a55110c00a03080c61788c069618bc294186fd036c1ba054a5523858c4256d857e09090d27ac832a0c980c200780c61d68e9e2f086ae124a506068815a20587221109f4643e9a56137838e37380da4a447230078d3e0b687211abc00a1bf466f090871291e8eed091dbc65dd41531ab87565a480c21de8c0646c800a06e82e6263a592054824696386fe1029bc638d42471de875646c82e696481ba0028eae1e69d89054c7565a480c6030877a46c82e6964a6e639781ba00787be3ab86b2762802a00d82468da84d219b8ee205446af1d5969203080c61de91b200787b638882e61ef86b21a286ae70947bf03080c696481ba002a58e3778da21bfa6be08987930e5a1d50b9c1ba00285a21678c4231780360b987911edc0c25e381ba1d59692031877a46c804212787b60078eaa1ac9d8a168802a9648a8e8d099551edc7565a480c6010849e06e877a46c800a6e69ed6168859e317879b00d879313486fd1dec75646496911d5de7a5768c9e00280c203181ba9a1a18238c91da2b785e22f98eea36f91a61bf47532f989de2d29d7a842473b324898235a800778480051cdcbea1fa470b21f80429c5470709683311b2cc4e314a09e133465317f8bf910bcc8e10b460b132a16115dcafa0bd456f77486fd15ac82e1e2986663785ea63e40d3194873501fc04e034405f0178c9235c405301f805262c449f5518f0a54f402f8d3a08e03086de0288abe2f98fee29c801200b802a28d8c0636fa5928e6859e12d849e0278eea2efa2120ce8aa21409605127caee32883c910dc0c22ca440b2f991a508fc01e1c5a0ea3428aee08f8e310fddc9269d85d66fe43cf11c90c10dac62e11583cd059c8fa333816634143632178ee907ad84e2b440330868b6e00c80420f840b719680b61b480c691d81ea4e542ab15b867107ace3209a827a19680b61b786d27b280c6007a34e28d82ca189846e976a4e214285e21448ede12c40b71968e322aa8a722ab9eca031801e19d80c2215846a05d87720aaa11e02d8f761448ede43d84ce1fe81ea053929e536953e1ae834a39983ba60c40b77b28aae38c8a722aa867603081761dc846a847801e0aa826a09e885619680c614281ea43d980e02d877a29341eb2e798aa2688a5629340b70078caa6938e0a36d8daa127850a2cd8dda37593da0028dbe14a87466be980e02d87720c9899207a836208b82262388e310d8c32621580c60078a4e2469f360aa8362019808e851992a0da93c20e2955907ac03e4849ad203d40b72cd800a60387463768dd632a93da0318daa36f877e0c380b6201857215a822645189e102dc01e02d8db6127860902dc01e15d83f61d581ea10d840a02d86c90fdc3f689b46e33d79881148cb1253b42f71c5871e1ca82f50ebc3a60eb85211a7c3be2f0469b7d28de519fc71634240e39ab80e108ec67e08e9f9119fceb22039f922bf84f519ecc3e133465b09c8e31015d3d265b9d2e0159d3516cc5b23d045df2e48b967bf859516acbb636c834d165c34e35783ca3ba45871d9a631150c37a0e4947914ec53a1a786a619e955d14ec67e55d8686555451b34a90f5137d3be55d957e51b870a559403300c9345136c6ce2b286dd0f8c0324b3439f03180324df436b00c92d90d4d0863bc433f0da835208842ff3e8907623e8835059c8fa42d90be4048f3e5748166035423f3108b81070c3e203081c2196808e4359109070c1c2031848d070c90a081410f1d7940d032cbb2027825900cc0321dc93423ee83a200c8fba007875a032830e070823e4b287fe0a5a09a84b931692087821c4871a0608e4e19e9306)))) (q (q (q (ReplayFast.packedGroup 6 0x3185ce22b81fa086a1d5093c02e031803a0308052178816e05380b638ca50609392de08f98a238c80c600e80c21788c0614091d2173424f05b814e301a50600e850203086d284ba61e2fd8a0105bcc06941803a00280c276084d2379915e8c58d561b386d24748eea11ea16102dc0c600e80c21788c0600b850256d81ca0758b9602d816e00d9d8245782e505be47a4a88eed02dc03a00b95b603180c21788c0607281d62e5850200280da3799d8200d859e91e8eee193848246f405338c802e00e850205b80520ca80b65a44053072803a14086460148e9e07541cb055843d02dcb960ca80b63178e12134803616792a23bb9f3201640b700e850203085a247987ce18d8eee02d405300e8502191a50603081ca0758ba201441d7941869e0f78bc23aa8fd5072deb2954862a38581c905bc03a1408e32191802e030877605b83260ca83de005814e51284621c29ca1072cf662f040b71e289c5016c03a14080c220b878a2719e0696c403306b809a5979e6500bc0b6072a502016803a140800a03080c61b786d20fb861296485e272881d61578b524b8803a030a5021b4a5921b7824e00e84b2030801e00c802e24386267e0424f00e8545075cde611e9c966c1995a6df842e72741cb02d805a00e80c203181ca075a5921789ca208fe71601094b5075c05a07280b600e84b600280c200786ce1b4870a0758a261ac8dbe3ba8d1e0f241d703185e220a889274a41cb00e80c20c081ca81ea12e1b441cb302803a12d800a030801e031855a2d481ca15481d68268de61b786d23478d223458c760ab8b5a235863d07acdde0308dc102dce3200e800a07a8a263798556157805a02d84b214080c22f9806e08f879a00784162b08e061369f9a0aa423f00e85020309ce21fc86d107ac05a02d803a14080c20318c9e476a18238c836278e85e22b781ea1b485161e341eb00e80c201680b61408c9e78e8ade04f847a119a18247683621b081ea19c82ae00e843507ac03a030855a204803104fce3247686de3e586ce6b4829e2449e75016c03a14080da016803a140800a0308492031875a3798a262d4855611184824ef84f611084de73a86a60ac405b00e8502002855e0368de5015cc022c08c0600e850200280c203185e20368e9e3ae8de61ad82a5014d91217285fe612403b014877e016805607a805200780c61c5872a1cb832a04f8d4632a850a4f685e238c9ece76898aa09c8aa209e826a0bd810a00e836a011809e24a939504fc286016c1ea0158162014801e031824e3b7813e1c59eda83a9d8e3f68e5a3948d5203b8c9e0168062120868907ac0521df805608f81e9093c01e32a867e7b141eb015816207a824e443428701581623b7824f014806d07ac0521c7877d015c052015877d04fc77e014c13e08191c603187722fa994a437803605380522158f620cc80b607a824e51288ae1af803e2dba56e0f8a2565e99d29093c13e1dc994a01491c60818bea0cc80b63d890de05380c6940a5da34e41eb04f8772014994a21584f1014c13e1dc994a081801e36087f6014813e1dc90de005a48e35183be8479605014c13e081877243780363f2994a2fa91c63518e9a87d80524f688367818b062c098aa62481ea0318e321ec86821fe82720bb41eb1498665014c13e1dc90de005a48e0818bea351898e43d805239f852621a413f1dc81ea04f885609387e61578e7e581850e44d8de5093cfde0f6960507ac77238c9eca29c8be6133a35600d9e0607a846a20d41eb058972e02d8bd504fc772093832a21a813e47b83da3de899e02384ce1d384f29569dd504fc24e21a813e1dc8fca0318f763b7828629781ea17090820539a060d284f20c6d1d654f42871dc8fca00780c639fa5521b2913a1ae84c2385a3620ee81e9093c86a1dc824e84d91ee1cd9e0a023424f2f5a212093895e19485d66139ade39f831a1af8be61c040571c5801e0318352140a13613f896e15d91364358b3601c82862fa8402861852a1ed82ba171870a12f808203c83f23cc80551edc35215d801e1c580720a18b2915dc4fe1caa06d13fc35214086a213f81660d4871600780720a18b2a00787160d480720a182ea0ca835214091361a8872e1c580c615d44ff0d485021a8a1361cb871600780c60f387b601c832a0a184fe0ba857772885e2301a0ea289857513fc0c61b49eda178814a13f47b70d485020d6871e1c587b601b84d51eddeda38aa0e90d4c85e0d49eda01b43530d481ba03185e287287b50adc01e03182b50d4c1ba216871e1c580c617883524598062173485b216885f1c78ed1216c71600780c61b385e23478d091e1c7864d0469b0078699213cc0a266483b01c949120dc4ce8478fca7af48171d9977d05fc17e139480720b865e0a9ce0e0a99ce11aac0c61aa93bd1fcc00a02d917a1bf8de62898b5284b878d1facd8234247df696808d0dac28645c4167058850e05981624f7836a6a945e717985ee17a9a35179c5e669e47d3309953d) (ReplayFast.packedGroup 6 0x1df800e7b686d200b805e2038055017c00e014877e7b686d200ba09a015c2ea22e405300b85120038856081801e1fa404f1019b01012dcf610c9b8d003c00e006c00a02d400f00b8512012800e1df8caa081801a48ca1966be85b619683261d186e2000801e0318e328608aae768940a2a8827a09a810a83280466bc89660278c1297b93764c49ea24ee404b00b800e33c802e48c88ba17a96061d186e2144800e000801e0818bea360801a0c99eb2954886a7cd8c2a1f98e161988bc2042895a6bc87ca304839e0849989003c00e00080c61dc85e23019eda00b8512462854a380400f003800200b801e031877214485e235e8d8235b8dae02e400f003802e29e8eb61dc830e14487462648c4200080c60ad85e26b487123c6400f00b851248c800e1dc804a00b923214480020318caa58385e21c9866d012c02e14486e20c387460ca9e4a48c8772012800203185e20079eda8728a5222680b9012c0021aa9eda6c9401b00b9232144800f5a6a196179400701b800305b8002030800e19d8176001400f00080c2058800203080523fc9ca20159a7d001c05204f81a23fa4003677824e0038002001802e7288aae6f0806271a400f725801a1ce4003093800a72599de01f8006017824e05b9ca2002804e3e6965294480020128e0e00b839a6f09a7e0529c6a6df9c060509e0221c808a08c800d000c002656404f000995a728847200b804e6f09b7e05092d200b9bc20028f4a3d18f1e3ea81d60a784aa1629602701407f001805e093816e728800a00b84561b3841a944861218b863a14a8dfa01f99b6680998267e99ea34c86fa08c85923eb84a101fc006017824e05b9ca2115841a14a96520128f9a002802e6f09c960528179017c16e0019c2a728822a69f85ba7014007006877e00b9bc2000995a001805e0aa99de050804e082816a3d28f3a70a820a00695b605b85ee47382c601f86f6020808a683987e69780720ca82420a2a77a79142ab0aa99f216f99e90aac142013820a05a8f4a3ce9c2a08291ce16f82c66e1808a01f405f00282aa0ab805e67742af001801a73f85ee16f9aba7369eb2090963a15f864e9de83ee9c19d263bb87890aac006387801a5a195fe7ac864e0aa405f013814205b805e3eca389017cd320508006006802e007852a62a98a670a85ee16f805e69f9c06745807a3e68242954857e07383fa0ffa77a0118c5e2f391d23bb896237442ab9c181f50a7d9de7259c5a050852e8e241d70fa9c89001c16e0a78b36014816e0a7883a2cd80063e6845667780022ad8252006800200b9bc26569c967229b7e05081d6013816a3d28f1e0fa86121629d150a9c14205a8f523c98d65001d9de71a80022ad829e05b8b3620e800605080026569c967f39c89001c00200b9bea64e99b66f9898208280050a7c16e387824e00281f6800a14284c8b390a1dd5282682ae1b4424f006877d07dc2ea2ca401b06e816e0068b36014401b69f824e38c81f60a1825206e802e60384d604f801a0c383327c18bea16941f709481f61dc8b290a1c25207d87722ca81ba09481f61dc828300b8bf27c186d20a0424f2f982525ae41f706e830e00b81f638c8a722f99ad220291762ae8e0a7f5834612b41f71dc81f60ba9ca107dc772302a09a1ff87121c6851638c84d5075c142013949e12a41a3081901a023400300099dd05bc02e60386ad036c09a58b40b700b86fd000c00200b86ae000802e603400301a813e0029c9602d81420008f9a01a813e34c805f0179c6902dc02e6f0400300b9bc211b9c2a116842601a813e00291ae7229b7e7258cce34c80b631f80da35a90c643290ce79390ba3d38cfe1a1a0a60009e0104fe11601440db25b897e8c39c7902ddc6a13b806334c8c92794405b11b8975015c5ee70a405300b9c961da99dd00ecb520d9855e4c3402f00e81ba00e850200280c2007802e0148a722f980560168c0605b856e0188ee237986b21b7813e9404063015805200b805a05b81562f9833209c805a00e80c2015802e0148a722f98c0602d8b29016c0560148be629c802e00e80c203185e2213806202d80da0c1832601640db00e850201880c603085e200b805229c8be6015884e02d878a6d1a5064f581d682e9cca1749d2902dc30282683de1b4802600580360ab8951018c03a030802e03185e221380560148a729418502209882e18a830206893d682e87a1015c05229c802e00e850200280c20368de6018840a3028c062c0856a015a32a2018831018c02e00e800a14080da3799d8205580522f98a7203080c62e881d601885e282e95fd018c03a00285020368de62d480522f9802e9418a7223484f607d869a0188cb66b48435018c03a00285020368de62d48052030a50213d8b29014c03a1408e3201480b6581805202d80c600e80c21788e3200b8502002801e05b8026053824e0a186ce1b486b284b8de62808b86018428700b80c600e80c201485e205b814e00d80b64b7823e38c803a14080c2)) (q (ReplayFast.packedGroup 6 0x8b8a6276f821a84c8dde2358d4a01782b60d383ca37193fe0d591d22908b161098b5a0ae80626ed9bba64c99a60379bad018c02e05680c2000806238d9bc638989be490825e0a940637199c9201899d9017c0c6000801a03085e20108302141a0520209dbe2e18056003822e3778c420f1805e10e8689020c0c6000801a03085e236e8042013805601fa0520c0850606e800e007a1d62dba6c61679f52371805e0f1853a112407f0c080c600080c21788c060038cba8609a9238c93d63ba80223528b6e8754057013801a03080c600085e20108302141a6e68148c0606e800e00b801e01a91ae37d8de636b8dba125807e0158cba8608e323dba45e1458b7214c407f088859e76d82169b14057003801a010804e46b8df68c3807e00780c600080c2178a05201a83021418de636b84969b981ba7d48dc601783c61a2853a7099c1a39c805501fcbe6800802209c86f228840571609b825ce404f031800200680c21788042814830214181ba0038bea415a14204980727ac804e38c84627d4805646b80da93c8699015c0c6000801a03085e200381ba010a0528509eb20138e327d4805e01c8302141812641584629b1827e0a5a1d6766805678a9b35017c0c6000801a03085e2010a05200386ce11c83c61a6405700380c2007a05a1128eea14e83c6371404f000801a03180c20108126875a1422fa85e281482be09c86d22dc8a221124043031800200680c2178804201593960108be6006804e98280c2007a5ee1c8a5da2388755015cbe606e80c2007827204aa212466a61d013c0422f980c6000801a03085e206e800e01391ae329806e7bf80563498472117807e2bb8af23baa61e19a8dde78e81f6017407f010800e2f9805678b9ad200680c600080c2178806e7bf8ca634983c2301a2364409a920c98eea91781e9015c00e2d18d22419404f01080c6000801a03085e237d8de6289804e8759fe666b8b6e2489ad24e5404f00680c2010800e9309e2e6b48b29010c01a01080c600080c217881ba0038e3208f804e0f18cbe3298df63798a26015807e8758d9e5d8844e724407f07c9fe607e405738c80c200b8151013c01a0308042013823e38c80c600085e200383b600b801e1d6805646b805e37785de01b89560149efe96397622b185962dc8bba8208fd101bc00e00786b256fa211017c0c200080c608b8791015c00200680c20ad823e38c80c61788c0606e800e0078df63798a261a68dae36e8dc63b98ee22088a7a034862a0739c26015805e1a2861a79a405f031800200680c21788a263798df6003802e00783c2880848a04480f27f999ae096a642418405703180a2122a7120638b15014c00e46b8eea963a05a11c86cd010c0020318042127404f00080c6091401b014804e00682821df405300b800e006816207d876d013c00e058802e1db801a07d801a003804e0f38de60078302826a73289d857201480722678f7a0ca8c3a374823a1df405300383ce058802e0fd82fe3e9401b006804e003899e31090d61ae9d3e11586c60238c7a215835a0f3816284d802e031877288d8af27548052289876e10380d68e1854e5014053000802e03183e5006c04e00383ce058802e0fd82fe006404f0038166013800e058899e310802e064a33a21a404f0318002178800e0138166421800e058802e064800e19b9119013c00e058802e013899e31081924469eda74f404f0038162143a602003801b1dc8f85003c00e01b802e006830e144800a33ca5ee081401b0158052000802e031a06e01f400f014800203185e2020805e0068056014800e00080c6023a14238ca3620ee804d017c05e020c052000802e031807f01f85e1017c01e01b8056017a002020405f2f9808a09d805d022c30a0cc408301480020318a4d017ca7285888468eb8b4a1f58b15015c056017820601ba5ee003805e00b80560028856465877202080560028052000802e03191b60c680f689587c20df836e09c945d020c00e02088560174083015800a014800200b80c69c1a23a02087721679afa46d858a1ec40830a1800d01bc05e003801e01b8066020885606a80c20b58052000802e0318512465820625b877202f831a1fe91b61f0929e6014083003805e21580c201b80660b58052000802e00780c61dc91961fea25646d838a0db831a7cd891a080406f014800203185e200b806e01fc206144406f00b851225b800e21580c201b805200b93da7a48e323818f921d1919601f86c600f82e209d88c501fc00203187fa1dca00246d831a4a7836e1f080820e7406f0178772017806e00f800e21580c2014800200b80c601f91b61fe831a1449196081929e1f0896e020c0be601407f003805e2159d5208885cd01bc00e017885601b807e826811901fc0c60148002895800e017806e1fe807e1b581327cd9e0e101407f003805200080c6023a0020db831901bc02e01788ba030405f00180530148019015c02e1444053014800e1df830e7b686d20b08052) (ReplayFast.packedGroup 6 0x18809200f8b324dc93261a39315095e05209e41a3068929a0e383dd068e19e7ba8279024c3e63c28c0e0e383820fa80924a686a691d887e0f6409330383e63c2838e4a683ea1e783ee06882566f6a56e38c80910fbc75e4c943eb0e3929a303890609e43e7303827a9cb83a10f6c3da4ab43e34b282f60e083df01793790f6d2c24b38b32237403f00f8785022c03e02243cf00f88150f1c03e16143c300f85190efc03e14e43bb00fa31d0ebc03e148439f00f8b3d028c03e028439b00f8f310dac03e3f9436700f8bc9069c03e069436300f85ad0d6c03e224435700f8b71095c03e095435300f86890d3c03e4bf434b00f9bc50d1c03e1ee434300f85d90cec03e4bc433700f85e10ccc03e9b9432f00fa7150cac03e987432700fa4dd0c7c03e445431b00f91fd0c4c03e5b442ff00f975d0bec03e5d642f700f93410bac03e5d942e700f97690b8c03e5e042d700f96c50b1c03e5dd42c300f97790afc03e5dc42b700f97890acc03e5d842af00f95790aac03e50442a700f94210a7c03e1b7429b00f97910a4c03e598428b00f95010a1c03e208428300f978509fc03e5c4425f00f86d1093cbea0938bba027424f0578d8a26a415f0278b9a2ec8ba62ef815e84d80b60c390e5057e136008413b29c813a78a401b00f8019011c0460c784ba057411704580d9087c93a036419700f94fd047c11e036410f2818a39036c25e04388625eb80da087410f0659519036c196546810e5c7a09a1e080da39ba6d6097a19e00397ae57397b65ea868e5b841970978102065410f097810e040e08e01740db040825e036824e5eb40db040825e3f08102489825e09f951e00184c6036424f867943a0dc886254741030978102093427f0e0825f00f9751093d7ae0e493565eb8382093951a4f280520a5a51a5e896821879799087c38e50d410f087810e5eb83924d5421f087880e826824f50d838e5eb421f54681970e097ad043c03e003810e06588fe08741975eb810e00397a209397be0149f06817979a2cc861e7e3963646e908a065907e3b29675093c00e00f821f0879519043d7ae0438382545410f5ee97ae0e4838e7c1935250c96de01493ca79c8e4e5e5967e9d997a1036c38e50e40bf37880bd035c25e03540c3093810d02fc0da02f88f6030427b929937909dc16200280b5099c00a0f5402f00f802d097c5f617c9abd035db5203585fa694424f0e3a5cd05ac03e7b68586428808605a424700f877a2868fbd073c03e5df400335f8001012c03e82381ce012824e52e82465b2424f01281ce82389ae012a08e0dca3a1092c03e6c941cf00f96d201293f60e388625bf418b088822d04ac03e1b3404b00f800609c826e5588e321b3858214e824a67b804a3e69e6e73b814a73e89825ba404b00f853a1b39b2e581818a073812a74f9fde3669a56012424b435905d091c3764f9420700fa381070c03e5e3417f2e58bbe03440438f1803f070803e0c38042008809e08140430708041000c00205f423f000834108ec0021cf423300085b108ac00212942230008649084c0029b7420f0008311082c00210a40ff00080fd080c0025a341fb000820d07dc00209241eb0009471076c0020be41d70009021073c0020a641bb0008605068c00209941070008105065c0022214193000a0d1063c00240a418b000833505ec00206241770009181021c002021416f000966505ac0022a94167000a20d058c002163415b00095dd054c0021d2414b000a74d050c00299b413f000904504ac0023fd41270008d8d046c002147410b000884103dc00220f40e300084f9037c0027aa40db0009d0d035c0026cf40d30008339031c0021d040c30009d1102fc00265840930009d1d010c042000803e219800203087da1f782f900fc002030803e024808603180021fb40931d8973100fc0be024940e00f86da00080be024940e03092120c081960a5852a4448cda2a940bf0dd800203080be031e12a13aa15502fc0be000829102fc00208180921a494e1024c002030876202440bb000809102dc002138409f0009ccd025c002038408f00099f5022ceaa7bc4083000832e0ce8b8e9ea407f000865501bc0020eb8dee379897229a4063000a50d017c1c221881d9015c00213940530008691013c0020254043000886d00bc0021e9a3c5008c002123401b2ff8b425e2400f00087a5002c00284a40070cb8003003801a002a11601a81623fa8ff200080c600880061df81a2081850e3e19f3697ba256003800a3faa11605881a201a886a2db87e643640071dc8006008c00e006800a845806a0588fea32c8ff20078d0a008877e7b687121438dc60f384563e78e8685786d1008c00e0068cb20078d0a00281623fc885630a8fa6143401b003801a030800200b801e03185e20108302141a0529b980223798ca601b9efe17780520cc86d22dc80721258579008c01a010804e015807e03080c600085e28148c0606e800e00b801e36b8da236e808207c8022))) (q (q (ReplayFast.packedGroup 6 0x5f182e20b182d60ba894a0a440030078002005800e0cda1ca02183c612d8119000c0020cd800e872a592004808a00c804e03b817e7bf404f003833687280860f18d7d00cc0020038336872808600583c604140170cd800e000a1ca96480120f2817e0ca40030cd800e872a592004808a14a8002005823232a8c9e0e64017003852a3298cb20e64013003833636fa1ca021862220781366e689ba5798e522ed8eae39183c600c400f004800e013828a03f80020cd801e0018252005806a01b82be2a580a627f80da25383760d287520a940170038016013c0020cd804e83d8bf2003800209f81c20c4858a1a19bed013c336000804e0c08bf2026881a014800e1679eb273881c20c4820e7828686092409b0ec8d0a30e8c4205e9f860cf9e5e655404f0cd809a01383c6021409b021800e04f83c603f83367b6812d01bc1227b680cd005c28a00580fd00cc12601b400303f800e00040170df8019000c016006837e0cd800287280160a28a76054880e83b8dba6e2a479000c00e00c833602183c604c8002097a59205e83a9000c0860f1833600c8132180801639ba72e84b809a05e815605f800605d8eea20e80020f2415736e8dc69b1859d04cc12a39b829d03ecb56036403304f80170038336005a0520ad828a0dd80321b082a5005c00e0cd801e04c8122005812a097822e98181ba77f800627d80a607380da09480f904cc00e04c406b295806904cc2b604bc1c20cd8bf200780ce0afa1ca0cc830e2cc83120a2809e392828e1f1819a029812e0369dfe010412f22f8795033e1ca37a8dba88c8a3e1f8835e0338dee1598b0a3698a51048cdba88c831e28f8dee32685a9029c2b25f38f0a5f5403704a811209740170cd8016964821209740170cd82120a7825e11e846e7b6816a02d8002134801600d8156037800501ac06a02980b600881d68329159041cc5e35f863103fc00e0ad40cf3e782863bd40a705781d5002c3a62fa800a08a406b295822e0e9806a027890e79b83a6027890e59040930718091028ca46036409b0188e31012c04a001827238c801200c810a0cb9ca1012c01200c80a270a402f38c832e740401305f819200b830230293d604c800600480660078276118832202689ea098824288e81620488106054833500bc1320018012019804a09d8322098802d012c006004819604c822629882ce28f80ce00c806605f801e064827602983d679b9e6a379839a30e83360d48dbe05b87be9c48c062e38be681a80e609882da0118b1648683660ce83be4238049029c27606581320898a6203380320018012019817e007819200882223518dda33280a603980fe09882da12f80462e384b20d083521c3853d029cdda01991aa04b80a64138f2e8d8419704c813f021884a0e740cf04c80ce02187660e740cf03380d22f9809e04c808600182520898a3e27d8a6203683ce1d982b203ec94e0af403300482120a74013004803204a406f332806d00cc27600c81de001a7067c1813d00cc01200c81de04c801e001827605380fa06f81d212f8d3903ec0fa0a74083008a56602d403300481de05f81320078006072826209b82720b782d209d814e2b6847e02c80fa156856238e801a0da89fa068808200c81da2be812a4868e32065833638893d20998695076cefa19c835900ccada13295b658e8031020c006059830e0808b8a132808103ec1de001826209b827611f80b205881da059830e2e2808218280fa08041db05d96a69af41cb0a78011009c1de007904207f401300481de0018276009813d058c1da185802104fd0e204f402709d801205987322f98e32009826658140270598bea2f9801209d873207781320018252007802603d8152200a74210e83522df956256883823d5947503dc336042402738c814e0cb82ae10e80ae9d084be20080a20cd9d01004c012077802602b83be95e80a1009c1de09d814e004801e00184be028401300480f600780e20cb8c1d004c44a00681de001801200a9dbe08681ae009814205881ca0374027009801203d801e001a10a2f68cd6092c32e709421b07780ae197821a00683be112421b07780ae197820203d802a004801e00182ca0d1821a06e9dce335832e0ef9ce5086c65e0929c0d07fca3634e41df086827904cc9160778bde867801e0018066096809a07fa19e8228a6604c41ff0898c1a2d38131077c9160c2886209581fe0068b6e3a281dd09ecb6e00642572458306004964600141eb07c833a03d865e0d3834668640cf0c3830a001818e00280ce0f4867a01540fb1908129010c0fa01041c7303838e0eb41a315083b902fc0be07a40fb03e83721f440fb51683821f440934e783820aa405f29880d900fc0fa036401b0f8801a452805e024930600f93860bda19e4de80524d8861e4daa10684b81c612f8005024c906006c862006405f017929a867937a0bd827a9b593722c7932600f841e4e1405f0ae805e006403f0bd9382017825601781a20fb80864de83a2) (ReplayFast.packedGroup 6 0xb782da00d86a61128009007c01600180269b5a12e040800a09b82620078f5a00d8046010810e38ca5ae0e54037009a12e09b801e09890423d68252008a09a1e0a6d60a58102000800a5f297ee5f7969e00d96fa814803a044980500dc02604097ca2f480020028452601803616681ed011e12219d80229b5810201182f25fc802684b826e00782624108f5a09481820408002388804a5b9968a3928eca0369ab243b80aa2d99f1e7c697d1012ce222c98102000800a8a79f0e2b58e4a41481b25bb40470098676094802282687829b58102000812a04c803a1d7853621497d25fd8ffe2f48b263a340430478049008c1020a0804201180fa8489f0204781a60084047009a6d604082c60c682fa84b800a2228006094826e098a2963d680ce0b9404319d8006008c0269b581020b18b260be8bd20c6a12e0608002002825209b82623d68e228a782e62a48ad695f4017005800a0e48026040800281c401704080c1004c3920024003004800286788624eb8016006c386002401700480022188289004c00a0db8002004a19e0a940130de800b00280e6000400b0398012013800a5518382600400b00280120058041002c012012800a0118041002c0260018252004804e00689f600280221d7811a81c8be60e0a02254d4023009804e006805e27d8006094801e00480be00883b602980261a980120e0a022015860e3f390922cb8052024405721f8041013c0e60134017009a19e0018016082405301997c5013c012030402b0cb8d0d009c02a009824e104403f241809500ec7fe02540377e4809500cc75e070402700a8026362814900ac09e0c28bea05981f60634027009804e002c026021802601f803200d8082002803a02d814e04280ae00a403b000a00900dc026020807e002803600e855200a403b0098032000807e802403700280b500cc026017402b1218049009c02632b899622c823e0264027008800b32f807a00288b23e68072014800a0e9807a32f915284c802a22c80323e68036038800600f805603b8086009403700e8052002901684c8cbe01e88b201b91523e6813a0e980e205980d200f8ba60c08036077405701a803e0fc80fd014c00a84c8cbe01e88b201b9152308403b3e68052015803a0e9807a32f9152002a13200a88b2016847e01a80ae01c805e03f405b00e81dd00ac02a09a8705014c03a002a13232f807a22c806e00c8f9a014802a01a8072022804e0218006009c0de07783020094053002a1320e980e100ec00a84c8cbe01e88b23e683a600f80e100dc00202b80967ad833a00d80c5002c00a00c80065ca807632f807a023800a00a803200e8d8a0158322415890a037805266880f6009c026041403b2a78d8a3e68056415890a002802a00c807a32f83a605080de077805202580ca11d80ea116805a15f81ea998855e02e403301e8cbe0e9915200e8d8a00c825a1c19bda098808e028849900cc3a63e6803a00c8cbe01e80b203c806202340f3028807203c411b059809502ec00202e9c061b99c59031c15a03186ee1ba86e66f340b303e8b4a02340ab7ba809500dd5b600a80b202a859e00da28903fc08a087848601ba13103cc06a02240c70318097025827d039c0f29e94097025838602580120dc94e1025d40e025a19e5cc409750380960e4827d025e19e5cc8002004801e019811a53580965378006094a02227d8019025c11a004a19e0078066535973200080e603f80965348bee537411b86797320e0827d03bc0ee07741178418ecd044cea61ea410f07c9735042c1f2078410707c81e5006c22e006405f017801903fc11600640f7295801903cca6600640eb03a801903bc1ae00640e70398019004c01200640db1eb8f71033cb2205c40cb2e980c9030c0020f040a7000a095026c8da22a408f23688b5022c942036408728c80d9020c91e036407f24880d901dc896036407334880d901bcb46036406b23380d9019c1ba006404f29680d9011c112006403b84c9e2e0e9903d00dc636967403303c8095005c00200c40130c0891600080d22f98012814800600784c60d5825e042802d004c016004403302386a201f40130c080d22f98e32001803201c804a2a580da23f80120c080d22f98bc62458002118818208182be04382b500cc01e0c0891600080060649dbe02380320a88362077806601140330c0891600080b6008801e012800676f819e7709f063b4824274f8c46314818a2304013004801706d822600581dd004c01e001801208b806606a822600c80827c18302245800200d810900cc04a08b8302245846e03d401301780060c0891600784c6005801200c9f0609780f500cc05276f817e0c089160348be600188da01d801e13180728548032015944a292800200e810a5248de500cc00292380be07e80c1004c016077804a0c080d22f9800601488da01d89160009dbe00880b60889dc27c18011005c3020348be600180660858461004db0612180be10885f63149d56728400f)) (q (ReplayFast.packedGroup 3 0x28006007a6d6051a09a1e0804600c803a38c800200d802e04a800e035846e585400f00980160028006007a6d6051a09a1e0804600c803e00ea12e060800d00dc026005800a001801e9b581468268782011803200f803a84b81820a586760bb800f00d800d011c0169b58e320408006002823a0e4832d00cc02600c875e08d8a1a0ac400f009801e3b080060408002002824600395aa08189c20af40430e482a500dc2960c58115007c01e008c0120a9401f004829a00980169b58006000800a39b82b20c4832e0708a1a392868606140130048007040945a00580220078006) (ReplayFast.packedGroup 2 0x181020ad800a0e28001001c01a000c00a0018392009801600180229b58146000800e2c6800a03e8a1e305801e8268782004823600e908a41f832685f8311004c0260018016008a6d6000800e03e80120b0802a0bf400f001800a010800600283920098016)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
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
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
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
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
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
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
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
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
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
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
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
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  intro h16 h24 h26 h62 h70 h78 h88 h90 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30302 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 31 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z972,(zp true [11,28,41] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1611,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z179,(zb 59 5 (by decide)),Z179,Z179⟩,⟨Z1126,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1126,Z1126⟩,⟨Z1858,(zp false [33,57] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2651 u56 56),(R (zp false [27,57,63] [] 0 0 (by decide)) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [31,47] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1328 26),(zp true [21,38,41] [] 0 0 (by decide)),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2053,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u70 70) u128 128),Z2053,Z2053⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,22,37] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1488,(zp true [26,47,62] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 63 0 [62,59,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 38 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1003,(zp true [11,38,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u16 Z1631 16),(zp false [9,53] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,47] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1167,(zp true [14,47,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1888,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1888,Z1888⟩,bk113.2.2.1.1.2.1⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1393,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1393,Z1393⟩,⟨Z2086,(zp false [9,17,29] [] 0 0 (by decide)),Z2086,Z2086⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1513,(zp true [31,35,37] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,30,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 47 0 (by decide)),Z88,Z88⟩,⟨(R Z1037 u88 88),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z300,(zp true [14,41] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R Z1199 u88 88),(zp true [19,35,47] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u70 70) u128 128),Z1962,Z1962⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨Z512,(zp true [7,11,21] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u26 Z1416 26),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2155,(zp false [9,24,27] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1572,(zp true [31,41,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.1.1.2.2.2,(zp false [18,24,27] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 51 5 (by decide)),Z158,Z158⟩,⟨Z1089,(zp true [14,26,47] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1807,(zp false [24,53] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨Z2575,(R (zp false [24,29,63] [] 0 0 (by decide)) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z340,(zp true [22,37] [32] 0 1 (by decide)),Z340,Z340⟩,⟨(R u26 Z1312 26),(zp true [21,26,47] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2020,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2020,Z2020⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨(R u16 Z576 16),(zp true [7,14,47] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1447,(zp true [26,28,62] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨Z2206,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2206,Z2206⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z921,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z921,Z921⟩,⟨Z1588,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z983,(zp true [11,31,37] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1615,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1615,Z1615⟩,⟨(R u16 Z2455 16),(R (R (zp false [23,27,33] [] 0 0 (by decide)) u24 24) u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z184,(zb 62 0 (by decide)),Z184,Z184⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [14,35,47] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1866,(R (zp false [57,63] [46] 0 1 (by decide)) u128 128),Z1866,Z1866⟩,⟨(R u120 Z2660 120),(R (zp false [29,39,63] [] 0 0 (by decide)) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [31,62] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1360,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨Z2060,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u24 24) u88 88),Z2060,Z2060⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,26,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1493,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1493,Z1493⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,24,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1014 u24 24),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1647 u24 24),(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,62] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1186,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1186,Z1186⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z459,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),Z459,Z459⟩,⟨Z1398,(zp true [22,28,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2090,(R (zp false [9,17,63] [] 0 0 (by decide)) u128 128),Z2090,Z2090⟩,bk107.2.2.2.1.1⟩,⟨⟨Z764,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z764,Z764⟩,⟨Z1517,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1517,Z1517⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1042,(zp true [14,21,38] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1755,(R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z314,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z314,Z314⟩,⟨Z1280,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1280,Z1280⟩,⟨Z1975,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,11,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1421,(zp true [22,38,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2178,(zp false [9,27,29] [] 0 0 (by decide)),Z2178,Z2178⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u16 Z797 16),(zp true [11,14,26] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1576,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1576,Z1576⟩,⟨bk109.1.2.2.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 53 5 (by decide)),Z162,Z162⟩,⟨Z1094,(zp true [14,28,37] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨bk107.1.1.2.2.2.2,(zp false [24,57] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [24,39,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z345,(zp true [22,47] [32] 0 1 (by decide)),Z345,Z345⟩,⟨(R u26 Z1316 26),(zp true [21,28,47] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2029,(R (R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2029,Z2029⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z594,(zp true [7,19,47] [] 0 0 (by decide)),Z594,Z594⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z932,(zp true [11,21,38] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1592,(zp true [37,47,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.2.1.2.2.1,(zp false [20,27,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z988,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z988,Z988⟩,⟨Z1619,(R (R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u70 70) u88 88),Z1619,Z1619⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z188,(zb 62 3 (by decide)),Z188,Z188⟩,⟨(R Z1146 u70 70),(zp true [14,37,38] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1876,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1876,Z1876⟩,⟨(R u120 Z2673 120),(R (zp false [30,51,63] [] 0 0 (by decide)) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1383,(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1383,Z1383⟩,⟨Z2076,(R (R (zp false [6,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2076,Z2076⟩,(R u26 (zu 57 0 [59,41,25] (by decide)) 26)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,28,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1498,(zp true [28,37,47] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1023,(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1023,Z1023⟩,⟨(R (R Z1674 u80 80) u128 128),(zp false [17,27] [46] 0 1 (by decide)),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z251,(zp true [11,26] [32] 0 1 (by decide)),Z251,Z251⟩,⟨Z1190,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1190,Z1190⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u128 128),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R u78 Z486 78),(zp true [47,62] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1408,(zp true [22,31,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R u120 Z2094 120),(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1524 26),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1064,(zp true [14,22,26] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1772,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.2,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z329,(zp true [21,37] [32] 0 1 (by decide)),Z329,Z329⟩,⟨(R Z1302 u90 90),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z1991 u70 70),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,21] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1425 26),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2197,(R (zp false [9,27,63] [] 0 0 (by decide)) u128 128),Z2197,Z2197⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,38] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1580,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1580,Z1580⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z167,(m.conC 9 (by decide)),Z167,Z167⟩,⟨Z1102,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1840,(zp false [27,39] [40] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.1.1,(zp false [27,29,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z349,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z349,Z349⟩,⟨(R u26 Z1320 26),(zp true [21,35,37] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2043,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),Z2043,Z2043⟩,(R u120 (zu 55 1 [53,51,39] (by decide)) 120)⟩,⟨⟨Z611,(zp true [7,21,26] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1466,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1466,Z1466⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z941,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z941,Z941⟩,⟨Z1602,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1602,Z1602⟩,⟨bk109.2.1.2.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 37 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z993,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z993,Z993⟩,⟨Z1623,(zp false [6,17] [46] 0 1 (by decide)),Z1623,Z1623⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z192,(zp true [7,11] [32] 0 1 (by decide)),Z192,Z192⟩,⟨Z1160,(zp true [14,41,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1884,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1884,Z1884⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [37,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1389,(zp true [22,26,31] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R u120 Z2081 120),(zp false [9,17,20] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [7,31,37] [] 0 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1503,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 42 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1030,(zp true [14,19,35] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [17,63] [40] 1 0 (by decide)) u128 128),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z270,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z270,Z270⟩,⟨Z1194,(zp true [19,31,47] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1944,(R (R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1944,Z1944⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1412,(zp true [22,35,38] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [9,23,33] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u78 Z1548 78),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1071,(zp true [14,22,62] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1780,(zp false [24,27] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.2,(zp false [24,27,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z333,(zp true [22,28] [16] 1 0 (by decide)),Z333,Z333⟩,⟨(R u26 Z1308 26),(zp true [21,26,35] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z1995 u70 70),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,14,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1429 26),(zp true [26,28,31] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2202,(zp false [9,33,57] [] 0 0 (by decide)),Z2202,Z2202⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,14,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1584,(zp true [35,47,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 59 1 (by decide)),Z175,Z175⟩,⟨Z1112,(zp true [14,31,38] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1849,(R (zp false [27,63] [46] 0 1 (by decide)) u128 128),Z1849,Z1849⟩,⟨Z2626,(R (zp false [27,39,63] [] 0 0 (by decide)) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z353,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),Z353,Z353⟩,⟨(R u26 Z1324 26),(zp true [21,37,38] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2048,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u128 128),Z2048,Z2048⟩,(R (R u120 (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1472,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1472,Z1472⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z968,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z968,Z968⟩,⟨Z1606,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 31 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z979,(zp true [11,28,47] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1612,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1612,Z1612⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z180,(m.conC 0 (by decide)),Z180,Z180⟩,⟨Z1128,(zp true [14,31,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1859,(zp false [53,57] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2652,(R (zp false [29,30,63] [] 0 0 (by decide)) u128 128),Z2652,Z2652⟩⟩,⟨⟨Z360,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z360,Z360⟩,⟨(R u26 Z1330 26),(zp true [21,38,47] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2054,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2054,Z2054⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1489,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1489,Z1489⟩,⟨bk107.2.1.1.1.2.1,(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 63 0 [62,47,31] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 38 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1004,Z1004⟩,⟨(R u16 Z1637 16),(zp false [9,57] [46] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1172 u24 24),(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1889,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1889,Z1889⟩,bk113.2.2.1.1.1⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1394,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1394,Z1394⟩,⟨(R u120 Z2087 120),(zp false [9,17,30] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z724,(zp true [7,31,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1514,(zp true [31,35,38] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u128 128),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1038 u88 88),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1731,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z308,(zp true [14,47] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1254,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨Z1964,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1964,Z1964⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,11,31] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1417 26),(zp true [22,37,38] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2175,(zp false [9,24,30] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 59 0 [63,43,27] (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1573,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R (zp false [18,24,63] [] 0 0 (by decide)) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 53 0 (by decide)),Z159,Z159⟩,⟨Z1090,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1090,Z1090⟩,⟨bk107.1.1.2.1.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [24,30,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z341,(zp true [22,38] [16] 1 0 (by decide)),Z341,Z341⟩,⟨(R u26 Z1313 26),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2021,(R (R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2021,Z2021⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1456,(zp true [26,31,41] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,18,27] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z922,(zp true [11,21,26] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1589,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1589,Z1589⟩,⟨Z2329,(zp false [20,24,29] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z984,(zp true [11,31,38] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1616,(zp false [3,33] [40] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2456,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u24 24) u88 88),Z2456,Z2456⟩⟩,⟨⟨Z185,(m.conC 6 (by decide)),Z185,Z185⟩,⟨(R Z1143 u88 88),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,(R (R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1867,Z1867⟩,⟨(R u120 Z2661 120),(zp false [29,51,57] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z386,(zp true [35,37] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1371,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1371,Z1371⟩,⟨Z2062,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2062,Z2062⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1494,(zp true [28,31,62] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u107 Z2241 107),(zp false [17,24,33] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1017,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1017,Z1017⟩,⟨Z1652,(zp false [17,24] [40] 1 0 (by decide)),Z1652,Z1652⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1187,(zp true [19,26,31] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R u26 Z469 26),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1400,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1400,Z1400⟩,⟨(R u120 Z2091 120),(R (R (zp false [9,18,23] [] 0 0 (by decide)) u24 24) u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z767,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z767,Z767⟩,⟨Z1518,(zp true [31,37,38] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 10 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1044,(zp true [14,21,47] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1768,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1768,Z1768⟩,⟨bk49.1.2.1.1.2.2,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z315,(zp true [19,22] [16] 1 0 (by decide)),Z315,Z315⟩,⟨Z1293,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1293,Z1293⟩,⟨Z1981,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,(m.sepC 54 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1422,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1422,Z1422⟩,⟨Z2179,(zp false [9,27,30] [] 0 0 (by decide)),Z2179,Z2179⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1577,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk109.2.1.1.1.1,(R (zp false [18,30,63] [] 0 0 (by decide)) u128 128),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 54 0 (by decide)),Z164,Z164⟩,⟨Z1095,(zp true [14,28,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1833,(R (zp false [24,63] [40] 1 0 (by decide)) u128 128),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.2,(zp false [24,51,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z346,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z346,Z346⟩,⟨(R u26 Z1317 26),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2032,(R (R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2032,Z2032⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z605,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z605,Z605⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [26,31,62] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z933 u90 90),(zp true [11,21,41] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1599,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1599,Z1599⟩,⟨bk109.2.2.1.1.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 35 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z989,(zp true [11,35,37] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1620,(R (R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u70 70) u88 88),Z1620,Z1620⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z189,(zb 62 4 (by decide)),Z189,Z189⟩,⟨(R (R Z1147 u70 70) u88 88),(zp true [14,37,47] [] 0 0 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1879,(zp false [3,17,29] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R (zp false [30,53,63] [] 0 0 (by decide)) u128 128),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [35,62] [16] 1 0 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1385,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1385,Z1385⟩,⟨Z2077,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),Z2077,Z2077⟩,(R u26 (zu 57 0 [49,41,25] (by decide)) 26)⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1499,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1499,Z1499⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,27,29] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1024,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1024,Z1024⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(zp false [17,30] [46] 0 1 (by decide)),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [23,33,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z263,(zp true [11,37] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1191,(zp true [19,28,31] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨bk109.1.2.1.1.1,(zp false [3,33,57] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62)⟩,⟨⟨Z489,(R (R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u124 124) u126 126),Z489,Z489⟩,⟨Z1409,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1409,Z1409⟩,⟨(R u120 Z2095 120),(zp false [9,20,53] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1530 26),(zp true [31,38,41] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1065,(zp true [14,22,28] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1775,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u88 88) u128 128),Z1775,Z1775⟩,⟨bk113.1.2.1.2.2.1,(zp false [24,27,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z330,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z330,Z330⟩,⟨(R Z1304 u90 90),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1992 u70 70),(R (R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,14,22] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1426 26),(zp true [22,47,62] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2198,(zp false [9,29,57] [] 0 0 (by decide)),Z2198,Z2198⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1581,(zp true [35,41,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 56 1 (by decide)),Z172,Z172⟩,⟨Z1103,(zp true [14,28,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1841,(zp false [27,57] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.2,(zp false [27,30,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z350,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z350,Z350⟩,⟨(R u26 Z1321 26),(zp true [21,35,38] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2044,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨(R Z612 u80 80),(zp true [7,21,38] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1467,(zp true [26,37,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z959,(zp true [11,26,31] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1603,(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1603,Z1603⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [20,33,63] [] 0 0 (by decide)) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 37 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z997,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z997,Z997⟩,⟨Z1624,(R (R (zp false [6,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1624,Z1624⟩,⟨(R u49 Z2505 49),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,(zp true [7,14] [32] 0 1 (by decide)),Z193,Z193⟩,⟨Z1161,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1161,Z1161⟩,⟨Z1885,(zp false [3,20,29] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.2.1.2.1,(R (zp false [51,57,63] [] 0 0 (by decide)) u128 128),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z429,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z429,Z429⟩,⟨Z1390,(zp true [22,26,35] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u120 Z2083 120),(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [7,31,38] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1506,(zp true [28,47,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1031,(zp true [14,19,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [17,63] [46] 0 1 (by decide)) u128 128),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u113 Z2521 113),(R (R (zp false [23,39,57] [] 0 0 (by decide)) u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z271 u14 14),(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1196 u88 88),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1955,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,(R (R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56) u62 62)⟩,⟨⟨Z500,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1413,(zp true [22,35,41] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 59 0 [57,63,43] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u78 Z1553 78),(zp true [31,41,47] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1072,(zp true [14,26,28] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1781,(zp false [24,33] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.1,(zp false [24,27,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z334,(zp true [22,28] [32] 0 1 (by decide)),Z334,Z334⟩,⟨(R u26 Z1309 26),(zp true [21,26,37] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2015,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u70 70) u128 128),Z2015,Z2015⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨Z559,(zp true [7,14,35] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1432,(zp true [26,28,41] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2203,(zp false [9,39,57] [] 0 0 (by decide)),Z2203,Z2203⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z883,(zp true [11,19,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1585,(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1585,Z1585⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 59 2 (by decide)),Z176,Z176⟩,⟨Z1113,(zp true [14,31,41] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1850,(zp false [30,51] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨Z2628,(zp false [27,51,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z354,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z354,Z354⟩,⟨(R u26 Z1325 26),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2049,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,(R (R u120 (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨(R Z617 u80 80),(zp true [7,22,26] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1473,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1473,Z1473⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z969,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z969,Z969⟩,⟨Z1607,(zp true [41,47,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 31 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z980,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z980,Z980⟩,⟨Z1613,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1613,Z1613⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z181,(m.conC 1 (by decide)),Z181,Z181⟩,⟨Z1130,(zp true [14,35,37] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1862,(R (zp false [54,63] [46] 0 1 (by decide)) u128 128),Z1862,Z1862⟩,⟨(R Z2653 u56 56),(zp false [29,33,57] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1331 26),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2056,(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2056,Z2056⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,22,62] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1490,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,24,27] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 63 0 [59,47,31] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 38 4 (by decide)),Z35,Z35⟩,⟨Z1005,(zp true [11,41,47] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u16 Z1641 16),(R (zp false [9,63] [46] 0 1 (by decide)) u128 128),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.1.2.1,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1174,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1174,Z1174⟩,⟨Z1890,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1890,Z1890⟩,bk113.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1395,(zp true [22,26,62] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨Z2088,(zp false [9,17,51] [] 0 0 (by decide)),Z2088,Z2088⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u16 Z732 16),(zp true [7,35,37] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1515,(zp true [31,35,47] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1040 u88 88),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1742,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z309,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z309,Z309⟩,⟨(R u26 Z1255 26),(zp true [19,37,47] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1965,(R (R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1965,Z1965⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,11,35] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1418,(zp true [22,37,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2176,(zp false [9,24,57] [] 0 0 (by decide)),Z2176,Z2176⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u16 Z795 16),(zp true [11,14,19] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1574,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1574,Z1574⟩,⟨bk109.1.2.2.2.2.2,(zp false [18,27,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 53 2 (by decide)),Z160,Z160⟩,⟨Z1091,(zp true [14,26,62] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨bk107.1.1.2.2.1.2,(zp false [24,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.2.1.1,(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z343,(zp true [22,38] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R u26 Z1314 26),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2022,(R (R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2022,Z2022⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z589,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z589,Z589⟩,⟨(R Z1460 u90 90),(zp true [26,31,47] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R Z930 u90 90),(zp true [11,21,28] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1590,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1590,Z1590⟩,⟨bk45.2.2.1.1.2.1,(zp false [20,24,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z985,(zp true [11,31,47] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1617,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1617,Z1617⟩,⟨(R Z2482 u128 128),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z186,(zb 62 1 (by decide)),Z186,Z186⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1870,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1870,Z1870⟩,⟨(R u120 Z2666 120),(R (zp false [29,51,63] [] 0 0 (by decide)) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [35,38] [32] 0 1 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1381,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1381,Z1381⟩,⟨Z2064,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2064,Z2064⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,26,62] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1496,(zp true [28,35,47] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨Z2242,(zp false [17,24,53] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 41 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1018,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1018,Z1018⟩,⟨(R (R Z1672 u80 80) u88 88),(zp false [17,24] [46] 0 1 (by decide)),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk113.1.1.2.1.1,(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,22] [16] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1188,(zp true [19,26,47] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk109.1.1.2.1.2,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R u26 Z475 26),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1403,(zp true [22,28,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u120 Z2092 120),(zp false [9,18,57] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z772 u80 80),(zp true [7,35,62] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1519,(zp true [31,37,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R Z2294 u124 124),(zp false [18,20,24] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1045,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1045,Z1045⟩,⟨Z1769,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),Z1769,Z1769⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z320,(zp true [19,22] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1296,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1296,Z1296⟩,⟨Z1983,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u70 70) u128 128),Z1983,Z1983⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1423,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1423,Z1423⟩,⟨Z2195,(zp false [9,27,53] [] 0 0 (by decide)),Z2195,Z2195⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1578,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1578,Z1578⟩,⟨bk109.1.2.2.1.2,(R (zp false [18,57,63] [] 0 0 (by decide)) u128 128),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 54 1 (by decide)),Z165,Z165⟩,⟨Z1100,(zp true [14,28,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1837,(R (zp false [24,63] [46] 0 1 (by decide)) u128 128),Z1837,Z1837⟩,⟨bk113.2.1.2.2.1,(R (zp false [24,53,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z347,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z347,Z347⟩,⟨(R u26 Z1318 26),(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2035,(R (R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2035,Z2035⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨Z606,(zp true [7,19,62] [] 0 0 (by decide)),Z606,Z606⟩,⟨(R Z1464 u124 124),(zp true [26,35,47] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1600,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1600,Z1600⟩,⟨bk109.2.1.2.2.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z991,(zp true [11,35,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1621,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1621,Z1621⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z190,(zb 62 5 (by decide)),Z190,Z190⟩,⟨Z1148,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨Z1881,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1881,Z1881⟩,⟨Z2681,(R (zp false [30,57,63] [] 0 0 (by decide)) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [37,38] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1387,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1387,Z1387⟩,⟨(R u120 Z2078 120),(zp false [6,27,39] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨(R u78 Z716 78),(zp true [7,28,62] [] 0 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1500,(zp true [28,41,47] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk43.2.1.2.1.1,(zp false [17,27,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1025,(zp true [14,19,28] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R (R (R Z1676 u80 80) u88 88) u128 128),(zp false [17,57] [40] 1 0 (by decide)),(R (R (R Z1676 u80 80) u88 88) u128 128),(R (R (R Z1676 u80 80) u88 88) u128 128)⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zp true [11,47] [32] 0 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1192,(zp true [19,28,47] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1939,(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),Z1939,Z1939⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨(R u78 Z492 78),(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u124 124) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1410,(zp true [22,31,62] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2097,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2097,Z2097⟩,(zu 59 0 [58,57,63] (by decide))⟩,⟨⟨Z776,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [31,38,47] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [18,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1067,(zp true [14,22,31] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1778,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u88 88) u128 128),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.1,(zp false [24,27,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z331,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z331,Z331⟩,⟨(R Z1305 u90 90),(zp true [21,22,38] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z1993 u70 70),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u120 (zu 54 1 [55,52,22] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,14,26] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1427 26),(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2200,(zp false [9,30,57] [] 0 0 (by decide)),Z2200,Z2200⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1582,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1582,Z1582⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z173,(m.conC 2 (by decide)),Z173,Z173⟩,⟨Z1104,(zp true [14,31,35] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1843,(zp false [27,57] [46] 0 1 (by decide)),Z1843,Z1843⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [27,30,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z351,(zp true [28,31] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R u26 Z1322 26),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2046,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u70 70) u128 128),Z2046,Z2046⟩,(R u120 (R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88) 120)⟩,⟨⟨(R Z613 u80 80),(zp true [7,21,47] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1468,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1468,Z1468⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z960,(zp true [11,26,37] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1604,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z998,(zp true [11,35,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1625,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1625,Z1625⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z194,(zp true [7,31] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1163,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1163,Z1163⟩,⟨Z1886,(R (zp false [3,20,63] [] 0 0 (by decide)) u128 128),Z1886,Z1886⟩,bk113.2.2.1.2.1⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1391,(zp true [22,26,38] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2084,(zp false [9,17,24] [] 0 0 (by decide)),Z2084,Z2084⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [7,31,47] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1507,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1507,Z1507⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 44 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1035,(zp true [14,19,47] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2522,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),(zp true [11,62] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1197 u88 88),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,(R (R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1956,Z1956⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨(R u78 Z503 78),(zp true [7,11,14] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1414 26),(zp true [22,35,47] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u78 Z1559 78),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1076,(zp true [14,26,31] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1782,(zp false [24,51] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [24,27,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z335,(zp true [22,35] [16] 1 0 (by decide)),Z335,Z335⟩,⟨(R u26 Z1310 26),(zp true [21,26,38] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2017,(R (R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2017,Z2017⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨Z565,(zp true [7,14,37] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1444,(zp true [26,28,47] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨Z2204,(R (zp false [9,53,63] [] 0 0 (by decide)) u128 128),Z2204,Z2204⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u26 Z894 26),(zp true [11,19,47] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1586,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1586,Z1586⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z177,(m.conC 8 (by decide)),Z177,Z177⟩,⟨Z1114,(zp true [14,31,47] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1853,(zp false [30,57] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2648,(zp false [27,53,57] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1326 26),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2050,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u70 70) u128 128),Z2050,Z2050⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z618,(zp true [7,22,28] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1477,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z970,(zp true [11,26,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1608,(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(m.conC 11 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z982,Z982⟩,⟨Z1614,(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1614,Z1614⟩,⟨Z2435,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z182,(m.conC 7 (by decide)),Z182,Z182⟩,⟨Z1139,(zp true [14,35,38] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z1863,(R (zp false [57,63] [40] 1 0 (by decide)) u128 128),Z1863,Z1863⟩,⟨(R Z2654 u56 56),(R (zp false [29,33,63] [] 0 0 (by decide)) u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z366,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨(R u26 Z1333 26),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2058,(R (zp false [6,18,63] [] 0 0 (by decide)) u128 128),Z2058,Z2058⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,26,28] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1492,(zp true [28,31,37] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (R (zl 63 0 [62,61,55,47,31] (by decide)) u56 56) u62 62)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 38 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1009,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1009,Z1009⟩,⟨(R u16 Z1644 16),(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1185,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1185,Z1185⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z455,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z455,Z455⟩,⟨Z1397,(zp true [22,28,31] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u120 Z2089 120),(zp false [9,17,57] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z750,(zp true [7,35,38] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1516,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1516,Z1516⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u128 128),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 47 3 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R Z1041 u88 88),(zp true [14,21,37] [] 0 0 (by decide)),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1754,(R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u88 88),Z1754,Z1754⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z310,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z310,Z310⟩,⟨(R u26 Z1258 26),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1972,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z1972,Z1972⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,11,37] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1420,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1420,Z1420⟩,⟨Z2177,(R (zp false [9,24,63] [] 0 0 (by decide)) u128 128),Z2177,Z2177⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨(R u16 Z796 16),(zp true [11,14,21] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1575,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1575,Z1575⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,27,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 53 4 (by decide)),Z161,Z161⟩,⟨Z1093,(zp true [14,28,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk107.1.1.2.2.1.1,(zp false [24,57] [46] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [24,33,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z344,(zp true [22,47] [16] 1 0 (by decide)),Z344,Z344⟩,⟨(R u26 Z1315 26),(zp true [21,28,37] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2026,(R (R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2026,Z2026⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z593,(zp true [7,14,62] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk43.2.1.1.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z931 u90 90),(zp true [11,21,35] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1591,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1591,Z1591⟩,⟨bk45.2.2.1.1.1,(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 34 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z986,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z986,Z986⟩,⟨Z1618,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1618,Z1618⟩,⟨(R Z2483 u80 80),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z187,(zb 62 2 (by decide)),Z187,Z187⟩,⟨(R (R Z1145 u70 70) u88 88),(zp true [14,35,62] [] 0 0 (by decide)),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1875,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1875,Z1875⟩,⟨(R u120 Z2667 120),(R (zp false [29,57,63] [] 0 0 (by decide)) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1382,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1382,Z1382⟩,⟨Z2067,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2067,Z2067⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,28,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1497,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1497,Z1497⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1019,(zp true [11,47,62] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R (R Z1673 u88 88) u128 128),(zp false [17,27] [40] 1 0 (by decide)),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zp true [11,22] [32] 0 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1189,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1189,Z1189⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R u26 Z479 26),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1407,(zp true [22,31,38] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2093,(R (zp false [9,18,63] [] 0 0 (by decide)) u128 128),Z2093,Z2093⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z773 u80 80),(zp true [7,37,38] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u26 Z1520 26),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp false [18,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 48 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1046,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1046,Z1046⟩,⟨Z1771,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.1,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z328,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z328,Z328⟩,⟨(R Z1301 u90 90),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1986,(R (R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1986,Z1986⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,14,19] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1424 26),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2196,(zp false [9,27,57] [] 0 0 (by decide)),Z2196,Z2196⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1579,(zp true [35,38,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 54 5 (by decide)),Z166,Z166⟩,⟨Z1101,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1101,Z1101⟩,⟨Z1838,(zp false [27,30] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [24,57,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z348,(zp true [26,47] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u26 Z1319 26),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2038,(R (R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u70 70) u88 88) u128 128),Z2038,Z2038⟩,(R u120 (zu 55 1 [54,51,39] (by decide)) 120)⟩,⟨⟨Z607,(zp true [7,21,22] [] 0 0 (by decide)),Z607,Z607⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z936,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1601,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [20,29,63] [] 0 0 (by decide)) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z992,(zp true [11,35,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1622,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1622,Z1622⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z191,(zb 63 5 (by decide)),Z191,Z191⟩,⟨Z1159,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1159,Z1159⟩,⟨Z1882,(zp false [3,18,29] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [37,41] [32] 0 1 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1388,(zp true [22,26,28] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2079,(zp false [6,27,53] [] 0 0 (by decide)),Z2079,Z2079⟩,(R (R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [7,31,35] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1501,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1501,Z1501⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1029,(zp true [14,19,31] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R (R (R Z1677 u80 80) u88 88) u128 128),(zp false [17,57] [46] 0 1 (by decide)),(R (R (R Z1677 u80 80) u88 88) u128 128),(R (R (R Z1677 u80 80) u88 88) u128 128)⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1193,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1193,Z1193⟩,⟨Z1943,(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),Z1943,Z1943⟩,(R (R (zl 53 0 [52,55,61,37,21] (by decide)) u56 56) u62 62)⟩,⟨⟨(R u78 Z496 78),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1411,(zp true [22,35,37] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 59 0 [58,63,27] (by decide))⟩,⟨⟨(R u16 Z782 16),(zp true [7,41,47] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1547,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1547,Z1547⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1070,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1070,Z1070⟩,⟨Z1779,(zp false [24,27] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.1,(zp false [24,27,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z332,(zp true [22,26] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1306,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1306,Z1306⟩,⟨(R Z1994 u70 70),(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14,28] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1428 26),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2201,(R (zp false [9,30,63] [] 0 0 (by decide)) u128 128),Z2201,Z2201⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1583,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1583,Z1583⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 59 0 (by decide)),Z174,Z174⟩,⟨Z1105,(zp true [14,31,37] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1847,(R (zp false [27,63] [40] 1 0 (by decide)) u128 128),Z1847,Z1847⟩,⟨bk113.2.1.1.1.2.1,(zp false [27,33,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z352,(zp true [28,47] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R u26 Z1323 26),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2047,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨(R Z614 u80 80),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1471,(zp true [26,38,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨Z967,(zp true [11,26,47] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1605,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z999,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z999,Z999⟩,⟨(R u16 Z1628 16),(zp false [9,33] [40] 1 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,37] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1164,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1164,Z1164⟩,⟨Z1887,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88),Z1887,Z1887⟩,bk113.2.2.1.1.2.2⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1392,(zp true [22,26,47] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨(R u120 Z2085 120),(zp false [9,17,27] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1510,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1510,Z1510⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u128 128),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(m.conC 4 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1036 u88 88),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [18,63] [46] 0 1 (by decide)) u128 128),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zp true [14,31] [32] 0 1 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1198 u88 88),(zp true [19,31,62] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1959,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z1959,Z1959⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨(R Z509 u90 90),(zp true [7,11,19] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1415 26),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u16 Z786 16),(zp true [7,47,62] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk45.1.2.1.2.1,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u88 88) u128 128),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 51 4 (by decide)),Z141,Z141⟩,⟨Z1084,(zp true [14,26,41] [] 0 0 (by decide)),Z1084,Z1084⟩,⟨bk43.1.1.2.1.2.2,(zp false [24,51] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z336,(zp true [22,35] [32] 0 1 (by decide)),Z336,Z336⟩,⟨(R u26 Z1311 26),(zp true [21,26,41] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2018,(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2018,Z2018⟩,(R u120 (zu 54 1 [55,62,22] (by decide)) 120)⟩,⟨⟨(R u16 Z566 16),(zp true [7,14,41] [] 0 0 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1445,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1445,Z1445⟩,⟨Z2205,(R (zp false [9,57,63] [] 0 0 (by decide)) u128 128),Z2205,Z2205⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z906,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z906,Z906⟩,⟨Z1587,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1587,Z1587⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 59 4 (by decide)),Z178,Z178⟩,⟨Z1115,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1115,Z1115⟩,⟨Z1856,(R (zp false [30,63] [46] 0 1 (by decide)) u128 128),Z1856,Z1856⟩,⟨(R Z2650 u56 56),(R (zp false [27,53,63] [] 0 0 (by decide)) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z357,(zp true [31,47] [16] 1 0 (by decide)),Z357,Z357⟩,⟨(R u26 Z1327 26),(zp true [21,37,62] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2051,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,bk49.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,22,31] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1487,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1487,Z1487⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z971,(zp true [11,28,38] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1610,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [23,24,54] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 31 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
