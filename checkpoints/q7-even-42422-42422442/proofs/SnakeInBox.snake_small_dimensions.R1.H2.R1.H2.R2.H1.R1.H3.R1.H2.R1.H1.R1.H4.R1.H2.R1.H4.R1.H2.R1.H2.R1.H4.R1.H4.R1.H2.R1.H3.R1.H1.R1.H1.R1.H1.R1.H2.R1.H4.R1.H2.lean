import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s26822 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 107212048367632) (lf 90119) (lf 90119)) (node (lf 837764100167843978) (lf 1008922871206674460) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080987069898670224) (lf 1144046255204139120) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132506789224625)) (node (node (lf 13624254603) (lf 139651063988278) (lf 13624254603) (lf 13624254603)) (node (lf 16308986035) (lf 15033172008) (lf 16308986035) (lf 16308986035)) (node (lf 2056415) (lf 7674728314962298044424) (lf 2056415) (lf 2056415)) (lf 1711436585663037532)) (node (node (lf 97316511015053) (lf 918813493921382416) (lf 97316511015053) (lf 97316511015053)) (node (lf 1597507) (lf 14227767350) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1044925284241702948) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 837756402512576650) (lf 112155286634524) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 130306960662733) (lf 954875276826345526) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792429645) (lf 96768432144426) (lf 68726792429645) (lf 68726792429645)) (lf 3539287))) (node (node (node (lf 1409359877) (lf 89620801388574) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 774706001621647390) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 122608164306980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306045013)) (node (node (lf 81000834017446539126980612) (lf 139646432993344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 123151745286184) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369933) (lf 6493992581253686394892) (lf 8389369933) (lf 8389369933)) (lf 140204310388927)) (node (node (lf 114910844559497) (lf 139647641436176) (lf 114910844559497) (lf 114910844559497)) (node (lf 8412670172895966150788) (lf 14227767360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 11812470832) (lf 15369543845) (lf 15369543845)) (lf 3326257)) (node (node (lf 105014166282383) (lf 12482723868) (lf 105014166282383) (lf 105014166282383)) (node (lf 100949364644900102929465414) (lf 1080966172667019322) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167084) (lf 1071960077219250224) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 442403) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 837756396002263070) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728711) (lf 14966833214) (lf 1728711) (lf 1728711)) (lf 8523800631)) (node (node (lf 17043571204103) (lf 131954482544752) (lf 17043571204103) (lf 17043571204103)) (node (lf 9224227824150620029082) (lf 11543707692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826975) (lf 1071960074803331084) (lf 1826975) (lf 1826975)) (lf 3178765)) (node (node (lf 14295408787) (lf 1080943082922835984) (lf 14295408787) (lf 14295408787)) (node (lf 12101532535097922191368) (lf 138552290541646) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 8121098345) (lf 1071986464424575084) (lf 8121098345) (lf 8121098345)) (lf 3473729)) (node (node (lf 1368227) (lf 8053506076) (lf 1368227) (lf 1368227)) (node (lf 5436465229) (lf 1080976068271767616) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485263) (lf 1062963873886077008) (lf 140203773485263) (lf 140203773485263)) (lf 3506545))) (node (node (node (lf 1140924423) (lf 983075) (lf 1140924423) (lf 1140924423)) (node (lf 11216124826914660876304) (lf 1144001175226941470) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1843417) (lf 90169080578056) (lf 1843417) (lf 1843417)) (lf 8523833403)) (node (node (lf 9346855575561) (lf 1080943082922541072) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638576148511) (lf 8265060173910305767468) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 8560081961807954444302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326229)) (node (node (lf 1220745) (lf 1134986279257047056) (lf 1220745) (lf 1220745)) (node (lf 59928820162629) (lf 102258876825654) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 882808892064038948) (lf 7449960491) (lf 7449960491)) (lf 3457357)) (node (node (lf 26940786663461) (lf 8053587996) (lf 26940786663461) (lf 26940786663461)) (node (lf 7584096337) (lf 131949449314368) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695729) (lf 8707908152260916215888) (lf 62129722695729) (lf 62129722695729)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 94568939094044) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 1144030862041055260) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1745107) (lf 9395920908) (lf 1745107) (lf 1745107)) (lf 1085498367919390896)) (node (node (lf 11476885643) (lf 954870335869190202) (lf 11476885643) (lf 11476885643)) (node (lf 2007219) (lf 17046683688) (lf 2007219) (lf 2007219)) (node (lf 2056395) (lf 130851011411976) (lf 2056395) (lf 2056395)) (lf 1139548161054703836)) (node (node (lf 114908697059465) (lf 7600833256674315042832) (lf 114908697059465) (lf 114908697059465)) (node (lf 1614019) (lf 16912449590) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 855775199403425830) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 1279072873654468628) (lf 138546786926620) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 121509793800333) (lf 954876376337989686) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824868412175078228012) (lf 1062952877561839658) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 954870333990141982) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 774706005379743774) (lf 95119232770189) (lf 95119232770189)) (node (lf 974931) (lf 14966718512) (lf 974931) (lf 974931)) (lf 16980549875)) (node (node (lf 112709673787531) (lf 112163273244748) (lf 112709673787531) (lf 112709673787531)) (node (lf 67623924949035) (lf 1080976068271767592) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305037) (lf 6494019602851450667020) (lf 15101305037) (lf 15101305037)) (lf 1148553160883421374)) (node (node (lf 7674638247921714299016) (lf 927820693310455824) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 581639) (lf 16912449600) (lf 581639) (lf 581639)) (node (lf 7449927719) (lf 127555966599272) (lf 7449927719) (lf 7449927719)) (lf 3277107)) (node (node (lf 8191210140627843072142) (lf 14227767324) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100949364644899552838074382) (lf 918836586618650682) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007367613317292) (lf 8560172052492199690288) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244397))) (node (node (node (lf 2617319431) (lf 12483584058) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 837756396404949022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1630359) (lf 720652915320127496) (lf 1630359) (lf 1630359)) (lf 13872496543863466164312)) (node (node (lf 87420906365067) (lf 139651063988344) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685107373) (lf 918828887084285996) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457348696) (lf 107761535320076) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162383)) (node (node (lf 1745045) (lf 7600977371862391160848) (lf 1745045) (lf 1745045)) (node (lf 5302231115) (lf 138552693194836) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 6494001601647080685604) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 918836583665713180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510223439) (lf 954876376337989696) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796814) (lf 1071984267280367720) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3375481))) (node (node (node (lf 9731907717) (lf 16912769148) (lf 9731907717) (lf 9731907717)) (node (lf 11879678096) (lf 9298113863140357341214) (lf 11879678096) (lf 11879678096)) (node (lf 680011) (lf 91268592222216) (lf 680011) (lf 680011)) (lf 16980598971)) (node (node (lf 44531361898505) (lf 6346391609265000529936) (lf 44531361898505) (lf 44531361898505)) (node (lf 140200551866527) (lf 9371873825534146887724) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 12617629710) (lf 1876163) (lf 1876163)) (lf 3473693)) (node (node (lf 972865490509791368) (lf 86865713807388) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100344827939109294114947140) (lf 1008908577555300406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1071960076413943844) (lf 15906726059) (lf 15906726059)) (lf 3440975)) (node (node (lf 57727649128487) (lf 954875276826345500) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573325) (lf 139646433427520) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992432) (lf 130857453863016) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 116559171977244) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 138546787581980) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 12617777235) (lf 1744981) (lf 1744981)) (lf 8255332403)) (node (node (lf 15944059559947) (lf 113254932701248) (lf 15944059559947) (lf 15944059559947)) (node (lf 2007229) (lf 116553870131240) (lf 2007229) (lf 2007229)) (node (lf 1810525) (lf 8707502790911056789516) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 88520417976457) (lf 9664118800) (lf 88520417976457) (lf 88520417976457)) (node (lf 5704884293) (lf 116560715481146) (lf 5704884293) (lf 5704884293)) (node (lf 16443580645) (lf 1062942981286101034) (lf 16443580645) (lf 16443580645)) (lf 3195179)) (node (node (lf 10551960965571011592206) (lf 918828887084204060) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8117504253868195217548) (lf 1080980466318344246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 8560172049193664806954) (lf 139104396091621) (lf 139104396091621)) (lf 3473761))) (node (node (node (lf 4630814725) (lf 1144021518340046878) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 112160789856286) (lf 103915728511141) (lf 103915728511141)) (node (lf 581655) (lf 122609506680912) (lf 581655) (lf 581655)) (lf 16980549845)) (node (node (lf 774698310208405636) (lf 1080980471888609364) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105016045559979) (lf 11543167020) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980353229) (lf 846773496364531724) (lf 16980353229) (lf 16980353229)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 79172890705936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7047012421) (lf 131955086458956) (lf 7047012421) (lf 7047012421)) (node (lf 15638257831) (lf 1071961175657136190) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 123705863954577) (lf 16912449564) (lf 123705863954577) (lf 123705863954577)) (node (lf 131405532717199) (lf 8855446063959214129210) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834702) (lf 127555160834096) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3244399))) (node (node (node (lf 4765048839) (lf 13691805772) (lf 4765048839) (lf 4765048839)) (node (lf 35737416605713) (lf 837756400163045406) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288981) (lf 78074452492296) (lf 6510288981) (lf 6510288981)) (lf 1693419988264484952)) (node (node (lf 113810124955787) (lf 774698303697944592) (lf 113810124955787) (lf 113810124955787)) (node (lf 138551150198956) (lf 94566053494828) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709622460577) (lf 129751768203276) (lf 123709622460577) (lf 123709622460577)) (lf 3408145)) (node (node (lf 1237139) (lf 9371864802941729341456) (lf 1237139) (lf 1237139)) (node (lf 13893214411) (lf 138553498501216) (lf 13893214411) (lf 13893214411)) (node (lf 15638249700) (lf 6494019616045590200356) (lf 15638249700) (lf 15638249700)) (lf 3408201)) (node (node (lf 15369347237) (lf 102262634922012) (lf 15369347237) (lf 15369347237)) (node (lf 53331750412305) (lf 1135020364117164096) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 15973449838) (lf 1974385) (lf 1974385)) (lf 3506553))) (node (node (node (lf 2885787659) (lf 107214866432054) (lf 2885787659) (lf 2885787659)) (node (lf 16107577488) (lf 1144001175227400222) (lf 16107577488) (lf 16107577488)) (node (lf 614427) (lf 8560081958509419560968) (lf 614427) (lf 614427)) (lf 16846315707)) (node (node (lf 44533509398541) (lf 711647910256951312) (lf 44533509398541) (lf 44533509398541)) (node (lf 139650796044446) (lf 9371954890327439704108) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892547) (lf 103364831641620) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 2080595987) (lf 1008893184392282140) (lf 2080595987) (lf 2080595987)) (node (lf 100344827939107644646129676) (lf 112155286831158) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846250155) (lf 127554355527716) (lf 16846250155) (lf 16846250155)) (lf 3375445)) (node (node (lf 57727112224777) (lf 1135019264605519900) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178595473) (lf 1080976068808933452) (lf 132505178595473) (lf 132505178595473)) (lf 132507192107217) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 13087211548) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 86865713889310) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762089264516544363790356) (lf 1310803) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306159701)) (node (node (lf 42334217707533) (lf 8053612608) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684927125) (lf 1008908577555300392) (lf 12684927125) (lf 12684927125)) (node (lf 6510321693) (lf 103364831576076) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902398014)) (node (node (lf 114909770817677) (lf 123154966773776) (lf 114909770817677) (lf 114909770817677)) (node (lf 1026937276964839618) (lf 138550948364346) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676933) (lf 936845490254381104) (lf 15906676933) (lf 15906676933)) (lf 3178801)) (node (node (lf 86441664369572064459407374) (lf 1080958476085461020) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8707854109071898083468) (lf 139646433427510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 882808892869345328) (lf 139104396091565) (lf 139104396091565)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (node (lf 130304812916909) (lf 131951999451166) (lf 130304812916909) (lf 130304812916909)) (node (lf 1827033) (lf 1540191) (lf 1827033) (lf 1827033)) (lf 8523817079)) (node (node (lf 918828891447050372) (lf 1080987068958376032) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 138001528610987) (lf 113261241024556) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 882808890453426188) (lf 778271) (lf 778271)) (lf 3318163)) (node (node (lf 1243008891726479364) (lf 837748703581650960) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7046995977) (lf 116562057658446) (lf 7046995977) (lf 7046995977)) (node (lf 16577781927) (lf 1062977066146562152) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 319523) (lf 112155286749212) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 1144016568390189114) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 936856487249707076) (lf 132507192090831) (lf 132507192090831)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446953) (lf 1008893184392560670) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 6125057697579801018376) (lf 8120967257) (lf 8120967257)) (lf 8389615723)) (node (node (lf 927820697673220230) (lf 79169132396560) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 69823350956091) (lf 8855274919476792344620) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714698912) (lf 846766899428884494) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178773)) (node (node (lf 10671546503) (lf 9371873810140984098832) (lf 10671546503) (lf 10671546503)) (node (lf 8634004080183119200394) (lf 139654083887216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255283307) (lf 846773497975144484) (lf 8255283307) (lf 8255283307)) (lf 3539273)) (node (node (lf 10847144904496058220550) (lf 113254932676636) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436448785) (lf 116556286296128) (lf 5436448785) (lf 5436448785)) (node (lf 62129856913489) (lf 114362363281476) (lf 62129856913489) (lf 62129856913489)) (lf 3375485))) (node (node (node (lf 5033287691) (lf 8053506083) (lf 5033287691) (lf 5033287691)) (node (lf 11289668611578869858322) (lf 12482723880) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810643) (lf 1044938476770623496) (lf 1810643) (lf 1810643)) (lf 14020088513050675347548)) (node (node (lf 10035389090457605750792) (lf 9297870661063897497616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 21475369022) (lf 12482723894) (lf 21475369022) (lf 21475369022)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 10671579275) (lf 1144001175226662940) (lf 10671579275) (lf 10671579275)) (node (lf 112713566560397) (lf 131948912050230) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 12617826342) (lf 62129722712141) (lf 62129722712141)) (lf 3490133)) (node (node (lf 10994736873683535806474) (lf 1080977167783411740) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132506252353681) (lf 1080977168320561230) (lf 132506252353681) (lf 132506252353681)) (lf 132507191877809) (lf 13087408144))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318145765392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578930204834) (lf 1080980466318344220) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1080987069898653840) (lf 116011094310920) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1085498367919587536)) (node (node (lf 10403045515) (lf 102265520652346) (lf 10403045515) (lf 10403045515)) (node (lf 1089973376418857106) (lf 16107044904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1826971) (lf 114358336749576) (lf 1826971) (lf 1826971)) (lf 139105067180221)) (node (node (lf 114908697059469) (lf 94567664025616) (lf 114908697059469) (lf 114908697059469)) (node (lf 565315) (lf 15033172022) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1062939682751217700) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 51129237020685) (lf 116553870016540) (lf 51129237020685) (lf 51129237020685)) (node (lf 121510062301325) (lf 1080976068271767606) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792233005) (lf 882808892466692138) (lf 68726792233005) (lf 68726792233005)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 86865915412510) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 7527046288075924013086) (lf 103915728511147) (lf 103915728511147)) (node (lf 9002984002601856041108) (lf 1004407181514620964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329300565)) (node (node (lf 81000834017453136196747268) (lf 139651063988288) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11437512780695877238806) (lf 131948912050216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241755165) (lf 846766899294666764) (lf 6241755165) (lf 6241755165)) (lf 1148555360443678942)) (node (node (lf 114910844690577) (lf 837748699420868624) (lf 114910844690577) (lf 114910844690577)) (node (lf 1630279) (lf 15033172032) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 103366039699506) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 8191075032088930599054) (lf 524316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100948774286038799349235726) (lf 102262634971194) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 12617908272) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3228009))) (node (node (node (lf 13221666949) (lf 1335350) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 918821190502891550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2023635) (lf 15571083368) (lf 2023635) (lf 2023635)) (lf 17114783987)) (node (node (lf 43432789811215) (lf 1135039060579942512) (lf 43432789811215) (lf 43432789811215)) (node (lf 9224227824150619963546) (lf 138550008840236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 12617613324) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 14295408787) (lf 79172890787856) (lf 14295408787) (lf 14295408787)) (node (lf 12101532535098593296392) (lf 123159530176596) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 66528037642281) (lf 1099008062188847212) (lf 66528037642281) (lf 66528037642281)) (lf 3506497)) (node (node (lf 1400995) (lf 138546787041308) (lf 1400995) (lf 1400995)) (node (lf 53331750412365) (lf 112158239719488) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 1071971073140834384) (lf 140203773452495) (lf 140203773452495)) (lf 3178869))) (node (node (node (lf 2751602697) (lf 1335416) (lf 2751602697) (lf 2751602697)) (node (lf 11216124835161333661712) (lf 918821193455861790) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 761931) (lf 6494001586253917896712) (lf 761931) (lf 761931)) (lf 17114833147)) (node (node (lf 26939175854093) (lf 79172890492944) (lf 26939175854093) (lf 26939175854093)) (node (lf 69823216705591) (lf 918828890037256236) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 96766553096206) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 1319049) (lf 9372080975723843518480) (lf 1319049) (lf 1319049)) (node (lf 44535388872717) (lf 918836583665713206) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 936852087592583204) (lf 16040960235) (lf 16040960235)) (lf 3490125)) (node (node (lf 22542605918217) (lf 138546787123228) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223377) (lf 1135039055815114816) (lf 6510223377) (lf 6510223377)) (node (lf 62129722499121) (lf 127557308317776) (lf 62129722499121) (lf 62129722499121)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 107213926793244) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 131949449314332) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 14966423564) (lf 1728707) (lf 1728707)) (lf 1085498367650955440)) (node (node (lf 13624500363) (lf 1008913531397734458) (lf 13624500363) (lf 13624500363)) (node (lf 16443220147) (lf 102258474139688) (lf 16443220147) (lf 16443220147)) (node (lf 1663131) (lf 720654015100207116) (lf 1663131) (lf 1663131)) (lf 1139548161054703804)) (node (node (lf 97317584773263) (lf 8855211853688846254096) (lf 97317584773263) (lf 97317584773263)) (node (lf 1630403) (lf 17046683702) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1044926383753330726) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 1279072873654468620) (lf 139646432772124) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 130305886822541) (lf 1080977167783411766) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 12617859114) (lf 139104396091627) (lf 139104396091627)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 1080971123556745246) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 10603642910) (lf 130303739125925) (lf 130303739125925)) (node (lf 679959) (lf 1004407182454145074) (lf 679959) (lf 679959)) (lf 16443662549)) (node (node (lf 95117487743109) (lf 1144026468625399884) (lf 95117487743109) (lf 95117487743109)) (node (lf 11585104751532957909018) (lf 1080977167783411752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 846770197829599244) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)) (node (node (lf 7674638256168252850316) (lf 954842291477331984) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 15503843527) (lf 17046683712) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 129754989854828) (lf 16040927463) (lf 16040927463)) (lf 3309875)) (node (node (lf 8191210140077751713934) (lf 15033171996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912858300559) (lf 9298077849736501100602) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 107763951239216) (lf 1957999) (lf 1957999)) (lf 3309933))) (node (node (node (lf 2617368583) (lf 13087752250) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 7527109338470707314718) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 846753704886501384) (lf 2023575) (lf 2023575)) (lf 1693419988264583272)) (node (node (lf 87420906365063) (lf 1144052856904466556) (lf 87420906365063) (lf 87420906365063)) (node (lf 16980091067) (lf 927836086473244716) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401457348688) (lf 114358605185036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293455)) (node (node (lf 2080563219) (lf 8855355968876922372112) (lf 2080563219) (lf 2080563219)) (node (lf 7181279307) (lf 139652204838996) (lf 7181279307) (lf 7181279307)) (node (lf 131957033582820) (lf 846768000416923684) (lf 131957033582820) (lf 131957033582820)) (lf 3227973)) (node (node (lf 10773348921001831055364) (lf 927843783054671900) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7583965263) (lf 1008919572671742016) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374734) (lf 15570796648) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3408249))) (node (node (node (lf 79174032212100) (lf 16913031292) (lf 79174032212100) (lf 79174032212100)) (node (lf 16107577516) (lf 9371900839435329765406) (lf 16107577516) (lf 16107577516)) (node (lf 1007699) (lf 846770197561163784) (lf 1007699) (lf 1007699)) (lf 17114816755)) (node (node (lf 44533509398543) (lf 86871082516496) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819316894) (lf 8265096202707324796972) (lf 12819316894) (lf 12819316894)) (node (lf 1876131) (lf 104463134605326) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 1269787) (lf 918821190502694940) (lf 1269787) (lf 1269787)) (node (lf 100344237589254090412032012) (lf 1080966172666970166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 12617809956) (lf 16846282987) (lf 16846282987)) (lf 3457359)) (node (node (lf 57727112241161) (lf 1008918473160097820) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595533) (lf 1144052852273938496) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 134155988795496) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 116561319460892) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1144052852273938460) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610133) (lf 14161510560) (lf 64327403610133) (lf 64327403610133)) (lf 9224480056519836713138)) (node (node (lf 15944059559941) (lf 131948912050211) (lf 15944059559941) (lf 15944059559941)) (node (lf 1351829) (lf 131948911968296) (lf 1351829) (lf 1351829)) (node (lf 6510321749) (lf 9002650696090946486284) (lf 6510321749) (lf 6510321749)) (lf 1139544861982818492)) (node (node (lf 97316510998665) (lf 102264245534736) (lf 97316510998665) (lf 97316510998665)) (node (lf 97926681115943859833552900) (lf 123157785346106) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 11409817642) (lf 15638241477) (lf 15638241477)) (lf 3244331)) (node (node (lf 10551960982613777399830) (lf 927836086473162780) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8707800064226900869260) (lf 116556286296118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 127554758180906) (lf 132507057823949) (lf 132507057823949)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 1597480) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 113260301500446) (lf 97318390243469) (lf 97318390243469)) (node (lf 974871) (lf 127557510332520) (lf 974871) (lf 974871)) (lf 16443547861)) (node (node (lf 918813498284261508) (lf 116561319755860) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399583387) (lf 102266124582956) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 7010555458514021908492) (lf 794719) (lf 794719)) (lf 3260675)) (node (node (lf 1220629) (lf 1134986279256506384) (lf 1220629) (lf 1220629)) (node (lf 7047094341) (lf 13691191372) (lf 7047094341) (lf 7047094341)) (node (lf 16577847527) (lf 12751994942) (lf 16577847527) (lf 16577847527)) (lf 3359035)) (node (node (lf 15100813457) (lf 17046683676) (lf 15100813457) (lf 15100813457)) (node (lf 131405532684431) (lf 1080966173204283450) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584177088541573222) (lf 129754184122416) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 13826023502) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446957) (lf 918821190502973470) (lf 62126769446957) (lf 62126769446957)) (node (lf 729173) (lf 792721504474628104) (lf 729173) (lf 729173)) (lf 1693419988130267224)) (node (node (lf 113810124955783) (lf 9663905808) (lf 113810124955783) (lf 113810124955783)) (node (lf 1564735) (lf 1144008871808253996) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 134149814779916) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440913)) (node (node (lf 1302679) (lf 8855364976076177129488) (lf 1302679) (lf 1302679)) (node (lf 15772262603) (lf 139653010145376) (lf 15772262603) (lf 15772262603)) (node (lf 16108036326) (lf 846770199440212004) (lf 16108036326) (lf 16108036326)) (lf 3424585)) (node (node (lf 1026915284114751620) (lf 1135009369000722460) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62127843434513) (lf 1144027563506122816) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 16376103028) (lf 62129856946281) (lf 62129856946281)) (lf 3539321))) (node (node (node (lf 5033271307) (lf 10939269174) (lf 5033271307) (lf 5033271307)) (node (lf 131953275011216) (lf 11543085096) (lf 131953275011216) (lf 131953275011216)) (node (lf 1007643) (lf 96766150443016) (lf 1007643) (lf 1007643)) (lf 16846250171)) (node (node (lf 44533509398537) (lf 7526983229984559317008) (lf 44533509398537) (lf 44533509398537)) (node (lf 17047216286) (lf 1080958476622889004) (lf 17047216286) (lf 17047216286)) (node (lf 1990891) (lf 1044923084413141012) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 2080595979) (lf 1080950779503951900) (lf 2080595979) (lf 2080595979)) (node (lf 100344827939109294114897932) (lf 113254932676662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 8560081975002093977638) (lf 15772246187) (lf 15772246187)) (lf 3391829)) (node (node (lf 57727649128457) (lf 1144026463994478620) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353741) (lf 1135019264605880396) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107185) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 139651063988252) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 1144001175226744862) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 1310815) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329415253)) (node (node (lf 42334217805837) (lf 138549404860480) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443220133) (lf 112155286831144) (lf 16443220133) (lf 16443220133)) (node (lf 6241820749) (lf 1062937482385784844) (lf 6241820749) (lf 6241820749)) (lf 14093884496544365527102)) (node (node (lf 114910844559501) (lf 131951059927056) (lf 114910844559501) (lf 114910844559501)) (node (lf 954875284410613892) (lf 139650460008506) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676901) (lf 1044931881311469616) (lf 15906676901) (lf 15906676901)) (lf 3211569)) (node (node (lf 88521357615255) (lf 94566053412892) (lf 88521357615255) (lf 88521357615255)) (node (lf 1695823) (lf 918836583665762362) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 936852088397889584) (lf 132507057627309) (lf 132507057627309)) (lf 3228003))) (node (node (node (lf 10000375941) (lf 1008900885470511148) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 10604183582) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777863) (lf 1827004) (lf 1777863) (lf 1777863)) (lf 8121147447)) (node (node (lf 918828891648401540) (lf 123158389522528) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816351084699) (lf 116559775957036) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 936852085981970444) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 1243039678052057092) (lf 918813493921579024) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7047094281) (lf 123159127523406) (lf 7047094281) (lf 7047094281)) (node (lf 15503777959) (lf 1071984265401319528) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 352291) (lf 113254932594716) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 927853678659469376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 1044942878306795588) (lf 140203907735783) (lf 140203907735783)) (lf 3441009))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (node (lf 62125695639569) (lf 1080950779504230430) (lf 62125695639569) (lf 62125695639569)) (node (lf 991321) (lf 6493992579054663139336) (lf 991321) (lf 991321)) (lf 8389615675)) (node (node (lf 927828394321764490) (lf 918813493921284112) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35738356211743) (lf 837764096744439852) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976446263456) (lf 846770197963816974) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227925)) (node (node (lf 1319063) (lf 9298113855443775946768) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 16912449656) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 8560081973902582349860) (lf 7315742795) (lf 7315742795)) (lf 3244363)) (node (node (lf 11208507526) (lf 116553870213148) (lf 11208507526) (lf 11208507526)) (node (lf 62128917192781) (lf 1135023662652096576) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 8707908145663846449220) (lf 62129856913457) (lf 62129856913457)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 10939727926) (lf 9597722763) (lf 9597722763)) (node (lf 11289920813158002606098) (lf 524328) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810635) (lf 1062952875280138248) (lf 1810635) (lf 1810635)) (lf 1711436586065756268)) (node (node (lf 10035389090457605734408) (lf 9371657637358869921808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 175926223028272) (lf 524342) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 747687708834709540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 12550660251) (lf 327708) (lf 12550660251) (lf 12550660251)) (node (lf 121510062301381) (lf 8053588022) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930637) (lf 846773498377797674) (lf 68727060930637) (lf 68727060930637)) (lf 3359063)) (node (node (lf 90068884532266470469812234) (lf 113257751363612) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080987069898670284) (lf 1144027563506466894) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507057856721) (lf 79168461365264))))) (node (node (node (node (node (lf 1106053) (lf 1144021517400522768) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 116556286296092) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 696403) (lf 14966390792) (lf 696403) (lf 696403)) (lf 1085498367919587504)) (node (node (lf 11476787339) (lf 107214866481210) (lf 11476787339) (lf 11476787339)) (node (lf 1548467) (lf 983080) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 127552476479496) (lf 2056403) (lf 2056403)) (lf 139104664527069)) (node (node (lf 88520417992841) (lf 774698304369164304) (lf 88520417992841) (lf 88520417992841)) (node (lf 581699) (lf 16107044918) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 11007164452) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 1279038238836817932) (lf 131948911853596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306155323533) (lf 112158239719478) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630956) (lf 936852087995236394) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 107212987432990) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 7600833264370896437278) (lf 97318390292621) (lf 97318390292621)) (node (lf 974937) (lf 14966620196) (lf 974937) (lf 974937)) (lf 13724918087124272316500)) (node (node (lf 81000834017453136398098436) (lf 1080976073842098252) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11437512784544503480342) (lf 138546787123240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369885) (lf 8707601870102859120652) (lf 8389369885) (lf 8389369885)) (lf 1148555360443547838)) (node (node (lf 6493974569610265067656) (lf 79169132609552) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 647239) (lf 16107044928) (lf 647239) (lf 647239)) (node (lf 7449944167) (lf 11946688562) (lf 7449944167) (lf 7449944167)) (lf 3195187)) (node (node (lf 8191210140627843104918) (lf 13690830876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100949364644900102929465358) (lf 1135009369000771642) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368015970476) (lf 7674701315354766327856) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178861))) (node (node (node (lf 13221798021) (lf 548918) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 86869472100382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2023647) (lf 15839518828) (lf 2023647) (lf 2023647)) (lf 17114783975)) (node (node (lf 9961376916589078724614) (lf 138549404860536) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9224218816401005428890) (lf 139649520484396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 7674701295563557027852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293453)) (node (node (lf 1220741) (lf 1134986279256588304) (lf 1220741) (lf 1220741)) (node (lf 12101532535098593280008) (lf 131955623329876) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7584161833) (lf 15839002732) (lf 7584161833) (lf 7584161833)) (lf 3522881)) (node (node (lf 1466531) (lf 139646432886812) (lf 1466531) (lf 1466531)) (node (lf 62127843434573) (lf 1135019264605519936) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 13960183888) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3309941))) (node (node (node (lf 9740061023700435124228) (lf 983107) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91882494649641645356941328) (lf 7822347315643144585246) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1007709) (lf 846767998537875464) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 44531361898509) (lf 1134986279256293392) (lf 44531361898509) (lf 44531361898509)) (node (lf 69823216705567) (lf 8265069181109560524844) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 936852086116188174) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 1777825) (lf 10603446300) (lf 1777825) (lf 1777825)) (node (lf 59928820162573) (lf 927843783054671926) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 1044938478649671716) (lf 16846266603) (lf 16846266603)) (lf 3359055)) (node (node (lf 57727112241189) (lf 139646432968732) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965201) (lf 1144046255204073536) (lf 7583965201) (lf 7583965201)) (node (lf 62129454063665) (lf 129756331606096) (lf 62129454063665) (lf 62129454063665)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1597468) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1135039055815114780) (lf 26941055131685) (lf 26941055131685)) (node (lf 1990867) (lf 1004407180440879124) (lf 1990867) (lf 1990867)) (lf 1085497268139327664)) (node (node (lf 7453250302387237781643) (lf 1135014320964337722) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548453) (lf 4295409704) (lf 1548453) (lf 1548453)) (node (lf 2056347) (lf 846754804666581004) (lf 2056347) (lf 2056347)) (lf 1139548161054572732)) (node (node (lf 114909770817679) (lf 774698308798349328) (lf 114909770817679) (lf 114909770817679)) (node (lf 1663171) (lf 12482773050) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 103365502828586) (lf 6778560549) (lf 6778560549)) (lf 3326247)) (node (node (lf 1279072873654419468) (lf 11543085084) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 130306960629901) (lf 113257751363638) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 8707718980185845383210) (lf 132507057873101) (lf 132507057873101)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 89620801847326) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 102265185058846) (lf 103915460059277) (lf 103915460059277)) (node (lf 778263) (lf 14966734898) (lf 778263) (lf 778263)) (lf 139104664461525)) (node (node (lf 112709673787525) (lf 1008919579315667022) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104751532957843482) (lf 1080987063388209192) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 8707628891700623392780) (lf 14832804045) (lf 14832804045)) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 1008885487811084304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 13893165191) (lf 116561923440716) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 134153036365940) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 10805829777) (lf 16107044892) (lf 10805829777) (lf 10805829777)) (node (lf 131405666967695) (lf 927843785873408058) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574823) (lf 8560226095687728234544) (lf 69826572574823) (lf 69826572574823)) (lf 3342701))) (node (node (node (lf 4764852231) (lf 1335360) (lf 4764852231) (lf 4764852231)) (node (lf 35737416605737) (lf 7822257243650597011486) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002143725928598) (lf 76974940848136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1693419988264583256)) (node (node (lf 113809185431687) (lf 711647907975233552) (lf 113809185431687) (lf 113809185431687)) (node (lf 139100906021037) (lf 954857684640120876) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401457315920) (lf 8707908114877520871436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326223)) (node (node (lf 2080563207) (lf 918813496874467344) (lf 2080563207) (lf 2080563207)) (node (lf 5167996939) (lf 131956428636256) (lf 5167996939) (lf 5167996939)) (node (lf 131957033582820) (lf 8560036937906308562980) (lf 131957033582820) (lf 131957033582820)) (lf 3293509)) (node (node (lf 10773348923200854310916) (lf 954865381221548060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465169) (lf 1080977167783411776) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788341966) (lf 1071986466303623276) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3424633))) (node (node (node (lf 1138699) (lf 17047249022) (lf 1138699) (lf 1138699)) (node (lf 131953275011216) (lf 1080950780041494558) (lf 131953275011216) (lf 131953275011216)) (node (lf 679963) (lf 846773496096096264) (lf 679963) (lf 679963)) (lf 17114816747)) (node (node (lf 26939175837705) (lf 711647909585862672) (lf 26939175837705) (lf 26939175837705)) (node (lf 17047216314) (lf 8855446056262632734764) (lf 17047216314) (lf 17047216314)) (node (lf 1925351) (lf 114358739402766) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 2080612379) (lf 927828389891653660) (lf 2080612379) (lf 2080612379)) (node (lf 100344827885064449117683724) (lf 102262634922038) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 8560172045895129923620) (lf 16040943819) (lf 16040943819)) (lf 3490127)) (node (node (lf 26940786647049) (lf 1080976068271767580) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353743) (lf 8855365009061525962828) (lf 132506252353743) (lf 132506252353743)) (lf 13577312604388730732592) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 123158389325852) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 10603528222) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 12617777247) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 24740957921293) (lf 131948912074816) (lf 24740957921293) (lf 24740957921293)) (node (lf 2007205) (lf 8053506088) (lf 2007205) (lf 2007205)) (node (lf 6510321741) (lf 78074720927756) (lf 6510321741) (lf 6510321741)) (lf 2089087)) (node (node (lf 114908697043081) (lf 9664200720) (lf 114908697043081) (lf 114908697043081)) (node (lf 125908377247941) (lf 131953878499386) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 103365905481776) (lf 15638241445) (lf 15638241445)) (lf 3309867)) (node (node (lf 10551960982613777399822) (lf 954857684640038940) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707854109071898132620) (lf 1144030862041055286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 8560090987698906873904) (lf 132507057823917) (lf 132507057823917)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 131954482479144) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 116558836432926) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038938879508502) (lf 1540179) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1135041812513980628)) (node (node (lf 7527046280383705464964) (lf 1135023667417153620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015911276715) (lf 11543248940) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 8707655913298387664908) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 46731190509587) (lf 1143993478645465104) (lf 46731190509587) (lf 46731190509587)) (node (lf 5436383241) (lf 138552156323916) (lf 5436383241) (lf 5436383241)) (node (lf 16040911047) (lf 13154648132) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 123156108132496) (lf 102258474139676) (lf 123156108132496) (lf 123156108132496)) (node (lf 8781650092566125297862) (lf 9298239979323086733370) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 12617924658) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3342703))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 62125695672337) (lf 927828389891932190) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901717) (lf 103364831543304) (lf 8120901717) (lf 8120901717)) (lf 2056315)) (node (node (lf 711647915559436422) (lf 79168461307920) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35738356244535) (lf 7822257251347178405932) (lf 35738356244535) (lf 35738356244535)) (node (lf 8302034753247350751392) (lf 792721504877281294) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457297)) (node (node (lf 1237127) (lf 927820696129224720) (lf 1237127) (lf 1237127)) (node (lf 13758980235) (lf 16107110512) (lf 13758980235) (lf 13758980235)) (node (lf 16108036324) (lf 8707628904894762926116) (lf 16108036324) (lf 16108036324)) (lf 3457353)) (node (node (lf 1368103) (lf 1144016568389681180) (lf 1368103) (lf 1368103)) (node (lf 6510223437) (lf 1008922871206674496) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946257) (lf 129755123646526) (lf 62129856946257) (lf 62129856946257)) (lf 3187075))) (node (node (node (lf 1812062219) (lf 13086752822) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 94566053412904) (lf 1466419) (lf 1466419)) (node (lf 104576584825608356753915930) (lf 882808890184990728) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 10035389073414974177288) (lf 7600770206279531741200) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 175926223028272) (lf 9372026947921477763116) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 10738630676) (lf 1925315) (lf 1925315)) (lf 3473695)) (node (node (lf 3959676955) (lf 86869471903772) (lf 3959676955) (lf 3959676955)) (node (lf 114912724082885) (lf 116553870213174) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 96768163708966) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424597)) (node (node (lf 1400875) (lf 954876376337989660) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 1144026463994839116) (lf 123709085556881) (lf 123709085556881)) (lf 132507192074449) (lf 139651063988259)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 94568603549726) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406084) (lf 1826976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867109)) (node (node (lf 80999653353768227677749252) (lf 138551552344128) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16443023509) (lf 113254932676648) (lf 16443023509) (lf 16443023509)) (node (lf 8389369941) (lf 10738565132) (lf 8389369941) (lf 8389369941)) (lf 14093884494345342271550)) (node (node (lf 97317584773257) (lf 9664659472) (lf 97317584773257) (lf 97317584773257)) (node (lf 1026932878448541828) (lf 13690830912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 1062946279820984368) (lf 16443547845) (lf 16443547845)) (lf 3244337)) (node (node (lf 88521357615247) (lf 1144008871808172060) (lf 88521357615247) (lf 88521357615247)) (node (lf 61028331806735) (lf 927843783054721082) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 1044938479454978096) (lf 139104127393965) (lf 139104127393965)) (lf 3260771))) (node (node (node (lf 11074117765) (lf 1008913530458210348) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 138549069316126) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023641) (lf 1099000917376532542) (lf 2023641) (lf 2023641)) (lf 7986896951)) (node (node (lf 1171471) (lf 1135030264486920288) (lf 1171471) (lf 1171471)) (node (lf 7010609527555859234970) (lf 123156845821996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1044938477039058956) (lf 1827023) (lf 1827023)) (lf 3514795)) (node (node (lf 10182981046450943836164) (lf 927820693310537744) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12101532535098593296452) (lf 131955220676686) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1908841) (lf 1099005863165591656) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 417827) (lf 116553870131228) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 954875276826345536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 13154877508) (lf 132507192058063) (lf 132507192058063)) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446929) (lf 86869472182302) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272277) (lf 846766899026231304) (lf 15101272277) (lf 15101272277)) (lf 8523833459)) (node (node (lf 927828394321764486) (lf 927820693310242832) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 69823350956087) (lf 9371783753541599313964) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 846773496498749454) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 1237129) (lf 1080943083460100112) (lf 1237129) (lf 1237129)) (node (lf 42336231399437) (lf 17046683768) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 8707655926492527198244) (lf 7315742763) (lf 7315742763)) (lf 3375437)) (node (node (lf 15436406946) (lf 123151745286172) (lf 15436406946) (lf 15436406946)) (node (lf 53331750395921) (lf 1144030862041055296) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 127556503011396) (lf 62129856716849) (lf 62129856716849)) (lf 3416479))) (node (node (node (lf 10403029131) (lf 8053612598) (lf 10403029131) (lf 10403029131)) (node (lf 11289920815357025861650) (lf 13690830888) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2056413) (lf 12617580552) (lf 2056413) (lf 2056413)) (lf 1711436586065756252)) (node (node (lf 79724190736521) (lf 9664004112) (lf 79724190736521) (lf 79724190736521)) (node (lf 175926223028272) (lf 13690830902) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 103365100175396) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 12550627475) (lf 3624206364) (lf 12550627475) (lf 12550627475)) (node (lf 130306155323589) (lf 138546787123254) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 8560081977201117233194) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 102815948431499) (lf 1135020364117164060) (lf 102815948431499) (lf 102815948431499)) (node (lf 1008921229322190992) (lf 1135023662652391508) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507057856689) (lf 79169333936144))))) (node (node (node (node (node (lf 1138821) (lf 107212987154460) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 1135023662652096540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 680003) (lf 87970326142988) (lf 680003) (lf 680003)) (lf 8892402629997261095088)) (node (node (lf 13624270987) (lf 918841538850160698) (lf 13624270987) (lf 13624270987)) (node (lf 1466533) (lf 16912449576) (lf 1466533) (lf 1466533)) (node (lf 1728667) (lf 129751499767816) (lf 1728667) (lf 1728667)) (lf 139104664527037)) (node (node (lf 97316511015049) (lf 6862963493724590800912) (lf 97316511015049) (lf 97316511015049)) (node (lf 614467) (lf 983094) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 103365234393126) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 8053391388) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130306960629957) (lf 1135019264605519926) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 1044938479052324906) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 918841536971112478) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 8855211861385427648542) (lf 130304007577771) (lf 130304007577771)) (node (lf 729111) (lf 14966636582) (lf 729111) (lf 729111)) (lf 13724936101522781798484)) (node (node (lf 95117487743115) (lf 112161125761100) (lf 95117487743115) (lf 95117487743115)) (node (lf 1531963) (lf 139646432968744) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 90169349013516) (lf 15101305045) (lf 15101305045)) (lf 1148555359906676926)) (node (node (lf 7674566190327676371080) (lf 918813493921497104) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 843847) (lf 983104) (lf 843847) (lf 843847)) (node (lf 7047274535) (lf 104466222415934) (lf 7047274535) (lf 7047274535)) (lf 3227955)) (node (node (lf 8191210140627843104910) (lf 13825064988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100949364644900102929432590) (lf 1144016568389730362) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298226494919463764140) (lf 104465416306736) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195245))) (node (node (node (lf 1006706695) (lf 1597494) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 1134993975837900830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2023623) (lf 16376389748) (lf 2023623) (lf 2023623)) (lf 139654554599654)) (node (node (lf 9961593089371192508422) (lf 138551552344184) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9224227823600260169882) (lf 837764092583657516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 104463000387596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326221)) (node (node (lf 14295408773) (lf 1143993478645547024) (lf 14295408773) (lf 14295408773)) (node (lf 1663051) (lf 14228062292) (lf 1663051) (lf 1663051)) (node (lf 8121032745) (lf 16375873652) (lf 8121032745) (lf 8121032745)) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 102258876825628) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535523155985) (lf 1144026463994478656) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144046262788374758) (lf 1062977068025610344) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3252619))) (node (node (node (lf 9731907719) (lf 1597560) (lf 9731907719) (lf 9731907719)) (node (lf 132503030833297) (lf 927828392710619166) (lf 132503030833297) (lf 132503030833297)) (node (lf 761883) (lf 8560036922513145774088) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 26939175854089) (lf 1143993478645252112) (lf 26939175854089) (lf 26939175854089)) (node (lf 69823216672799) (lf 927836089292013612) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 1062952875682791438) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 1777801) (lf 837756396002066460) (lf 1777801) (lf 1777801)) (node (lf 59928551661581) (lf 954865381221548086) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1062952877159186468) (lf 15906726091) (lf 15906726091)) (lf 3408207)) (node (node (lf 26940786663433) (lf 927853678659469340) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192721) (lf 138546787582016) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 130855843250256) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 107214866432028) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 1144046255204073500) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 14966489108) (lf 1728659) (lf 1728659)) (lf 7852679219)) (node (node (lf 1155085) (lf 113254932676643) (lf 1155085) (lf 1155085)) (node (lf 1548437) (lf 112155286749224) (lf 1548437) (lf 1548437)) (node (lf 9224371956932425629850) (lf 7010402336126691033100) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1139548160517701820)) (node (node (lf 114910844559503) (lf 9371720687753653223440) (lf 114910844559503) (lf 114910844559503)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 855777398426681386) (lf 15906709733) (lf 15906709733)) (lf 3162411)) (node (node (lf 1302559) (lf 94561624227868) (lf 1302559) (lf 1302559)) (node (lf 8707854109071898132676) (lf 1135020364117164086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 104465013653546) (lf 139104127639725) (lf 139104127639725)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 107212987891742) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 10603724830) (lf 130303739125901) (lf 130303739125901)) (node (lf 974919) (lf 116011631607876) (lf 974919) (lf 974919)) (lf 16980549861)) (node (node (lf 112711552868493) (lf 1008922877850550356) (lf 112711552868493) (lf 112711552868493)) (node (lf 94905178124557991190806554) (lf 1144046255204073512) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353237) (lf 93467883945996) (lf 16980353237) (lf 16980353237)) (lf 3227907)) (node (node (lf 3422724115) (lf 1080943082922754064) (lf 3422724115) (lf 3422724115)) (node (lf 5436399685) (lf 123158993305676) (lf 5436399685) (lf 5436399685)) (node (lf 15638257863) (lf 1540256) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 15100813471) (lf 983068) (lf 15100813471) (lf 15100813471)) (node (lf 113813078204559) (lf 9371873833230728282170) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 114361021104176) (lf 69826572574799) (lf 69826572574799)) (lf 3162479))) (node (node (node (lf 2617434119) (lf 1597504) (lf 2617434119) (lf 2617434119)) (node (lf 26941055115281) (lf 8855274911780210950174) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777753) (lf 720654014831771656) (lf 1777753) (lf 1777753)) (lf 13872496543863466164312)) (node (node (lf 113810124972175) (lf 79167521783824) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091053) (lf 1008900880973873196) (lf 16980091053) (lf 16980091053)) (node (lf 123709890896033) (lf 127552744914956) (lf 123709890896033) (lf 123709890896033)) (lf 3375377)) (node (node (lf 3691241495) (lf 9298077826646756917264) (lf 3691241495) (lf 3691241495)) (node (lf 99740291179273090748661770) (lf 15033368672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 91270471270436) (lf 131957033582820) (lf 131957033582820)) (lf 3375433)) (node (node (lf 11611185285) (lf 1080966172666970140) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192783) (lf 113257751363648) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983758) (lf 15839232108) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3449251))) (node (node (node (lf 1006739467) (lf 102265520603190) (lf 1006739467) (lf 1006739467)) (node (lf 131953275011216) (lf 9372026940224896368670) (lf 131953275011216) (lf 131953275011216)) (node (lf 1007691) (lf 7010555456314998652936) (lf 1007691) (lf 1007691)) (lf 17114816699)) (node (node (lf 44531361882121) (lf 6862900443329807499280) (lf 44531361882121) (lf 44531361882121)) (node (lf 139650796044446) (lf 1008900882584829996) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990887) (lf 127552879132686) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 3959660571) (lf 954849988058529820) (lf 3959660571) (lf 3959660571)) (node (lf 100344827939109294114947084) (lf 1144016568389681206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 114360215797796) (lf 16040943787) (lf 16040943787)) (lf 3539279)) (node (node (lf 57727649128485) (lf 112158239719452) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085573265) (lf 9298086866831360507980) (lf 123709085573265) (lf 123709085573265)) (lf 132507192107241) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 131954482479132) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 86865042800670) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 14966816928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727597867123)) (node (node (lf 42333143965709) (lf 8053588003) (lf 42333143965709) (lf 42333143965709)) (node (lf 2007189) (lf 139646432886824) (lf 2007189) (lf 2007189)) (node (lf 8389402717) (lf 792721504743063564) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902529118)) (node (node (lf 97317584773261) (lf 116557896908816) (lf 97317584773261) (lf 97317584773261)) (node (lf 117111747289221) (lf 12483231802) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 855780696961564720) (lf 16443613413) (lf 16443613413)) (lf 3326251)) (node (node (lf 10551960982613777367054) (lf 1008900880973791260) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8707854107422429315212) (lf 138546787582006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 855787295105073200) (lf 139104396091597) (lf 139104396091597)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 13087211560) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 123155906297886) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777875) (lf 1728700) (lf 1777875) (lf 1777875)) (lf 2023543)) (node (node (lf 918828891648401546) (lf 1144030866671910996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015911211163) (lf 112161729380396) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 96766418878476) (lf 1040479) (lf 1040479)) (lf 3293443)) (node (node (lf 46731190509573) (lf 837748699823554576) (lf 46731190509573) (lf 46731190509573)) (node (lf 7047159877) (lf 139651667968076) (lf 7047159877) (lf 7047159877)) (node (lf 16040911015) (lf 13959954512) (lf 16040911015) (lf 16040911015)) (lf 3522875)) (node (node (lf 303139) (lf 4295409692) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 9372026955618059157562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 12752224318) (lf 140203907735787) (lf 140203907735787)) (lf 3375473))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (node (lf 35737416572945) (lf 954849988058808350) (lf 35737416572945) (lf 35737416572945)) (node (lf 794713) (lf 1044923083607834632) (lf 794713) (lf 794713)) (lf 8523849851)) (node (node (lf 7600770206283894702214) (lf 837748699420655632) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35738356244511) (lf 8264979109117012951084) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764448) (lf 10738581518) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522833)) (node (node (lf 10671546515) (lf 9298086833846011674640) (lf 10671546515) (lf 10671546515)) (node (lf 15772278987) (lf 138554572243056) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 93469494558756) (lf 7449976939) (lf 7449976939)) (lf 3490121)) (node (node (lf 10847144912192706764834) (lf 112155286831132) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7583965261) (lf 1080980466318344256) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946225) (lf 8560226106682844512324) (lf 62129856946225) (lf 62129856946225)) (lf 3219847))) (node (node (node (lf 2885804043) (lf 113260637044790) (lf 2885804043) (lf 2885804043)) (node (lf 63225878470707) (lf 442408) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827037) (lf 936852085713534984) (lf 1827037) (lf 1827037)) (lf 68727732084845)) (node (node (lf 10035389090457605750796) (lf 711647914015047696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 175926223028272) (lf 1144008871808794668) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925283) (lf 12617678868) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 10671579283) (lf 1134993975837704220) (lf 10671579283) (lf 10671579283)) (node (lf 130305886871749) (lf 123151745286198) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1044938478783889446) (lf 1941613) (lf 1941613)) (lf 3473749)) (node (node (lf 10994520700901422022666) (lf 1008919572671741980) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 132505178579089) (lf 8855392031758801862734) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074417) (lf 10939924496)))) (node (node (node (node (lf 872488965) (lf 86865713848350) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 6862963501421172195358) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 116011094540324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093)) (node (node (lf 81000833945388945089052676) (lf 139646432968739) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098981675118133396) (lf 116553870213160) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6241820701) (lf 6272631652368769122316) (lf 6241820701) (lf 6241820701)) (lf 115457101795695841518534718)) (node (node (lf 114909770817673) (lf 138548129792016) (lf 114909770817673) (lf 114909770817673)) (node (lf 1026937276495052932) (lf 13825065024) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 1071953479075741744) (lf 16443547813) (lf 16443547813)) (lf 3309873)) (node (node (lf 105014166282395) (lf 442396) (lf 105014166282395) (lf 105014166282395)) (node (lf 61028197556239) (lf 954865381221597242) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368016167116) (lf 1062952877964492848) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 107213927415852) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 139648580960286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777815) (lf 14161526846) (lf 1777815) (lf 1777815)) (lf 8523800679)) (node (node (lf 17043571204107) (lf 131952335061104) (lf 17043571204107) (lf 17043571204107)) (node (lf 9224227824150620029098) (lf 131952938975276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089183) (lf 1062952875548573708) (lf 2089183) (lf 2089183)) (lf 3227913)) (node (node (lf 1220755) (lf 1008885487811166224) (lf 1220755) (lf 1220755)) (node (lf 12101460473105837752328) (lf 13825409102) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 66527500754985) (lf 15570567272) (lf 66527500754985) (lf 66527500754985)) (lf 3440961)) (node (node (lf 1351843) (lf 123151745204252) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 1008918473160097856) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 1044949475376562256) (lf 140203907735759) (lf 140203907735759)) (lf 3482023))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333661736) (lf 1134993975837982750) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777877) (lf 8560027915313891016712) (lf 1777877) (lf 1777877)) (lf 8523833451)) (node (node (lf 1187857) (lf 1008885487810871312) (lf 1187857) (lf 1187857)) (node (lf 69823350956063) (lf 7600977387255553949740) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 7010555459613533536270) (lf 876647) (lf 876647)) (lf 3293461)) (node (node (lf 10805747849) (lf 9372026932528314974224) (lf 10805747849) (lf 10805747849)) (node (lf 59928551710733) (lf 139654889193596) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255299691) (lf 96768029491236) (lf 8255299691) (lf 8255299691)) (lf 3391821)) (node (node (lf 126455045701766) (lf 131948912050204) (lf 126455045701766) (lf 126455045701766)) (node (lf 62127843418129) (lf 1080987063388209216) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 129755526299716) (lf 62129722695761) (lf 62129722695761)) (lf 3441021))) (node (node (node (lf 11476770955) (lf 13087211574) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 14227767336) (lf 12550824083) (lf 12550824083)) (node (lf 1810587) (lf 104462731952136) (lf 1810587) (lf 1810587)) (lf 1711436586065690716)) (node (node (lf 88520417992845) (lf 79169132494864) (lf 88520417992845) (lf 88520417992845)) (node (lf 21475369008) (lf 13825065014) (lf 21475369008) (lf 21475369008)) (node (lf 7315726437) (lf 855774099891798052) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 12550627467) (lf 4295295004) (lf 12550627467) (lf 12550627467)) (node (lf 114912724033677) (lf 139646432968758) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722466349) (lf 8707655929791062081578) (lf 62129722466349) (lf 62129722466349)) (lf 3490135)) (node (node (lf 129205167038635) (lf 1144027563506122780) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080978823360118928) (lf 1135039055815180400) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507057660081) (lf 107212047908880))))))
set_option maxRecDepth 524288 in
private def p26822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c9625984970cae3c927a6c6e303153d2e3ee87ca9e931bac3ca87e29c0b38140c94f2b897e3caa7a3c5410bd53d1631c82d91d813d0e37b81929e830eb406d4e999d320bea79fc45f1de53cf625d8f229e7738543e5406780d2019c00e4f398c723aca753c4b308b2125c75347358fba1cd279bc4050622105a396c7e90e593cd6192877b8fd21dec21a4f338c86191427d4e9b85b63a6c7774ecf9d9e0bf2761c4731d85108622f84208e8b1d1c3a24f318fde1dae3df876a9e5f165c1fb83949e5b0204238818a9e57198c3524e6f8c6239ba783c4b905ce3c1a794c45909321322793c4b30c7619841718f258d323b342644f2387f21362790c2d505f137e626082e91bf13c7e0a484209e3b116c78dc5410ca1131622b83e109893c66206848e9e2f14c42a74f1587e20eea789c42f06853c4625483f309a53a4e74987e69e0f195c7838df09e1f115c1f184c69e1b1fa43f38ec49db71cec3a187e90f2a1bbc3c98edb032539ce2048e728df31d1c37c4f0b89520fd426a4f098f9e1cba783ce031d853c1674d81929e071f743ed867e9e03195c75f4eff8cc23afa77ec73b0e861fa43ca86ef0f26064c23384c89d7f0b7475f8ec49d333a643f34efb8e760bda77cc2d11a5d3b5e76b86ee9def19b433584fa9d5f103433586128def1bdc75782fa9deb12fc33782e90d553bce20484ad08413bc620484209ddf053c75c4eed892e12cc39d878b0fb20bec26585e30cfd3bae28785a09dd3023c0c54ee78316023c092441d88121072772c7950f253b8e76884c89dc305bc0c44edf89561a32731c52b0a1e398a76ec09719853b6e21384c89d5710147554ed98cb619f22ddc5b70b7613ea756c4b71d593b5e3f4878a9d5b13243c587e90dde1f9c7564ed582f203240d14ed39be63b4617c8ecf8f263abe3ca87428ee73abc3b94ecd8f163b2e3f487e69d9319a4763c4b10b2e1a3a762c4b70c820b7434c4ec3896e190417386989d831a6475fc7e70fd21cec17c4ebd9c1e19f275dc7dd0fb53ae625c82d702ea064a75bc78d1be53ad63b987518fba1d423bac7cf0ee93ace25b86571d2e1a64758c7db1d5f1f743f54ead832610cc34c4eab88361dd43e786e703113aa629586a29d4f19f42648e0f9c1e1f6a752c7431bee3a8e3ca86f68dcb1f743724ea18956135a74fc7930f2a1f4274ec2db1bf63a6e17c86ef1d331fa439d4e978cae19f274ac6ef1d271fa43714e9182a637e22d4c4bb0b513a3e0bc81a4839300c40e4453b80fe38e229cc53b0a721132746c56f0b8d3a2e27b84ed00aa077a744c07f01613a1e39186fa8a9b143c2a64e858a261542741c50f0b453a060e1807f045a081a73fc56900fe08bc103470b8e161bf2343c6870a2e169a05dc089091d02de05b8007017539f62b482029cf7158473a4e798a621eb23aac43b087a1d5273bc52b0b8d39d603b81f88e031b743d987009ce7129c2104e71810a0812737c4af0d1939b600280d48e9b1e243a64e6b8e0e1bea734c55d0b1116162e985849ccf01c40514e6580de038c04e4e638bde153a3d1c7c70f45398638986b11c691ab635680029cbf05f41604e5d8a36168272dc571091d39661818509082a0c4a3e2c38706ee123a391c7d50e45189e2448394827b189c09e86b90f891c9e39387c70e2516162ab85250b0a13843d287d50f311a2e345847d0d250c8618483208f4f1c2c3d347ad80ae077a385c7d70e351aee35d87ac8e0f1f5438346b18d621c2a72bc7170f43138435d87a08acf167c2b2c5650ace123a72ac25f1ca71c1c3ea871883ef01c410781f68e131c24388c7d70e210e660df8e5303a6138c27283989ca7001400381df09da0812728c56904091ca609782788d6b1ad43944e4f8e1e1b02726c309008a148418e4e4b86120114290831e8dbf04ec35cc6b90dbd1c3e3ea870e9c9315a42d147258e121f5c392439983be003c1024393873211ec1c94e4786aa0e52722c0a31c871eac362c7890d891d2e3e3874a9c8306fc022852103a538fe3d486ff8f8e1bfa71ec507005a073271dc5730116081a3cdc6b10f36138271cc56f040938de38787d50f4916a6253845d09a916962d284e50b5138d60dd804b03b138ce3678e318fd21bba717c5130a9538b628c868881bb10d437987cf0ef9036e06d800f01b92fb65f68e2d07ae0f044a94bed87ca0f641e68bec9bc30f5c2a08de09c5b25241e5894a9c57012429381d894eb151453a4e298c721944713c2fd1c4b1f343e7873e8eab12ec26886a309120ed22aac7bf0ea9154e2aa84e30aa5388e25d840908ba113262fc1e903c2317a710c4bb07d20d441db4e1f80fe08940584e1d8ade172270dc571040919c6339867109f5386670081ab0adb05e400e456b8ada15ac2474e178f1a38563ee87729c271dd43e786e69c231b94707c7dd0f191db61a4836a8d7b1af43b6442d886610b434c4e0d8cde1a9a705c6690d2138261a8838e8b9b15bc10445cb8b9a13b42e54e07897205d433081951c0b1a64701c6f70f2a1fc215fc16f05550ace1598089040d0af615f848d057938060ab8177035537fe288854a9bfb09741ef809701ed37ee25c816d1bed37e60bd81a49bef0b6c6f84df58bb217546e34df38966114424984c89be3053c0c94081892a0f741b5407d80fa02042474def836e07226f6c03b0165) (q (ReplayFast.packedGroup 6 0x14542a7464f9e76193a485c0c901960072483c1531bf1132625984c8920b18ec32648e98cb63a9a3c9c7db0cf91cbe25483e9071d199e25d81af1d21113e3e5864885eb1cbc55a8a7305ea113c230866715de2bb42a1825905fe1cfc3e787cd1f462b3a333ca730966126433382591eba1322377c3e10bd5199e5798f6310790bd655a890702de1cbc3338793097e29cc4828259157a12ac75081af11d20b5c17a873b0fd21bbc75c84271582150c7bf4905956a1cbc3338793097e2bcc4828aec920f289455a872f0cce1e4c25f8adb15ae241675081b304e6242a3c9ca73093212cc7b1883d15e60bfc3a187950f26131241ec4b31ebd199e55a8a2514e620f43338461143d199e55a866702de20f43978a7315e2241457b8af504b2150c22d82ff0e7e1f3c3e68fa315a524162a9866105b22ba476084331e0a28a40d78ade8ccf1cbc55a8a2514e62b6c56c8add04b2150c78f8ad508aa38a416e8ac68ccb199c33284fa907b2ad4261872f144a29cc48384b308b23ca43c987950e861f4441e890505fe096457a483d95b22b742a186390ca11d4e3e7875290771644486472f94e6289455a872f15962b44331843d08721a8c2df85ab089e118422f8aef107620f45758ae50a8e12d41928ae315c20f041a4831107423e7419e4ae38cc612c47c746ed8e8e1bb2565c44f08c23ecc50f490f89563c8a486c58b09f5241e5778adb15ee241633082d91dc61094760472f921e12fc55a8a2514e637c42558ea109a63ddc0d983ed07e623a425c816d0e5e2b6c4868ae715c60b5c719472f82da12e41df854708b63ed431b8fb70e5e3a945658fa512091cbe12b8907121224141928eef029e1bbc37987e90f9e1d3c397834303ce0a927dbc2db15613ed633184bf05d61a926f8ca73144a2ad46f88abc9f1f165c3448f458c5218bc2dd490f94e6289455a8df1121d2ba625b8ae8943f2bc456b490f94e6289455a8a1f02de2bc425d84ab09a63ddc1df83f907da0fcc47484b905ae3e3c25c890f15d319847a2490f921e2ba412b8fa581863e4a50fcadb15ba2b5c50f854708b612ec25584d305be38a41fc8257120d2bc65778af10a8e116c31c866105b23d5e32887c90fcf1fa425b87e70d313c5625d8ea0943f2b5c7bb8a1e9be33ed4568c6630966115c7dd86371eae3edc0b784b315a20b5478a8a291be21bbc3f4878b1f4a3ee278ac49909660be43a187950f263c3c7dc8f1512193eee25f86a50d460b4c2df8ed11f73115c24c84b31e52131c1e48ae69f6f115c2598adb1e52151c3c987950fa23e8c5634fb588ae3ece7d98ac51dc7126425982d91dc53ece22b84b315b62b7479485471f6318e47d7ce9f0ca13eb633084b705c6190434c4fab893219847d4c16f05ca3ab67568fa7884e10947024f23897606c47914f9380c63e4a7d2c4bf0b7e0bac3534fa38c7619427d0c54700c60c441a24f9f88be3c7a78ac4c10b7e033c35184471e293e763b2874e9f3702b400e4419880a10627ccc09703153e5e0b68f429f13018c07d4ea59d4a0bd27a1c4b91e853dfe25c82fd0e761cfc3f487cf0dde1f340c984330ca13de6372873c95bf29cc579825914ea09ac68d4a259efe118425584bb09a6135c0d98a25156a05b425c8a7315be3de47c48ad11bee0b6c37b4f899efe118425d84ab09ae06cc2698adf04e62ad4485ca731ef2154c7c4890b0a8e018c7cac16318e13e262a18db095bf0efc5128ab51efe12e453983ed07e62b7c4868ae715c6095c061832506923e247b84adf944a2ad4539890304ae018c56f87e90dde37ec56580c31f273dbc07c86d38ea61f3c3694adf80c61d3c3678f6f01f6025c56f4f918a8a36c27c7c90d15ce2b8c719c257018606547198f709f1b151c7144f8b864a0d0a7c4c3a31f0f1d943674f8584b636c2755c49f1d553e0e12c82fc9f030c4419e4f7f9efe2af235bc0030f121ada7bfcf7f15813c7e3188f1e9c73070c71c4421881212bc2104f7f944a2ad425c8f290f161fa43778dfb15612b26482809715913df609981889ef712e41738df09ec311240b44a278dca1b42512cf611eee28723bcc7950ef128862a98d3e91d328a451084bb14e6118426b84d3036623a412b8a25144e09cc2a185531b6128961df83ed07e6289451180631ede025c3ac80fb0daf1d1c36b47658fd21d927bcc25904ae242a7bbc4ab1eeb12ec0d7846109ad39460e18e509ec30b2c7b04f7388e611940c44f71812e0f1c07b4f6f8a8e116c0318325079a0d0a7b6c03f01613dae3a282fe9ed30b7417c4f5b89663d6a3dec7bf0f793d9e25885970d113d9625886889ec33d847b28a1c9eb312cc7ac4f658cd20ba40bd82c10586071425f817b05d2054c0d58085040a15bc7064f61958a2ad47b08a1c9ec7096455f4f619ec2130474881ad14e609a455882dd1206095c6cb4f61957a05ec3348f609e3f10242578f1e9ec312641698a731ec212dc481825705fa1d0c3ca87931e1d3d860a984c1035a068c0678ab10c82126455c82f9096e1cec3a187e90f2a1f9c3c9869d099616bc1e18abf1d8e2ada7afcf291ebb1e4c3ca874305fd3d6e7688f289eb33b3c7944f579e521e4c3ca87d10a8e1942782c4b91e093d2e2048f1e8fb73d2c3ed4f559d761cf2702c4b71c093d4e79d864c9d8312dc7604f51895e1a427a7c351091d) (ReplayFast.packedGroup 6 0x18fc72b47498f061d2272ec5691cb941267e783a6a08f11ec269504580fe0812821cfb70f154106186848ea07f3b946f9503d80c603e281dc493098d40e62df83b49c07380c34e5037889606aa81ac57301160812784c7311e123a8c761c7ed1d8540ce31c864ca063139410242c18cde0b027f5c0c31fd60e92817c0c301e940b60618190a05715ec4c845c383a600140ef45c18b86170427d50298a320c72813c17901a2068a812c54108b618e41a483250b5e0e8480e87689ef705b47bd502382da064a747c14f1d1d40860618f289ddf126c3b68eef082d193e3278416a03f196c3bf4fbd8ed21fb47de501d8f0e1942359c6b30fa1406e3ad87eca0331b8c71887651fe33fc40c850179ee2175c1b7473785561cdc3f250158fa2404e77284c8a023165c2c8831ca01f01ec058500d8f0e1932805c46f06dd40263c387531c7506260b68188a00f3b94265458b8b22162a802c43d089605a2801c03f0635400624583949fff0c9470c4ffd863e14641ca4ffb8a8e3e8a7fcc66905961a42704c3eb1c113fde2ad877e9feb190476a4ff38a420c827f8c43107453fbe1e18e189c370b840ba8e1a9fdb16bc1d383a508623fae23881909fd30b4c2d586aa9fcf158c2d14fe5861e185420e4fe38dca061a7f0c0c30f69106e7a9841a9fbf00fc18e4fdd87423cc434b4fdb8ea60cfa7ecc08f072d3f5e1b78fd58ec21ba2747c1751d1d3f4e1748fd18cde1a927e7c76b0de93f36332848e9f97195c34b4fc9886619327e3c03900660e4a7e2c38f007e0c7a7b6c07b1ed93f0e25186e50ebe061c7e0c47106d53efe01d80b09f7b0e847ddc46f0d2d3ee623986989f6f38c47658ec39d863dea3f4c45d0fd10d5e1ab85b907693ece32b8fa58c721a5a7d0c3310c913e4e0bd81aa9f1f14446ff84ef0c693dfe1a28eb59d6a105a7b1c0851c711f7637987690fb93d7e330856b8c721a621d8c56b07620d6279dc3111e213c9631c8f249e530c941d14f2780720c6a78fc6570cf13c46249861f1be6385e70b84169e1f1264264816d0f163c2e71881909dfb3b342644eef8ec21dda771c78d098d1af623a87f08bcf0e842f386bd0f811d4619e875106d13aa675486aa9dc3055c00e4edb8c723b5632b86989d5f068c0bd82ec9d5316ac1d34ea58a3a0c72750cf3b082d3a461a883b49d1f19841708e048e1737bc38582649cff11c41d14e7d82ae04c273dc56b0b9139e633186a68d6f1adc3c04e758a260c72738c4a51db138ee71d86489cb31ab436c4e3d9d3e133271dc42f067938ce21786509c57198c3514e1986920e82703c0430639317e2d783a095bb144c18c4035806a00e420f4adb8266108a3f4c4a709a51f7625a8ada8faf0f347c947d589663bf23e7c4b31db51f362608e188f8f114c56e47bf88b23c9a3dac2e51c0d1ece2598f0e839314340e447af894a3a5a3cfc4b31e511e760e18e7c8f3306e473a479583ce317a394c1bd0e511e260f58e2a83ef06ec0fb4747836e38f20cac4b90329133625984cc84f706f413d427d837a09f213cc1bd04f107660dc81d883af06e40eb41f9837607e20fdc1bb03f50c4e1818312839b06dc0e643a3896a0e8a20dc4050835105e2028416899712cc2654699896e1a620ccc4b90331064625c8190832f12e40cb469b896e1a6a34bc4b70d2d1a7e25b869e875312d41d443a7896a0e9a1d0c4b507410e9625a83a4839706dc0e541c7836e071a39bc7470e6d11d63ca84748d671e5435946eb8f2a1baa3abc7950ead1abe3e386ae8db71f1c36d46bf8f8e1afa37ec7d70df91d863df87608dab1efc36a475b8f9e1d6a3c3c7cf0f991df63ee877c8ebf1f743af477f8fd21dfa399c7e90e651ce639c87b48d971e2436546dd8f661b723c1c7d50f051ab63ea86ac8f0b1f543d746c98faa1b22270c79d09c11e0e3cc84e08f031e7c27044758f0e11d23bfc78308e91df63c28474886b1e0421a475b8efa10d2359c77f08690d3e3ad834e80071acc00146af8d5e000a262c4b30989386e0a781938972064a263c4b3098d38360a981a48d3b12dc34e4df7897237da56bc4bf15ad380625d8f0a9bf313047474df189823a4257bc4bf1d412bd60178e5895e306ec73d4aef838639c23d6c1c10f5914ee0e1853a95db14dc70e46138386386a2e6c4bf1c19103e0e185cc86330c2418c431f86120c7a206c40d0c250ace0e182b28263103c09841d3837e074a100c1c30401136625d84d889af12ec26b44d589761352269c4bb09a5077e0e081de83bb07040ee41db8382076a20fc409083d108e204842286b30c341ac431b86120c6a18ec30906390ede25e83b689b712ec26d420983860822101c1c30405081e0e18206840b070c10243b9897a0ee21dac4bd07690eee25e83ba877b12f41de46ab897e1aaa351c4bf0d451a9e25f86a68507071414141a9898206a20d1c4c10345069626081a4834f13040d346a5897e1a92354c4bf0d512bae3218eae95cf070c73f4ae5838239e2571c1c31c750e66110839895c313047004adf82a205a256ec3d91f4106ae26081aa95b7064423883a295b30d441ca4ad78c8a3aa22c5c58b1e651a4e2c8862f0d252b562608ed495a30c3c2bb8392959f12947704acb82da3c1a563c7e30ec71e543b14a298ef21f8a512c4bb1e21287e192876d067e1d463a8875e921b))) (q (q (ReplayFast.packedGroup 6 0x7c620840d143230ec222c28d051e0a141488c25181e30b4623860f025e142c13e8e870395103662091411876058c6028c0b09061204222828d050a0a44612840d058e457c50d821f1889286e2b481c303e2078c6218c270a62143c50d515f981600a46208c3b051e0a141488c0f185a311c097860f0a16073437d872304fa0b5413d46db8db61c4a8aec51522b700dc0e9515989da168a89fc6c9018d30f614a868c985718041394c29a27e0732611cc29183a30940b181ed180930361888a5688ef1bec3878af0887315740fc4413898212fc61d82c905e20b3c105828d051e0a14148914108ee10e477884bf0982308c61e8c0d1856142c016860f025e073437d872304f609f42098eff147e3a744d94413897e12ec2608b2116522c8c5958a2f093a104c78d45378a6e07728abc5af134d454602b81daa283450425f84c122a22caa8aaca2f163e030c48a51538aae161a8a8d14f145e0b74515514f85be0b9c57d514d80aa077a8a5c05503b5452602a91478a62077a891c6ff22453a3e3208e8ea28b39ac89551418982450416f914385ba0b645205141897e130451f82db161544fe84b809ca27b12fc26082f29437077c00a84fa943312fc2608a1b14320b945534a1b897e130416b82d9143544ee5868a2f05ca2caa7d4c4a50cb63ea2894c049225144e602a91378a6e077a89ac07703f144ce06f80daa26315840fc512f81e60982896c0df016544ae02591298a520762893c04b0a4e0762892c085081d40ee228903aa24700a40e3512188c2135a88fc20d223b008c6f7511b8ad2089c57751199c7e161a88bc0291bdd445602585271ca7098472981d889bb137426f8586a2271184700c1b31c01444619283c90745434e01980fd21a5443e2b1859ea21b16f419583b49f9b12c47e6510b8a2600e418f502f878e40ba884c4570792131a863c457218d441e22b84cc8b0b13fc2c2510580ae4322804c45b0a824022034c45f00d2051c0b4510389323b44264510188ae0f8482d50ff9962356410f8d9ea1fb00e473a50fb8ad2146c11585a29a83350468f85e11a7543e6114803d017143de1f485c88faf030c3eb4e6d8f7a1e42631c5190a3a1a2a4c2c5411309316e62d8c5983de07a40f98c5898b7316c0f881e518c535267368da298b7352462d4e6d9ad608646614d0b9cda02ca680cd871aca08346ce4c5798ae342c0f18d0094eb29cc2a38a7515e543a68748d6aa1eb358c1098cbaa1e7048c697505d851236d2438c87120ba32ac10a8ca2a0bb085c82e4871997e359c1098d8890df21bc4388f328107067404180d4a1e3150445d40138026005479950ef8a36074a456c8ad07c20f5445248ad91720f2c4564ac99592263a876c6d70f2d03ee04b80faa1d70fa426950e99986084c6c550e78a82372a872c09b012a249a82ec21f1aa538b682e86f09b1b08746c6462d895e18b4716841ca1c738440c54ee38dca3b8a159cae30ade0acc2474e9f9d3e1942870c56f040535260f58d489f5f11642a18faf0991437e03e890b01614376005800d1e65063629b87ac830b0614233818ca1b712bc2c8862d0d11436635386a90c8a3bda86bc495098d435601f90d380f602ca796c78d0ebe1b9424c8f2ca1a301fc05950cf87fa433630683ad0c09432e0208045083d43260ef86450a6e1aaa839c2d30b561732821c14f0c76116417390731e37410c2644daf9b5e046465b4e3d88b20f8471e8f1a854706e40de82a2a18f125c26344698dea1dac37984b901860c943ad846907453f8e378809709463f8a862c3250eb5430e22e84a709ad0e8623783a0a1831e1c78e50bf9d961a5a701c2e71c063dea85ec09707b203d285dc4ed0a95242e01d803f083d15b62a08de8834f42c448590b10352069c0ac856ca1733ccc35450b780f6036285ac489071d42ce0bd81a6a16305dc0ab81a49cfb05dc73e50af8c9a1f6c34050ad8962167434750ab86920e92854c5990d1d429e80686f29dc305647704c5f87ae0d241928c5ea14312a48504eef8622025c77750a58c7618e44e246b38d66194279ac4b51e693d4e30f8f5299ab12a466a50a38b321a2a850c3f509b1427e2bd865b0cfd42761888d34a1370c9406e4f539ea6105a824d0490331426623a87e2a12f1bfc36150958b0619fa849c599049142368469095212635ea84ac20d043232aa849c213196142366ac908d1aa54246106821b1b11423e10a8d9ea11b083c651508b8b320902844c4650991421e34e90859d9a131a296c52f0a5a113272bc5111cad420e320905ba0b6131a840c6390c7624d283fc311083141f63268e9f9d3e131a83dc007040941e61888eeea0ef0fb426c5075845e3942818c07f206141ce23384651c09106e22a861f093a106a66ac3f309b11c46388871a991705bc252818a989f322c62780ed19a941c61f384ca831312640c4506f85b6053c3ea82f8a0ab126482a879ea0db10ec269506b8d4a1a9c321858b0b7641a6317868aa0cf1aec2c34e378b0e38dc0fc50658e1e07e2831c5971c1141862a38c84a0bf195c1728e711d621a6282ec6e50315416e3f3878a9d6f1b9475b50598962165c1c750578c3e193282ac78d0dca0622829c3f702514146738904f9d761bc2785c0c31e15413675d867ca09700f4058479b810a00721a7c79b069d395e287868a8c7f) (ReplayFast.packedGroup 6 0x1e1c3255223829e488a91bc2db16113dae7b587d2a46b12a48904fc9884e3f22901d2031e091c9e39381f8a4671dfc1af867ea03b10cc80e5231894219fc2378368a45f3d240c5501981860d2480c818aa45b25ec12b88d2a4071cfc21392029fcb150422d87871fca10bc78e522b8f7a1ba2914c3f909b53f5e04b8fd71f31429e6fd863b214d489e16b82f8a43f0b4c17e506f88b241ba7c5c57b08b615047c5909ea3cb479490f44e1825e1382912c311243d488e19286b2a443126c18885411c75487e22a849b082d338e65b8c7301c2338a90ec5470fcd486e12e8b4c86e3030c1a48370816b08a405a521984ae2a0290bc519063138ee22d8e3aa42b093417b521385ae0bda857c63b215d42562509094a42318bc31484faa41f0fb43f4520d95ae152a327c4550c9d47e61eb8f809f9f39348fc831c86e3065c7e783709c77105c3bb8e150aaa1f2c71d520b8a86192a904ce270c993d5616b8ed91eaa0be21acc57306b1481e12e82fea40b0f1c3b652038f0e3f228cfc2d7233d48060fa82aca3ff0c3c19e51fd864a1d423dcc7b90bd90dc61e383a282e705cc1b8502187b20d248104f8b864a0d241eb87d90fc61f843b287630eae1ef41d1836f1f1617b405e808f00be092c09251fb8c7645da2e4c4e30b9139ce22e8e72958b094456251f98a3209028fbc5770cf547d622e890b23a53f963c387530ca63f9419e51f384ba2d5a8f8c3df013215fc1b747558b7e0fb483b875509a51b762dd86a282e70c3c30a9074827308346b5404d8cae196c5d34003809a05c40b980030dba04e28f7c14f1e091df61a4877ca3db2d3412c8a80a3d7093417f51e98c3e19f2781c2f91e0a1cf42398f02a3cf198c85446bd8cc21af48b451e58ed61dda39bc7371db1470627191c0a3c713c4323c4f90c8e2b7a8f0c4e909e2152a633c4f1061613d41868c66a3bf01ec8eec05301a93fce0228ff2a3b7151c0318c84a3b317c435151d798c60c628eac6390cc20b947ab44f78a2e3092157cf0905ce0a820dec1bb037a0aba275c4eb09ee168a02dc1db03ba016c29c51d388ba39cc7528a22a3a300d418e51cf811608228e6c569040d0dce2bf8d4486db0db42318372a3973b2c2b551c98a82378a8afd15f0fc1471e3c38652a38b16946a251c38ad2167a8e0c4ed0b3d46fe2b48208a37b18ec31c8a96a36f139427986349437147c1198a1a89cf46dc27384f30b3d407e25c901ea3770f0c86b40b580fe02d28dcc577048946de28b86349d871bcc76151b5865a0ef28d9c6630d1d3a862a3849b06223a828d8ce0f1db146be1728f5e9e3f187c2c18f1ea35b160c04c836e9c2f0f541888e17098d46ae2c1867a9a87160c6a151a98a3e1a428d3c7db0c95469630f9184a347150480e51a185b60b5c5b7519f8942427c8cecf5505f5466e002800701a938a637b81968fcf0b7c3f384271c51466612882fea32f19fc805c46520151f9e31c82df05fa3d0c39d84730fcd46562bd867aa3270b6474c9168a32338c4765819508e615aa8c7c175231b0b5c8b1517f86920c948bf518b8c7618e45bf4adf8616102c22649858a8e2612053c0a7015600720a0c45f02822b7a750c4551d4104c613f8130a31313942768550826305440984d8d841e36327b0c43b1ec1461e28983209d6b014c019806a8efb101424d877c90272044409801c8d6b3ad419e44e18c42186413e86b509c1192e32584250ca542ae31c85af0d3a3cc48555185893611542a083111d433a84329501f82ea407a8c1c2d705b6248a8bcc2d922f1460631c82df1d6545fe31c86610b5e3f728bec25305ed45ee2bd854107ae0d2419285e6a2f318e424d861f1d6545de25083111ea545d6250861f06223b645148416a2e70fbc26a843b087e0edc24581a2a2e3126c83f511583d2445278dc4991e3545be31d8faea2db128484f4f9989463e6279dc4571e7530962b48c2498570484615511f83da447a847c20d211d3c462288f10a2d7195c76250eb895243aa87cc07f21f107260428200836f06dc0e44a2388ba288a8b4c66105b215aa8b3c669059639ba140c28115d545962d783a10d353ab632b82df1d59458e37b8194a2c313141f0879122bf1ef42f64ef78c8a190c77b85bb0d4d450671884b90cb63ae40ba842b0efd0ec62478087076144f60bd84c10cd212c424750f582f6068a878c2d5108d43be32091008e5f0c24186872ea0eb1174253841ca0b3187c6f550318612353622f8149083d319e2e383bc98b712343474c43a1e222e23cacc5b18861e546a681ed18cd3a1e87a8d848d330b9434c81938866064a15bc2b7091d394e1f58d7386120c3482c4d5b87e2311e186830b207131162cc82cf0d15310e62d8c711ab6078c6b94c2d8926438c81d4c25844e168a611c8ab062222da511c4a7083d1a0604a8097144519ee33d84650d0130762308af6981f0c7c1c7478990d221ac27d45c38a6214542e142c5838a070c162448180fe41d2222c04b1ca5104e0dc8788827b183c09e440d888a10342098269022e3072222c48118461112240cc2d081a104c2418481051a00f414381d320620b12222cc2d054e30ec222828d051e30940168c0e985b12fc26082f122823102613c03d21dd302e03f8200980b145450dc03d03a5286608580da8a1714c40ee440d983a44f46058163180a)) (q (ReplayFast.packedGroup 6 0x1e1c5ba8b67153d3f6e3c389049e87000c0a09113095a117c0a48ef11646185422d8003247a1e3c7a192389e0f166c74dc2670491050600181411639194e7838b708283000c0a086530c3e11548c291fb16f1194e0018e9b164105060a086529f170c941e0833e9d37430c3294bbd8a820d248fe46539d361164329800309723e2c5b88bbd029e18ec202861f1e2248f43c5878f0ef61e1c7d04f8b88b2125c590861f1c2d3d5628c85170839194e0018b230006116491e878f0f0e194c31d86511e87151c53d465388b248f43c787530f0e000c5b8845f02922a341ea85470ca6194430a842f23fe108a781c97f16ce26da755c76f0df20642721c4a51c853a86256848e9d37000c5914e438b061ca471ecf490cfd350e7d58b2a9a7b000c5944d2d8006268a691c63b1c792fde2a98d3f172315042a38aa29717193431d8afa971313b42d04b8387c20f245fb4b818fda1e1c324472d9e661132359c5410c95138630f88e88543126c22a8405029e18ec25c85471d422d9c8ea86b30f921f2c193872d1d963854150856b20fe197c2704b6f88b645da5b5d15f0cf51f6e24e861f120a1f6c76c4b6788b63fea569c3f702592b4622a8ac98c3e2412554c2fb1ef2062a54bd25703152a2e503831113e1256e4ad8311129d05f6844856a826305f40984a759ffa0e42495d1f3123d1c96231818a80071c94001892a925f0b6c0a78f4292573a74584472b87ea16a2394c4a30136062a393cb410186247a392c9b10007063c001869505be0bcc69944e7893a187c76c417187ee0e4a02dd20305f1000e001805b02e23a7458141718e4e016e22c923d0f2e1d14273817100b62dbc69782c915a647ac54b427d9c86161a02dc49704fa05b422c923d0f1a1b940c590550e5605c427387970e8a1e3c3c382f905fe0b4c02d8fd10c6e1934328861f0a8e2a4202dc0270822102422f86df081a29dc02d824d15620b246918d07050e078467e46df8e52119e09786de82e3139c22c923d0f2e1d143c787870f161cb4718817084fb139c22c923d0f2e1d143c787870f161cb4718899f02e318ec16d814f08ce48fc6fb82a50ca20bf40cb861702e2012c29381e904fa1c940ec472b8e56139e74d84e68e5741bc57c4727800626aa273c459247a1e5c3a2878d1d761e2c3998e31092e05d4273472385ae440a380cad10cf5156e6a382911a5d09e628081cc8043115482b400384f200847818003136a187c24e8f54804309e42308e9d00421c0422a861f02821c8c26d83bf07da33542ad4723894a3d522adc92316c63bbc5b244e785ae196c76c91411d720ab40ca82fb055619fc30b855b029601dc13d82110e4d050623092288043129474e816d08c20084254911309aa0fa40a0861f09ce3d5430f816d1d3a248c7ed8b6489cf24bc5b592611715050623084a909aa0fa488984a51d3a05b40a0872302923bcc30a84e68e4724ac5b3918d1711139e23084a909aa0fa41df9113094a3a747aa892316ce2d94511845b0a820c94061830f24be402421987dc82832e444978b6b1716052477982d7018618548274021894a3a740b6802108aa187c0a087230e56139c8cb917512451cae30f872a8e473a7439587230af6427c33d8a8b0fbe150c8e34723894a3a74391472b894a3a747aa8b6a8283050401044e796c6249c16b8ed904ba46720a0c3bf0c3e129474e814109ce1c8e7aa8b6289cf187c910414188aa2dac8ba8b8280433a740b6802102822e045c89197125505062528461094e05245118ef10a3a185431591d102820a0c1488f550e5500862528e9d004216a45b38b81213e2e42010c3ef00422d9c5c08b911f162e22010c461094e05248e98ef10aa6002401a90cb0c560a0c14880208547097417d42799e0609e4001899e805f12a41f984d48007187c24e8455080a12e431d82db029e24147a9841b0f920c0c0178e310e5a1dec6fb81970546000a13cd23508c23c0c0b68e9d04f2136c39183f9016e139c64e42798822187c22a8eab026a04dc13c4723859234ba273d0e5159109e6153855304f234b469e82c9155216946a18a7484f3154c2738289052a0a446918cfd1a5634a413c850715521c8c2c186fb03993c0e86189a90e03430c3804cf185b6053c250857b1e051c0674e8b008043348c62a8cf119fa34a409780210a0207c409d870103951cae74e8d2318aa33c4394812f00421b7e36f872aa4db094417d526b893a187c8c04cd781b6335a934c0950315499e061918ea4cb030c12e918ea31b0974061918ca4c70b5c924526181860b5c827ced9209e065292fc6490f921f2c3b28ebb074611bc33e525d85b6267a92dc05701a9479618891e51ffd496648580b2a33f1d542df83ed08f611f41da84470d45465e2bd84a5012e0f7c0c586e90dda1d843f29196a13f12940b682d7233e427c12587d90fc638c43758195031602f492bc08f02553ffe1e08ffea4ab0d247ea836aa4a7116491e525184ae0bfa927c441091d49360578392a497127476c4aa98a82151c55452498cb6467433e524784ba030c8b1524587d21352921c31520e93f6e12e80c305fe1cec39f8e310f0e3f240c847319fb61e3a233c63b029e0a843988ee51d46119a920c9051c4a0be291fc9050f921f447188ee508cf37dc23384c8a47b125c264523b892e41f622c907ca473) (ReplayFast.packedGroup 6 0x45c275ac0fd1d6915ce2b991cea04b0f1481250df8812437a756c4971d5911a61e684689eff114c7bf4a1f8782287a8d0c3530ae9224e24b91b124791a660ba8ecb1c62198434c45b981862cfa2c9c3510cd20b142cb83eb0b72164c348851d112546760a79040a31b021492d4eab81863aac1d2501d8b7e40728bac2db160d45960ca819708e610b2844c3e3220d064e7188ecb0d361a7423981929ddb3b2c77647d585be1cec3a187d51d963b94844842ca21b15148b04ca3843a328a86dc30d06120e5a86bc6570cfd427634e842f22c9415e19583b6a09b0d448da4bfd892e124c5fe50418c823812803d0070fe140e628286b68b7319cc2dc901ca067005400c830b01aa0eda73fc7651c62030c0cb8195086239fa80ec4bd06a20fac9278e9082fb11640be4c7f81c231fa80ac2db05f902361aa808ca01b097458a4ffd881641027f8c59b07293fb61f183c912793fae24b8e969f7b0d441dc4fab8b3a1a42707ce0f0cfd3df616b904c9e9f0d4492783bc9e5f196c78cc57d0cfd3c0e2be8dce9c130d441f5839499e712f47a74b79862e107a2c9c4bd06a20fac8868e090b2616343384ad781863fb23c0c34d0d6d1ae635c8780955b030c4bfcfeb08620e9a44ac57d04aa17b2449c4bd221a19c627d86711e31223e1a4873181863fc2197c35107d640e2150c4b11e5d05461e48731221105061f08ad6827b0a84889815102823e7c22d813d065e223c0b6849909921e343c786e50f0e1d4c7be845b0aa62e44328864b085e18ec5ba8b7907c233cc19e488f82823e7c09e89db13be124c262878f0f0e3c0a197c13d02820a84235918b0b2e116c258888f027a05047cf82a113b6124c4db814f08d627948c5859708b612c425c897f0a8e475419789c70c2a3fe2448c54122c1223e24c8fab09923fe43c78615201911ae331877a854304f40a08aad08b60a845df84ab08c2307479e84d5178e2f041df83ef0c722eec19285af23463ef2150cffd08c2050460e84ab09aa0efc1f7813d1e7a4674150901d0a8211ac8128bc9111e2dcc448901488d7462c22d84b917ba2dfc5e9840524450a867fe81410956118426a83ef027a307479e845b233a12e45eb8be516f2225444982e7029e0a84235501d88b612e4546814f08d5405617382a09ffb0544556c45b027a3ff424c84c90f1e1e1c5568e3396ce29ea556cffd0932116c264878f0ea61e1c0a08f9f027a2dc41ea8a8d0a8e38cc5564cf3882a33ca7fec45b027a26dc4eb83d521ae1e3c3c38b6712fd3eae22c849909921e2c7188fab1e36386c5d34fab96fe3eac5b04fef8a863e8a0a8c13d164504fe0a8813f02d13d162d789d8883304cc20c4ec78cc63b1a54ec6630c9e3d14351446b954e2a8c54e863908d53fa61678ab49def01f405c4dff8cc6436c6864c5f8c2a40ca235c3d718be16bc1a483250ed23f74235875a9a1b3bdc3524bd58c6e3fa256bc3c917992ab67c08b74955708546864a979d82415c17c4a9395ae15346ff868894430f845104a8f87c213323e4c4b1234105f63e4817d0fa128863c59106886b1ce4386413d951e2a5c0b6813d08b6050425c8bd51fde46f4510854115262abc556814f05b637ec255846109aa381437c83ef08d610d41928aaa94432a3c5104fef97aa04f40a08c1d15012f5654b879f0f1638c46fd813d14ed1bbe2a086ee951f2a3c0a08f3d027a2a02547c141027a2a5c5ea879f0f1638c46fd8a8e9d4b0b7c17c4a91883e3a947784a8f8cd23e7c165877b1522475c84e8a8e97ab050479e813d15022a5c09e845b0e4629e254bc13d12f51f9e19291070f161d947f7413d8a8e288422d85470fce05b480a8a9705be050479e813d16a60efc3f3816d0a8e116c24c879f0f161e343c787971c621b943c387530e8a1944219842f03220d0c05e805f17a92a5e16f81411e7a04f45a987e702da151c22d84990f3e1e2c3c6878f0f2e38c437287870e8a19442198191017a0bfc1258a968fcf3ff409e8547136645d43f34ffd828204f479e89ab231a151c22d8ffd1365404e8098742a02b0be4782901d0e7d3ff631c8f570ca2119480a4f578c723d5a36fc2d705be2752355c6370d5504f609e81410cc6151c22d818f238e34fc56b85511cae144c28a85111a6a34146a38e9d00623ed431b828f050a0b3c3288cf51a4a0bd43e984150dbe09347fe51c78cc634fc1658ad71cae154209ec1410a8e198c33a8d3f15ae154427e8e570a2614542888d351a0a351c018828f050a33d4692812f082a04f28d0c5971ff146767cf8140826304fc098509f88b2427a8c6c2df13652f565ea82fea2ef053c16d8196a2eb25ec12c89aca1cb3df4778509f8e761d0c0bececb1dca05f283fc2f90c723b0482bc73d0dca3dca827c7cf05f1413616d8af89ffb1d149094ffb85be46827b3c2590a861f9a736ce6d0bd53cf62558f3c9ea318c47394f118c2a39ca773c2cf1a5d34f60f391289a5b150c12c85ea857b07140e182bc8643318c1904bf78c623d425eac24b1dcd1dee7b382911d8d193e3318f66828334f40a0800317ed0506001814117aa34b432791131645193e1fb816d0c3e12747888df2865f115420286490c9e1f243e8877b1dca0cbc2634f438cb612748264f119e221e3418786e51d763ba48fb839297ab000c0a091131e862f5422c923d0f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x38661e2857b0cae435c2d78e190fb142be30a8f4aa13342648b641978b5e0e9406181969d33115430f90ae9cd73a6434d446d9cd64472234c4690eb611b481645c98ac617247f34e2d8c764af48bb4df78946025c0b68e2d1bed4af60a784688d6b114c18883c1064a1ad2708ce111f314aee7bd92bb0de1418e25890628aeb16dc2ba4eaf8c623aba95dc6e51f31287e1888a1e8a23010c18d41818032006c0c08ffc89df144431a84ef0aa14ae60318f7f89363dfa95bc1b324dd4ad61f987e8a567128c80c52b18d1e0a4434452af88b611a2956c50f0bde1682955d1eb01b54aa61bf8e74a54f0edc2e752a58a263f7a366c5d50a520e7406385b50e721b32951c7850b694a86697828d1a0a08546894aab955634aa741c5fd1d054a7e01c9028a53b344c1098d04a53734d419c8d3ea5334a5464e92979a42083c6895295841602da392c0c302da025412880f70d9e1b4439886e50e491be60d9813c8deb390421143a58df21fcc37a876b018616bc1d2442d8fd61bc4330842d1d714a4e0da81531f253e567ca8d1aa11f0b7c84746f785be1a6477d43cd85ae1bdc70d43a7864a0f341d351ad869246b2948c499012a09448765079896241e2563cac70cfd05ce37486ed0ec21f9433f867b08de05ca817c72908e6425235bc5250d6d223e04b888f0d9e40ba947c00f01654a361e68f28a517128c04b92048f5f3d243d7528982f6054c0d681a4a1eb054c0d690f4a0f3167493d4e97a45e3a5a7c4c45b0c3e41e2127c24f1f1148e60a981ad15aa48e403350eda1da132a90fc0bd01c6487c0d5524b8cb6101430f84750fc6492a943c325017a1d9c1d1501982da025c1e39018a50b0dfc86a4e35875a172a161c17b0cde0ba416144df8e0e1c3c71a84df0f313dc61a48f7107451a7631c869ca347166493d5091893a187c79c508f8cae3a642b54f7d95c615a405d82069ddf14641be831c9beb157403880a31b9b393c0fc4d51838a070c163433d86d2174c19e42e182a6068a0ccc63b029e0b8422d80c302ea11a40cc4c9784ba2472043c08701b1314e64b80e118a530a67be8a2b05aa28b25c4c21f0a0e30a255fc2171aa12af62718b8895772c3451782e115f5287655e84d789ae06bc50e898d156a3a745584ab985be05b432b8ec108663c1226bcac109ae2afa55bc0bd1d55135e23084d708c23c5456184a71576187c22a898d005e2adc93783bf07da0fe455c8eef12052afe55f9121095212ac8d18ac29b87370c6fa8dbf0ba637026e1cdc31b92177c6e64d67822e04040d14d539aa642448478d7a9aa735646b382111aa52e0631c8b81235d41060a7816d208141a61c280b69eff0f641888f7e8b2316448345049864a0f340619048955b0f4c5565283835a241a88bc1af24dd28660d08a18889b05940ad844c8dbb141c10f91168d27054c0d790f48b17198c25590170d1e1a4c314858b0db938663b28ecb1c3210bc34b52458952491278cc4a51e31404e2a383c91d3d0afe32d82be9e4b1164792476fa0260bea1d4c4b90ed21dbc3ad86f907514a0616791e69f730fa47de4efd83ea090a39bc65b0e6d1f5622c8efd22d11f3e39d87d50f9e3b2c2128fb8a4ff18e4760527d9b9e35ac10a8d8a9f4f3e9c34c878aa4f719a4166868ea4f31b94394527785be064c77d415188ae0c940a85275806a2a42939c25f0e3a1ac48954e619cc21e62938c513063d44d62ae9134a4df118426d52618416168a0fdc55d03f545162cd83929c7f38fc0e641cba28a072a92fc00f000e01aa683ccfd1a2a0784683525b8bae454a92bc12f027509ee307827a80031c3438b81d9000207e2927c1b3224148fe02990b6a47304240bbc1770345223e3b28e3102da223a914c4a31ce641d4099830f24aa061234fc3ef0d3d05560aa81ad0196068a157c641055d39a610a8e689aeb078c0f68d74a44731f4910c3391b790046008801701b142ae1e290aa93d3124c24a849913d13a7e22c8e9ea4271b943c684caa407116478751ff9f0e43b687680f6a3fb2a041268abca3f70ba40bd8fd10b9a112c7b181aaa1ff38445674ee38942025c7718c8aa06f02141044ca3a1fe328a1d8c3b1206d441603190c987b2320a0acd0c9220a05640d54f4b88be3d2a2b8c571040d3b362668ecd22d1133622c84cca3ef1d9476583a49e2312943728ebb159e3c4476c51f38dc61f645678e711e2304cc78851eb876a0ee419680d4a2e701bc05050ffa2e643fc10c8cbea2e7087c10d8cb09947359c65190fea02f198c76f42a58c820a927ddc57104051cc63b28e310e613e1e24a83dd09953dc67c38f709d5f12bc33186889d5706bc0a98eaf23d50e961d383a5085e3eea34fc0cf22e606c423d847f076e11240d143a988da06620cbc197032a10c4219847108e60ea4798869e83230d241e380c30946025c0b681911d561bc437a875f0daa405a8f5c153035e06a28eac66f0d45474616e8e9922d53e5e16d814f1f2d473e12e8f5d20e1471e2b48aee9daf386c76b9252a38b12643df51bd893213228d8c61f1d4d468e55b857b0ba219d48e2516582ea0b5c0ca503d85be40f27d3c1750cc23e9c266503d9d9638c48b24baf975e0b9416b8bd2975f2e7416f8bae955b1d947188aac92ff095c81e46a9818638c43b28e7f05a61aa42d5897ea2e706c48b9517188a6) (ReplayFast.packedGroup 6 0x3a6422a861f02663d4c8028f7508fe12a40d1888721a60d9c669441f89e2054c26084610c8d10763b487ed0741102e20e829d083d0c0640e87c3060206ac260815308be478a1e1c4af25a50c0618092cf0caa4b4c43588552362219a180c491035605ec43388530ada213c186840b227a12440d5886710a60c04428884710a6219c22c91bb0f2e1d147b44301861a102c89e867508b20c043fa88b71156206c1a483c323761e2c3c6878f0eca1d7c3c388810c762414328861918460dac1b48fff013616122b6c56d10d6195c4178ea68adb13e42748635114622dc465856d1036054c6a387db035a2012403d293216506ae174817b1fa6112c0d58019002a4a0c06c419582da06521d2c3d307491f9e22b8fff0eca401a3edc3d109961e5c3a2878d1d761e2c3b2867d08e611bc616921f22211f0e00d884a8b8b16bc2a28d3a8adb22dc30f88ca8a07187c22743cf85aa2aa21cfc73d1e410e5e2528acf0dda1f9476c401b8f863e7c2b68503003622b41fd886723c20c241cb88b1114a0c446eb854710690e5e2b68503003622b41fd886723c20c242a08dd710a20c4442a401b8a06219c8f0885309ea13c41cb88b10a82006c2e287e7116d006e427856d0f86140c43384b1072e22bc5c188b1073e13042a08309001a0c3400d8019002a198c7fe881302d61e7c24c878d0dca062c1e78fd8873f22bc153882905ae3e9c45b84bf1fc50e5e202856d109e140c3e1886708b6478442987db102a124c1e484c70f161e443de88071032205c2608ecb22d2214c25882a7096a0c2418684f509f2006c00c8541079e0e5c1c780af0236040c40d880b040e198c1298ffd181235f4670828302d60e7c6ca82a90efd0f3e2bb859d079e458240cc4b10612003418680190802438a403c84f10ce214c40a83c908b6131c3cb8745244e201a40ac56d10291f6e3e1884f0a0615b43ed47e78b5e37a23edc859093e05bc258886710a60f24616808f21b615dc2ce885f11220f3e1298838867b0f3c81d878f0ea61e343af849308ae0c941a48311067a1f9a3e1c56d0a06478442987c30fb620c445d8bfd118e22cc1e790c70f1a1b9475d8ed91032151441b48198612377420a8acf103120c627c84e90ada140c3e1863523c220c462188bd20b222ba418c4f909d215b442985030f861f6c31a91e1061220c445a85411bba37ac20a8cf9051e372a418c8530a0615b43e187db079e116c24b84c70f1a3aec76c882f8c3e21523edc8c11172230c45883c92076187c7a1878c8f87217c4298309061a1f0c45d88c7079e431c32d84970f1a3aec8b6867f1e5e22a42bb883f095a436c1c780af08011f0e81891e107f622b48e4456d8a06478442788530ada1f6c3e14801859e135a3edc2a709f213a491a90230c6a1f6c40c88c710fe22cc0b7849f05aa101441888a90952444c4008f75248e20ba418c65b096a0d2484c47db8a821f6c82c88548fb70a9c91a886a8f870a9c460845b246a408c4618b050fb622c22b6c50310be219c42788530ada2ba43e1883105ae491c37c88048adb213c27a850309e217148f082a710a60c247bb856d079615046f18ddd1b960b447a3880507fe09742548db1047208dc86d4f47836242848618c228adb16bc2b64c0987963d1a281c84f10a643c440688c90a0529d616c909091930fe495b480383624282281c16f001a006453a88c9100622a440084a325ba231c80c865b0a05200e464800d003229d405992db25ba408c251834902de12d440180971f321b8c3748c090ec222d4925c3112515200e48b924b10054b761539234a5b30c2496c52db94ea214296cc63120e9232653a88c925b22ba445552d994ea1fe40b78f990dc61ba4765876122d24a2c8118c229193003400c816f1152200446484a320321984281c82f035e140a604c65b18121dfa878c84f10b2203487892d788ae440a96acd8b1b4608446e7514587ee02bc8a25031895a40c2227c67d1d76113a91ac4bf0956198c7bb8180a1c70e441c7859d016129d6184800d061a00642548a2507e6117453a838f0b3602c2832c09521c5385e2288e16a00f1e2c8dd4c07a00e3eb23e1c17502de201a312c1af2469028632d84a519162b3c33f802700e2028472784388a07037c25a835b0692128c7cc809701661b8c603877e84ef19fc13b8071042e1574281862520ca1f0a969c669259d4b46010861f1e861f2a967c4c102f63ff2811c4a720613f8e33181808847117c2114aab955633f262dc16d1fc6408a5fdc47f18b529c65388bf525662fea5dbc2d7176d4b36257841ca597026c04a8950a59312ac26947398e721c5a366c5570d9915962b28eeaa58f08848ad434f864a0c9c1a752c58056028a961c2931bda08fa624c0e318913e764d2831113510e8e192831106923e2c7ce83a2a5831d841b54425a47a109476a507d8c2a41f23d0c1b90a521e8284ececb0dca3dcc762503fa07e1fc277dc25d05ba427477d52bf84de32da764c2cb1d913e9631d825d1e3a389480a4a938cc62a4a1d0c325079616bc1d08fa49d273e6474991689b570c446d552bd8cc239aa8bbc48b071d3c261fc85a89c2338447c344238292108a152c14f1e120a920cbc3d3032d427676587650b5e0f4c84e4f7182da3c12447c3c7111d10c648382d08323030c12e819108623dc20cbc2df032d)) (q (ReplayFast.packedGroup 6 0x61a5c7c2dd21052e262748d5d1afe084c65a4793893a195c31c861f0f2600823b1c0970dd61d8c7e08f98884b3b2c772842484073dac328417f840a40d4101817f091d0ec622183b097070b547ad442f8c6e10bc7544b79a0ea381c7394b319c2645c2040c2e901012b7e02983ad02122b1a56bc5d322a52b1e04280d8957714040f88dee953b138c8ac42b980e2078c10982b8951f12c41ca4a21820242da50cd2a1193634441098d0292ff0c7c465c4ad15b1231e1ea83e116611c4610880e711621c4413048c38932484c0c248c188e211cc563836e9117434c63e486d8c663bc2336c16f094a48bc738466b8cd619b42dd90b890d7403c00290b690bf023c77e48598b3602bc1ca4855a34e39c2419c5531b9502868b680a08f6720cc63240158616006c44580150b7e0ef2233c4990f6509ee097802708ce09ea2b3c5670a3608fa419c8331aed21460338168834b054c0d781a4909f4acc5c7484b84ae2a1a423c73d05f520ce0f88d4a903b095c472480d87d20d447e28ad88ff315ec8af916c8f13141c88c87468e1303b4052427d84fa0292366c0e308891a8e2eb855706ce161a350c1e9224d075e29481d68cf3143c2fd854e8583039416044358a5244ac21a85b48b8f367c65882171af513a62748219043a083c6aa44e989d232941068cac89d3084410d8c9e889b138c27285c6802b005400c80d486130c240d08a19021606d41f682708767114c79b430989d206840858a19097a06d4184846109a611ec23e86790d460ecc226469d8666371233cc4470d420ed227cc47b076913d627a8cc91bb20d946ef43af897a11041d7848e89eb13d46f2836319a113d61b08367199513c61ec8c8089d30684179448586222f6a23cc56d03690c26242844308f2042c0d081b508c21a8c7a084d285731584894870903f10ade15c82b68583012c03786cc8357486c48c408182f60b02006c67910b2219c006886b08b213a41df8497098e1e2c765808110da213c8b588468103213c185801b061a0c242df83bd017a13a4006886b10ce19e442c8459077e125c26387970dae0fc43fc897f106500360d58309003613a41f887f907d62144006830d0616006440680b3012e020443685bf1cf20ef40d08c9c8103006c18484e907d621441f887f9101a025c33c885910ce213c844878d0ebe1e2c76581ab077e3b3442583c310aa0c44040846f1d8a211a0d5c8670cf2216400d830909d20fc4186830b0032005440e80d5077a16fc0d544e98cf2216418484f509f213c4274869d07c60f543fc885110be22243c4469d86122234436867910b2213c00d830b061a0ed42d584f509f213c427488c10f1235cc428849510ce1164263878b1d961a7416e884691830c24446886d0cf2216400d830b061a0ed42d58867092e11648428fb290bf006c186830b076e033c40e8309111a21b41da85ab017a19e442c865708ae20348de8f0f0f1610cc85f467980360c2433c883987da15b2397c46109a519e600d8309233e21b4433830b061a0fb41da85ab10d6195c7d987eb1c2a3aec81188550c3e127433c85770e5e21442cfc61f24490c2600d88c30b3e21441f484a909b2006c461859f10a20fa4184830d09520e441858e2101fe06bc41c459f8b3e219c463885510be13c4274854b0a820c4446048c7a5b2230a460c3091bb9167e433885f10d615ec27484f506b6167c461801b001a0064278880d11820fbc3fc80b30a96025c2a08ccc9187217c00d88591186213c46388a310da02f4067881d207a2882463c80d10be230c4278859118e207441b878b1c6237ec42348c790b220dc3cb87452506212c79088468603095418048c390be21643fc884f101a12648e748c190ce217c00d830b061a0ed427884e9221e21442a58de08f9f0b7c3e748bd98522aea45dc029171122e61ee8ee28b2712c42c948b791122a72437c49d10dd201625088048d6b126c35a45758cda15d245ac5071cd122ce24a8e168627143418948b1842244d2457c22b1cb922b62b192ac9157040c94248a981fa477a452c4ab20ed20e61868838800719d400148a398ce006a448c23318090d6611e8c268117022c1ac488d988e006a445cd5b00351cbe397801a9113394c00d45939ca6164a443c3d315ad22062508f1e90ff0f148bf486f88aa3d4a429c4bd1e9d0abe0a782ae907f02bc7834839a066006a41bc457151d20d625590a88d2f129c8fa431380620c4a1d3c6971e620e9a418d0511c3520be1ee91fe8fc3128c3f0847108de38f47cc47e18946025c1b78fd70ec211cc3f0867e905305b4934481b82a601a40d348198066403a40bc03300fe045405846f585361bd240ac03f071640a2409c5071bdd203e2568b789017141c88e4805878e46b22edcd41100a175c2ed8d38900b34742e98d1a8feb05e410047ed9996379410f8d6e8fb7297c3e1ca570c3e2972395c72b0952303a3b4c49f012604dc0c3401b80361da4406424d849a20f23b4c84f1d3a211a323c6571c8518d6128908e8b0b12ac8d1456d88c24b2220fc4ab249d0e863b28ecb0741106e21e8e2a8603025407b41ab908e410c436401b903a13040a9801b035611848f141ab8602216200dc81d035620740a983010982219c00d84f509f213a44458461035e2b7c31b841f15ee21bc407888d2046129444486350836) (ReplayFast.packedGroup 6 0x467c66a91171eea25544a683bf08fe0d243be928703452ade0508e5f0b223b340d782c5093e2d6c64b82fb0e7a3aec39d87330ba22c5c0b7865b079e0ab433f808f03ea15dc1388ab71a29028672f859111922d5406f8efd16b63b3424f80a1162d3bf612c8a84952b096454a42c5960e397c16288c91dee3e5c51d81af0b223be2162ce5f093e3bf47668ac1162e2d6c1628b549dfb16443144b459f2e28ea314ce9d147516460d78906858b05bc6b982530141005614082cf0cc600548f385990b2211ec16285bb168a4752140c6290501397e77e849f169e1144264878b1c622c1c6fd8a3a985b0b6c0b68d7285130f7404b8c2c814f099c1678289052a0a5c73e908b2126070c0534a6b94d6397c73c4f07992e2d5277ecefd1d9a3b4c5a74ecd9d9a2c5a77ec49f25063bec5a784511eba132277dc91d04ae2a1277bc91d04a22b02771ce1d05860a141634a6b8cde29aa767c053158d3b3616a8b068897112c77a4ebd9c56163c7994ea985920b0a74ac2e90b9939ee7e9844b85d2112c7c942c785d205ec1634e778066497c05942c597f60b12734c1631a5d0c36175866a802b0c3400a4e5f8b7e006a72ecebd247939662e08afe9ca7460c4764e3d8a721eb2710c47f034538667a4867a8143196c0b782fb0e761cf439986e51d760ab479780a09abb16747b24d5b9eea11fc0d24b459e6607fc2ba4b398b0a135a57bc3f31fe12ade146824294d70b2c8354a698e523a546fd4a65968a1fe65a38b211aba118453587f9122e299451a81af1d5602f45a58b011ab60a8c77d874116721b549228dfd165929965908d5d0ff2245c5358461146a06bc4838af716022c440498b488ff329ac23081b30ff229a434f83ef14ca12ac26a4a6994d61fe48898b2d16962ce451a8d5b156e42aa3fcca6908c206cc57b9113165a2ce451a8b49078a4a0c5888a7f04b2150c3fc4a6b8df2245c12e8f97160129a634f8a3494cb29ac8898b2d094629a495b8e1907de29926c4c16d05ae2aa26aecb21168638843cf87970dae1d143c58e311b122c046fd8a351aba245c1518dfd05a602f44034d5da5063572710cb0117062c421e7c16f079d381e0b7818a8127481c39e86e51d76381c39d8733094a05bc16a865b159e322c15f809305591b6e1748806812719fc049843980e210e436d92569c2f05ec33484ab09760ba479583b10b9a10f4221864521d639ea703c4a51a7137ae0d889069bd3430439f4de583e63e8a6f0d0d10481377e9598b388c8f05b43234ddd800a4a3a6ebc16d02de29326d8c0b71985367e04b882e9b2b048c08b8cca8fc315ec1ef87e09a1b3aec372902e984705bc39445cf988e182461183510b9d09ee17291af0d323a3c3f586e30fb21cd413d4c238c1a0e3c61183948cd719ac68643a78b5e0e9a6c4c17d1351217e2bb885e9b0309bc6d14d7f835a34ba5eac0af17a935f61768d329af712648384d73812a09445544d558f3e2f620bec17d16022c845c18b468dc30ab4155855d0dc2495a5eac59b07ee099c8a281ad17a9340e681907097ab35545ea4d57859e3b1a6aac12d0256442c89286068b9f0d4c2e74bd59c96090a5cac3f70b364514885860c972705bc93448b78f161e3439986e51d7609ea444ce5924ad1fd676382cf0c9e18a43178663097e22242cb84b1116e34342dd84431e660bac1a991a10fea123a0bec9a902fa2c42352c1ad1c1a1234352417d965a35540be4acd8c2a35ba0bec49917aa2c840be8d57146905f66b99079096219a4165868d0c2a05f45828b9517262b346ad909f22f92f565908bd51ae628d45a48b472506494c48b87970e8a0bfc12b8a7e9ae72d2c5a48b471ab63c925eac4b10596165c7638ff90c2a2c040becb4b168e356c0be8bd49aaf4a0c6ab89169adf0b346044d5d96962d1c7ad8d5b85ba2c026abd1cf168935565908b011bf638c43c5879f168d352e0da8d2e9a8f352424081389a831b9475d818b0cfe023c8dc4d3b81523e6a69cd26908e63c62696c37f049134768fd82c29a3702540c24d118cde0ec60bd84c105d23f4c1d885cc9a070974767427b857e39c4567827b191533e6768923c99c312ac26c4cbd9b8e359410f8cbc999b092411f8f552385022e04582b68817393420543af88c206bc0a98168810f0164220848f075e021a65fc3d5220d32d65398caf98fa35ac0f88dca995b330c6e782171b1532ae204890b1ded329e6538d6286170c341854ca99b4632066408d8a994f36141068d9a8273362c09c8da295cf09fc72f457180fe2b9c2b8868e994b19a47dd4c6780fe319a650c3b5193f3d8c81a83b6993741ec0e943b389360eca623c6090a561832185c30b188e006a3bec4b50ef932061078cc28b8f171c6408c9b041e32fa64dcd89190308741088caa98cf00cc05c4c4787e20eda55fc3d706220db2274c4e9157d072610081c90112068a10cc20d043232ba621cc431abd2e262b185ef1ced2afe5c48c47043e2afa623cca1042a32a200bc017001202c2621cd81042632da613cca71abe083c6ab46838d063df2611c03f24e1106e20d8f14981f12a426c4c098cd22ff62588faa97ab1164482473782de1cda370c5870d761b82519d025146523061ef857b1181093e04a824e8cb31e7c3c887bd093209647d78d2d17aa3d62238c6591fee19fa0c3c41508e2))) (q (q (ReplayFast.packedGroup 6 0x10345314851851e0a44739482f878e2312214c657096e129478891f30fd610a43bf480fa56a021a2dcc1331ea106565388e37147605b42dc81950de21b947cc8b32810f021c5a7476f87c6301a043c0871d9a4b5a2e2c3f71c8d0f0e0bd866f05d235441e18dfe881b3a745c241a58692203a043c629010e024434a8f9f081a069477d85c4834b117c0bd8153026206b456a815500d2478c4314087969e021c0d28b5c8e5b054c0d68ad510a1069617481a5059236da0d2d28309323bdc3b74087969e2d740a982d31f264a240bd840d0cde3544048845f0292069475481ff1df602f4433891d010e12b46cf8b32810f1024043886d0e590696169928902a63e4c05e8091034a05ec3378ac11dee247404a9291105e0f445998b3f095a4072048c091168d090e2ca82428b1f05bc252865b19160ab442f867e84ef196c0b784a501220be439d873d0e661b9475d82ab055a381c13b8ed8834b2d5431481a5169e163c1768ecd1a6606b45ae8499160e0b74681891c95c30e8c583486390c600722c7c09114ca2d747cf858f1e0e171658391d116b5163e61681ad0b96154c2e241a5834a3b345a784990b1e1dbe22b876e8c5318a458341a5969e069424c8a3b02da45d482741a596aa4a0c0488a651e0e05247cf845f15e62d6c0d28ae095e74a0c16482711b452b8633791fb05860b1c1458ef316652b6e3308eed1f592a563378fd31cf63a5432280cf1dc52a1612e89208e6f129439b4a51859e36da47bc9171c2205f242cc3f710b11f3e16f87cf05f1203e1e08f28834b12640d24147828e203a121c1d10485231630a9228885310a476a48c18b5a2c12008c01115c10e8e16e83a305f5219604b8f2d1f0d218604b83ce8ed3185477945ad812e23048cb43a38e76427439e416b88fe05ac872435f86be1dfa1a2c1b1218506961ed84cb0f1a1b943af8ebb232a18542bd867f24623dcc1878ada8183114c1e083a28123069406f809101823bec52840c1918a2c1c24f809111ee06946c48bf10b0a0b7c0b6864117f23edc0a786cf0dc61d74702876916aa197432f846f05be23dc24f8411032e16b459f886110ca0d14599809707be37f462d836b2016030405f8135207123164628b5a94a3362416f816d034a23dc24f86f724ee458c55485ab017a030c04b8bad1f722ea2462cd891572024651d88c51b12176447b8091035e35f2462c8c514760b2447b895d835e34ba462c1a501be362447b849f1dee23145288b971eee2912462c1a501be3bdc6c491d1160d0d161658c090b3a18bc1a248bf89522bda43dc4d712ba3de493645d985b22c5a2e2ca850b8a2cfa0d2c1a51d3a2c1a0d2c91d10f628ec47b81b308c202442ec83f909aa11fc17681a48bb323dc34f8d890bb23b3454a45d991ee06cc6c4809105ba0bb475590b10bb121ee51d813111ee06cc6c490f51be2032c16985d91e7a05144628f0110f505160d9815315aa1a7c00d81448bb323dc0d9815315aa1a7c00d8d890122172c2c782fb0e7a1b945798f7302660ebc02f810900ce041c2a98f951a3222fc2ec8d1e95e73afc5834a95960a2db454a8af317190516033801d028a0eba54aca95160938de16f8a3a91ef2c1c5a788f71b11380e0d68ee6814f2fec0aa80a69b1302445ae4d7387aa3e026a0d079165d25564aa8b0a99ab0b745814a8984ae2a2239ac16f0e6a48046a04c97801a0072562cac512412cc604b8b31030930b606790f497ff0b748a78a2a97f319047014bf182da0b7c5364b1b87a60c042d791f70d9d2bce2d792bc956f49e4378480d862236f2369c1af24890d16254880c81f70f7c22980630a8a0c4407d86d3068929b66b984d694cf3e5c5854a5185ba135c17d8d730e7611cc786495d9a36135a4aac2d5163523ee49a8dfb11f524c61fa924c91ef0b7476948a78c8212dc7bd80dd829e0372416c2cd2145163e77e8b54858b38c48b240919cbe11840488663183a06bc0d982c50b1e2db45228931105a2e149598b8d114e467c58248a7812e127c12e8d88905b4b241df90eb12c22e3439284d68b1f397c0488c1d035e0b1433184bf0956060423092c9077e127c2c7882d11ee25546fd8df70de22ea44538bf10dca162c5c9880092ab127c5368a5114c6467c0b780971f32299c4a6c6e906920c4496048f7a5920efc51290eb12c229b45fc872515e520b660e81b3035e101447b895d097237ec0a7919f1f6a1bcc4aa863708a643122c7ce5f012230740d782c50cc612fc2558181093e253455b882d1bf637dc3788ba9114e1b945c9858e905b198c25f84ab030220b45288a6302de025c7cc86e90ec2163c5f9c57f157d2ade331896109ae30b451d4961859e42b24a6ce5f012230740d9891c8b1f135c16790170d1e18bc2c78f331f6924e62ff826e858b397c0488461259230740d981af160e198c25582cb0d1e0b1449785850bfe3bdc6d1492f94da3c1c7cb42c58cc612ac165868f0ba20b1412e8f971b4609bc83c823b1dba298a162c8f702da325c49740a1816e0b4464c4091960e397c04880a11df62d12050c8c901423a7453640a19dfa2d12048c2c50416397c24f81af0b223b340508ab712722c5c0b78efb079e025c048894d17fe33545f9494d85f61cf475d873b0e66196c92482ad0cfe188c2ae8e36927316440d78153127225844ae816f0cb6) (ReplayFast.packedGroup 6 0x2f479480c10ece017c70a8419075d0d5600882c502e602845af891f1bd628f20b9c01102e60b1637c80a11d3a2442101c2590da505ce00980a102e6080c4648011058a2c14008861f15f2150442a42c5a22618ec1a292d1162a15ec58742038022244431d92d1122505ce2ad8013014200442c881732226232410180110c3e290c58291950fbe1e1c9058a1684070d14518857b147105ce2c888ea81ef0be44908a3f05a64a22050c0f702e6028406f8b5f1256467c5a08461144a4acc59a40f782e603dc05041738142004c10182c504ba3a740b98b04858b0d541628e9d15f10f4e2be8e1903f10d5606f8e9d031e127c2618173160a16b457e872701b62bfc1e980c30e4a28741648ce882e711848cf8a2502e5080e10180a0858b004430f849f09ce498c33687d901c60b12101ce9d1615028600986b306aa1bd451e884b002211540508b090c76150410140a188c2127c0508b57161228941e78097166902862308bb5144a2eac04b80a08deb164451e435580260d5437a47278952004424f83e906a2187c2a083e51c760c3c1c7857716d51bd637a825714291bd6008861f08aa08b451543558022187c1aa46d39ed6482a116c63b04591ace5af855b8026004430f8a3f06ab06bc2ad422d9ed61932009c02f14ca004c46489168027004c31f802f08c229945128b2d233e377a009c02f002618fc0178b2d012e28d4050c0df02a606bc2c88f751a5e3274050847f046e08b40d190d300f60d541d7463f805e2d2a319ce211ee918a60178f77146900be7cf802e8333066458245eb835e29ba1d0c5af0bd60e843db45d992a22adc47d45c5835a206a152c2e7054916ee29485b48b0302a42e2442d89fe2b5a14cc2990de910a641e8010884f464c008440d9eb20042163c66f058d102e5c18010878b008c55d43b181fa20621d4cae90021051e22f8146874700fc954439f8f3e00421cbc10f1e810d5614792c2869f0c1c1a7434d8cc641aa1a5c3f50e550d1624e8e9883230f140c842ab85ca10b213bc3c11f1107e62528828832b415400840f98df228f206bcc4f18a6039c624409185223d2a017c02f2185015e12e8a38805f00bc07c8057035e28f202bc02f002206bc31c84a5094e3d2c30a8bff1d6500be01781af16163a7451f402f805e11743f483f900ae06bc8cf8a250022024451e801101ae18ec6fb8dfb029e4abc5f740d7948e213c5c3409191f224cc4a78957246e1c9c31d814f064a116c1d481a480af00bc3f483f9233e006c22e8a25094e004420581af1e96052430a86330c5649d45488195000a001c00582d301ae16ec02b809104ee07e422d924084ef1294336924901da08c60718c5083f329045b292b316c502468cf8a2523aa05cc86e9189052232bc50a4057894e3d2c319919f003618ac22e8a2502922a4400585bb24ea185420587e907f210440fc805723e63c441cf809083f3475486e9189052232bc47e4195a33e006c22e8a25094e21b4548800b0cd505ce74e8afd25662bfa07cc2df002241fc17c80f91ee100be0178b051d3a06bc51c40f982661cfc2138e730f0e317a07bcf97161102461cb866d004e38c425288ed0ff61ff47298eb92282459439b814b029a01e444440879e42481c91388ec80af23bc74e8922805f00bc2538f4b0c2a097400882ff0e7e1e1c359402f835e06cc4888e9d11d500460088090802711845128a648023004c1a2802f0022021c22e819500ae004e04383450022004c76686631ea239bc09982cf10f5015e017801300220d1404380570c5205cc12e86311ea241d4099830f074609da02bcb8517322db458284a3012e17640b7825d155100be009834501be021c22e8a251d9a3c1c15582ed03f20bec0178741035e054c75586d50b52491468b8d271bf202f406c8e35077e09bc118822301ee03e402b8d3119fe343c15c8d088557021c00887e90c623abc1be907483f32e645b68b050bb2198412e8e6b0dee16bc52286d3171905ce6008eff1765004e0088345010e1174009817303f2065678a920f035e065213bcbf51802025c1ef8fc3108d07e60098b0710c60d1406f8f0702e6004404382fb0e7a1b942dc80df1e0e2b840c2809717e905ce1a280df010e004422e8a25160e00bc0bd8669081212ec31882cb17ee1f1483a402f9e0e2d12009c0110cd20d1404384a700260ec42068345160e37dc51d4013810e19a406f84a708ba12ec512907909ae437c1288095257d00465ad802f094a004c0088345010e0d5443e8879170a2e645b680970cae17640b791f3191619b472184290e663b2c0b9834b069a0aac1568ed50b02183c31f81f8805f021c1a28011002600bc7668277162d00be2538b85005e2db404b87550cda20bc5c6401396b6203c0098b06901f00444078087094e3442017c4a511822e12008c80f068a037c043845d00223b340d7802f1e0e0bec39e8b171e222d6a1aac6291e0209dc5dc401196b6021c1a280df101e2c1c00880139e022d72008c17b094e102433782e919e6004425d84a7081205ec337848f06a60d541748d51259e11740a38ee1003a3e4c02c8e23002618cc921480f868a2c1c4078a3b1bee2cca407c867160e0d1406f880f125d219e583834504ba2d12431c2dd16b918a616a85d917710d16314891d068a021a13fc27f1cf9217e0d98f08881b)) (q (ReplayFast.packedGroup 6 0xa148f68cf51a0a34946908553046e088c11c8d3f193a344c6a2854103060aa42ae835f0f1100be790873d1d761b9439d873305aa004c008863b035a1744017826716a2129432d858f051a1cd2017c73302de0b445618c151822129432d8c8b246600ba06ec0131625024e02b80a100262c0c00980dd0356004404986631f3e299422a849f143a246458982cf079e08b404b861517fa2cba049c0110c76004c5a6891916a22c4c968809281bb03740a2c0131605037650e801301ba355c940849112322c4c597921910c10376008863b0ba2004c48c8b5116263c840b782d50e761cf439986e51d763e64017c16f0022129432d92d1005d015e009805725062d4a050c01316a5015e02b801300b70bfc90c891880af004c581873f0f0e004c0088b671501014613380af15a500be5678c8b1ce219fc013861d0dc1004e00880570df2037402b802f0026245c02889108027037402b8011002600bc3fc80511ece29da028c40505be00440b68bf9055e46747cb855f0c220142009c02f0026016c05080bf893e128c59640a180ae063c06e82df0d2a05b4178818680b7015c06e802f028a299442e885b0141004e02b816d00220374009802f0302299424f8bf1017e2c5416f8d6f0c2a016a05fc0bf084d06061f9856c81bb015c74e89110322004406e85d1005e1fe424f825d0326015c009816d09562a4c0c082d714da0b3c87341819f2e2be206ec1910302037402b80130ada00bc48b801108aa10140b684b905022c1431d8dfb029e1bc4379875b0dca3854151894b0e52135c16790170c2a0eca151c3e9064a254a140c057031e004c2b683bf005e245c255919f07e63ed431b928109ae05b4140892914d22522140c49f00221154202816d05021ca404d894c850312e44938dfb029e426a06ec02f0302245c0088455080a015c009895f0ada0fb44ac83250972063c008908111f6037449a41818322015c0c78013095612ec0c986630ada06041df828109ae09443928f97160a3ed41f686450c8621dc41d92b08503015c0098193095612e4017801125020b3c5328b05202e101422a849f0c7637ec0a786150de21bcc70a87870eb63e8420b419380ae06447fd816d0c7e127c5368057031e0bbc7fd8a51002506460c88011032600bc3fc84550026015c1658281202e185448890a700210a060c880571d3a24d20c8c193002619a425582cb054615b4347819109ae02548348cc28323004c16590170c5e19a4255868f050241e4009805704ba3e5c006884315fa3af40c88e588547015c0c9825d14cd064e0c984611236004c165866900ae05b40c784ab097628942c292c90d1e135c05b83ed0be217fc2ec801b1c5639e42c58443011606fc846419380ae004c0178011059605145328b0508aa18ec6fd8f970de6095c3c3864d0c2a405c55741458026161426b80950289015e23080110326015c1aa801309560a8c88981b309aa0fbc5198a308547064c02b8355002218e478e87d30e8a23ac5ff82a28327015c1aa836f06da015c1aa836f08c2004c51288c925920fb401783a1080a127c0c984790549064e25b801111ea23cc477834903250a9602b835522860a9223cc01306aa00bc16791d7059e203451843a18022245c5268dd71d262cb21b7c36f06aa28e21b7c46106aa004c51285851192135c0a28681013623ca1b6c3a9149d0d567bb8012860b0f2c162c54107410a9626b801114da49b423991cb0e75064e0b786bc829b37648018cca80af004c255924f00ad03067938511075d015e0098f7711d600bc02b80c1032605bc0a68a65093e004c7bb82eb1852061a0a6c0131eee118433184ab25920bac0a686a68327015c0098f771459061e0098a5114d905362f892b08183004c7bb8a3e80af004c06081870b0a05342c8805711d5061e26b8ac504a2094c47587f7123605ce1748a6a829b2a145ac40c1802603040a682d302e5053606080130cd212ac1658f77029a0bcc60e84790d1e24e46d1414d8596365c0a6826e818303040098669095600442c282cd030e0b4c33382bd147e405c79586a724f6258430a86450ac648444159185104d061e00982cd0022030422a81871242164480b88ed0c2a064a0c3c013059a00440608455030e164480b86151456064e31d9208830f03045858013059a161424f801108aa19a4255863b24120bf430a873d1ff22ff4372875f0aee2cdc04b819306de061c1b6419388c20efc1ef85eb09a905ce1658d81029b0b2c15e84d71d9229ac965814585963b246d840c18c52004a05fc0110c720aac3da86e501c6381a050c01108aa0b7c0b68639152e3c1402d8ec105f204dc09a814d0c32188432f873b0e7e064c8c88787017e1adc328405197f20a942948ec30f0e18e422a864d0ca2229c31081e9060a01443d0870d03b1004e00980a115722c2474e80a180261a540508173036628f44348eab0196051406090b082e7028448f8011005e2d2422a801316120b744258f8d150d030609882ec8143004c32b802f0022028475f8b0114ea2be2050c657005e004475f8b01145642441698666802700441628173005e004c0088455093e0284060835502e60044009845516322d5c5848a8705aa3fbc7128f828833389c5b340c1919211844b188f9233e28940a981af12ae3dd488b894f08fe0efc1a4895b0346) (ReplayFast.packedGroup 6 0x1fa41b18dc48cbf0d9432646599b7a194e19a8dc48ca301bc070809c8c9b03bc46d464b9b8a0d846de46479c9a36f221acd790aae10d20fbc70f03ed19163508d7887d33714661836386ca0d8c1f44643a23633a231fc583068918ce1d68e1c86130c24697462f9b8a0e844694629a22a35e2215c42b12ba26aa308cf4513c917ae4d189a105aa267a2ecc9a30b8b268416c89b28b1f268c12e88d28b17455c4d9458582a618ca1d0c0f101d603cc1d0455f92ca036c674855b91a614fe06189a68a2325ac188896e8a07488c6e544b7862227ca23cd1391af1118e36f89a28887265c4f588df016e0264661442b85d622f46db442993c2187c4ed44278b4a0e7c6e744198c3e469a206cbed07fe3712205c9d713c6277c4ed857b06220fa66e792171b790f6e529857b14bd0f3e1ed83cf176e2f921d4c3a917d50f6e52d8a6f05b2293a1e7c2df05ca2e821d2cb37074a292c16c8a5287530b9416f8ba4874b0b7c1728b9a874333a44458cc2873f0e7c4cc89ed0b0628321cfc39f09ae15fc4f8439f8afa40aa1b7c5731cb50db6571838f072a00fc18f84e51d010d7e31c86570a050d5600884a3094a2f121a6c01117b62cb43238a5686872f9c09e8a5e8617194c5e242f5981a294a13dc011191619b413d86e30c3e1a6452e427b80222f6413d8a5685df2e7c5d1861f17490b162528e96855f00445f5866d174d0aa600888f1012e294a152d2a11a550a8e105826e850b079c6a742238416088a140ca290b3d095e9598bc8849b117470042398f5e07e211bc2370afa15fc5e2423797c6160c5e0422d8022025404d893a8447328c8468f551c9106ae37687e5235506a60b680c306021b3c36887310dca118c93441a780222c7a0cac5ad1735064e9598bce830f2dec37c892483030e942d7902d110e10cc3b587ef1f95052e59285af163d05160088b208277004459440dd8a82116c1f28639074e107419282c50ea6039c1a1406780222c9202bc011164d00be2528f38802b004459540138c2a187c7a58a648023015c1cf878b1c6205146fd87970e8a1e3c3c3801108b200bc53b824d0e462be40098b090cd20054582920b1ece1854585806701b900565848ab1002a3a9458540138022015c1cf878b1c6205146fd8a770f1e1e1c009861f0a8e192a009c057073e1e2c71881451bf629dc2148259160a05b47568b0b002211643918af90cde1e5c3a282f905a61e343728499031606541258027011e00bc0098003036a2114420878f0f0e3aec2598163030202f4901842b0866052c7e484710ca204ec30b861d0a7e1ae20c0c4590252414c1f88afd15fe1f9c2a385ab0d5619420a2c057073e1e3c3c38011005e28ac5b38a1480cf0f6c32c405780ce015a07bc6e51725019e74e814480af004c51b802f805e015c033801109321f5496b82dd15f1019e03392d705a60b74944891080cf10a412b806725ad037658481871561028616685991c15019e16e8a7680af00bc02b801319aa082c0088b0323fa1064540405780ae00ba02dc01b019e0c2c451405780ae004434a81530026335402d82ed001a287442b8b13123217143309169035a2b545a187f3035242c40d3806708aa1d140e78f5705ee2a048a88c5880b7015c0088153002605ec098800d143a215c48c82c9035a2b5461690f502aa2cec00e8a8122a2073c683824b04ce0c145a6405780260ea458980570026335450e80110c723b0423982f90e7a1b947cc80131a81015e0098cd505f200440098cd50e763b2c76d8b50805f00bc02b801100b6093453b840b14f1016e1cf87970e8a063c02d80df250603da02dc011073e1e5c3a2824d05fe094447e4057805e028402b8013035a4a0c10591fd00b609ac690405b8026082c8fe8ef90cc6016c251809b16060f3c589405b8ef62cba02bc0a1005e015c009801101ba246404a81931f3e299422a849f0022004c48c805b0e7a1cfc372878717262da45d88fef15310376009820b04d203740c081930cc61dec05b8cb68327004c02d873d0dca2c4c6458b508323082c68e828523f60b1a0c0c013012a246206ec2511231029e814824881270a1473e402f805e024c0c0839f014e004420580dd0f1e1e1c22c891114ee151c881865105a618dc35240a781ba0e7c3cb87450f1e1e1c0088499001a244c5598af90c76064c053819083272124006801116320be401082d30b8a2c4206ec0dd0326102c53b419384ae10a206ec39f0f1e1e1c008845915662be4482861501ba064c622900c832700441678849001a126420682d3069a064658a916f14f10376008839f0f1e1e1c57c84590c76241430a87970e8a2c6492880dc8303024c017895525ad05662568a64812700bc049928302b2060448880110932246c8b788fc830f35bc57e4181873e1e5c3a29251240e2a0a0acc17b0cde0ba46a88a6b030219bc174817b02b2241c941839f0f2e1d143c78787002211644818911059218ec32882ff11fa37940f4816318c906060c0842904ae29da0c1c4ad1e9506061cf87970e8a1e3c3c3801108b218ec48292510c2a2a1c06ec02114fe117c0a484231de60c3c4328a7c812700bc1cf87970e8a063c2148a8901ed00be0098b030126015c0178e0305e9029e1678599014e3112017c011035a004c06e816f1e421cec0178c1b183234bc168828f051a))))) (q (q (q (ReplayFast.packedGroup 6 0x31f46d180b31986352407688d10106236c24a807b0aee130c1ea84571b8a131c201878d0bf616643af8ebb1b96239419c9230816731f403d808303fa169c3228dca80f701ec6e78cc301660d8a1b3c10b1a5d02ce73480b284fb082c0e940b380f6330c63e80b31b9e020c13e90f3099d02ce03d8cc31b9e02cc1b1c3e91b8902ce05983630ace31f21b2c5f50abd0d8e1df80b300f6368c1b1807b1986373c28b864686c7330c00f8dcf1b4608746b581ed0dba07ee38186c50ca233a40868d2e8167368c03d8cc31b9e02cc6e283a106ca236a059c0b318fa01ec6618083098607ec1248e4d1b7a179420141fb816631f403d8cc31b9e368c10e8083098623444c880e306ce33a46de840307fa43f486640b380f6330c6e78da3043a03b446d836311a101ee03d80b30236044c062c68d1b8902ce03d8dcf010639dc05b82331ad608946c5820b098631f43468dc50d66202c37d870f016644d467440b3a1aa36f4351840280f701ec206807b0066368c6e78083098602dc059807f048207ec05a862e80f7373c6d18c7d08ee43e46c5803d084e020c26180b300da01ec67480e7008e22c438a86cb018a063c6a5447798fa11dc213c42703f911de63e8dcf1b4635ac04184c3016e090403f80b3007e36f419a8dc508ee374428185f5080511de63e821b03da202c37e871b0df61c1c2eb8d3d0d6e35e46748ae50a050e8e6b58da30a1e17ec1d185a31fce36f42b48dd10a1a362c09c8477223d191622192228b4f130c2fd8402816b00cc08a80b51b16169c6e581e91af216ee02a806a8b4f157408a86cf08060ff475a80550ba217d41cd8ce91af2374445887390b7507ee26184351b8a231c0fd83e3120110d60198115016a362c6d18dcf08060ff41cd85a719d210d44588dcb0c0a1c4c2de86b1229a191221ac5d10d9e17d402a84351ba11b3e019811500d51af608190cf08051ae601e84030ba21c4405a8d8a8d6f039c13041fd83fa3712359ccaf0c02100a351c6010d2f0ce46e5468d8d1a36f463e8fdf0a261a4e19d8dca8d1b0cd463e46738a3608d48ad466784423d8a32fc7ad19d11936084806a8c870ccc6e546299b1601c489845e58ba2373c2828da3043a00ac04184c307fa169c67480e31cca1b1c35d86a31ba217d42de8dcb229a18a22d3c03700a601aa2b3c11f1a5d157e295890c8a2f371400f80ed0106130c10e850506ce029436086c70d921aec19c86a31b9637442fa83fb07360eb4674804700de031a13ec5d118fa020c261827d1b8a18042fc8dcb1ba2145c1cd83fd04ce0ce46de8e4d0d65145e2ab8dcb0a4a31f419c8dbd1c9a35ac657821f10164a8c37d427d86ca03bc2e8801f06760cd46e58dbd0bee39346e88d6b0aae087c283827c89a301c403786431b15133e26184031b8a03bc1b283e1129507ee6e28dcf0c1a0d840fd44438a323f7a0fec33b066a372c0fdd2a51b7907de08e8d2e810726ac04181f707f207ea0fbc1f7010607f4661840d822234ba0fec1f703fa368c041840d023e430c7938672881b3714333840d13da373c2f285dd1b96102c6e8442b873a27e2206c3650bc627b20fbcc7d03ee330c041840d084f0464697440d8fd2371480183aa881714ac2a641f783fa10ac04781f7084e12ac334868d0d1e135c28b8e49195107de63e801f03fa368c04180df08560a9c105840b1b1601c404e81f70d81102e041840b011e07f4206810d218626941b192170ce5103604183ef03fa10ac61b8c3b024a06c4267808b1b6e259492e89a28817199c4d243ab866a36f20fec08321e607ee95b8083935607ec6d1842b0886020c05b8cc303fa236c4688ca91a92087401b8dcf21f615a428d85a72022459c3268dbc83fb020c05b8cc303f6368c1d08dc51a5e133c0fe83ed1eea157a0fec4d704aa02644f6408391a6110c0fd8da308560e846e2808307da0eac66190d3006633a4059869303fa34bc7e7815f1b7a1a5c28880c313ce0c444fa43ab83f6368c1d08dc501060fb4221808f01c633a40298ac7047e00dc035408383f6368c1d08dc5088610ac61b8c3b0106330c01980b303fa34bc7e784cf02be36f403e86970cd2102c12e89ed0622280a041c1fb1b460e846e2840d01c633a41d5844300a634bc267808f085630dc61d8083091e19a40d791dd03fa159c122444398fa110c66188d303f6368c32f80e71a5e33a426884cf00f6435492c86739f3a36f232fc7e91b8a400c1d08dbd11b619361888916888707ec6d18c7d01da234a1b1c08f1b9e09241b3864683f739a463e81fb016e330c22182710cbe373c2ff87e91b8a0d8c326465f98fa07ec05b8cc3088609c4215865f1b8a0fb433946b39ad6087c65a46738abe05ec46986731b16085c50e4673a06a30dc61d80e11a5e33a42678aef0ce6123a0fdc1fb13550fa61b289a483f70fa4138842b054e39dc66186b303f617fc33f46b387d209c4215867f07da157c76786928cff058c937464b846a32ba1f4cc7d04e219fc32585ff04761fa41f4464b84e231f433f8dcf0d66330c119897b195e1804952864a8d67373c63e827108560a9c0fd865f044237143008caf12f51aae37f827885730ae46bc46a598fa35ac65781e30a1e3c5c6bc468183ca372a0fdcd8b1b9e082c0478071048e07ec72687151b7a1b141b392c48cff236c03189808ccf) (q (ReplayFast.packedGroup 6 0x13f429283131b7906e61058dcf0aae0d6c11e915d22b60e647208dcb09fa147c6bc8dbd0a4a374c0dc831386060a4c143831319ed08f66e78d6b043e0764661412f8056082c6e7802500ee31f411e812f1b16085c66188911b96488c4488dcb06fe07ea097cc7d025e372c14ece41244504be01283991af201240dc807706b6224428a8cc303a6390400f80411b7a0e4c67b83030c020a7467480e100de027c361874b0d5e2bd4097905d1ba50a76087826c847b31f46b5823d1af2078c4bd423d9b9e00ac6b582151b16087c661820b1ba201dc11e8dcb0ba60a74674922306fe37147de860308550a76661807f040a13b43d6423d8056082c6e782151b16087c661807f004a081427684e51ba201dc5728ce903be41342a786011b8a0e744d3402b9ba2373c2ab802500ee0d6c0158dcb0a4a174c21687a50f521c3c3c2874b047a0a7463e83311b162bc489885b519d201c41cd80531442330a198d2c70a3e14846e98dbd15ea0a4c67b429d847a374403b835b085a1eac36287a50e0e0ce46de829d082635e214ec02500ee0d6c1cc8e411b1608cc6618071003e028a11ecdd100ee0d6c21687ab0d8a1ea437f87a50e1e35ac1e28c7d047a362c5788ce904f23ad466142798052399a11ec07706b610b43d486ff1ad60f1463e87a50e0e009411e8d7903ca1b748958cc319d208941d8423d9ad60f1463e80251d16013c661802904f1013e11290448057373c6e8802500ee0d6c02788910a2a330c11e8c7d258e362c03891310e2a1b140518027005633dc6de829d0306442a11ec0251122330c6e8807706b6007c11e85150aae0e641108d7903a639040dc8529008236f467b83030a0a0a541438dd3062736d4130caf50c1e1d2211ecdf51b15013e6b58077004a37446e7804f18fa08bc661802906b608f4674806f01461b0c37f81610e8e33da11ec10700a601ac7e386010aa508be6b585070aae0d6c0ec8d8b1d6a33a457887170d76161c0fec5d10aa5076608980331c3d013e6b585071ba2013c66181d91af235ac5728ce900de038445d404f8a0e37440278d8b03ae35e40ecc04903c614a423681d883af008c2838ae519d22bc438986ff0399013e0128225131900066e78dcb06b60dfc0278001041614ec96a400189fe368c2f0835b227235e40f485270002362c0e3c2290a75013e6de8dcf1b96368c61a8c391ba207f46bc81c703d206e42928557060613fc2f0842d066e0cc43d287a90d761c1c3c287830f461c840eb81d90b6618f432e854904be0b74027901b0ad507f608a80370b75071e105881725a902ce029864c804b39a401240759b1600062ae9067000101562f180eb088a09843d384dc808f0154367402598fa01dc6d1804700ea009410580b31b8a01e40e38c8080cb1afc03241c78ad2146c64d40b380ee0df46de83391b9617ec2a9402580ea011c63e8da3004a37143498077008e01d46d18c7d004a02cc661801f06b6371407980a50d821c3c7318cc31ba218a46e88da318fa3714079822b238e33a40948fbd073a2422059cc7d004a371403b807987160eaa012c07706b60df41c28dbd1986009407680a50d861ac419c8dcb00f235e469e83651ba101e6298867880eb011c63e8da300ee0d6c6e780751986007c10e80ed014a1b0c36386c50d621aec38f80791b8a1a4c661821d003e01dc1ad80ed014a1b0c35f850b1af20124059407986b6087403c8dd101da0d946e585e103e60982059c1e700c901e692d8d3d085a14146bc8dcb1b7a14c47424075808e01d41058c7d00f23714602869280f301dc1bf807880eb26346d18c7d00ea37140798077015e234a03ac0751b9d01e6602850280eb01dc1bf8dbd18fa1a5c02380771b4631f403a8dd106ca011a03ac37f1b7a14141ad925b0f4a1c1c3878d3d067235e46e58531180a08a46c588b10cbd011e63e8da300ee0d6c6b5802303da011c03a8cc31a9203b405291230d8501d61c2838b0cb1011e63e8da31ad607b4011807706b6373c10d88130e061b1402387091985011e6d18dcf1ad6086c63e802303da204c37e871b008e37142f1912e808f01dc1ad8da31b9e35ac283821b18fa008c0f688130e0a1aec92d8dd10df61c3c1bf8dbd0672372c059804700ea33a4458853b1b1501d66b58da30436040c1d684d70801011e03b835b1b46373c6b585070436008c0f688130e0a1aec92d8dd10e061d341bf8dbd0672372c29580b306260904057856f0c6633a4073804700ea43dc46f407580ee0d6c38286bb016610441df8c351872130c249903b08021e2c1cd81c700f201d43bf86550ab242b42c486771f1e374a0e3d13f0df502ce2e885f50b0e155c6e84083866636f203bce6900ed01ee7378ff280ef01dc03d8083016637140fe81c71b9507f663e80b303f70cec6e241c78bfa231a059c07700f617fc04184c321e6100a04ec11b047602da03bcc7d00ee02746e28e4d0755027663e8da30166330c076801f00ee39342818cc300f617ec87d8d8b195201c404e86c10e1e44c47318dd0816701dc03d823d016e109c63e407798fa01dc6e28da31ad607b404183d5130101de04184c300f602cc03b8d49198631f46d18d6b03da008c0fd81c680ef037c63e8443020633a42818047088636f46d18d6b03da17ec1d183fb041608bc1cd81b71b161bec03b913e8167) (ReplayFast.packedGroup 6 0x17541dc8b3c818f0894136404f8066013c6bc80190022044c63e82211ad608cc063422183c629ea027c0331b9e013c6c541e583c631f2063c8911c82372c6de8339018d013e6bc8019011e092c139820b046635ac02780b183c6072a027c01115462a8447f849907ce43b446184df005a1bec4094033809e012c11280191ba200440198101023633a46e29035073a0ee458f403380fe0894058803f006636f463e92231b961804329404f809e22441198dcb03ca044c14e41e5846639046de88911b96412c19c925f18f9013e11085f70bf2373c6bc8d8b1ad6372c6e2855d0a4e08540f2804f066629cc7308dbd04ce435467442218032373c6bc8d8b1ad63744008821514f62c8c55a81e303ca099c63e8dcb122a18041178dc507ba2c720fdcb2303df00444d541ed8a6a0eda0ecce450859074e0e98dbb067631d20e9c333066a31e20ddc1bb1b8d073662e8c7b042a31aa0dbc1b71b8106e60dc87b28377359410a8d86837306e40f281eb18b906e66b28c7903c635da0dbcd85042a358a052c58f1359028e40e89e2813f48b44d14031806203cc0768cba811314ac03cc5150aa101de892856f0ae64a9a037c55b12c901060d785848063312c0788c828057395469e4025804a31740f98d64804b07bc0f68c788033009401580310be600642af8dcb0ce606e200cc02b004a00c46b58019008231f489c8d7903ca0222020c5f300be1a9200ccd6b006200ac012807706b6006463e806f1b8a01046c58079198600a410982790d861bfc6f785010113398c6e540798476044c2f9826c808300c4015802500ee30dc61d8227008212c41c388ad00e3190c6de406f806200ac012807706b630dc61d837d070a0e046de8cc30082362c1098279212e06da020c5630be6089c3ce817f0cd219bc22685a0803335ac0158025006217cc03b805f0082371400c8d8b00f2330c10983630816372a00cc0310056009403b8c371876070c1138e51206a006404481d90a1e14ac7e688ac8083017c6b5803100ee0d6c1be83851b7a330c28680411b16084c13c9097223901060188077070200ac2b180250be630dc61d82271ca21e740bf80890cd215940ec4031839600c46e580411af201dc012802b1b9e013c661801f06b601c4674806f01c2029404f4071804a00ac03b8dcf0062372c0278cc3003e028c1ad86671b1601c4052c6c30d62104a051c0311b9600ac6b580a3195e079423c40a380ee00940158dcf0062372c0278cc30052087c1ad86dd0e061b1413c80a3014a362c036806f081e33a40dd8dc501de072e7348c7c837717e41cb86331c6a14cc7e9404f809e35ac11981bb18fa044c7208dbd04da17e434e41bb83f6020e1bf9220809f012c6c5855d06b608540278c7d227235e40f291391af2149c0258d8b042a157427f8e6119d2014c51083ad1b8a177c2c387a90dfe204c016816119ed013e27f835b078a1c1435d83390b0e36f42ef837f1b8900c601580250bee14ac48680411af2020c6b581e318fa01dc012802b009e330c0148dcf043e14ac2fb835b037633a4037854f0146144c36180311b7906ee083827081070094015852b0bee020c4868d6a825f08842b78c9a80e301c410b80a2810701dc012802b008235e40278cc30a5617dc6e7835b043e00a436e87030d8a09e405280a31b1601bc70e8ce9075a232c6e2839301de442c63e404f8a5617dc6e788911ad6012c6c5855d042a013c0f18c7d1d6a33a43cc8713010600c601881cc809f22446b5804b1b16085429585f7009e33a426f86fb036e020e7178dbc809f17dc0808270809715bc02740418a6e00ae0208dcb004a00ac0258673046a0a72020c0250056012c28d82351ba201dc1ad81d31c8201046de8cf70606020c6c581bb0ac20c4c6bc8529052a0a1c6e98db50a120982041c04b0056009411a851b03a6001c2fe8077115e473425886691879012e015802500ee35ac097804b1b96020c674911b0661020e6b5804b1b9608f46bc81e50a0200ac6e880770106330c01481ca8663362c1098083198508f6025802b229607666e581b980ee31f419d922306fa3712025c12f1ad606e4015802500ee17f40258d8b0426330c1c2838b1b8a36f419a80c7866231f2025c077004a00ac6b581b903b235e46e8835b223633a4025823d1986134401483a1013e1b0c36086b10d9244ac06381e3073a0cda1d0c0e101ca0cde63e8c2b1b8908f6240802a83b3143c11e412f9ad607646e58337025e362a041c3850716020c6e2412f80560d8c63e8dd10ac206e4012807706b604bc019811324be02c21b1c07706b60f1438186c504f20ce41b143379ad607640dc833700550d8e6de838b19850cde6b58dcb00ee0d6c2408e51198601b401480a30d561b0a0eccd6b037200ac6e8802500ee0d6c2fe81d91b16158453983131af2078c63e8331025f330c268812e8663044c13643138056143c012823d8bfa3c5a0ecc025005635ac6e8807706b6446c674823d229235e402581d91986134401480a30d861b0436481cd1b7a0df46e2839d01ca031a0e6c6ff0a1a073211ec02b1ad606e401285fd0d4a29ca0dcc02b1ba2009403b835b041608ec1138cc31b1613442b0812f9b9a09e2015cdd1004a01dc1ad8dcf0aae00ac105812f0372362c0dd8217042a330c6b588911436456c6e58dd31c82))) (q (q (ReplayFast.packedGroup 6 0x3ce07680f319890b961728a2e86870b2c58643378c3e39c442a87df0a861e1c5688a8c866316e45324313956a0b245d0430b82ca2972184c01104a62632181c63b1bd20bfa101c4a900220c0c101897c8607185430f8f4b1379021e0bb84a9002211844d080870e7a1cfc75d84e70f0e00441f2854108b63f947d189bc851f0044147808712ce235c4da825d20290bee00888e313a225d44e0825d07990a3e008873b0e7a38c475d828f05f626d467889c885f7004470d916d13710ae6471899b13de20144fd429d84de36ca147c96b22da259a13cc01104a6097446842738ebe3aec918426d84a24742081c25300221bdc93b82fb11ae16ac2d7873b0e7a272c76581030ebe15ac05e846508de3ee48f889c8847b0044507823d1415099600889a484c709bc94c42618f7617b212fc253002208ec18289ca847b2ba44e7423b84a6464a119c011135908be00888e704532ba446b422582da195c721830a83cf04f41a18a5714a6195c0f342178936287a077cda5196603bc63742158f2626a20f9c01112c907a684889a883cf0a0407441d78c6a26520e9c0111365072e008865702ae49fa0c6ceb101d105de00889ae82cb0a3c1d7415d802226c20abc2df12c9040e16f919081e3187c11c40e9893a47a2058c011133d02761dd83b9087611ec26a401f9bb635b410a8d90803300444bd4001816200041b38270800331f400c8dc50d2603c46e88c7d016209ac000823b0206330a00ccc7d016233a407480190022000400f815704e6192c47f401f98fa02c40008019013a330c00f8ce901d200440788dd102ae09cc47f820b044e08d43598d8b06b62bc4727917282af43cc05841038002143c11382351b163c5c15c8d6a81d303a400040b19b4631f400c80110162372c0f98a7a816300042878f1718fa368c6bc81e7016103a607480e11b8a330c04ec385013903c67318000816b074c05a40eb99b6084c66c407980f2312a072cbe10022282a071c0fd247d02d66df8c77067236e203ccc6b04263172023c079008e02d2062c15702ed01e603c8c8c816b33740728d9a806315a4018879c80f332c40758cba808f03c40718ce4806319a40bf4023806231b465880ef1b3500060118001008e14dc1cc8da3003200446e78dd10bae2c941cc80788167087c66140478032004453d80230a16452c65740019b9e008c00085d1008e02d46d185e10166372a05ac047000217446e780230166372c2ef8dc521e609c2023cd8b1b9e35ac10a8047048200640088ab4808f362c6e78d6b042a00042e880190022008c55a8247008e374489c8271015e046c0624047842a174c2ea8dcb1b8a011c0eb8c7c8167145478b40019b1600640088dcf004605740598da325aa2ad41228103031a33a4458870f0e32097c13180e701d631f46e28365000202d2081c15d0166006400892d5156a09146d18d8b1b9e008c03c8bdf02ca037c057826317821c6438788b119d2040c1ea8dc482cb0064008802302ba02cc03c8da3187630dc4a08d2f02c6056c0b28c7d0a72039c32f407980f21812059c0230a6e05746c5802322a233a401980190022373c0f48cc3042e2ad413380b3039507a644882330c06046c134415d804614dc00c80111b16373c6b58215156a091c283855d004605742c3835b164a00640088d8b1b9e35ac10a8ab50482091c1338ddd03b505766e88dcf042a1e943d4870f0dfe2bc46748ae51b963ad41e28c7c804b00946ac8c6d03e2367203cc53100f102ce07080548107082c102407599ce084466d406780fe08a482540658cc642b202ac91500930044469403380ce26b2015c8e100222502011c0331af2008c0158dcb1b4607a46e785e100320044551402b806635e42a980238ba2368c6e7802b1b961834302852703d2008c024805519860874539824515be1b346744055800210d2024cda303d2373c00c80111ad6086c539824115be33a472a86a08047368c0158dcb03d218342e8802300920fdc7269222809317440158dcb0c1a368c0f4802318fa01246e780190022015466180ed003e087413280650e39015630685d1007a368c6e581e91b9e13fc293805519d2403c35e820b04520d6c03a405583d2020c35c402398fa373c27f8da3003200446b5821b004629cc385824901ce33a445592228057368c6e7801900220574112802b18fa02cc29585f51d0a37146de836100aa33a46e78da3044a02245398eb5049102ce6e78da3044a29cc2e88019002218246e8927319d202cc75a8037049100ae11285d1005637442fa8dc501e6099438e86ff101602246b542258416087410d8cc3180a35aa0aecda303c2079c6b58c7d0a2a30ec61b855102ce0574296422180c625120fbc47f22ed078e0088b91106500ce01980b18032004453d40338066330c6bc8dcf03ee078c6bc80b1039606fc0f58dcb0c0217dc28a8dc5111a374486c82c1061233a20fbc033198635e46e7822103c709c40f181f718f9078e0f181eb1ad6372c2af8dd11a5e048c0858dc5058233a2110c019002200cc66180b10442099c55a8e41013605c458e42219af2072c00c801103d6372c3008dc501de250c4a3893f08b23ec43cf40b19af202c46b541eda06a172c7468f6303d9031e23e8626809f11fc80040338066013c02582251b9e37440638101023633a46e29035073a) (ReplayFast.packedGroup 6 0xbc06180f7042a27541408a0881ef02fc33a802f01860b2410a899d141218fc4e240bf809a02fc07b8197059e135c255802f033206c434f890f08b613641df81a91412283c4ff849b096e15fc5de41a98d3e06a44e389d910fe277a0d4c25f0465066611788d8832f03dc21389e281ef0b2c0ae89e2817f01340178b37017e03dc25582cf13ae264446d89c904763c8c4f640f7805e27c205fc2cb13e101360268b27009a05da043c32520420dc43b584330fde3b52026c461005e021c0268bc713ca227c45080bf1eee4b2453083bf256605b45e98f9910721b9c3748be50ea61dd43b080f11f3e2f72078c54108b6025c2518311166247e41d98abf06d604dc09a83270652188430c85790f0102fe4f2802f178e2fac05f8bdd0fd2430c0d78a6125662f4c1f687e117c902fe5f5861f13ca00bc5e3809713ca2fac0178bc703520abc53082c902da2ad40d58728809b01347cf804d010e00bc16582cf156a118496483bf1eee03c405f80f7032e05b47cc92bb0dc61a645b04197817e0bd452487630fe244ec7af40f797360e9407b83a881e30f144e3404d90a200bc04380f10332065c04b80bf05a2037c594804d0b5a06a413d8a49058a2e820d4c02f008206bc0b290d31939065e5cd8bc5032e2cb20ccc9c713c6276c0cbc661081503c604382c9033200bc06f82c9156a08b405b8c9d035e0d34078819702da3e6437687e511022ca20cbcab5005e297c3e1819681e32f140788a52833300bc06f80b7156a275c4f180990852065e2c18cd319a206068db8686810f2144008808703023ddc4bc82cb13aa118c0088f7712f205d48f789c4830300bc59b801107b2282424d84b71426187c71d85471315021e0088087059606047bb801101be065c41c823d04ba464c4b382df020620020cbcf7708c2065c96483bf1002126c00882510132464c4b389cb05be0d2473f83110eba0daa0cbc011005e272416784432325021e0178087035206640cb83cc835306640d48011140e0b240eb41a982ba2ffc84841999ab60b4c00881e91361065e0ae849b0022187c8bc918112cd021e008808713e1060657489cc81bb18b45bc40c393e227bc4f980878f262cb2017c087002200bc5934087934612a492788d308c243ac4d38475018600bc043926513a1030e0178461144a0392043c4a9249e015423a846121d6289404389f9137609740a782db0a7e38a2043c08708ea00bc254846109a60efc51280e504f21cec12e90151381021e4d184a9249e234c23a846121d628944d38033032e26ca017c02f010e037400884a908c2134c1df90eb144a493c16782cb156a030c02a801103522c7a061c02b179a06645d0402f8952493c02a818101ba00bc04380110952118426983bf21d6289411c8ab50592030c5e88b9d072e2dca061c0c30022118426983bf08b615041818b29094a004c5b0865b1ce2113c3ec86370d5108e600881a907022f420c0c08701ba0044254846109a60efc8758a25249e00ac5e680c306062c1206ec087002212a47ba8a2e805f021c254924f0022245418280870952493c7ba8461144a43ac06e816d0022134c1df802f059e0b2c55a809506621b8c37486d50602030c1d08bd2805f004411c8ab505920c4c009818117a62ebc017418180220134252816d08b615040c08ba7089e39c42198f0b0fb10c4e1d38bea847300441898bd317a2004c11c43138022030c21a8b1b17d50c1623090eb144a021c0088bcd0952493c0158f7501ba05b426983bf060a0b3c1658ab5079e025473f83e6860b00445f2863917c6004c7f082390625037600888f114aa296c53080dd060a195c12a8fe908890c0e192845b0972053c31d84690fb9021e04389a284f339fc8398aac8407116c0618e2c810f12a423090eb144a3dd49278087059e0b2c26b8965040609e44698303139614fc8c743038186463c4d042038056273c4fc825124cd021e254924f11a612a49278461144a080c4d689b11eea021a101c2c90952493c23a8461144a08cc13c84770606080a23bc8e51f4a270a23ac4a91eea25920e5c1cb03a511b6508801117cd11364fe801117a1111652f801112ed110e12884d6886b07e45138300831b195c0c68fb2870315041c0442d89124ac2215c61113bd109e0088a1113a62ba450944199db63fd45bd43a9978e2f0c7af8b9a874f25145d28bd1075219840ba80c30b5e0e9c219904888272f1c7d68b7085030a0427341d78022075c1d8440d8022271484889bc85af004416b440b81d21f7c3c3918b00410b1631c816d0816103482f82c5126e025c5cd440d8cea187c1778917165a025c13d440b8c7205b425c84a50952166c205905f0cfa0b145cf87e3011e101445f834708e9102e31c86750c3e0bbc48b827b1fc2023c7048bc886cf196c2a0836687d300444d043e78dc60cc207bc0f70fd50f961d891a512d50e8e1d18a52879b00444d442d785ae02949244337866e2e6c2bd834516c106562e883cd032a39c43ec8e310cda0f3470d809716e10f361d683ab072e24920cac011094a06521e2c9691d1e26da1d8ca57002225ba1d6c9370022235a1d5c8f1002223321d1ca5d234a295a1d0c69917390e7674789248663062c0c2849f06610e5e70d88311c62187c8f98a64870307e4915889486cf1064074436589ca42ea1b1c14b1655)) (q (ReplayFast.packedGroup 6 0x2c948b78a7a821307e448a40f1802200ac591404d894a013206ec4a520ca494a06dc02b1355030e2be80c19c1e494a05bd2a11a89026e9298d0d0f1901366bd878d0dca3aec69c404180222bea017cb050a822dea015c04d00ae0104026809b009a00ac0b68041002200bc05b84ab059e493c26b822d06621ba43b08b1d17e62c9205bc02b0df202dc026813b0c3e1154026849f00560104019857b0fc219ec3ec87e30dd61de420b849f080a05b4008872903162ad41ae82c9203e0eb205bc04d0056063c0208011005e2f045e2861f0df224ec1e98ab505920652015c041009a00ac04dc85114c900ae020804d002200ac0178411013602dc0d98c1d0182111205bc1650212445a04dc04d093e0104008802f0136296c5298823103e0eac1ef80b705960b3c52484d717261b9c37487530eea1d8407840b78022294c24f85ad0889026e020804d005600bc7bb8011165200cc2c88011066d01060268011164e00bc026801101362ad4164802b233e006c020818f08c223240cc80b70186129c0a4886d23a6002c18640b780560134020801101362ad4167802f059206640e588c902da0d548cf80b7127a05d42cf40b7880a00441a492b3126e407c3b8859e808300bc026801101362ad41678355059200ac8cf8199119201042228a5514920aa41d583c7016e0ec40a48a2319160c3c92a40b782de0d2425a8405032e3d32020c8c90081026e02681990136082c015919f002200bc05b80db05a2198c06e8bd9179e114c10b805f061623240c040db816e01340cc802b233e23242c880db030300440c9894281b701340088a5c816f0664105802b233e013401780b705a2198c06e80db1eee232406183b081b700bc105804d016e0b44015866301ba066404d84a3233e004406d816d08c24b241df818b0dc61ba4718876103020c443b64181973a386c5b940db8136128c8cf80111eee232452a8a4905ea0eac9028fd5172502de02681990136082c015919f002200bc0c0818f119202dc06d40c38022030a0c0c19905960604015866f009a026c105919f002200bc25d85910762118446484a71956036e06d915519290606015804d0136082c8cf8011005e10440d5818f0396160c30f88c9016e036c8aa8c910302324a0e5d19f0022113495988c9128906ae8cf86f50b2209dc52a4199805e03dc02640c18746296a026c02b018230740e580c10356430c0cc804d03ae04f450280e513c215ec1eb831104e61cf44c389c105b63e0a0ebc13d1421072e46481ab8396030402681ab13be278c4f090c303d106ae0d581cb0182430c0cc802f224226c424881e6835700bc0d581cb8056467c0608199031e156c66b40c1836603020d4c253006503060d482cf09ae0b2c0cc818f005e02dc0e5826f05d622f406041cb83520b3c01780b70332063c2b684d7059600ac8cf82eb117a036c2ad8e79191e43842fc85f11b1a337a0d4c1b30332063c230802b005e072c0eb81a9094e05247a59023152221b4315800b0b820bac86c41a9839606a40cc89b1009a00bc25081e713be27840f4d1a513b5079e0c781e705f603920f3c18f051e273c501861f05ad075e0d48199031e00bc1ff8bed01b6156c67641cb835200bc0d5c2c90b4a0e7c052829c835306cc0cc818f0056467c2ad80db03520bac45e8cea83530664015919f0ab600bc164804d0356072c42881a8839728444fe88e50406270a0d5c9e111b226dc4ec83d9060506a692e82f90e761cf43af8ebb057206a44688993078e39fa0d4d095235611cc30f91ef1379066601581a9035612ac26c819907f20fbc167841b09ae013401785c906e600ca0ccc1a903563c5421b82cb0056198c16784bb0956106c159843d09b200bc05b819904c6135a0ccc2cf09ae00ac33184ab23b217e40cc8688835706a4861804d005606ac0e5896f12ee25d48d289728397430c48389af136226a45b7863b136a0d9c58241ab8352430c026802b005e467c0d5896f12ee25d44b685110936115430f83490782167c13b86b523ca1dc43bb853d0b561d942aa8761034a3e2c1b480e10aee23341fc8602835700ac861802f120e0b4402083f904ce03e47ce8d34808300ac8cf804102ca014c92f80d881bb117431880dc8353268c0d781f283330a6c27441978cb6065a084c1090081065e0b7877e82eb384c7cc4103845a2ad207ccadd242e1832061c257122d030625584bb187e331c6d3821d041e37543418d8e817f08c4626404d805e2692015c02b00ae00ac008804d017e12ac060924f128d030601580bf009a107c16784d705960044017893b075a02dc1168851122e0c4466480c1073a0eaa05fc0c3017e00ac008802f166e2fac4288bdd119246945f240c3817e00ac0618793036623248618a6481ef004458e40c3817e00ac00880c317b606cc86140c38056004444d889d017e00bc20881b3256e079c91c8164817f00ac008804d122900ae4d7802b017e013401780c30fd2129c07b83ef07f2072c4eb842b13be45ec4ec40f791b6233447388d9094242bc8c040c3805602fc026802f0186232437c83e512e5030e46688e711b249ac48b402b817e01340158f9f018500ae05f804d005e030c25582cb059e493c1d684d711b62334473891711b20b640ba86610556040c3be802b10722372061c0f911c902fe42880bf0cea) (ReplayFast.packedGroup 6 0x13243c686e50316004c0d68153059e2ad4165826b03924a5a009c04100262ca2020c011002626c2013cb77002226fa009c159004e010400981d28083009c0098b2a803725e40088a608027004c164801b005f2ad4008898c803700bc00d84970f9d006e32b8497003603dc4f0401b803600bc32b8acb009a089475386150c3e060c5ba402f803607cc01740138036004c24b806100221f3c4b3402f945e006e013801b03a6010400dc02f01220b2400d8011131a0044469826d133d006e04882c9005e00440139289185a0b4c00d809b012601cc404409b8022195c24b845701362e3c1e489fb212227d204dc011081a2702048c01307d200be017806105922ad40a4845f0cae125c5938ea7018218542c18ef3163901ce0a4845f02a60b240d6928921ea2b5414c809100d205a415884ad0172041c0c2406180262c32017c02f00c20b2455a807313b6245c5ec80dd02f901ce32b845101e2187c5934061805e195c00989c7030224da017c657092e00bc9448c2d08ae0b4c20c87eb0fe23aec7728feb098e10a405880e907922f3a017c65700262e8c1778ea68027004c01381d3004e2cac009c0130022125c04d401380260a9c013818e80273ea40098a5d05ca3c92009c1890026174409d802f08ae052422f88930c2a3bcc0ba402f82de125c25988f708ae10146f984e1112600bc3c5878d0f1e226444b89430c36188c20a8135026e065c3728ebb0ea622e41f1818b21ae11c42c38073069e1e9419f80610d5904ee0138189156a0a9c00981ad02760a9c5ea8457247a1e2c7658fad08262dec79d8b74831f27842ec8f2483130a9c10582d0830b310c10c8c2682d71f6421287e28027004c0ac416594b200444b84159805607ea09dc09105da11fc70640e597d6004450940138026030e09d89b081371f544d74041804e2caa009c0130082026c0618b050cae3b143f9874505ba00444e782c9133206a417b40c38cae004424b80c30cae125c32082dd2201030e4da89c10592030c4c7409b804e074c0094041804e004c0e9804101ca125c3ea40418026009c0e982d90cb60044020927f1381010616c8ada805f43fc91e4013805e004c01380410cae013422c809b13be296c78d8b048137195c24b809b02b22d8204dc4590cae125c04d8159859205aa04dca491e36271a026cb7b13c22974173904080832f940208b7e805f0a9c0138013227600bc20c87f11d463c945bd89e11ef62972017cbe916fe3b5c5304013805e009c24b80131656059432b8b61136e2dec164863908b22ad40c2804d1249004e0728be51742277c22c865705922ad404d80f11782187c0ac8012830b4a2461682d30282416a0b2c027092e2cac32b8165156a15f40608b2682cb009c0178b2b0cae0b245d18885138e220c0c0893701262994177816483032e8c22c80f10c2a0604177416b81862ad2020cd2317d100be0138041092e26dc5bf8b7b10e621d422c80db012600bc1af8a6481b7116432d80f109c2185406d4041892e009c020865b004e125c0b582e321dd05ae24b8be922de2a9a020c0e50f7e2f92013c0410022009c4d74109838a070c163888281e3125c72e40b187aa05f2020cb27004f0104015802703dd01060158b23004f0104013815c80832ca4013c02724a61e5c3a280411e4202c2020c027002201044c682c91341009e4d1816b00822ad41649253004e062427088bd116d009e929878d0dca1e2c399849709662c3445e865b02de3b5c47484e102122b3c64580f1057e06f415680c114ae208441286150c2e061430e808f004e09d492b81f50aba15dc7a583db15d61b6423d8a5b0f0615d413382430a4613ea0b5c9a302d606260208ab505922c320b2c63b092e1164482834510de48ec3e583bf06c2385475d8b9b015e0592049c45f0292024c39641818292117c2118ef3061e21945cd416b8082125c929878b0f1a1b94567816f0316009c39988e90c2a196c06084e108b205ac16982bf08720ab20b5cb21092e1b94567813308be05ac7798e0d035a05d658e88b900a904261838407032d03c6929878d1d761b943c58e3108b2125c32d8ed901d2185406d8e1b12d206141548c8a81b726dc4928b751172052422f8ef316e1010606d804102b9036e594804181b601044d740db8416036c218810881b7036c92987970e8a04240d680f123320152084c0db0082268c4cf906f12c903de0608ea70b061854214818313ad000e4ee800312e1036e02080da81e301044d140dda4a61e343af84970b0602641ee900b018101060088b2704160b4433784bf00560104084928302f61b6c05e80f124a61e3468680f701ba05d40be40dda4a61e3475d8e150dca1e2c3b284a5002247a4239846f01ba062c047816507d6444449e40f7a4a61e3468680f682eb10240a4845f095a3bcc247828b206a0b1a084c04101e204240c08174830b18540c187da82eb0044929878d1a1a294c1fb8185029205d20c2d2530f1a3aec70a86e5094a00443ed83b11d4e05942398ee883030424078845900821294008816d237a1e343728e151d7634340c4818b0266023c58e83f702ca05f40bac45f05223bca084c0f10022494c3c686e51a1a04241d58a53012a03740c2847302663a9c30a8f3f0fb50426929878d0dca0044084416588aa187c3808416808303c425280110082)))) (q (q (q (ReplayFast.packedGroup 6 0x3252078c36f041103a62ef8d9c81b705b431c86571c0903463c38b6681630edc1dc832b1d19028605880a11aea0a1205ec4f511b502c60508c6103c231a2050cc731aea357a04bc3f30b3612a42e7406986fa34b202dcf331fa1015e1c78481072100861fb859b228a18346238e84803b004c5734015802a036c261801100263e7c081810901e204c494186db058602f4042802101a6062c02b879f0f2e1b5c00e4021802a3e7c08184c301e24a0c36d80bd0cde05ec00884c10932008402b879f0f161d940d38409251a06941a38ea102e9008600a8f9f0206130c07892830db602f4337817b002213044a1893d0f3e1e2c3b2805a802b00840ac80db00220054084817301e1008603480f10986040c94186db017a004402b879f0f1e1e5c3c386d7004205f45ba80f5153d0086078810309864a0c36d80bd00d2025c0ac85bf1dea111c197801100ae1e7c3c787870c6e03443cf87970dae1e3c3c3801100422df407a8bc4812f004459080f10986040c94186db0142015c3cf878f0f0e1e2c3b2845900d202f433782e90022025c21780b101a3008455240b18f3e1e3c3a98f6e8143015c3cf878f0f0e1164034801107ba0f440be809796e62b245e8406981e2040c94180111286245c4a284590f3e187c3c78fdb1249016e2049111034a0d1c750893a802b005434a80f100d2028405880e907c6115c24c84cb0f1e1e1c3c68011109a2c7402d809702660342074c4090d2a00441a8913d01d102c603480b10932115c264878f0ea600445908b27031e2c72058c0f100d2028409a866901be05ec258835119e6110405890630b26165c1f582cd1c123db41db40b1802201a405080f1026a12c4334817b07c6126422b81530162214c7c985ab05a6421c3208afa8163126426487970dae02f483c8011156a0c0459240a181e201a406f80111fda04d40a381450932132c3c787870f1a02c458e8457014204ce5938615171502c6078806901be00447f68135028e1264265878f0f0e1e343728b2708ae18e4058813315f6346c4828acd1569051e0088457093201a406f8fed09961e343af8b21028e069c008924b1639051e0a2806901be00447f681350932132c3c7878701e22c9c62f87c8828b130c03480df080200447f686950b96052c6f341358d2a040e00880e9909a016a050c4af00220344050810281a3117c21092cd02660c3c7e140b188be41f47794069802203c409a801109322c9c58f910915f61e3c3c38e3280b700540088b2901e201a402d80570162130c06f8f2505a6201c06880d3017a494c3cb86d702620076008800d003a051c58e8a7b00c642f2058c01124a61e3c3a98b1f1ede29ea034c0111652195c02b92530f1a3aec074814480b7004402d80b101e224540bd8153035a2b54034815502620072058c0db093200440588be902de2f4c8c583c9030502c60088b290022036c58681810fe240fc77280b1218d060648a928905a610620b7cba7185a251a09acc2d122903c60088b0d01b705bc00881811f3e06140c480db1c222f1206dc011031204d40c0845f1f3e0524078879f0f1e1e1c0c284591172036c5b38a9a831306140c0813508be3e7c0a480f108b21264008892512760f54263878f0f0e2d9c47f4185830204d422f8f9f029203c40088ef30c2a1e7c474878f16fa1e1c0c240f18022250c23684570cb622e40788769178506060a281890316004424c845709921e3c3a98181031f1f1c53d41818022060458e418b802204d448a41898302004409a816f12862f641448bc28303004422b801302b212641ad817d09921e3c3c381811d8e015c2708b7d030b2d9c5524181826a06040088b2b238a2bea0c1ce9f0a8e2a9a0c0c4990022250c5f4876f16f505d65b88a9b177618ec8094169802637120acc0570026078a09dcde1049104de26283e10a8a39b209ac0131afd03ee0098d2e814f3934053405b80b61ffa049c663012503d604b83dd08b2367c6f280f481ef17441b140dd88a647e2060c02b1b95026e01588348127004c737409180260a7a039c0131875018612d80fa809b099c5ca40418056368a009c02b03f60104008801305962684009804100c23e7c008817708b2013426487970e8a3c844cf404d809a004c02080110596124c4f488110fe90186020806100e63b4422c804100221324232927f136501ce0bb804080c3004c020801105961712026c013059e010402682ff0e863b9441b8032809b00440d48309133101064d18013068601040b7806100e60134235801280c3004c1678ab500c23e7c58e8c230dca1e346f98d5480c305bc0208499002612cc1ad85971f3e05f420284511be61e2c3c686e51c2a062c04782a102e20d1c187877f082e198430a864f16550106030804100263e7c1678ab501222f045eb8eb71845024600982cf156a3e7c02087f91be61e343728c23163901060098f9f06b605f46f9878b1c62010470d8afa8083010451740738082350c517404180260b2c0208b0c80c30d0c009404d802612641678ab5045a062c372878d0932115c02683d5098d0136233893a808301340098f9f08ae06b4020816f09320b3c55a82cb09921e343728c230316023c58e84b10b2e0fdc0b8836d1c822862020c041009b05bc0098f9f09320b3c55a88f71be61e343728b931229010622b816f0932) (ReplayFast.packedGroup 6 0x26e65181e8812f00443c989a910be015203bd11300a901662308a248033016400c8b2680b320e400c8b290032467c5958a2f1346036c57d40478876136a01dcbc5090a2514552822109e100661f6872f0032025c02383ed0136021403b88c901aa01641ab80832336477401d919f02ae00ac23d91eb0bee04ec72680a305e6027a051c01107da02f200cc047010a026c03b88c923ba0fb406a805906ae020c41c919b0076467c01580a3014e006204fc01101de03cc86489a48033055c008809f015a006407c8547220a27ba051c09b119220e48cf80a281f300440a140a38496055c0994097808e02141f6809b00ee232406a805906ae020c8c691dd041e085404b81312555025e00883ed233e2e243ca87e901f2027c4c08dab130501de01d8047010a0fb4254835104ee09e456c403b87da00ec254872e80770fb4023809b010a342c07f88a900ee02ac01d823f1ec209a203bc0470136021468580ff019a22a40b68461027d011e03b80111362026c04b83ed047e0ee411280a3233e055c2d5802b0cae1a6c3f58ebb212a05740238011134a444c469415d8b56092c73540a3a33e074a04bc011233e26cc03b919f0136055c051801107da26bc4d88edb0fd638543f480971352167c4d241578022055c4d940a3840601dc04d83ed233e05743f485ab0022028c4d489af031a26ca0aec3ed028104ce0e980a300220bf4099873a826311ec397407787da467c9648141087616f403b826d1671026e1f6815d2592229421b843b06ae04c41db8489047e026a098c4ab097606740988b39206d05761f6919f02ba11840d7862509aa16a423f8e0d02ee0b4c00889a90022429484884b710dd028e008844508da284c4c480a32439050e46788e311ce239422d85470cae3d5a0a0c3bb077210ec823412d84ae04a2095c66304e9032e2eb8de68193065c8ea40ad9b5a36a419a8c70804305040088020815300544d0407180263742026c6311c9500be0098c3680430f841e589f6803b075c01740098012080c0104009803a01341fb8597001202b4038408d80261a42038c4b1044609f4146816f23510136258859707ee088c1c9816f14360a34348401d87ee00741118153009a359c1ac81f6809b007411183f702e217f400980711b890076401813513620fdc0df800900260134056801d0192176411689b3011a06a409581b1019626aa046c0a902f20232095c12b03460d6411181f68197125c0b590d70aee4b52064c00921e901361fb8009009a02b601e80370251013614d827d0a2a181a00ec3f7003a0134304801d009a02a42db808300a3004c96a404d815a0a6a00ec3f709820074028804d048608ea028c23f081212b41ca858d047619bc0bf401d87ee00240098129006e0a6c0aa4009819200740fc827900120144009810b071a32a2028c009003a0e1c1c681f90a360fdc1428013025a17f414e401d801212b400e80ff009b392c0b8401d801212b472583f7003a004c1c981010c1208ac152401d8192032c0df8249008a082a004c1c500120a6c14f8203051e02bc24483530026055481b801d04fe06840a1804d00a10a7e0e2800905360fdc111827d07261454080860c8537146c13e81f8838b032406583f7037e325c0e280450726004c14d85fd02160a766de869d1a510a6e1fb81bf019607140648c97008a09241c98013019209e46544299802632a2105cc9705260a1c73e418b8416062a148c20b194904c610581308213082c084402f926200ba04bc097005d0a3e42c802e80430084017413b827600ba034c069005d029e053802e8517082c55e41ed841607b2144c20b18cd00c61058030850b082c8ad406580ca00ba140c20b1f7d0146028802e84f720b401742798416394213bc8bf005d09d66ae802e84df082c602404d809a00ba136c20b193d09ae105857084d3082c650426784162a720bfc20b02fd005e105801684c7082c775425f8416302a12dc20b10d5095e10591c684934514017424784163a0a122d079005d090e10591fa8483082c7dd423f841640d211ec83f005d026e04d802e8477082c3ce4239841613aa11acc45005d08c610585c2845f082c8ae422d84164382115c20b1ec5089e105900e844b082c29d42238416390210cc20b0c25085e11a802e839f073c0174215845600ba107c227005d07fe0ff802e840f082c1344205841609aa100c20b0401080e133802e83f3166c01741f58416169205cc20b017107be105820683d3092401741e78b2a00ba0e8c1d1005d078e11f802e83c3082c2d040ab815600ba0ebc59d005d072e1118ccd005d02be057802e839312ac348405b9a5633f410d8d14801b003402d41c5801a34ea0dec00d0cd506ae006883a8353003477041a5801a19c20ccc00d0cc9065e0068f32832b00343e64193a28e02820c7c14b1d3608120c5ce3902950626529801112d505060a08bcb07962f7a0c2cccf1ae2084c6c94183989a0874639418180563b7a0bec599005d05d61208d53005d05be23e90b482db00340e1879a82b33ecc3b9859e82ab171c122802e8297091c438802e81b7053c17380da828f2efc00889ea828b006453d4135802a07ea099cecb1db626ba098c085206a184c247410999463a246a940b39b9e02cc6b541039a0a351410f8c9c81eb235400a892c817f338c05f80e701da)) (q (ReplayFast.packedGroup 6 0xfc07a82bf0151029607a80a500b2013c1fb8483090e11fc0d480bb02f6078a07ac0a5071616341118483090e123423f817f03a9031e31881d2814b029411180c707ee0df4103809a818f031c11180a500e602cc01787c4818f029407a80c70bfa0514013854703dd03d61118170814b0e241c580a501ea16041118109022e08640e24109843205d207ac223071600fc084838b007e02a670f81c8814b00bc1bc838900e6123a04fc4ab1672027c104409388f610b2013c177164d005600a8d951b5d00566908d3702363272006cf91028900260f4800d028a05b40bb845b0a8e00240498026801300540b6801102ee116c00682a70012270c09a8cf8801300540b6801102ee05142a3845b014a003416a8fa30fa21f4c7728745197e422490a80a913e22394004823c815305b40bb845b001a0b5467c40a582da05dc0088553130a07ba049cfa31c4a3c8200acf77012600540528541006502960f78663053e483200acf770029024e0bb816c802b11ac04982ab03f6005412d400d814a00440bb80a905d203d4006816b078611ac73c819104f616ac2df8b390c2a27dc50091e5028d05ae00680a91c2e07ec07ac0f5001b0294008800d136103d60549283014a05dc26180a908b600440b9816b11c215041f091070f1e1e1c7d180f482e70ba4156817282d702940bb801121121e3c3c3845b046615047d1899e81530fa4052cb0d0b2205b2006c00d161a0fa4006c00d0b2207ea050c063028902061f48b0c801b00540068081152a2682040c00d002a02a44d1801505d2173405285ab02ee494c3c887bd0dde00ca006c015134205ac0de84c30db60ba415682b1010208ac00681e703a20282040c2e9010106f694180a881030fa41588081089606f414380a0837b070c11d81e70379028e30a80a280af15ec0a1401d87ea12ac02b801c858f17ec14742c5843a082c19a828084773a5411d42c380c606aa076c0e301da0572147c28f03560cd40b442bf822e03ea12dcf9d051d003674a82e9001a0ac20b8c171005b038c016825a829b02540ae40b5829a32da009c013016903a600980e881d7004c07541b9802606e215ec0130641036e00980da839b004c0e64079802601e204fc013013d06ee00981ba836f004c0db426b802609aa15dc0130a0508f6009823c8317004c0c5410980260422034c01300d1008e0098022804b004c01240658026019203dc01300f50ae60098cbc8397004c0e5415580260552040c01301010ad60098ca68567004c5fd42b180260b0a157c0131b85026e009809a855b004c15e42ab8026475a154c01318c50a960098d008543004c743429f8026395a045c01301150a760098c208537004c6194297802632e2147c0131b790a360098c748507004c6c142818026366213fc013185d09de0098da084eb004c6e4426d8026330212fc013183d096e0098d6a8493004c6b44243802635820a5c013029509060098c5c82eb004c0ba422d802630c2114c013180508860098d9c843b004c6cd421b802632ea10bc013189508560098c98841f004c63b420b802631b2100c01319b107de0098d8483e7004c63541ef8026372a0f2c0131af104e60098ce8805b086c0a14021804200ca000c013005a04e400981ef03ca00b400090a1022e43a20f7c01303ca00b4151813883d7045c0e241e5802600b42cb927c82df0d4482b4001802605bc00041d5802643a2016c01303ae07541ad8d8b002619d467b81431ad6141c45a802d1c7d075600981d7052e1a2a0e3c013000105c60098d46826b04d42f54161802605c40e392d481c7004c6d140a1802605140f981d501c6026c75a80a081c705140f980e30d2a17440a1820703ca07bc1cd80131ad637440f581610f6233dc37f874683cb004c0f28d6a83df004c0f740e3802607542df80e30bee1a046b540e38026026c07180a083e7004c8a88d7883d7155c0f541ef81c6014c563814a83d714a42d841e9802625720f1c0131a9507860098d488363004c2fd81150a0501d6009807519b903ce0098f028123004c62a4017802649f400980b300fe0a04048801703624a5402c825f047e086415d81e107060fac12d8807036a03cc60b848e83c302cc11282070c11074e009868a8393004c93e405b8026016a0e2c013155506c615a828309e607ba0d5c01318f902ce00980b28353004c65641a1802605c207cc0f912f5065e09180b6801b15bc006418f840a085a0c6c56903c1015e11f805682f30fd418e4171829a368a074c1710bc603a20b8cdbf0bc2366a0b7c11321d105b6591816b802a268a0a6c14d02bb004c661414d843a050e0098dce827f0e140fa40898c1a0224304413b83d633ea099c07f017100ae01584ab236504c600889f081ff17ec87d40f9935a09644d140f38026304a077c013027103ae0758c8c8107001c04140bb847e090405d820081b718042fd809a81ab0f640a6409f89da13cc04f40bd81be4a52056c4571ae501be06f806e814f055c4d140a38056072204bc58b0065022e65481e28093004402c802b011601241fc87e903e606c426d843f15aa028c7ce80968147485c7f99003063213940c74097836234d2045c8c902ee00441148059002205dc16f802b0976025c47284ab107215b459c8669252a1a3c61b8db70bfe022a04fc1ab03321a3a045c08b1951) (ReplayFast.packedGroup 6 0x840168335054100b600e8049004201340d580530402038402a80670045008602681ab00a6012400e820101c20154025802d0046008402585690092007412f829d000200b4009804704c5007601e8071009600b40008023003a0084009401d80e2012c011803d0ad200b40008263048e00740e34071809a06ac029804901d6038402a821300020a0c01183350542019e091929c80a7012c011911b009a00b402482a302164a72026c02d0046013406f82a2809b008c02a804d0356000414b83350435012e0d580010092050c0258053066a1fb2029c049005a008c02982a2807b00b401e404d82460852025c297043e090a016c049005a02ca024c0010046012402585ff0bfa004a025c049031e008a024c0010092008c009804b0546048c072404b8092035401140498352050c02480230a2a081c097804b0c0205740f2807102d20b04065813880970814011404980460e641038049032e000411880128093008c0008205046217fc009402182460082023c0ed0061008601181c7214207d427b82910301000601182070002008c01080a50446011c01f81330391011e11180010165008600080230066008401f811b022e071c2d480470092144c8c38379069501260a182af009606dc2ef81ba8043000402481d30002050c019857f0afa03f40e3804d07ea052c0a187ed0bbe175415c80210a2614ac0c58e1d000e25fa024c001016600040a180330afa15fc02480fd009b071c1268e4a8093013400080490056071a029c12302050126000814b0a3a00cc0e380270092172c1f781ec8093052c0a1804900a61fb42ea802080a705e41b280828093150415c402184da087c124400180921464016800124c2008440a803306ca009c2a081848093012428c802d000208e4133819900f50006024802100a6146418b827d0001016e04b801101ed012601681f506fa14641458021102a016c486804880b7071c01980270a820302010c0530a32008c0168c2506ee0df40c680ed2236102401884bb097e00c405880210459014e01688150a32392c18f8319000e0df413c80498542000403c833b0516153c0c2403d8546008a016c0230bfe17f406b4023804600b440a8049038e0124016803d00ce004c287805b031a014a02dc03d009200b4011805b04ce1204000405b80b6019e01e8049006600b4011838504ce009c2a6854109020a9201ec4bb009200b401181bf007a146c0338385027e099c93080b901da06641b280f500f9019e02480330026016c29580950589016e00980490a9a00b2029c2c5020a0ad40808335041a090a024c053005b008c016803d0092019c11381430132012402a807501ce038a024c1430092016c019809d01d214ac7178049051d016e024805b01520a3a04cc20b042207ca024c04907ee016e011817121f20142024c05b028600cc02480230232089405b405b8046046402d8099017201fc137817480b7008c01e805a82030a0c19a81f68047008c0d040fd826208da076c4ab038d008e14c802301da04b207ac22904fe0ce414d40ed81da008c0e383f521f60782076c0ed004603f407a81711c9a014a07ec1290456182a076c50f0ad2008c12b81290bf6498404cc3f5038d02560b485dd00e1008e02a80ed0046082c10b818304a2095404a80990286275c4ef80f586fa17ec15d4049809209dc2f0827481cb4a6c04840d783de06ac19d816881ab0aec0528e4c8197042c07d40a3824a035c02a409d813a178c2ea8276813b032c10e408980320f540fd4053858e0aea024c5d70ba60882023c5a91c9500ee04d91c3011500de32485770145007e52a801112d900661328b1c802f01641f6919f01ea00dc00b801900aa007c101809b01fa04442d588a5027a009a00fc3ed0032015407a8037002e007c02c8289047e026c134811d008d007e0ba81130295006606f8017006e03d41f680591cee052c88b8018802f007c9078017006e03d41f680590092012c2fb803b03160ae43f6800706760ccc18d828c8093005c07a8037013601fc02c88c9003237b41d7403b8406022200fc3ed241e03d402c860315ba0a3a00bc3ed0fd200dc07a814b00b2400c1f680170ada00ea00bc017006e03d41f68675003e06dc0e6833b09de06ea00fc017006e03d40ba820300aa051403181450cea009c2779060802f00dc07a81750356005c10180a100a9005e01b80f5029605d41f68017036e040408b833b066a02742fb801e807700dc07a814b011e05d41f68059009200ec0f582028093467c07283ed00b2004402489f11516035201bc03700a6022602a82c30289014e1f680f50112050423d803700b2129c7f983ed0276042c02983b8827700dc02c8141094e3fcc1f6813b00a717dc0094037828211ec1f68053076e0cb401b405380a600de01b88c900d505662a38144827b1a7c2d4813d0312006c22281590761051e83683b682830fb439741058416090410681f281eb05840a383ed01ea17bc0a0805921a604ec082847b076a0cb42fe806b006e445c00c808a82c30fb42698167028f0fb402c87e9242e0a3a07ac3ed00b203d43f49217002504ee26d84d9087613e209ac1c1037e04263ca814481fb03f4088809c81eb0fb433f40bb98ae07c409d40a981ea02940d080a5015205d41bf82250c1102a61bf80a502c21822052c223014a))) (q (q (ReplayFast.packedGroup 6 0xdfc1bd8375062a052c0e1835b0812035c0a984c100b201ac007804d01e201b40e385f90c02051400b80630045003e06b84c1001e03c4207848d033e1a9c032805080d7130415b8f9280b3070c22f840901ae054c2608085033a03c40ff81a50a7214b40dc81448087058c07d4039a3b60512018c089012100ae0158144805f0c742718e75006a0514035802b83be06e2014c03500d201fa011cc4d18c2321c644802900ed005e6678cef01c23212005c035002e002c019802300d200bc015807f013605d4063809901ce02e4053402b802e00d401180690a320c7418c80431ea1008e0058033002e0efc187824b004615dc28c8075063a0c640218e73004e185405e4023802e00ac00580330046031c0a285cb006215142a9827480470354005c0170956016403982a9063a0c64003800b08ba027c0114017806a02340198059002e02ac060807f03ce0c740028007007e00e405f40c1811a00cc0558059006a18040a280630182001401c81db0371030618e831b0a3a129c22e90c30356057c77840bf81b202fa03fc09b02ea00fc03f40bd8a82402413040a782122bb42ed408d8ba2030c1df8035061e023406580a7063a0c6401f84a708ba072c12581450a8a00642bd82730f71029e28c81430af6006201dc0b9016e026c28c803a811b02340a2854500c606ac87e80c0811b174401a80d500d101160379133027100d67268521008a00d418f829505263bca008c01101f101be008806e80fb004405340038022000a03bc01103b1019600885d880c300444cf405b802226ca029c01112c900de29c81b8806b117c18f402d8022268a011d0cb1216052a00dc03d2241004602d801b0022008c02c803304aa033c02040238022006c05e814c8023006c02d8011094e11740a280371a9a0524436802d063a00140e78035004500de1258145003600dc02d80270fae03a406a801a805b009c0a2854700b6016401985531f0900460688011145e016c01381450a8e00b42a980c0805b009c0a285470036018c01680c300b6004402c80530c3e4ae458e405380b6016400b8011165a223c5e4402d804e116c02d8011005a016402980750066150403e81d3010218545c08b2a805b009c00d805b002205140318019111e018400b802d17910186019806114c9006e02d803d003500de06880648037016c03b80c7003a016c04680c3183a016c03b832501de0d240558033011a030c013854108b60efc0688011006e006c7cf8a65080a03743a781872316053c79a40378b5e00da077c05b00ee032c00c408d80b601dc0658011163a016c03b80ab077e031c019857b094a016c008801d06920c9401391a508b615045908751094e0c3c6a6407780b600442d48077163a2c8404680c301de016c00b801d004e187c0a280df0d69023602d808d01df00cc1eb8d3681db005c019407780ee016a068c1e900b503262e880d4811b02ac670406788f61224046405b80222c8c077801102da2c8c6f9878b00ce2c74517805b16563edc57d405b804e37cc3c7878708a2004402d8b8a80cf004459183d5028a0044591849909961e3c3c380c901ee03b4019802100ce2c842288b2715f63794068821c81ef00440b680f4819300440b680c901eb035c07d40c9819234dc0b1820e81930044591849901da00cc064801d02a20c44077c067164103b60088b2309322bec8b7802681d7153c297852b1d2103a600b801c80ff01fc89640e7819639d2068c3bf099a03443c74083802a02bc04140df8a8e009a035c0df00d5039606f83fc81c7037c20140d981be036206bc0df0369035606f8270819f037c1034055824e0152057c0af00a903361fb805481970fd402a40c987e20152063c3ef00a902ee08680548173046402a40b78246015205ac10f00a902ce08580548163047402a40ab87f20152054c11f00a902960668054813b033c02a40998156015204bc11100a902560d68054811f041c02a402180420152012c1c30049022602f80ba810701d4547407d802a091203dc01503e901e600a8b3880eb00540eb4073802a05f2033c06700e33e7c061406780222bec01392530f1e1e1c5b3814480cb004451740378c720c942a0845b083a3f742f387870caa00da02dc6150c3e030c00a812a80a700540324051998e31fc675404b82520152018c05b006500be01c82bd253e031a00ac053005e00549588669006209ac0284031809600be039802f090200c2025c053002a012c0aa404d83360132018c35900a603ba017c053002a00bc018829880a708140108206809b06740cf819480970a4495840478796007200ac4b1002a12ac044401582d200540008121040d005600a8047011e0682023c169002a023c00080470093146c142404783c217fc09082a2802b00542589295000204540b440158956011c00a81b51939005600a84ab02d9011e02380b5095e12c4665829903c203fc7f9851b199e332419c828518990056258801500aa4a541288cb7040e00560ae8015096200840b8804921f21a140284049804212bc258817103a63fcc0d88168802b00cc1298014808f092c00a403d83660152016c3d900c6151c3e38f7f0eb2185436b824f046900962b4820904f2079c064402383260092010c20301f60474000c023040e000415f8022803b069c4d34001800206ac024801d0486) (ReplayFast.packedGroup 5 0xbe459802080330c440104017892a0082007c00f0059005600a8020800f001c038400d8042003400c4015801a05a2009c0a5236900060008d36800f19d4001c0070006030a003c013000e07ba008c00d0041001e28780070021002e005802c8007000c010401382b2009a005c00b002e00bc020400b81f6058c0054009802a0024061400380ae000a000c0030002004a008c011000500c60fe8002805f0324001402b826e000a014d10d0005002e0058002804b0cf4001401d906e000a00ccfe50005001e0018001000d005e12e8002801f0964001400d87ae000a004c0010006003c0794003805a00940fd80fb035e000400c8017004a07ec076801d0012016c0ab805300de44cc6758003001a021c0614025802e00847c387970e8a00947b48060804b016c004c009002e00940768044804b03d400b402388b2017c65f83d5028a1e3c2a387531e263a7a00bc0fb005a025400b802700a641bc03040218002006200bc03d03f5000602181ab01420002009c5d107f500462e8854a801f174403d400d810201e4019400b8ba2071a003c5d12381000e15382f08003000c00080cd006605142a281ee8007000406685528003001c0108001000600cc0a28545001d000e00380210aa5000600180070042000400583930a2603aa005c003000e008428780ea8007000c009800106a2000c1c88007011e3ef42d5802109220034019824b002d000e00683510106030c00380210066092c000800b0162023c7de83b70b5611240a28011009e2b640d18491026e000c0134011800e0084019800b028a15141a8808f1f7a0edc19185ab00be0c3c006824b0aee17a43e087570682115c0fd400b802200d41a8800b0046051489b80308047000402a84bd1d2210ec2248441028a38f40184017828a04dc0fd4011800e02cc0b78351001600d4015400d86a2001c2548c0f0166051a003c00d0002001c0b882990342004412b804a802308bc00b400783f2001a006c0330aa60044006400f808e378a000c0af001e000200bc60d009205c2003c0070725003e04b80fa80170cb405283b6800f00d404d4005806a03ec00580b9016e026c777800700d2146418c808b237e00148b3803a800b00d407d800b017202dc04d8eef000e022c0348519063200142f88025015202e4204809508be056c179807d1882005a005c043001e002c18f85130045002e01a803f0086002c0e380db004700e4013400f8086002c07d80d702a6130401a840908be003c002803f062e038c00bc0db028a00dc015400f8086002c07d80d702a6003c072831d005e0cb427180d303ba0172007ceef0052010c07d800b006a)) (q (ReplayFast.packedGroup 3 0x54c00580950002027481382e1018a122c0018009002e002c01380210146026400b800b028a00c4007802b026a16ac0098c968007000c00b824b028a00a42bb82b28003004400580950001001600880070002000c0b2801d0f1e00141d884af08be003401340058012000c00a8005003a1e3c3a98017001600640178615028a003c06f802b005200cc2d585770646019c1de80b50501001e0b2800b000e0ec4012801f002a02ec0a28003003a1e3c3a98017001e037c0158029006616ac2bb832301260ef2011c01b004e07ec01680608037000c00584ab003500860118020806702b4010402da0de00b2012c0250041) (ReplayFast.packedGroup 0 0x8c00d800503f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26822 : (runProg 6 (evenMask 217) (s26822,get4 s26822 0) p26822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h30 h36 h64 h76 h78 h87 h90 h92 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u76 Z1442 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1451 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1453 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1455 76) 90) 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26822 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4040 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1089 u87 87),(R Z5178 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2100 u100 100),(R Z5870 u124 124),(R Z2100 u100 100),(R Z2100 u100 100)⟩,Z2885⟩,⟨⟨(R u65 Z227 65),(R Z4512 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1287 90),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 Z2320 109),Z6863,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z382,(R Z4791 u84 84),Z382,Z382⟩,⟨Z1678,(R (R (R Z5526 u23 23) u87 87) u91 91),Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R Z7302 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3493⟩,⟨⟨(R Z665 u78 78),(R (R Z5080 u78 78) u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1983,(R Z5681 u91 91),Z1983,Z1983⟩,⟨Z2751,(R (R Z7577 u64 64) u128 128),Z2751,Z2751⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4214 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1122,(R Z5212 u96 96),Z1122,Z1122⟩,⟨Z2204,(R Z6316 u30 30),Z2204,Z2204⟩,Z2960⟩,⟨⟨Z270,(R Z4587 u96 96),Z270,Z270⟩,⟨(R Z1383 u28 28),(R (R Z5377 u84 84) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2337 45),Z6934,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3255⟩,⟨⟨Z398,(R (R Z4825 u23 23) u87 87),Z398,Z398⟩,⟨Z1782,(R (R (R Z5545 u23 23) u87 87) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3551⟩,⟨⟨Z758,(R (R (R Z5104 u23 23) u78 78) u87 87),Z758,Z758⟩,⟨Z2017,(R Z5713 u96 96),Z2017,Z2017⟩,⟨Z2782,(R Z7657 u30 30),Z2782,Z2782⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4373 u23 23) u87 87) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,(R Z5247 u91 91),Z1143,Z1143⟩,⟨(R u107 Z2232 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z305,(R Z4712 u124 124),Z305,Z305⟩,⟨Z1515,(R (R (R Z5428 u23 23) u87 87) u124 124),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7006 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3372⟩,⟨⟨(R u76 Z489 76),(R Z4864 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u36 Z1861 36),(R (R Z5570 u23 23) u87 87),(R u36 Z1861 36),(R u36 Z1861 36)⟩,⟨(R u36 Z2645 36),(R Z7392 u16 16),(R u36 Z2645 36),(R u36 Z2645 36)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5135 u78 78) u91 91) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u36 Z2050 36),(R Z5764 u96 96),(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨Z2827,(R Z7783 u30 30),Z2827,Z2827⟩,Z3831⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R (R Z4409 u23 23) u87 87) u124 124),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1224 u23 23),(R Z5276 u96 96),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6792 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z354,(R Z4764 u78 78),Z354,Z354⟩,⟨Z1584,Z5483,Z1584,Z1584⟩,⟨(R u49 Z2505 49),Z7113,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3420⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4901 u124 124),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1955,(R (R Z5653 u91 91) u96 96),Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z7454 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3675⟩,⟨⟨Z990,(R (R (R Z5154 u78 78) u96 96) u124 124),Z990,Z990⟩,⟨(R u36 Z2066 36),(R (R Z5783 u96 96) u124 124),(R u36 Z2066 36),(R u36 Z2066 36)⟩,⟨Z2853,Z7833,Z2853,Z2853⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1094 u87 87),(R Z5182 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6097 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u65 Z237 65),Z4532,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u109 Z2325 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z386,Z4806,Z386,Z386⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5530 u23 23) u87 87) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7312 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5086 u78 78) u84 84),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1987,(R Z5687 u91 91),Z1987,Z1987⟩,⟨Z2759,(R Z7601 u30 30),Z2759,Z2759⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5219 u124 124),Z1127,Z1127⟩,⟨(R u43 Z2217 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u90 Z2979 90)⟩,⟨⟨Z277,(R Z4640 u124 124),Z277,Z277⟩,⟨Z1484,(R Z5393 u84 84),Z1484,Z1484⟩,⟨(R u109 Z2357 109),Z6959,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z402,(R Z4842 u91 91),Z402,Z402⟩,⟨(R u43 (R u36 Z1793 36) 43),(R (R (R Z5549 u23 23) u87 87) u96 96),(R u43 (R u36 Z1793 36) 43),(R u43 (R u36 Z1793 36) 43)⟩,⟨(R u49 Z2588 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3559⟩,⟨⟨Z775,(R (R (R Z5109 u23 23) u78 78) u87 87),Z775,Z775⟩,⟨Z2022,(R Z5729 u124 124),Z2022,Z2022⟩,⟨Z2786,Z7668,Z2786,Z2786⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4378 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,(R Z5258 u96 96),Z1147,Z1147⟩,⟨(R u107 Z2239 107),(R Z6715 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z328,(R Z4728 u124 124),Z328,Z328⟩,⟨(R u90 Z1550 90),(R Z5446 u91 91),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3382⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4876,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u45 Z1892 45),(R (R Z5575 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,Z7399,Z2650,Z2650⟩,Z3632⟩,⟨⟨Z906,(R Z5140 u78 78),Z906,Z906⟩,⟨(R u36 Z2054 36),(R Z5768 u96 96),(R u36 Z2054 36),(R u36 Z2054 36)⟩,⟨(R Z2836 u87 87),(R Z7788 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4414 u23 23) u87 87),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),Z5301,(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u45 Z2306 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z360,Z4769,Z360,Z360⟩,⟨Z1614,Z5493,Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3455⟩,⟨⟨(R u76 Z613 76),(R (R Z5063 u78 78) u96 96),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1964,(R Z5658 u91 91),Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z7458 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3683⟩,⟨⟨Z996,(R Z5166 u78 78),Z996,Z996⟩,⟨Z2077,(R (R Z5787 u96 96) u124 124),Z2077,Z2077⟩,⟨(R Z2862 u64 64),(R (R Z7847 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4166 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R (R Z5190 u78 78) u124 124),Z1099,Z1099⟩,⟨Z2155,(R (R Z6257 u16 16) u30 30),Z2155,Z2155⟩,(R u49 Z2911 49)⟩,⟨⟨Z249,(R Z4563 u96 96),Z249,Z249⟩,⟨(R u92 (R u90 Z1346 90) 92),(R (R Z5357 u84 84) u91 91),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨Z2329,Z6897,Z2329,Z2329⟩,Z3209⟩,⟨⟨Z390,(R (R (R Z4814 u23 23) u87 87) u91 91),Z390,Z390⟩,⟨(R u36 Z1742 36),(R (R Z5536 u23 23) u87 87),(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R u113 Z2550 113),(R Z7328 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3519⟩,⟨⟨(R Z746 u16 16),(R Z5094 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1991,(R Z5694 u91 91),Z1991,Z1991⟩,⟨Z2771,Z7613,Z2771,Z2771⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1132,(R (R Z5227 u23 23) u87 87),Z1132,Z1132⟩,⟨(R u43 Z2223 43),(R Z6580 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R Z294 u78 78),Z4680,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1494,(R (R (R Z5419 u23 23) u87 87) u91 91),Z1494,Z1494⟩,⟨(R u109 Z2363 109),(R Z6973 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3322⟩,⟨⟨Z455,(R (R Z4846 u91 91) u124 124),Z455,Z455⟩,⟨(R u36 Z1840 36),(R (R Z5562 u23 23) u87 87),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2605 113),(R Z7374 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3578⟩,⟨⟨Z812,(R (R (R Z5113 u23 23) u78 78) u87 87),Z812,Z812⟩,⟨Z2038,Z5743,Z2038,Z2038⟩,⟨Z2808,(R (R Z7681 u64 64) u128 128),Z2808,Z2808⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4392 u23 23) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1215,(R Z5265 u124 124),Z1215,Z1215⟩,⟨(R u43 Z2243 43),(R (R Z6747 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z341,(R Z4753 u78 78),Z341,Z341⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z5451 u91 91) u124 124),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨Z2479,(R (R Z7033 u64 64) u128 128),Z2479,Z2479⟩,Z3393⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4882,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u109 Z1918 109),(R (R Z5579 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7411,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,Z3653⟩,⟨⟨(R u90 Z927 90),(R (R Z5145 u78 78) u124 124),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2058,(R Z5772 u96 96),Z2058,Z2058⟩,⟨Z2840,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2840,Z2840⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4472 u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R Z5311 u124 124),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R u45 Z2310 45),Z6824,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z369,(R Z4774 u96 96),Z369,Z369⟩,⟨(R (R Z1622 u87 87) u96 96),Z5502,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2513 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3462⟩,⟨⟨(R u45 Z631 45),(R Z5068 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1968,(R (R Z5664 u91 91) u96 96),Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3707⟩,⟨⟨Z1005,(R Z5170 u78 78),Z1005,Z1005⟩,⟨Z2085,(R Z5832 u124 124),Z2085,Z2085⟩,Z2869,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4180 u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R (R Z5198 u84 84) u96 96),Z1107,Z1107⟩,⟨Z2177,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2177,Z2177⟩,Z2949⟩,⟨⟨Z263,(R (R Z4579 u96 96) u124 124),Z263,Z263⟩,⟨(R u90 Z1350 90),(R Z5368 u84 84),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2333 45),(R (R Z6923 u16 16) u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z394,(R (R Z4821 u23 23) u87 87),Z394,Z394⟩,⟨(R Z1778 u100 100),(R (R Z5540 u23 23) u87 87),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2554 113),(R Z7337 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3545⟩,⟨⟨Z750,(R Z5098 u78 78),Z750,Z750⟩,⟨Z1995,(R (R Z5706 u91 91) u124 124),Z1995,Z1995⟩,⟨Z2775,(R Z7653 u30 30),Z2775,Z2775⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4316 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1136,(R (R Z5231 u23 23) u87 87),Z1136,Z1136⟩,⟨(R u107 Z2227 107),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z298 u78 78),Z4696,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1507,(R (R Z5424 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7002 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3326⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4856 u124 124),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u36 Z1853 36),(R (R Z5566 u23 23) u87 87),(R u36 Z1853 36),(R u36 Z1853 36)⟩,⟨(R u113 Z2616 113),(R Z7388 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5130 u78 78) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2046,(R Z5751 u124 124),Z2046,Z2046⟩,⟨Z2816,(R Z7776 u30 30),Z2816,Z2816⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4404 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1219,(R Z5272 u96 96),Z1219,Z1219⟩,⟨(R u43 Z2248 43),Z6779,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z349 u87 87),(R (R Z4758 u78 78) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1576,Z5460,Z1576,Z1576⟩,⟨(R Z2485 u128 128),(R Z7073 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3412⟩,⟨⟨(R u107 Z556 107),Z4888,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1939,(R (R Z5583 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u49 Z2686 49),(R Z7425 u30 30),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3660⟩,⟨⟨(R Z959 u23 23),(R (R Z5150 u78 78) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u36 Z2062 36),(R (R Z5776 u96 96) u124 124),(R u36 Z2062 36),(R u36 Z2062 36)⟩,⟨Z2846,(R (R Z7822 u64 64) u128 128),Z2846,Z2846⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4501 u91 91) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1275 u26 26),(R (R (R Z5329 u23 23) u84 84) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 Z2314 109),(R Z6851 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z378 u16 16),Z4782,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5521 u23 23) u87 87) u91 91),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3467⟩,⟨⟨(R u109 Z659 109),(R Z5072 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1976,(R (R Z5668 u91 91) u96 96),Z1976,Z1976⟩,⟨Z2737,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2737,Z2737⟩,Z3713⟩,⟨⟨(R Z1065 u23 23),(R Z5174 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2095,(R Z5847 u124 124),Z2095,Z2095⟩,Z2876,(R (R Z3996 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4044,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1090 u87 87),(R Z5179 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2101 u100 100),(R Z5994 u30 30),(R Z2101 u100 100),(R Z2101 u100 100)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z231 65),(R Z4514 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1306 u91 91),(R (R (R Z5336 u23 23) u84 84) u87 87),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 Z2321 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3193⟩,⟨⟨Z383,(R (R Z4799 u23 23) u87 87),Z383,Z383⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5527 u23 23) u87 87) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7303 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3495⟩,⟨⟨Z689,(R (R Z5082 u78 78) u84 84),Z689,Z689⟩,⟨Z1984,(R Z5683 u91 91),Z1984,Z1984⟩,⟨Z2754,(R Z7598 u30 30),Z2754,Z2754⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4215 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,Z5214,Z1123,Z1123⟩,⟨Z2205,Z6320,Z2205,Z2205⟩,Z2963⟩,⟨⟨Z272,(R Z4588 u96 96),Z272,Z272⟩,⟨(R Z1384 u28 28),(R (R Z5378 u84 84) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2338 45),(R Z6937 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z399,(R Z4838 u91 91),Z399,Z399⟩,⟨Z1784,(R (R (R Z5546 u23 23) u87 87) u96 96),Z1784,Z1784⟩,⟨Z2575,(R (R Z7344 u16 16) u30 30),Z2575,Z2575⟩,Z3553⟩,⟨⟨Z772,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z772,Z772⟩,⟨Z2018,(R (R Z5714 u96 96) u124 124),Z2018,Z2018⟩,⟨Z2783,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2783,Z2783⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4374 u23 23) u87 87) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,(R Z5250 u91 91),Z1144,Z1144⟩,⟨(R u107 Z2233 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z309,Z4716,Z309,Z309⟩,⟨Z1516,(R (R Z5429 u23 23) u87 87),Z1516,Z1516⟩,⟨Z2435,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2435,Z2435⟩,Z3375⟩,⟨⟨(R u90 Z495 90),(R (R Z4865 u96 96) u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u36 Z1862 36),(R (R Z5572 u23 23) u87 87),(R u36 Z1862 36),(R u36 Z1862 36)⟩,⟨Z2646,(R Z7393 u16 16),Z2646,Z2646⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5136 u78 78) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2051,(R (R Z5765 u96 96) u124 124),Z2051,Z2051⟩,⟨Z2830,(R Z7784 u30 30),Z2830,Z2830⟩,Z3842⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4410 u23 23) u87 87) u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1225 u23 23),(R Z5289 u124 124),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 Z2299 45),Z6794,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z356,(R (R Z4765 u78 78) u124 124),Z356,Z356⟩,⟨Z1585,(R Z5485 u124 124),Z1585,Z1585⟩,⟨(R u113 Z2506 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3451⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4903,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1956,(R Z5655 u91 91),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R Z7455 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩,⟨⟨Z992,(R (R Z5155 u78 78) u96 96),Z992,Z992⟩,⟨(R u36 Z2067 36),(R Z5784 u96 96),(R u36 Z2067 36),(R u36 Z2067 36)⟩,⟨Z2856,(R (R Z7836 u64 64) u128 128),Z2856,Z2856⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4132 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z5187 u78 78) u124 124),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6100 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z239 65),Z4536,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1340 90),(R (R Z5352 u84 84) u91 91),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2326 109),(R Z6885 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z387,Z4809,Z387,Z387⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5531 u23 23) u87 87) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7315 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5087 u78 78) u84 84),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1988,(R Z5689 u91 91),Z1988,Z1988⟩,⟨Z2762,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2762,Z2762⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R (R (R Z5223 u23 23) u87 87) u91 91),Z1128,Z1128⟩,⟨(R u43 Z2218 43),Z6504,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u90 Z2982 90)⟩,⟨⟨Z285,Z4648,Z285,Z285⟩,⟨(R Z1489 u30 30),(R Z5399 u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2358 109),(R Z6962 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩,⟨⟨Z403,(R Z4843 u91 91),Z403,Z403⟩,⟨(R u107 Z1827 107),(R (R (R Z5550 u23 23) u87 87) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3560⟩,⟨⟨Z776,(R (R (R Z5110 u23 23) u78 78) u87 87),Z776,Z776⟩,⟨Z2026,Z5730,Z2026,Z2026⟩,⟨Z2787,(R (R Z7672 u64 64) u128 128),Z2787,Z2787⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4380 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z5260,Z1201,Z1201⟩,⟨(R u107 Z2240 107),(R Z6722 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z331,Z4732,Z331,Z331⟩,⟨(R u90 Z1552 90),(R Z5447 u91 91),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3388⟩,⟨⟨(R u43 Z525 43),Z4879,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u45 Z1898 45),(R (R Z5576 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7402 u30 30),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3635⟩,⟨⟨(R Z907 u26 26),(R Z5141 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u36 Z2055 36),(R Z5769 u96 96),(R u36 Z2055 36),(R u36 Z2055 36)⟩,⟨(R Z2837 u87 87),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4416 u23 23) u87 87),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),Z5302,(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u45 Z2307 45),(R Z6809 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z363,(R (R Z4770 u23 23) u87 87),Z363,Z363⟩,⟨(R (R (R Z1619 u87 87) u91 91) u96 96),Z5494,(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R (R Z1619 u87 87) u91 91) u96 96)⟩,⟨(R u113 Z2510 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3456⟩,⟨⟨Z618,(R Z5065 u78 78),Z618,Z618⟩,⟨Z1965,(R Z5659 u91 91),Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3684⟩,⟨⟨Z999,(R Z5167 u78 78),Z999,Z999⟩,⟨Z2078,(R Z5788 u96 96),Z2078,Z2078⟩,⟨(R Z2865 u64 64),(R (R Z7848 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4168 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z5192 u78 78),Z1101,Z1101⟩,⟨Z2171,(R (R Z6258 u16 16) u30 30),Z2171,Z2171⟩,Z2942⟩,⟨⟨Z258,(R Z4573 u96 96),Z258,Z258⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z5359 u84 84) u91 91),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u45 Z2330 45),Z6899,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3210 u128 128)⟩,⟨⟨Z391,(R (R Z4815 u23 23) u87 87),Z391,Z391⟩,⟨Z1756,(R (R Z5537 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3521⟩,⟨⟨(R Z747 u16 16),(R Z5095 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1992,(R (R Z5695 u91 91) u124 124),Z1992,Z1992⟩,⟨Z2772,(R (R Z7626 u64 64) u128 128),Z2772,Z2772⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4260 u23 23) u84 84) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,(R (R Z5228 u23 23) u87 87),Z1133,Z1133⟩,⟨(R u43 Z2224 43),(R Z6582 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R Z295 u78 78),(R Z4684 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1500,(R (R Z5420 u23 23) u87 87),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6974,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3323⟩,⟨⟨Z459,(R Z4847 u91 91),Z459,Z459⟩,⟨(R u36 Z1849 36),(R (R (R Z5563 u23 23) u87 87) u124 124),(R u36 Z1849 36),(R u36 Z1849 36)⟩,⟨(R u113 Z2612 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩,⟨⟨(R u76 Z821 76),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2041,(R Z5747 u124 124),Z2041,Z2041⟩,⟨(R Z2809 u23 23),(R (R Z7684 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4396 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1216,(R Z5269 u96 96),Z1216,Z1216⟩,⟨(R u43 (R u36 Z2244 36) 43),(R Z6767 u16 16),(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z344,(R (R (R Z4754 u23 23) u78 78) u87 87),Z344,Z344⟩,⟨Z1572,(R Z5453 u91 91),Z1572,Z1572⟩,⟨(R Z2482 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3394⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4885,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u109 Z1924 109),(R (R Z5580 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z7414 u30 30),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,Z3654⟩,⟨⟨(R Z932 u84 84),(R Z5146 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2059,(R Z5773 u96 96),Z2059,Z2059⟩,⟨Z2841,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2841,Z2841⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4474 u91 91) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R (R Z5313 u23 23) u84 84) u87 87),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u45 Z2311 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z372,Z4776,Z372,Z372⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R Z5503 u124 124),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R u113 Z2515 113),(R Z7183 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩,⟨⟨(R u45 Z633 45),(R Z5069 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1969,(R (R Z5665 u91 91) u96 96),Z1969,Z1969⟩,⟨(R u113 Z2726 113),Z7507,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3708⟩,⟨⟨Z1008,(R Z5171 u78 78),Z1008,Z1008⟩,⟨Z2089,(R Z5835 u124 124),Z2089,Z2089⟩,Z2870,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4188 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5207 u84 84),Z1108,Z1108⟩,⟨Z2178,(R (R (R Z6291 u16 16) u64 64) u128 128),Z2178,Z2178⟩,Z2952⟩,⟨⟨Z267,(R Z4582 u96 96),Z267,Z267⟩,⟨(R u90 Z1351 90),(R (R Z5374 u84 84) u96 96),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2334 45),(R Z6928 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z395,(R (R Z4822 u23 23) u87 87),Z395,Z395⟩,⟨(R Z1779 u100 100),(R (R Z5541 u23 23) u87 87),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u113 Z2555 113),(R Z7338 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3546⟩,⟨⟨Z751,(R (R Z5099 u78 78) u124 124),Z751,Z751⟩,⟨Z1996,(R Z5709 u96 96),Z1996,Z1996⟩,⟨Z2776,(R Z7654 u30 30),Z2776,Z2776⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4350,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1137,Z1137⟩,⟨(R u107 Z2228 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z299 u78 78),(R Z4700 u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1509,(R (R Z5425 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7003 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3328⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4860 u96 96),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u36 Z1856 36),(R (R Z5567 u23 23) u87 87),(R u36 Z1856 36),(R u36 Z1856 36)⟩,⟨(R u113 Z2617 113),(R Z7389 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5131 u78 78) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2047,(R Z5761 u96 96),Z2047,Z2047⟩,⟨Z2818,(R Z7777 u30 30),Z2818,Z2818⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4405 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1220,(R Z5273 u96 96),Z1220,Z1220⟩,⟨(R u43 (R u36 Z2250 36) 43),Z6781,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z350 u87 87),(R Z4760 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1578,(R Z5461 u124 124),Z1578,Z1578⟩,⟨(R Z2486 u128 128),(R Z7098 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3415⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4892,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1943,(R (R (R Z5584 u23 23) u87 87) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2687 49),Z7429,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3665⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5151 u78 78) u96 96),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z2063,(R Z5777 u96 96),Z2063,Z2063⟩,⟨Z2847,Z7823,Z2847,Z2847⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4502 u91 91) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1278 u26 26),(R (R (R (R Z5330 u23 23) u84 84) u87 87) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z2315 109),(R Z6852 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4783,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R (R Z5522 u23 23) u87 87) u91 91) u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7293 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R u109 Z660 109),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1980,(R (R (R Z5669 u91 91) u96 96) u124 124),Z1980,Z1980⟩,⟨Z2748,(R Z7569 u30 30),Z2748,Z2748⟩,Z3716⟩,⟨⟨Z1067,(R (R Z5175 u78 78) u124 124),Z1067,Z1067⟩,⟨(R Z2096 u100 100),(R Z5851 u124 124),(R Z2096 u100 100),(R Z2096 u100 100)⟩,Z2878,(R Z4001 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u87 87),(R (R Z5180 u78 78) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6028 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z232 65),(R Z4516 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (R (R (R Z5337 u23 23) u84 84) u87 87) u124 124),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u109 Z2323 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3201⟩,⟨⟨Z384,(R Z4801 u91 91),Z384,Z384⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5528 u23 23) u87 87) u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3496⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5084 u78 78) u84 84),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1985,(R (R Z5684 u91 91) u124 124),Z1985,Z1985⟩,⟨Z2756,(R Z7599 u30 30),Z2756,Z2756⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4216 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,Z5215,Z1124,Z1124⟩,⟨(R u43 Z2213 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2970 u26 26)⟩,⟨⟨Z273,Z4636,Z273,Z273⟩,⟨(R Z1385 u28 28),(R (R Z5380 u84 84) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2339 45),Z6942,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z400,(R (R Z4839 u91 91) u96 96),Z400,Z400⟩,⟨(R u43 (R u36 Z1789 36) 43),(R (R (R Z5547 u23 23) u87 87) u96 96),(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u49 Z2576 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3555⟩,⟨⟨Z773,(R (R (R Z5107 u23 23) u78 78) u87 87),Z773,Z773⟩,⟨Z2020,(R Z5715 u96 96),Z2020,Z2020⟩,⟨Z2784,Z7661,Z2784,Z2784⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4375 u23 23) u87 87) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R (R Z5255 u91 91) u124 124),Z1145,Z1145⟩,⟨(R u107 Z2236 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z321 u23 23),(R Z4722 u124 124),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1517,(R (R Z5430 u23 23) u87 87),Z1517,Z1517⟩,⟨(R Z2456 u64 64),Z7010,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3378⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4866 u96 96),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u36 Z1863 36),(R (R Z5573 u23 23) u87 87),(R u36 Z1863 36),(R u36 Z1863 36)⟩,⟨(R u36 Z2647 36),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u36 Z2647 36),(R u36 Z2647 36)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5137 u78 78) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2052,(R Z5766 u96 96),Z2052,Z2052⟩,⟨Z2834,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2834,Z2834⟩,Z3848⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4411 u23 23) u87 87) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1227,Z5292,Z1227,Z1227⟩,⟨(R u45 Z2300 45),(R Z6797 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z357,(R Z4766 u78 78),Z357,Z357⟩,⟨Z1588,Z5489,Z1588,Z1588⟩,⟨(R u113 Z2507 113),(R Z7139 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1959,(R Z5656 u91 91),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R Z7456 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3680⟩,⟨⟨Z993,(R (R Z5156 u78 78) u96 96),Z993,Z993⟩,⟨(R u36 Z2068 36),(R Z5785 u96 96),(R u36 Z2068 36),(R u36 Z2068 36)⟩,⟨Z2859,(R (R Z7839 u64 64) u128 128),Z2859,Z2859⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,(R Z5188 u78 78),Z1096,Z1096⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6204,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2892 u128 128)⟩,⟨⟨Z244,Z4548,Z244,Z244⟩,⟨(R u92 (R u90 Z1344 90) 92),(R (R (R Z5353 u84 84) u91 91) u96 96),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u109 Z2327 109),(R Z6892 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z388,(R Z4810 u124 124),Z388,Z388⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5532 u23 23) u87 87) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1989,(R (R Z5690 u91 91) u124 124),Z1989,Z1989⟩,⟨Z2763,Z7608,Z2763,Z2763⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4242 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R (R Z5224 u23 23) u87 87),Z1129,Z1129⟩,⟨(R u43 Z2221 43),(R (R Z6532 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2989⟩,⟨⟨Z286,Z4656,Z286,Z286⟩,⟨(R Z1490 u30 30),(R Z5408 u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2360 109),Z6967,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317⟩,⟨⟨Z405,(R Z4844 u91 91),Z405,Z405⟩,⟨(R u107 Z1828 107),(R (R Z5560 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3572⟩,⟨⟨(R u76 Z808 76),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z2032,(R Z5735 u124 124),Z2032,Z2032⟩,⟨Z2792,Z7673,Z2792,Z2792⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4382 u23 23) u87 87) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1212,Z5262,Z1212,Z1212⟩,⟨(R u107 Z2241 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z333,(R Z4751 u78 78),Z333,Z333⟩,⟨Z1554,(R Z5448 u91 91),Z1554,Z1554⟩,⟨(R (R Z2460 u16 16) u64 64),Z7027,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3390⟩,⟨⟨(R u43 Z530 43),(R Z4880 u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u45 Z1899 45),(R (R Z5577 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7406,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3639⟩,⟨⟨(R Z908 u26 26),(R Z5142 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u36 Z2056 36),(R Z5770 u96 96),(R u36 Z2056 36),(R u36 Z2056 36)⟩,⟨(R Z2838 u87 87),(R Z7791 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3860⟩⟩,⟨⟨⟨Z194,(R (R Z4420 u23 23) u87 87),Z194,Z194⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z5307 u124 124),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u45 Z2308 45),(R Z6820 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z365,(R Z4772 u91 91),Z365,Z365⟩,⟨(R (R (R Z1620 u87 87) u91 91) u96 96),Z5499,(R (R (R Z1620 u87 87) u91 91) u96 96),(R (R (R Z1620 u87 87) u91 91) u96 96)⟩,⟨(R u113 Z2511 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3458⟩,⟨⟨(R u45 Z622 45),(R Z5066 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1966,(R (R Z5660 u91 91) u124 124),Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z7469,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3686⟩,⟨⟨Z1001,(R Z5168 u78 78),Z1001,Z1001⟩,⟨Z2083,Z5819,Z2083,Z2083⟩,(R Z2866 u64 64),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4172 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1102,Z1102⟩,⟨Z2175,(R (R Z6259 u16 16) u30 30),Z2175,Z2175⟩,Z2946⟩,⟨⟨Z261,(R Z4575 u96 96),Z261,Z261⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (R (R Z5360 u84 84) u91 91) u124 124),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2331 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3211⟩,⟨⟨Z392,(R (R (R Z4816 u23 23) u87 87) u96 96),Z392,Z392⟩,⟨Z1774,(R (R Z5538 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3524⟩,⟨⟨(R Z748 u16 16),(R Z5096 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1993,(R Z5697 u91 91),Z1993,Z1993⟩,⟨Z2773,Z7638,Z2773,Z2773⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4300 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R (R Z5229 u23 23) u87 87),Z1134,Z1134⟩,⟨(R u43 Z2225 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2993 u124 124)⟩,⟨⟨Z296,Z4688,Z296,Z296⟩,⟨Z1503,(R (R (R Z5421 u23 23) u87 87) u96 96),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6978,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3324⟩,⟨⟨Z466,(R Z4848 u91 91),Z466,Z466⟩,⟨(R u36 Z1850 36),(R (R Z5564 u23 23) u87 87),(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨(R u113 Z2613 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3591⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5127 u78 78) u91 91),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2043,Z5748,Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4400 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1217,(R Z5270 u96 96),Z1217,Z1217⟩,⟨(R u43 Z2245 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3105⟩,⟨⟨(R Z347 u87 87),(R (R Z4756 u78 78) u91 91),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1573,Z5458,Z1573,Z1573⟩,⟨Z2483,(R Z7056 u16 16),Z2483,Z2483⟩,Z3395⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4886 u124 124),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u109 Z1925 109),(R (R (R Z5581 u23 23) u87 87) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z7419,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,Z3656⟩,⟨⟨Z936,(R Z5147 u78 78),Z936,Z936⟩,⟨(R u36 Z2060 36),(R Z5774 u96 96),(R u36 Z2060 36),(R u36 Z2060 36)⟩,⟨Z2843,(R (R Z7814 u64 64) u128 128),Z2843,Z2843⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4476 u91 91) u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1254,(R (R Z5324 u84 84) u124 124),Z1254,Z1254⟩,⟨(R u45 Z2312 45),(R Z6849 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨(R Z375 u16 16),Z4777,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5505,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2516 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3464⟩,⟨⟨(R u45 Z634 45),(R (R Z5070 u78 78) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1970,(R (R Z5666 u91 91) u96 96),Z1970,Z1970⟩,⟨Z2731,(R (R Z7511 u64 64) u128 128),Z2731,Z2731⟩,Z3710⟩,⟨⟨Z1042,(R Z5172 u78 78),Z1042,Z1042⟩,⟨Z2090,(R Z5836 u124 124),Z2090,Z2090⟩,Z2872,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4200 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,(R (R Z5208 u23 23) u87 87),Z1111,Z1111⟩,⟨Z2202,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2202,Z2202⟩,Z2957⟩,⟨⟨Z268,(R Z4584 u96 96),Z268,Z268⟩,⟨(R u90 Z1353 90),(R (R Z5375 u84 84) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2335 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z396,(R (R (R Z4823 u23 23) u87 87) u124 124),Z396,Z396⟩,⟨(R Z1780 u100 100),(R (R (R Z5543 u23 23) u87 87) u96 96),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2556 113),(R Z7339 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩,⟨⟨Z752,(R Z5101 u78 78),Z752,Z752⟩,⟨Z2006,(R Z5710 u96 96),Z2006,Z2006⟩,⟨Z2780,(R Z7655 u30 30),Z2780,Z2780⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z5233 u23 23) u87 87),Z1140,Z1140⟩,⟨(R u107 Z2229 107),Z6624,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3015 43)⟩,⟨⟨Z300,Z4704,Z300,Z300⟩,⟨Z1513,(R (R Z5426 u23 23) u87 87),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7004 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3337⟩,⟨⟨(R Z484 u26 26),(R Z4861 u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u36 Z1858 36),(R (R Z5568 u23 23) u87 87),(R u36 Z1858 36),(R u36 Z1858 36)⟩,⟨Z2628,(R Z7390 u16 16),Z2628,Z2628⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5132 u78 78) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2048,(R Z5762 u96 96),Z2048,Z2048⟩,⟨Z2819,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2819,Z2819⟩,Z3829⟩⟩,⟨⟨⟨Z139,(R (R Z4407 u23 23) u87 87),Z139,Z139⟩,⟨Z1221,(R (R Z5274 u96 96) u124 124),Z1221,Z1221⟩,⟨(R u107 Z2269 107),(R Z6784 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z351 u87 87),(R Z4761 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1579,Z5463,Z1579,Z1579⟩,⟨(R u49 Z2490 49),(R Z7109 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3417⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4898 u124 124),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1950,(R (R (R Z5585 u23 23) u87 87) u124 124),Z1950,Z1950⟩,⟨(R u49 Z2688 49),Z7430,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3671⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z5152 u78 78) u96 96),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z2064,(R Z5778 u96 96),Z2064,Z2064⟩,⟨Z2850,(R (R Z7826 u64 64) u128 128),Z2850,Z2850⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4503 u91 91) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1279 u26 26),(R (R (R Z5332 u23 23) u84 84) u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 Z2316 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z380,(R (R (R Z4785 u23 23) u84 84) u87 87),Z380,Z380⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z5524 u23 23) u87 87) u91 91),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2522,(R (R Z7298 u16 16) u30 30),Z2522,Z2522⟩,Z3489⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5076 u78 78) u84 84) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1981,(R (R Z5670 u91 91) u96 96),Z1981,Z1981⟩,⟨Z2749,Z7573,Z2749,Z2749⟩,Z3719⟩,⟨⟨Z1076,(R Z5176 u78 78),Z1076,Z1076⟩,⟨(R Z2097 u100 100),(R Z5860 u124 124),(R Z2097 u100 100),(R Z2097 u100 100)⟩,Z2879,(R Z4003 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,(R Z5181 u78 78),Z1093,Z1093⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6037 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2889⟩,⟨⟨(R u65 Z233 65),Z4524,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u109 Z2324 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3202⟩,⟨⟨Z385,Z4802,Z385,Z385⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R (R Z5529 u23 23) u87 87) u91 91) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5085 u78 78) u84 84) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1986,(R Z5685 u91 91),Z1986,Z1986⟩,⟨Z2757,(R Z7600 u30 30),Z2757,Z2757⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4224,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,Z5218,Z1125,Z1125⟩,⟨(R u43 Z2214 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2971 u26 26)⟩,⟨⟨Z276,(R Z4638 u124 124),Z276,Z276⟩,⟨Z1466,(R (R Z5381 u84 84) u96 96),Z1466,Z1466⟩,⟨(R u109 Z2356 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z401,(R Z4841 u91 91),Z401,Z401⟩,⟨(R u43 (R u36 Z1792 36) 43),(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,⟨(R u49 Z2579 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3557⟩,⟨⟨Z774,(R (R (R Z5108 u23 23) u78 78) u87 87),Z774,Z774⟩,⟨Z2021,(R Z5716 u96 96),Z2021,Z2021⟩,⟨Z2785,(R (R Z7666 u64 64) u128 128),Z2785,Z2785⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4376 u23 23) u87 87) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R Z5256 u91 91),Z1146,Z1146⟩,⟨(R u107 Z2238 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R Z323 u23 23),(R Z4724 u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1518,(R Z5443 u91 91),Z1518,Z1518⟩,⟨(R Z2457 u16 16),(R (R Z7015 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3380⟩,⟨⟨(R u76 Z500 76),(R Z4867 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1890,(R (R (R Z5574 u23 23) u87 87) u124 124),Z1890,Z1890⟩,⟨(R u36 Z2648 36),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u36 Z2648 36),(R u36 Z2648 36)⟩,Z3620⟩,⟨⟨(R Z904 u26 26),(R (R Z5138 u78 78) u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2053,(R Z5767 u96 96),Z2053,Z2053⟩,⟨(R Z2835 u87 87),(R Z7787 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3854⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4412 u23 23) u87 87) u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1243,(R Z5295 u124 124),Z1243,Z1243⟩,⟨(R u45 Z2301 45),Z6801,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z359,(R Z4767 u78 78),Z359,Z359⟩,⟨Z1591,(R Z5491 u124 124),Z1591,Z1591⟩,⟨(R u113 Z2508 113),(R Z7141 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3454⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z5062 u78 78),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1962,(R Z5657 u91 91),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7457 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3682⟩,⟨⟨Z995,(R Z5165 u78 78),Z995,Z995⟩,⟨Z2069,(R (R Z5786 u96 96) u124 124),Z2069,Z2069⟩,⟨(R Z2861 u64 64),(R (R Z7841 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4148 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R Z5189 u78 78),Z1098,Z1098⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6232 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z247,(R Z4561 u96 96),Z247,Z247⟩,⟨(R u92 (R u90 Z1345 90) 92),(R (R Z5355 u84 84) u91 91),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u109 Z2328 109),Z6893,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z389,Z4812,Z389,Z389⟩,⟨Z1731,(R (R Z5534 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z7324 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩,⟨⟨Z724,(R (R Z5090 u78 78) u91 91),Z724,Z724⟩,⟨Z1990,(R Z5691 u91 91),Z1990,Z1990⟩,⟨Z2769,(R (R Z7611 u64 64) u128 128),Z2769,Z2769⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4244 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,(R (R (R Z5225 u23 23) u87 87) u96 96),Z1131,Z1131⟩,⟨(R u43 Z2222 43),(R Z6574 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2990 90)⟩,⟨⟨Z289,Z4676,Z289,Z289⟩,⟨Z1492,(R Z5414 u84 84),Z1492,Z1492⟩,⟨(R u109 Z2361 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3321⟩,⟨⟨(R u1 Z414 1),(R Z4845 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u36 Z1838 36),(R (R Z5561 u23 23) u87 87),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3575⟩,⟨⟨(R u76 Z810 76),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2035,Z5737,Z2035,Z2035⟩,⟨Z2795,(R (R Z7677 u64 64) u128 128),Z2795,Z2795⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4384 u23 23) u87 87) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1213,Z5264,Z1213,Z1213⟩,⟨Z2242,(R Z6732 u16 16),Z2242,Z2242⟩,(R Z3076 u28 28)⟩,⟨⟨Z335,(R (R Z4752 u78 78) u84 84),Z335,Z335⟩,⟨(R u90 Z1563 90),(R Z5449 u91 91),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨Z2476,(R (R Z7030 u64 64) u128 128),Z2476,Z2476⟩,Z3392⟩,⟨⟨(R u43 Z531 43),Z4881,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1913,(R (R (R Z5578 u23 23) u87 87) u124 124),Z1913,Z1913⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7410 u64 64) u128 128),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3652⟩,⟨⟨(R u90 Z926 90),(R Z5144 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2057,(R (R Z5771 u96 96) u124 124),Z2057,Z2057⟩,⟨(R Z2839 u87 87),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4470 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1251 u87 87) u96 96),Z5309,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u45 Z2309 45),Z6821,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z366,Z4773,Z366,Z366⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5500 u124 124),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u113 Z2512 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩,⟨⟨(R u45 Z628 45),(R Z5067 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1967,(R Z5662 u91 91),Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3688⟩,⟨⟨Z1002,(R (R Z5169 u78 78) u124 124),Z1002,Z1002⟩,⟨Z2084,Z5821,Z2084,Z2084⟩,Z2867,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4176 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z5196 u84 84) u91 91),Z1105,Z1105⟩,⟨Z2176,(R (R Z6260 u16 16) u30 30),Z2176,Z2176⟩,Z2947⟩,⟨⟨Z262,(R (R Z4577 u96 96) u124 124),Z262,Z262⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R Z5362 u84 84) u91 91),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u45 Z2332 45),(R Z6920 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z393,(R (R Z4820 u23 23) u87 87),Z393,Z393⟩,⟨Z1775,(R (R (R Z5539 u23 23) u87 87) u124 124),Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R Z7335 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3525⟩,⟨⟨(R Z749 u16 16),(R Z5097 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1994,(R (R Z5705 u91 91) u124 124),Z1994,Z1994⟩,⟨Z2774,(R Z7652 u30 30),Z2774,Z2774⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4304 u84 84) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,(R (R Z5230 u23 23) u87 87),Z1135,Z1135⟩,⟨(R u107 Z2226 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩,⟨⟨(R Z297 u78 78),Z4692,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1506,(R (R Z5423 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3325⟩,⟨⟨Z477,(R Z4849 u96 96),Z477,Z477⟩,⟨(R u36 Z1851 36),(R (R Z5565 u23 23) u87 87),(R u36 Z1851 36),(R u36 Z1851 36)⟩,⟨(R u113 Z2614 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5128 u78 78) u91 91) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2044,Z5749,Z2044,Z2044⟩,⟨Z2815,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2815,Z2815⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4402 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1218,(R Z5271 u96 96),Z1218,Z1218⟩,⟨(R u43 (R u36 Z2247 36) 43),(R Z6774 u16 16),(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z348,(R Z4757 u78 78),Z348,Z348⟩,⟨Z1575,Z5459,Z1575,Z1575⟩,⟨(R Z2484 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3399⟩,⟨⟨(R u107 Z551 107),Z4887,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1930 109),(R (R Z5582 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3658⟩,⟨⟨(R Z958 u23 23),(R (R Z5149 u78 78) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u36 Z2061 36),(R Z5775 u96 96),(R u36 Z2061 36),(R u36 Z2061 36)⟩,⟨Z2844,Z7818,Z2844,Z2844⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4486 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1267,(R (R (R (R Z5328 u23 23) u84 84) u87 87) u91 91),Z1267,Z1267⟩,⟨(R u109 Z2313 109),(R Z6850 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3163⟩,⟨⟨(R Z377 u16 16),(R Z4781 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5507 u124 124),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩,⟨⟨(R u109 Z657 109),(R Z5071 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1975,(R (R Z5667 u91 91) u96 96),Z1975,Z1975⟩,⟨Z2734,(R Z7534 u30 30),Z2734,Z2734⟩,Z3712⟩,⟨⟨(R Z1063 u23 23),(R Z5173 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2091,Z5839,Z2091,Z2091⟩,Z2873,(R (R Z3994 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4213 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5211,Z1114,Z1114⟩,⟨Z2203,(R Z6314 u30 30),Z2203,Z2203⟩,Z2958⟩,⟨⟨Z269,(R Z4585 u96 96),Z269,Z269⟩,⟨(R u90 Z1358 90),(R (R Z5376 u84 84) u96 96),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2336 45),Z6933,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3237⟩,⟨⟨Z397,(R (R Z4824 u23 23) u87 87),Z397,Z397⟩,⟨(R Z1781 u100 100),(R (R (R Z5544 u23 23) u87 87) u96 96),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2557 113),(R Z7340 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3550⟩,⟨⟨Z753,(R (R (R (R Z5103 u23 23) u78 78) u87 87) u91 91),Z753,Z753⟩,⟨Z2012,(R Z5711 u96 96),Z2012,Z2012⟩,⟨Z2781,(R Z7656 u30 30),Z2781,Z2781⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4360 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,(R (R Z5234 u23 23) u87 87),Z1142,Z1142⟩,⟨(R u107 Z2230 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z302,(R Z4710 u124 124),Z302,Z302⟩,⟨Z1514,(R (R Z5427 u23 23) u87 87),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7005 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3353⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4863 u96 96),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u36 Z1859 36),(R (R (R Z5569 u23 23) u87 87) u124 124),(R u36 Z1859 36),(R u36 Z1859 36)⟩,⟨Z2637,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2637,Z2637⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5133 u78 78) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2049,(R Z5763 u96 96),Z2049,Z2049⟩,⟨Z2821,(R Z7782 u30 30),Z2821,Z2821⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4408 u23 23) u87 87),Z141,Z141⟩,⟨(R Z1223 u23 23),(R Z5275 u96 96),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6788,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z353,(R Z4763 u78 78),Z353,Z353⟩,⟨Z1582,Z5481,Z1582,Z1582⟩,⟨(R u49 Z2495 49),Z7110,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3418⟩,⟨⟨(R u76 Z602 76),Z4900,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1953,(R (R Z5586 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u49 Z2692 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3672⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5153 u78 78) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2065,(R Z5779 u96 96),Z2065,Z2065⟩,⟨Z2852,(R (R Z7829 u64 64) u128 128),Z2852,Z2852⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4504 u91 91) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1286 90),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 Z2317 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z381,(R (R Z4789 u84 84) u96 96),Z381,Z381⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5525 u23 23) u87 87) u91 91),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7299 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1982,(R (R Z5671 u91 91) u96 96),Z1982,Z1982⟩,⟨Z2750,Z7574,Z2750,Z2750⟩,Z3722⟩,⟨⟨Z1077,(R Z5177 u78 78),Z1077,Z1077⟩,⟨(R Z2098 u100 100),(R Z5869 u124 124),(R Z2098 u100 100),(R Z2098 u100 100)⟩,Z2882,(R Z4012 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26822 ok26822)
