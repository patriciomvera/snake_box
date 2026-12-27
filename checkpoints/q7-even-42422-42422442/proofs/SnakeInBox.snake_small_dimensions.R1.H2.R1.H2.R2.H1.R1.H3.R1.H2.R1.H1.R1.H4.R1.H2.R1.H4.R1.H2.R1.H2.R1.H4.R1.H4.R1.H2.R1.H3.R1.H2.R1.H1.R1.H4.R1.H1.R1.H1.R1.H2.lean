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
private def s24848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426211) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 139651667968076) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 8560136017098110894116) (lf 5302214667) (lf 5302214667)) (lf 13429720636300764741676)) (node (node (lf 110511187435657) (lf 10200907800) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 10738532360) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573265) (lf 130857722298476) (lf 123709085573265) (lf 123709085573265)) (lf 2089087)) (node (node (lf 44533509398543) (lf 864777994169057310) (lf 44533509398543) (lf 44533509398543)) (node (lf 65425170161703) (lf 8560081960708442816524) (lf 65425170161703) (lf 65425170161703)) (lf 16711950553) (lf 3244337)) (node (node (lf 1261021641035644936) (lf 16643981356) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691323553) (lf 8560136008302017871892) (lf 106115691323553) (lf 106115691323553)) (lf 1597603) (lf 3244399))) (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 14161117196) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114897932) (lf 8781496947082539794470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040911055)) (node (node (lf 10403045515) (lf 8265096191712208519192) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 7674692286165279014920) (lf 11476983951) (lf 11476983951)) (lf 1728659) (lf 3252619)) (node (node (lf 97317584773263) (lf 113260301500446) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819194011) (lf 8560136003903971360780) (lf 12819194011) (lf 12819194011)) (lf 1810587) (lf 3547567)) (node (node (lf 1269787) (lf 1144030862041055284) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 846770199171924010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676901) (lf 1008913528579162128))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 1004399485335765034) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898083468) (lf 7674692304856976687146) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121147447)) (node (node (lf 112709673787525) (lf 1116985074618007580) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605737) (lf 747685508469276684) (lf 35737416605737) (lf 35737416605737)) (lf 680007) (lf 3375385)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956063) (lf 6936768483318561112078) (lf 69823350956063) (lf 69823350956063)) (lf 1843421) (lf 3440975)) (node (node (lf 10551960982613777399830) (lf 136351656640566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 936852087324147772) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266164902) (lf 112161125400604))) (node (node (node (lf 13745036271623) (lf 112159850332176) (lf 13745036271623) (lf 13745036271623)) (node (lf 1925291) (lf 1044951124644003900) (lf 1925291) (lf 1925291)) (node (lf 1712209) (lf 8781496952580097933360) (lf 1712209) (lf 1712209)) (lf 136905641238745)) (node (node (lf 113809185431687) (lf 1144024264971190300) (lf 113809185431687) (lf 113809185431687)) (node (lf 16308953267) (lf 8560027917512914272268) (lf 16308953267) (lf 16308953267)) (lf 1777753) (lf 3178789)) (node (node (lf 116558232961156) (lf 12885426220) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325175) (lf 6936714443421567451156) (lf 17114325175) (lf 17114325175)) (lf 1013431976714764448) (lf 3318163)) (node (node (lf 123708011454623) (lf 9371900858127027437632) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147913) (lf 7010555471708161441828) (lf 128106595147913) (lf 128106595147913)) (lf 1117020816129196200) (lf 1335340)))) (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 139651802185806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772278987) (lf 8707718976887310499876) (lf 15772278987) (lf 15772278987)) (lf 1957999)) (node (node (lf 7379382255801213173892) (lf 7084369463003828371480) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 6936723444023752441864) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085524113) (lf 8707718990081450033212) (lf 123709085524113) (lf 123709085524113)) (lf 8523735103)) (node (node (lf 44533509398537) (lf 1144001175226777630) (lf 44533509398537) (lf 44533509398537)) (node (lf 855784546461073558) (lf 6936777489418304241676) (lf 855784546461073558) (lf 855784546461073558)) (lf 16711884953) (lf 3506485)) (node (node (lf 1261056275853262856) (lf 900825483422728244) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 869299194305052832) (lf 9002866873271107174420) (lf 869299194305052832) (lf 869299194305052832)) (lf 7047258181) (lf 3252619))) (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 122606285078542) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 7674638261661448142890) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515)) (node (node (lf 7453250302387237781643) (lf 123155503644696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419471) (lf 78074720927756) (lf 16040419471) (lf 16040419471)) (lf 102762089264516544363790356) (lf 3178761)) (node (node (lf 114908697043081) (lf 123155906297886) (lf 114908697043081) (lf 114908697043081)) (node (lf 104466222497946) (lf 7674701295563557027852) (lf 104466222497946) (lf 104466222497946)) (lf 1728667) (lf 3342661)) (node (node (lf 10671579283) (lf 16643981364) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 882802294725836848) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 107212584484888))) (node (node (node (lf 1006706695) (lf 1143993478645383184) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289445) (lf 14966718512) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 9003074050948594499626) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712130791)) (node (node (lf 112159850864778) (lf 426012) (lf 112159850864778) (lf 112159850864778)) (node (lf 11215908654132547092496) (lf 846764700271607820) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1827033) (lf 3522841)) (node (node (lf 7748434236364146507923) (lf 139649252048936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575607) (lf 7231970431693979353102) (lf 12953575607) (lf 12953575607)) (lf 794719) (lf 3391829)) (node (node (lf 88521357615247) (lf 7822320312737077985344) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259987013) (lf 1099008062188847212) (lf 57729259987013) (lf 57729259987013)) (lf 13282196222757368004648) (lf 1335324))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416811) (lf 1071979319478042684) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 103366038880306) (lf 53331750412361) (lf 53331750412361)) (lf 1121531563521933528)) (node (node (lf 10671480971) (lf 1117005965339246620) (lf 10671480971) (lf 10671480971)) (node (lf 64325524299827) (lf 6936723446222775697420) (lf 64325524299827) (lf 64325524299827)) (lf 5973385241) (lf 3326245)) (node (node (lf 2080579607) (lf 927853678659469356) (lf 2080579607) (lf 2080579607)) (node (lf 12819292319) (lf 6936768486617095995412) (lf 12819292319) (lf 12819292319)) (lf 876647) (lf 3473761)) (node (node (lf 123708011454609) (lf 139650862661696) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107668971721) (lf 9002803831672416895012) (lf 128107668971721) (lf 128107668971721)) (lf 7315742763) (lf 1335348)))) (node (node (node (node (lf 1597573) (lf 1144026468625399884) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 136353669906516) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928820162629) (lf 6936768496512700645414) (lf 59928820162629) (lf 59928820162629)) (lf 1648378493627318350)) (node (node (lf 7379454317793767399556) (lf 7822284261949826400280) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468651) (lf 6936768480020026228744) (lf 16040468651) (lf 16040468651)) (node (lf 1008921229322190992) (lf 8781532987974186729532) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140203706269886)) (node (node (lf 10035389090457605750792) (lf 9150404802561591132190) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1107989974220062870) (lf 114358605185036) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 761931) (lf 3277119)) (node (node (lf 88520954912905) (lf 12885426228) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 11007164452) (lf 1614019) (lf 1614019)) (lf 7852564549) (lf 3539321))) (node (node (node (lf 4630814725) (lf 711647907975233552) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 950363984912433172) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301325) (lf 6936777505910978658346) (lf 121510062301325) (lf 121510062301325)) (lf 16712114419)) (node (node (lf 15944059559941) (lf 864777994168942620) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040583311) (lf 6493920523659648335884) (lf 16040583311) (lf 16040583311)) (lf 9003002018649834406084) (lf 3326221)) (node (node (lf 97317584773257) (lf 11274649640) (lf 97317584773257) (lf 97317584773257)) (node (lf 35738221977645) (lf 792721504877281294) (lf 35738221977645) (lf 35738221977645)) (lf 6510321749) (lf 3457353)) (node (node (lf 1269899) (lf 105565330604086) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 1062947379332612146) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375) (lf 954870333587488792))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (node (lf 1044931881915957412) (lf 14161428530) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912858267791) (lf 127555160834096) (lf 114912858267791) (lf 114912858267791)) (lf 17114783975)) (node (node (lf 43431850270731) (lf 1144014369366392860) (lf 43431850270731) (lf 43431850270731)) (node (lf 11215908654132547092496) (lf 1098966279404814348) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1728711) (lf 3473693)) (node (node (lf 46731190542357) (lf 426028) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575607) (lf 8781496933888400261134) (lf 12953575607) (lf 12953575607)) (lf 1843423) (lf 3539285)) (node (node (lf 8191210140627843104910) (lf 9150503900445091135552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120437257) (lf 6567806592340562624548) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915945) (lf 878307491057238046))) (node (node (node (lf 79791760605864921497911300) (lf 10200776728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124898317) (lf 6936606350433440595976) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388905489) (lf 107764756545596) (lf 44535388905489) (lf 44535388905489)) (lf 16443613373)) (node (node (lf 13892837519) (lf 15033171996) (lf 13892837519) (lf 13892837519)) (node (lf 33538661720085) (lf 6936741460621285212172) (lf 33538661720085) (lf 33538661720085)) (lf 8120901705) (lf 3260711)) (node (node (lf 10671562903) (lf 954876376337989676) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 97866467393556) (lf 1581121) (lf 1581121)) (lf 1990885) (lf 3211625)) (node (node (lf 1008911880453079184) (lf 123158724870216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7969930299079227113608) (lf 104464611000356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726059) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 14228676692) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 139654620758136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947140) (lf 7231970444888118886438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718443)) (node (node (lf 9597722763) (lf 9371810764144247308312) (lf 9597722763) (lf 9597722763)) (node (lf 12819243151) (lf 127552476479496) (lf 12819243151) (lf 12819243151)) (node (lf 942163) (lf 8707908141265799938108) (lf 942163) (lf 942163)) (lf 8523620417)) (node (node (lf 97316511015053) (lf 105563719991326) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819341467) (lf 134149814779916) (lf 12819341467) (lf 12819341467)) (lf 614427) (lf 3440961)) (node (node (lf 972865490711134356) (lf 13690830900) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 46734412161093) (lf 11141382182) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3359103))) (node (node (node (lf 13221568645) (lf 9663905808) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 14966620196) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629901) (lf 129753781469226) (lf 130306960629901) (lf 130306960629901)) (lf 16443547861)) (node (node (lf 42334217805837) (lf 1144001175226662940) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176731369614) (lf 7231790286609372577804) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 9003002017000365523092) (lf 3408145)) (node (node (lf 6493974569610265067656) (lf 109962437656616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1581245) (lf 6936714440123032567822) (lf 1581245) (lf 1581245)) (lf 6241820701) (lf 3440973)) (node (node (lf 10478164998020038606860) (lf 116560447045686) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 15570567272) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 1144021517937393688))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (node (lf 1044931881915941000) (lf 16376291444) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8191291231262545068174) (lf 7231970450385677025328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2039929)) (node (node (lf 87420906365067) (lf 12885426204) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751733905) (lf 90169349013516) (lf 106114751733905) (lf 106114751733905)) (lf 2023623) (lf 3440927)) (node (node (lf 117108257235077) (lf 1008906378532012076) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114341567) (lf 10738630676) (lf 17114341567) (lf 17114341567)) (lf 1843297) (lf 3359067)) (node (node (lf 106113677910169) (lf 9150512907644345892928) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877828) (lf 7674611236765148987428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136904835670185) (lf 13087604776))) (node (node (node (lf 84122371432581) (lf 92369177608216) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 6936642379230459625480) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 130854501072956) (lf 123709085573325) (lf 123709085573325)) (lf 16376496316)) (node (node (lf 26939175854093) (lf 17046683676) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363716799950764785684) (lf 9002776796880513089548) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 14564368585) (lf 3195179)) (node (node (lf 10671546503) (lf 14227767340) (lf 10671546503) (lf 10671546503)) (node (lf 4362575921) (lf 129752305074196) (lf 4362575921) (lf 4362575921)) (lf 1892547) (lf 3195245)) (node (node (lf 319523) (lf 116561923440716) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 134151425392676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1071986469458493610) (lf 918839888039215168))))) (node (node (node (node (node (lf 90117) (lf 12886237248) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 116562057658446) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 8707709969688055742500) (lf 13893214411) (lf 13893214411)) (lf 15906726093)) (node (node (lf 110512261177481) (lf 1143997876691894296) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124849165) (lf 846764700003172360) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556937) (lf 134156257230956) (lf 123709085556937) (lf 123709085556937)) (lf 8523833455)) (node (node (lf 26939175837705) (lf 1008893184392396830) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544503578646) (lf 8707655913298387664908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101272217) (lf 3326257)) (node (node (lf 10330573011789929414664) (lf 17046683692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115557105825) (lf 8707709960891962720276) (lf 106115557105825) (lf 106115557105825)) (lf 8929278100447367282850) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 1144037463741677664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 14966423564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 96768432144426) (lf 114912724082885) (lf 114912724082885)) (lf 17114718415)) (node (node (lf 13624270987) (lf 116558433779736) (lf 13624270987) (lf 13624270987)) (node (lf 16040419495) (lf 8560136001704948105224) (lf 16040419495) (lf 16040419495)) (lf 1744981) (lf 3326211)) (node (node (lf 114909770817679) (lf 8265096195010743402526) (lf 114909770817679) (lf 114909770817679)) (node (lf 12013887643) (lf 8707709956493916209164) (lf 12013887643) (lf 12013887643)) (lf 1827019) (lf 3178821)) (node (node (lf 2080612379) (lf 15033172020) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 1062942981286101034) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547845) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 79168327221264) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 14161362986) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 8560136020396645777450) (lf 1695823) (lf 1695823)) (lf 8523800631)) (node (node (lf 79174300680324) (lf 1144006672784883740) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055115281) (lf 765699906978791436) (lf 26941055115281) (lf 26941055115281)) (lf 581655) (lf 3408153)) (node (node (lf 12013707411) (lf 9371900844932887904296) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 103363622961166) (lf 69823216672799) (lf 69823216672799)) (lf 14832804045) (lf 3457359)) (node (node (lf 10551960982613777399822) (lf 139650191573046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 1044938478381236284) (lf 13893165191) (lf 13893165191)) (lf 1908841) (lf 116559171977244))) (node (node (node (lf 13745036271621) (lf 113259361976336) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131685) (lf 1044957721713770556) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 9002857881465015205936) (lf 44535523156041) (lf 44535523156041)) (lf 1121531563521933528)) (node (node (lf 10671497359) (lf 954875276826345500) (lf 10671497359) (lf 10671497359)) (node (lf 1089971177395601554) (lf 8707601870102859120652) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6510288981) (lf 3195173)) (node (node (lf 116558434312324) (lf 1008916274136809516) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564831) (lf 93468420816916) (lf 1564831) (lf 1564831)) (lf 1013431976714698912) (lf 3375457)) (node (node (lf 106113677861009) (lf 123158187999296) (lf 106113677861009) (lf 106113677861009)) (node (lf 128107132035269) (lf 7674638258362913259556) (lf 128107132035269) (lf 128107132035269)) (lf 1117020815994978472) (lf 1597484)))) (node (node (node (node (lf 1138821) (lf 1008918479804039244) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 123159530176596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 93469628776486) (lf 13893197963) (lf 13893197963)) (lf 69826438324303)) (node (node (lf 7379454313395251101828) (lf 100065759117336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879669927) (lf 93467615510536) (lf 11879669927) (lf 11879669927)) (node (lf 1008921229322191048) (lf 7674728343549600366652) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 115457101795695841518534718)) (node (node (lf 10035244958226898321416) (lf 864777994169122846) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1107989974220161190) (lf 103363488743436) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9150593986187708924056) (lf 3522869)) (node (node (lf 1261056275853246472) (lf 918839882200645684) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115624206496) (lf 747687708834709540) (lf 106115624206496) (lf 106115624206496)) (lf 7047258149) (lf 3375481))) (node (node (node (lf 4630585349) (lf 17047249022) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 1004406080526581774) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 8707655929791062081578) (lf 130305886871693) (lf 130305886871693)) (lf 1108019665060905138)) (node (node (lf 1155085) (lf 9150593950447406153752) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 6936615359831718608908) (lf 12819161231) (lf 12819161231)) (lf 102762974726248130400632852) (lf 3293449)) (node (node (lf 97317584773261) (lf 9371954882630858309662) (lf 97317584773261) (lf 97317584773261)) (node (lf 103366039781530) (lf 9003074034455920082956) (lf 103366039781530) (lf 103366039781530)) (lf 1663131) (lf 3375433)) (node (node (lf 10671579275) (lf 17046683700) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 1062946279820984368) (lf 125908377215173) (lf 125908377215173)) (lf 7047274535) (lf 878288798956634136))) (node (node (node (lf 2617319431) (lf 864770297587728400) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 846773492539424816) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 97868346441776) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16712130743)) (node (node (lf 112159649513604) (lf 139646432870428) (lf 112159649513604) (lf 112159649513604)) (node (lf 1369129474381414440) (lf 855771899526365196) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1777863) (lf 3375389)) (node (node (lf 1220629) (lf 112155286732844) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 7674692289463813898254) (lf 1581247) (lf 1581247)) (lf 778319) (lf 3424597)) (node (node (lf 105014166282395) (lf 109964048269376) (lf 105014166282395) (lf 105014166282395)) (node (lf 40136939708425) (lf 91270471270436) (lf 40136939708425) (lf 40136939708425)) (lf 13282128667113555558440) (lf 1597468))) (node (node (node (lf 40134926082057) (lf 139647641436176) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124898341) (lf 720652915320127496) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523123217) (lf 129754318340146) (lf 44535523123217) (lf 44535523123217)) (lf 136905708339416)) (node (node (lf 113810124955787) (lf 14227767324) (lf 113810124955787) (lf 113810124955787)) (node (lf 29140480991253) (lf 6494019602851450667020) (lf 29140480991253) (lf 29140480991253)) (lf 6510288969) (lf 3162407)) (node (node (lf 3691192343) (lf 1008918473160097836) (lf 3691192343) (lf 3691192343)) (node (lf 17114325175) (lf 7010555462912068419604) (lf 17114325175) (lf 17114325175)) (lf 106994141370981130044981282) (lf 3514795)) (node (node (lf 864779649745617040) (lf 112163608428616) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107132035209) (lf 97867541135396) (lf 128107132035209) (lf 128107132035209)) (lf 7449960491) (lf 1597492)))) (node (node (node (node (lf 1138823) (lf 13826023502) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 139652204838996) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 103365233573926) (lf 44535388872717) (lf 44535388872717)) (lf 1648386740300103758)) (node (node (lf 1006739467) (lf 8265006119719660945432) (lf 1006739467) (lf 1006739467)) (node (lf 12819243175) (lf 103363220307976) (lf 12819243175) (lf 12819243175)) (node (lf 1008921229322158224) (lf 8560226102284798001212) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1148553160883421374)) (node (node (lf 10035389090457605734408) (lf 7379562407478526738462) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9076653868811560468630) (lf 127552744914956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 761883) (lf 3350935)) (node (node (lf 119307280490633) (lf 1116998268757737524) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 846766900637040676) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3187075))) (node (node (node (lf 9463472261) (lf 79167790219280) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 1004396186398179364) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 103365502009386) (lf 130306155323533) (lf 130306155323533)) (lf 16443662549)) (node (node (lf 24740957921293) (lf 900806791724777500) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697633505422) (lf 81373255860236) (lf 855780697633505422) (lf 855780697633505422)) (lf 8117540287063797563540) (lf 3162383)) (node (node (lf 114909770817673) (lf 11274715176) (lf 114909770817673) (lf 114909770817673)) (node (lf 35738221977629) (lf 846764700405825550) (lf 35738221977629) (lf 35738221977629)) (lf 6510321741) (lf 3539273)) (node (node (lf 10478020865789331144716) (lf 109963377180726) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412634141899923931268) (lf 12617777212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863) (lf 1008913529116033048))) (node (node (node (lf 11208302727) (lf 7379562399781945344016) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 14966734898) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405666967695) (lf 129754184122416) (lf 131405666967695) (lf 131405666967695)) (lf 17114783927)) (node (node (lf 43432789811215) (lf 900825483422728220) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460905) (lf 6272631652368769122316) (lf 12953460905) (lf 12953460905)) (lf 2023635) (lf 3522845)) (node (node (lf 46732801155093) (lf 136347495333932) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691372703) (lf 8781587005880947834894) (lf 106115691372703) (lf 106115691372703)) (lf 1827023) (lf 3359063)) (node (node (lf 8191210140627843072142) (lf 9371864829330008408128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933166948361) (lf 93469494558756) (lf 48933166948361) (lf 48933166948361)) (lf 128108608430249) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 1116976278524887064) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 7231754255613330292744) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750395921) (lf 114361826410556) (lf 53331750395921) (lf 53331750395921)) (lf 16443482301)) (node (node (lf 7600770206283894702214) (lf 1117015860944044060) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325524299813) (lf 7010528436916257636364) (lf 64325524299813) (lf 64325524299813)) (lf 5973286937) (lf 3309863)) (node (node (lf 10268893319) (lf 13825065004) (lf 10268893319) (lf 10268893319)) (node (lf 35738356260913) (lf 103364025614356) (lf 35738356260913) (lf 35738356260913)) (lf 1876163) (lf 3309929)) (node (node (lf 8265006124671624741008) (lf 136352864600136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8560226109437932765320) (lf 114360215797796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943819) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 1144030864524427348) (lf 1335435) (lf 1335435)) (node (lf 12282306727) (lf 116009215262728) (lf 12282306727) (lf 12282306727)) (node (lf 100344237589254090412032012) (lf 7674692302657953431590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943823)) (node (node (lf 10403029131) (lf 109961363914776) (lf 10403029131) (lf 10403029131)) (node (lf 16040583345) (lf 129751499767816) (lf 16040583345) (lf 16040583345)) (node (lf 1745107) (lf 8781695117560772362300) (lf 1745107) (lf 1745107)) (lf 8120967233)) (node (node (lf 114908697059469) (lf 9150449838557864919070) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685041835) (lf 7010609501709550452748) (lf 12685041835) (lf 12685041835)) (lf 1007643) (lf 3473729)) (node (node (lf 972861642219094152) (lf 13825065012) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042086981) (lf 846768000148668454) (lf 55531042086981) (lf 55531042086981)) (lf 15638241445) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1116971880478375952) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824421) (lf 950362886474530852) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132676) (lf 134151828045866) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1117027414004498644)) (node (node (lf 81000833945388945089052676) (lf 864783491727163420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731336846) (lf 7674512144379207122956) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 778329) (lf 3440913)) (node (node (lf 7674638247921714299016) (lf 112161460944936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1564735) (lf 6936723447322287325198) (lf 1564735) (lf 1564735)) (lf 6241755165) (lf 3457357)) (node (node (lf 10478164998020038557708) (lf 9371900852629469298742) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 5302198343) (lf 15839002732) (lf 5302198343) (lf 5302198343)) (lf 16040911015) (lf 92369915805724))) (node (node (node (lf 13356032135) (lf 9150449830861283524624) (lf 13356032135) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 16376389748) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297806) (lf 7674692308155511570480) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121131113)) (node (node (lf 9731956875) (lf 1116998268757737500) (lf 9731956875) (lf 9731956875)) (node (lf 105564995911824) (lf 6936714439023520940044) (lf 105564995911824) (lf 105564995911824)) (lf 1630359) (lf 3473695)) (node (node (lf 83572884127876) (lf 12214255660) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117023) (lf 846764700808478740) (lf 140200686117023) (lf 140200686117023)) (lf 12986944728738600517712) (lf 3391835)) (node (node (lf 123705863954585) (lf 8265096213702441074752) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135164195684672269221896) (lf 8707628904894762926116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1117020816129425608) (lf 116559171977260))) (node (node (node (lf 110511187370117) (lf 900803493190008856) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 738678308946083848) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858316945) (lf 134153036005436) (lf 114912858316945) (lf 114912858316945)) (lf 16376365244)) (node (node (lf 44531361898509) (lf 1144050653250650140) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950764670996) (lf 96766418878476) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 16711885013) (lf 3326251)) (node (node (lf 12282224791) (lf 1144030862041055276) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702576) (lf 134150351650836) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990891) (lf 3244397)) (node (node (lf 352291) (lf 123158993305676) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 7010609514903689986084) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 918841539252813888))))) (node (node (node (node (node (lf 90119) (lf 12885450816) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 123159127523406) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 8781496945983028166692) (lf 15772262603) (lf 15772262603)) (lf 15906676941)) (node (node (lf 110512261243017) (lf 864774695634239512) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723173) (lf 6936714436824497684488) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724066449) (lf 7674701321951836094524) (lf 114912724066449) (lf 114912724066449)) (lf 8523833407)) (node (node (lf 44531361882121) (lf 10603560990) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503480342) (lf 9002803818478277361676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16711885001) (lf 3391797)) (node (node (lf 1261056275853262868) (lf 1144050653250650156) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115624304816) (lf 8781496937186935144468) (lf 106115624304816) (lf 106115624304816)) (lf 7315726437) (lf 3342703))) (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 950362884863918092) (lf 1384489) (lf 1384489)) (node (lf 130306155323595) (lf 6936768498711723900970) (lf 130306155323595) (lf 130306155323595)) (lf 1144045712696983758)) (node (node (lf 11476885643) (lf 9150539907251877609496) (lf 11476885643) (lf 11476885643)) (node (lf 12819193999) (lf 8707709954294892953608) (lf 12819193999) (lf 12819193999)) (lf 64327135043605) (lf 3350935)) (node (node (lf 88520417976457) (lf 116558836432926) (lf 88520417976457) (lf 88520417976457)) (node (lf 104466222563498) (lf 8781496932788888633356) (lf 104466222563498) (lf 104466222563498)) (lf 1826971) (lf 3195205)) (node (node (lf 1946378259) (lf 1117015860944044084) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115943859833552900) (lf 11812470832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547813) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 819734300642869264) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 1004406082405629994) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 8707709972986590625834) (lf 61028331806735) (lf 61028331806735)) (lf 16712130803)) (node (node (lf 918813498284261508) (lf 360476) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605713) (lf 792721504743063564) (lf 35737416605713) (lf 35737416605713)) (lf 103367511432038938879508502) (lf 3424537)) (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (node (lf 1432213955031851062) (lf 129751902421006) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 1810645) (lf 3539279)) (node (node (lf 10551960982613777367054) (lf 7527172407557188288576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8486430125394151096454) (lf 1062952876890751036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500738633) (lf 116561319460892))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350187) (lf 1062952873400885308) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412365) (lf 8707718983484380266544) (lf 53331750412365) (lf 53331750412365)) (lf 136905708437736)) (node (node (lf 113810124972175) (lf 13690830876) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538661834789) (lf 9002749775282748817420) (lf 33538661834789) (lf 33538661834789)) (lf 5973385289) (lf 3227941)) (node (node (lf 1237015) (lf 13422362668) (lf 1237015) (lf 1237015)) (node (lf 2089151) (lf 6936741465019331723284) (lf 2089151) (lf 2089151)) (lf 1013431976446263456) (lf 3408225)) (node (node (lf 123705863905425) (lf 9150593972437638709312) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455598217) (lf 8560081973902582349860) (lf 114912455598217) (lf 114912455598217)) (lf 1925227) (lf 107215269134388)))) (node (node (node (node (lf 1204357) (lf 13691543628) (lf 1204357) (lf 1204357)) (node (lf 92370051022980) (lf 9150593983432754987092) (lf 92370051022980) (lf 92370051022980)) (node (lf 8634004080183119200394) (lf 6936741474914936373286) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826438291535)) (node (node (lf 7379454317793297612932) (lf 7379562404179991855128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819243179) (lf 6936741458422261956616) (lf 12819243179) (lf 12819243179)) (node (lf 8265082710607389065360) (lf 8560172059089269456956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 140204243271902)) (node (node (lf 10035389073414974177288) (lf 10603626526) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1107989974220161174) (lf 104463000387596) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 778333) (lf 3359031)) (node (node (lf 84122774184073) (lf 954868679756480564) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115489988768) (lf 765702107344224292) (lf 106115489988768) (lf 106115489988768)) (lf 7315693637) (lf 3408249))) (node (node (node (lf 4630618117) (lf 684626311150501904) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 116009215361044) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 9002803834970951778346) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 15944059559947) (lf 136349643374616) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040583335) (lf 720657313635139596) (lf 16040583335) (lf 16040583335)) (lf 102762974708232082422267924) (lf 3326217)) (node (node (lf 114909770817677) (lf 136350046027806) (lf 114909770817677) (lf 114909770817677)) (node (lf 104465551409306) (lf 720657313769357326) (lf 104465551409306) (lf 104465551409306)) (lf 999920077649821850) (lf 3408201)) (node (node (lf 1302683) (lf 1144050653250650164) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 1098975076840013872) (lf 117111478853765) (lf 117111478853765)) (lf 7449927719) (lf 107212584681496))) (node (node (node (lf 2617368583) (lf 9664102416) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289417) (lf 950362887279837232) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929465358) (lf 103365904662576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783987)) (node (node (lf 112159850864772) (lf 864791188308672540) (lf 112159850864772) (lf 112159850864772)) (node (lf 1369121227708629008) (lf 1062937482385784844) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 2023641) (lf 3391773)) (node (node (lf 46732801122323) (lf 113254932578348) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953575583) (lf 8560136005003482988558) (lf 12953575583) (lf 12953575583)) (lf 1040479) (lf 3473749)) (node (node (lf 8191075032088930599054) (lf 8265060184905422045248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259986953) (lf 6936723459416915230756) (lf 57729259986953) (lf 57729259986953)) (lf 108807751456828358694338600) (lf 139651063988252))) (node (node (node (lf 79790579942186610048679940) (lf 83565836730392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 6051162634893771505672) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 134152364916786) (lf 53331750412305) (lf 53331750412305)) (lf 136905574121688)) (node (node (lf 10671480967) (lf 1117009263874179100) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412517) (lf 6567806579146423091212) (lf 64324987412517) (lf 64324987412517)) (lf 8120967257) (lf 3211559)) (node (node (lf 3691241495) (lf 13690830892) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 8781442893991406600212) (lf 140200551833759) (lf 140200551833759)) (lf 1892581) (lf 3539297)) (node (node (lf 1008894837821472912) (lf 113263120072776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906121) (lf 6936777502612443775012) (lf 128107668906121) (lf 128107668906121)) (lf 16040960235) (lf 1008913531129298998)))) (node (node (node (node (lf 1204359) (lf 1008922877850550356) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 127554489745446) (lf 59928820162573) (lf 59928820162573)) (lf 1648386740300070990)) (node (node (lf 2885787659) (lf 105563317338136) (lf 2885787659) (lf 2885787659)) (node (lf 11879637135) (lf 104462731952136) (lf 11879637135) (lf 11879637135)) (node (lf 1008921229187940496) (lf 8707800054874742849596) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523817057)) (node (node (lf 79724190736521) (lf 7527136360068471586846) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819341491) (lf 129751768203276) (lf 12819341491) (lf 12819341491)) (lf 680011) (lf 3375425)) (node (node (lf 119307817394313) (lf 1144019866924613684) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663171) (lf 1062939682751217700) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3219847))) (node (node (node (lf 10000343173) (lf 864770297587531792) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 1004399484933111844) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629957) (lf 107763548586026) (lf 130306960629957) (lf 130306960629957)) (lf 16712114405)) (node (node (lf 42333143965709) (lf 954849988058529820) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731369638) (lf 6936642381429482881036) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 9003002018649834406036) (lf 3293455)) (node (node (lf 114910844559497) (lf 100066832859176) (lf 114910844559497) (lf 114910844559497)) (node (lf 35738221912093) (lf 855771899660582926) (lf 35738221912093) (lf 35738221912093)) (lf 6510321693) (lf 3375437)) (node (node (lf 10478164980977407000588) (lf 112162400469046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 12751994942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 7527136352371890192400) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 15839420524) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532717199) (lf 134152230699056) (lf 131405532717199) (lf 131405532717199)) (lf 16577781943)) (node (node (lf 9961376916589078724614) (lf 954868679756480540) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879653521) (lf 6493992581253686394892) (lf 11879653521) (lf 11879653521)) (lf 1827015) (lf 3359007)) (node (node (lf 46732801187861) (lf 139646432870444) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117047) (lf 738678309751390228) (lf 140200686117047) (lf 140200686117047)) (lf 2089183) (lf 3424599)) (node (node (lf 8191210140077751713934) (lf 7822347334334842257472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 6936741473815424745508) (lf 57729259970569) (lf 57729259970569)) (lf 136904835899561) (lf 13087522846))) (node (node (node (lf 92919001325703) (lf 7084261376612771282968) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403964941) (lf 720654014831771656) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 127555966140476) (lf 53331750363153) (lf 53331750363153)) (lf 15906611389)) (node (node (lf 1187857) (lf 1144037459110920220) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 7674611223571009454092) (lf 64325524299797) (lf 64325524299797)) (lf 8120901657) (lf 3326247)) (node (node (lf 12282175639) (lf 1144027563506122796) (lf 12282175639) (lf 12282175639)) (node (lf 4362592317) (lf 104463537258516) (lf 4362592317) (lf 4362592317)) (lf 1925351) (lf 3342697)) (node (node (lf 1008911880453030032) (lf 139651399532616) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262138234951729288) (lf 127554355527716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943787) (lf 13087719478)))) (node (node (node (node (lf 1597579) (lf 1144030866671910996) (lf 1597579) (lf 1597579)) (node (lf 11342766215) (lf 950340894631034892) (lf 11342766215) (lf 11342766215)) (node (lf 100344827885064449117683724) (lf 8560136018197622521894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140203773452495)) (node (node (lf 11476770955) (lf 112160387203096) (lf 11476770955) (lf 11476770955)) (node (lf 16040468623) (lf 7010609499510527197192) (lf 16040468623) (lf 16040468623)) (node (lf 1728707) (lf 8781713131959281877052) (lf 1728707) (lf 1728707)) (lf 211114689232960)) (node (node (lf 88520417992841) (lf 109961766567966) (lf 88520417992841) (lf 88520417992841)) (node (lf 12685041819) (lf 7231970430594467725324) (lf 12685041819) (lf 12685041819)) (lf 104576584825608356753915930) (lf 3506497)) (node (node (lf 972865490711134344) (lf 14227767348) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 46734412128261) (lf 792727003643379754) (lf 46734412128261) (lf 46734412128261)) (lf 16443613413) (lf 3178881))) (node (node (node (lf 11074117765) (lf 7084261372214724771856) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 1004406082002976804) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 7010609518202224869418) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023543)) (node (node (lf 81000834017453136398098436) (lf 1008898681950502940) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071961176328683662) (lf 9002677717688710758412) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 729159) (lf 3457297)) (node (node (lf 7674638256168252850316) (lf 113260972589096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35738356211743) (lf 93468018163726) (lf 35738356211743) (lf 35738356211743)) (lf 15101305045) (lf 3539277)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 16375873652) (lf 13893181639) (lf 13893181639)) (lf 16577781927) (lf 13086654492))) (node (node (node (lf 7305658333200028598407) (lf 9371810759746200797200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130965958639626) (lf 950373883201585212) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125265038) (lf 8560136023695180660784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872496543863466164312)) (node (node (lf 87420906365063) (lf 1144019866924613660) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 7010501415318493364236) (lf 1466419) (lf 1466419)) (lf 2023575) (lf 3490079)) (node (node (lf 954846693886673028) (lf 1116992771199516716) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564855) (lf 1062937482922655764) (lf 1564855) (lf 1564855)) (lf 1013431976714764496) (lf 3440987)) (node (node (lf 106113677910161) (lf 116561118134336) (lf 106113677910161) (lf 106113677910161)) (node (lf 99135754527527676485877768) (lf 96768029491236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1117020816129425576) (lf 116561319460908))) (node (node (node (lf 110512261111941) (lf 954846689523761176) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538393350157) (lf 747685508200841224) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573321) (lf 129755526299716) (lf 123709085573321) (lf 123709085573321)) (lf 15839494332)) (node (node (lf 26939175854089) (lf 92369580261406) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 6936768482219049484300) (lf 1499191) (lf 1499191)) (lf 14564368537) (lf 3178801)) (node (node (lf 6715326495144419672198) (lf 15033172012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691421873) (lf 7010609506107596963860) (lf 106115691421873) (lf 106115691421873)) (lf 1925315) (lf 3342701)) (node (node (lf 1351843) (lf 9150593979034708475980) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 7231970443788607258660) (lf 5302231115) (lf 5302231115)) (lf 1639370194860933164) (lf 954870336271843392))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087801408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 136353267253326) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 9002857874867945439268) (lf 13758980235) (lf 13758980235)) (lf 130307833233612)) (node (node (lf 6198790635083801870468) (lf 10200973336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 91268592222216) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556881) (lf 8560145037491505184828) (lf 123709085556881) (lf 123709085556881)) (lf 8523800639)) (node (node (lf 44533509398541) (lf 1116979577059901470) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015642742935) (lf 97865930522636) (lf 105015642742935) (lf 105015642742935)) (lf 14564270233) (lf 3424565)) (node (node (lf 10330573011789929414664) (lf 12214255668) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624304800) (lf 7231979442191768993812) (lf 106115624304800) (lf 106115624304800)) (lf 7852597349) (lf 3482023))) (node (node (node (lf 872488965) (lf 16644595832) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 1004406080392364044) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 7010555475006696325162) (lf 114912724082829) (lf 114912724082829)) (lf 16577896691)) (node (node (lf 13624500363) (lf 9371900836136794882072) (lf 13624500363) (lf 13624500363)) (node (lf 16040583339) (lf 8781496930589865377800) (lf 16040583339) (lf 16040583339)) (lf 102762974726248130400632900) (lf 3547567)) (node (node (lf 97316510998665) (lf 9371900839435329765406) (lf 97316510998665) (lf 97316510998665)) (node (lf 104466222563482) (lf 9002857861673805905932) (lf 104466222563482) (lf 104466222563482)) (lf 1728715) (lf 3227973)) (node (node (lf 1946378251) (lf 1144037459110920244) (lf 1946378251) (lf 1946378251)) (node (lf 117111747322053) (lf 846773497706807344) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 1144021517400522768))) (node (node (node (lf 7231862348606289805445) (lf 9664036880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 14161412144) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197523471) (lf 8781496949281563050026) (lf 61028197523471) (lf 61028197523471)) (lf 17114800375)) (node (node (lf 918813498284261508) (lf 105557411659804) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416572945) (lf 10738565132) (lf 35737416572945) (lf 35737416572945)) (lf 1777875) (lf 3473689)) (node (node (lf 12013756563) (lf 136350717116456) (lf 12013756563) (lf 12013756563)) (node (lf 1432213955031851038) (lf 7010609502809062080526) (lf 1432213955031851038) (lf 1432213955031851038)) (lf 1810637) (lf 3375445)) (node (node (lf 86441664369572064459407374) (lf 7600959383852160712768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1646665) (lf 1071960076145508412) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 123158389325852))) (node (node (node (lf 40133852274697) (lf 123154966773776) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 1062952873400983612) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523155985) (lf 9003074054247129382960) (lf 44535523155985) (lf 44535523155985)) (lf 136905708437720)) (node (node (lf 13892722831) (lf 13825064988) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 91268860657676) (lf 33538661834773) (lf 33538661834773)) (lf 8120901717) (lf 3309861)) (node (node (lf 1677910035) (lf 1144024264971190316) (lf 1677910035) (lf 1677910035)) (node (lf 17114325151) (lf 96766955749396) (lf 17114325151) (lf 17114325151)) (lf 843877) (lf 3440993)) (node (node (lf 123708011454617) (lf 136352327729216) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595131529) (lf 8707655926492527198244) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 123158389325876)))) (node (node (node (node (lf 1335429) (lf 13691805772) (lf 1335429) (lf 1335429)) (node (lf 125355601207458) (lf 9371954912317672259668) (lf 125355601207458) (lf 125355601207458)) (node (lf 1679437) (lf 96768163708966) (lf 1679437) (lf 1679437)) (lf 1648386740300103782)) (node (node (lf 7379454317793767399558) (lf 7527136356769936703512) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879669903) (lf 96766150443016) (lf 11879669903) (lf 11879669903)) (node (lf 941365585509941392) (lf 8707746011679214305340) (lf 941365585509941392) (lf 941365585509941392)) (lf 140204243140798)) (node (node (lf 10035389090457605750796) (lf 100066161770526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1107986125593821334) (lf 107761535320076) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761939) (lf 3424567)) (node (node (lf 88520954929289) (lf 1008911876090232884) (lf 88520954929289) (lf 88520954929289)) (node (lf 565315) (lf 792723705108496420) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3449251))) (node (node (node (lf 4630683653) (lf 83572547584016) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 950356288330924052) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 97867943788586) (lf 114912724033677) (lf 114912724033677)) (lf 66528305913909)) (node (node (lf 42332338626571) (lf 139648178307096) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040386703) (lf 6051198665889813790732) (lf 16040386703) (lf 16040386703)) (lf 134704470204565) (lf 3244301)) (node (node (lf 114910844559501) (lf 139648580960286) (lf 114910844559501) (lf 114910844559501)) (node (lf 1548349) (lf 738678309348737038) (lf 1548349) (lf 1548349)) (lf 1810525) (lf 3424585)) (node (node (lf 1269907) (lf 7527136373262611120182) (lf 1269907) (lf 1269907)) (node (lf 8412670172896167502018) (lf 11946688562) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463) (lf 918841536568459288))) (node (node (node (lf 9597689991) (lf 7084369458605781860368) (lf 9597689991) (lf 9597689991)) (node (lf 792726454291169416) (lf 1004406082808283184) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929432590) (lf 104465416306736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880247)) (node (node (lf 1171471) (lf 12214255644) (lf 1171471) (lf 1171471)) (node (lf 1369129474381381648) (lf 1071944681640542220) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 1777815) (lf 3440925)) (node (node (lf 29139004497941) (lf 116553870114860) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114341567) (lf 8707709957593427836942) (lf 17114341567) (lf 17114341567)) (lf 778271) (lf 3490133)) (node (node (lf 8191210140627843104918) (lf 112163071557696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 6494019616045590200356) (lf 57729796874309) (lf 57729796874309)) (lf 136904835915977) (lf 864780749256523806))) (node (node (node (lf 79791760533807327459983364) (lf 864774695634042904) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 76974940848136) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 104466221613116) (lf 53331750395977) (lf 53331750395977)) (lf 16443613405)) (node (node (lf 113810124955783) (lf 1144030862041055260) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 93467883945996) (lf 64324987412501) (lf 64324987412501)) (lf 6510288921) (lf 3227943)) (node (node (lf 10268893331) (lf 1144026463994478636) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 9002803822876323872788) (lf 17114325151) (lf 17114325151)) (lf 1925349) (lf 3195235)) (node (node (lf 1008911880453079192) (lf 116561655005256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262142083443769540) (lf 103365099356196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726091) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 14228414548) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 139653010145376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 129753513033766) (lf 59928551661581) (lf 59928551661581)) (lf 140203773485263)) (node (node (lf 2885804043) (lf 9150449835259330035736) (lf 2885804043) (lf 2885804043)) (node (lf 16040468647) (lf 114358336749576) (lf 16040468647) (lf 16040468647)) (node (lf 696403) (lf 8781587031169715273788) (lf 696403) (lf 696403)) (lf 8523817025)) (node (node (lf 88520417992845) (lf 7822284265248361283614) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819341483) (lf 130851279847436) (lf 12819341483) (lf 12819341483)) (lf 679963) (lf 3408193)) (node (node (lf 720660063086346376) (lf 13422362676) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 792724804620124198) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3416479))) (node (node (node (lf 11074084997) (lf 900799095143366672) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 14161313828) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 127554758180906) (lf 130305886822541) (lf 130305886822541)) (lf 16712114389)) (node (node (lf 42334217707533) (lf 10603446300) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071953479747289230) (lf 7010429357724455305228) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 9002984002601856041108) (lf 3375377)) (node (node (lf 114910844690577) (lf 105564391079976) (lf 114910844690577) (lf 114910844690577)) (node (lf 33538661785629) (lf 936836692953399310) (lf 33538661785629) (lf 33538661785629)) (lf 6241820749) (lf 3391821)) (node (node (lf 10478164998020038606868) (lf 113261912113206) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670172895966150788) (lf 13154648132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577847527) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 7600923328666862616592) (lf 11208351879) (lf 11208351879)) (node (lf 1044931881915957384) (lf 15839518828) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8781650092566125297862) (lf 7010609521500759752752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372063017957968363702)) (node (node (lf 9961593089371192508422) (lf 1008911876090232860) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953460881) (lf 6567779557548658819084) (lf 12953460881) (lf 12953460881)) (lf 2023647) (lf 3408159)) (node (node (lf 117108257235091) (lf 927841584031383596) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575583) (lf 792721505279934484) (lf 12953575583) (lf 12953575583)) (lf 1826975) (lf 3539287)) (node (node (lf 88521357598865) (lf 113262583201856) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729796874249) (lf 7010528450110397169700) (lf 57729796874249) (lf 57729796874249)) (lf 128108474212521) (lf 1008913530189774888))) (node (node (node (lf 110511187370119) (lf 86871619387416) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350181) (lf 6936615357632695353352) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858317001) (lf 129754989428796) (lf 114912858317001) (lf 114912858317001)) (lf 16376496348)) (node (node (lf 9346855575561) (lf 16643981340) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 8707628891700623392780) (lf 64324987297813) (lf 64324987297813)) (lf 15101272277) (lf 3162411)) (node (node (lf 10671546515) (lf 1008922871206674476) (lf 10671546515) (lf 10671546515)) (node (lf 4362592305) (lf 107762072190996) (lf 4362592305) (lf 4362592305)) (lf 1990887) (lf 3178861)) (node (node (lf 303139) (lf 113263388508236) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 129753378816036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187) (lf 900827140743299136)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 1004396184787566604) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114947084) (lf 8707709970787567370278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718439)) (node (node (lf 13624254603) (lf 113259898847256) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 7231970428395444469768) (lf 12819194023) (lf 12819194023)) (lf 1990867) (lf 3195139)) (node (node (lf 97316511015049) (lf 112160789856286) (lf 97316511015049) (lf 97316511015049)) (node (lf 12684976283) (lf 7674692288364302270476) (lf 12684976283) (lf 12684976283)) (lf 1810635) (lf 3522881)) (node (node (lf 972865490711117960) (lf 1117009263874179124) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97926681115943860034904130) (lf 11409817642) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906676933) (lf 878307490117713936))) (node (node (node (lf 13221601413) (lf 86871082516496) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 1004406082137194534) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 7231970447087142141994) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523817079)) (node (node (lf 112709673787531) (lf 11274616860) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450033) (lf 738678309214519308) (lf 1450033) (lf 1450033)) (lf 729111) (lf 3522833)) (node (node (lf 7674638256168252833928) (lf 9371873823335123632168) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823350956087) (lf 6936741461720796839950) (lf 69823350956087) (lf 69823350956087)) (lf 15101305037) (lf 3359055)) (node (node (lf 10551960965571011592206) (lf 9371954895824997842998) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 882808891795603516) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 107215269134364))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (node (lf 1400971) (lf 1004417078730031164) (lf 1400971) (lf 1400971)) (node (lf 8781650092016033906830) (lf 8707709976285125509168) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905775554793)) (node (node (lf 9731956871) (lf 13422362652) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 7674584201973245181964) (lf 12282388627) (lf 12282388627)) (lf 9076798002143725928598) (lf 3522847)) (node (node (lf 116558434312338) (lf 1144014369366392876) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819292319) (lf 90169885884436) (lf 12819292319) (lf 12819292319)) (lf 8302034753247350751392) (lf 3539291)) (node (node (lf 123705863954577) (lf 9150539929242110165056) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035271) (lf 6936768495413189017636) (lf 128107132035271) (lf 128107132035271)) (lf 1049465172316979368) (lf 123158389325868))) (node (node (node (lf 92919001391241) (lf 1008889885857513496) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477755949) (lf 792721504474628104) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858284177) (lf 129757942218856) (lf 114912858284177) (lf 114912858284177)) (lf 134156258083004)) (node (node (lf 44531361898505) (lf 9371702681051725103134) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638307680295) (lf 7010555458514021908492) (lf 34638307680295) (lf 34638307680295)) (lf 15101272265) (lf 3211569)) (node (node (lf 1253401) (lf 1144037459110920236) (lf 1253401) (lf 1253401)) (node (lf 106115691421857) (lf 7231970434992514236436) (lf 106115691421857) (lf 106115691421857)) (lf 1990851) (lf 3162479)) (node (node (lf 1368227) (lf 136353133035596) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 7674692301558441803812) (lf 7181295691) (lf 7181295691)) (lf 13429720636300764741676) (lf 1008913531800387648))))))
set_option maxRecDepth 524288 in
private def p24848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5540db4deb82d206124b7c849016a25ba25ac5450cf612d4197814b036d329e2a78343194d378e2aa836092030d946b7476b8d9a1ae20c5c901031624123a7c76b0e9d1afe39086be921306046c786ba8e7f1e6c39f418b92c2241c1b1890903be211c16d8931058e062c6dbc4ff1976032457d80b512d924262a085511956133c2b0487b858e211a0c5c931011e2a3c032806910f506060c584bf0301241e2a089038aa2076c6db49019bc6240c48389011bd635bc4844deb9bc6240c480836512131a644844907920e24026f1cde31bb537a634c89549bc7378c4be4de78d32260a6f1cde312c137966c787189a0f126c6834de38d320d8c6b789829bc3125c27381550c5e14e42554d838936360a6efc0b508ce043a69ac49b1a6937762e384f100d20eec23583dc9bb725844be869b1301376626784dd0ccd375e2a38676920f1a6c4834dd5875612c26e8c35f02f63742683c6371a0d374e0d68dcb065137460d68dcf8aae32ac0ea80e303e937362748daa9b97192c6e3817b05420c426e4c5470cf9333e0a881b68d8b060c29d80b50d8a333c0da4dc78aae05ec0d681d49b8b136c26c830c9b8702d40da4dc1880614b2185c1550a7218bc6a64309861213741854dbf82d235626dec6531ad935862ab8d609b7715446db40818102336a039c07900e6008a1aac5550ca60d543474db9892e0e64253470d8f361c326dbc5030ac136d630c8db09b670eec3a9c79b0ea613126d8c64d0ca2160a6d7c2e517211c7e390871e8e871e1c3a14dad80ce06226d5c151030936a62a88d449b4f155c1b38caa9ac70d74193832905c2358a6d2c5b50bbd368e32586669b430ce433d4d9f85ae0e126cec067030536662ab8d989b3713ac23a855a9b330d346554d2d893634b236fc7210dbd365e29f84870abd365604085de9b271b64181870f8f1e1c3a6c8c7671b1f1e3c3624d8d8c9219142c14d8b898a1b043cd87529ad335a436a4d898076056c00c80ca9b0f126c2a184b49b0b126c25a4d83874e12c26c0c49b096135fe2f6877c9afb06146bdc1b71a7f1b343614cb7834605a469f81c0812332dc0c2408f811e00240484d798a8219ea6bbc5af0b2a177a6bac5c30cd535ce03383da9ae305446a6c4971a9935be3238d6d8aaa1a3a6b5c509033135a63cd87629acf06ac06c81cc9ab313a424b8d588e3b1dac38e4749892e13a40b48153030a1b04361879b0f2e1b543a481c10a2612aa3ccc79b0f31359607b81b49ac709842c14d6186be05ec655436186c234c26afc5511a9d35761de83f69ab71d243cb872c8e971e3c3a54d59895606146abc7490f2e1b0a6aac6471aa715541a7868e9aa31d243cb86d69a9f14046a24d4d89561d2c3c786cf036d352e2d7868c9a9318c431a85829a8f1c74286876b0db91b363cb86cc9a8b15042b04d43867a2ed26a0c1a3195a34fe0db8d3d8daa1e6c3654d3b82e232aa67ec55119f934e627d86669a6f0eec1ed420989de156a018c031041134d62a183a709651bae27a81888817102c65f46a980e21bac3c986a89a6716fc2de84de9a63194c347405b83fe16fc02d4d2f8076032a3c4c5950bb91df62ca86068dcb1b943c4877b0bf91bbe344860e8233046406146e38dde1a243c487810c1d0b26164877d0dc50296052852c819b167433d40c98192002c0664d2d8a7a12d2651c03b19451b8668c86e09a57032c21cc42b087214b2694c1430076056a66fc38f094a0e8a02dc05b044519b60218cde8ccb1994266866c9a4f06c40d780229a4b0d2c1924d238a8e19ea34fc69f000d328e065867501351b2668882ce876f0e4421b83b6886b07f46514429886a10a429646a78d4e1b22690c391076d347e2fe82cb1a3b1df43bc4d1b83fa00f4106477d8f2a1bfa107c1fd041d1a96352877c9a331e4c3754601882e180268bc1fd0b4a083a350c6a10ddd34562f7852c9a270b2c688c6eb0f261bf2687c6ed0df31e5437c421383fa084a686c391008a169c1d94d0b83fa166c10746f78f261bda684c5f10c0d11062a384409a0f151425a4d058d5e1c9e3c487269a0707f402285a7042134063bd8cff8f121b9267ec53d09ee157a67dc1fb009a085a67cc6b719ef1e6c36a4cf58b3e19da679c4c50db21e3c3aa4cf18c5218ea677ccf119de2184231886299e3217c4f5846713d933be238846b13ed33b602585ab042d33ae12b824f0b36176a398c7870e61178e2a884ff0912157a2f0c5e30ada1782674c551093613dc26f4ce78aa214042b04ce58aa211e420184589983154c6604ce3813a030a670c5f30c490fe60d5802287e70fe426583f299bf0e4425785a3076d17ce2f9852c99bb141c0cd4cdb8a0e067266cc76519af1e5c3a44cd58a7212a4669c1b519a31d2c667c78f0d9d333629a81b50ab6332e36687970ec933261fe841a998f102c22f4cc589fe154423e8cbf0a3e1572661c553077a100c23b845899830ef422e4cbf877a32f62a8847d08b132ee2a884830a7e157265cc189196f1b543cd86c0996b14240ce419f8bee14b20cbc19f099e065a659c17703520752658c5970bb532be30186050b0532b62a781a30a1932ae0d681ce99531364266808507e9143619e8ca68977125c25d850d0955329e0b681c0994b14cc239841a8137026c04f852c994701041094ca182860b8a64fc1f70411) (q (ReplayFast.packedGroup 6 0xeec1fe844a9c1714642254d5b9ab60f6a704c5fb0cf1381e29d81511b9a0e646664e058a82380e27f855c9c0316641d94dff9aae060a6fec21b062137ee29e84f70ab937de02285a7042537d619d8dbc9be30ff42244def8a6a370a6f4c6371bcb13ec3328d811b0a17546b84dd58bb219926cdc4d90cd535c602183b29acf15146c04d3181c636aa676c40308b1335631b8664999b355c2544cb78a7e157243dc5d907e51e6e2cc83ae8f2f00d401c84b28f2b015426f47938b3a167c33184d907dd1e3e2a58d668757126c1d547878a7237da3c2c54f196d1e0e29c8d708eff125c66a47798a9233323a4c54f0e911bbe2d486ee8eeb0bd4698476f858221ea3b0c5491b3500c62c980308e4308c467641c38a9e070a10bc1f9042d096e0fd825a84bb07ec12e43a1871e0e821d1c38f07450e7e1c7839e874b0e3c1d244ad892e12b2225c54b089512ae24b84aa894f125c25341c78a9e071a0dfc54f037d07162a781c48d171534345444f8a96113a224c54b089111362a5844c841707dc105470b8e421c2a2b5c7950ad51a7e3ca869e8e4b1e54392475f8f2a1de239dc7870e751af63c386bc8d471e3c35147078f1e1c1a3aac7970ea91cde3cb87368e0b1e5c38247578f361d5a389c7130f091d7638987748e531c4c39446b58ec21ad2355c7610d551c463c187108eb71e4c3bf46b38f261aca2b5c76f0ad514763af851c8eb31d7428e47578eb214723aac75b0a3913163ab84c48d471d5426240078d46001a10cc1f90431371e0b681c18a9e07026e1c4ef0ab715242ad4d8389f2150c6c14db782e2073a286c54f0a19352e2a28d4a9a8f15546a34d978aa2365a25ac509096935162aa8d4499e316946784cc78aa6331a1d7c391075d0ed61c883b48c57127c315414989420522108c1fd042108360fe820c844707fc11145638aa2158a2b0c5510ac1157e2a8855e8abb15442ae44b9893612e2259c49b096512de24d84b6881b0e5420643b187220ec21d9c391076511662a984588acb15442b243c587260f1222dc55308b5115e2a9845688bb154c22e445f8aa6117a346c5550d191a462aa869085c7080c1714ca1840632820e9c55703a507362ab81cc9957155c65541cf8aae073a0e8c55703a11a4e2aa86929b570d7c6e34cbb89fe32ea659c557196507562ab81d49b230cec4b54d7d877e137a6b3c1bf0a32112a104c4ef0a9206246c882089a9f00cc0434d4b893618e46ea4d478ca2352a4a5c1531295350e2a983bd09bd34ee5388ae904622c82698c2f717dd341e2ab8d66989f0f8426f468f8b36177a1ecc5550d1d03766ad83d881b3036406e8022952b05c46d349859af606024bfc1db1ac125d62a881db1a7525be24381ea92d7153c0b481c092d322040a8897892cf052c0c0495f92d6260a397c78f0e5d1c761bd8de503111b7636e871d06f51b4e39086d28dab1b3c6c78180896b192c33544b18bf619f21b6c55706da34c2254c49709510d8605a81b88317062c0de84b50aa215044b086d506c2353c28081eb0aba121c258895292af13cc6be49539202260a258c3410a9e22044b689510a760ccc0a78cb6875712c46c183ab0c0d0d8625a818b037a15044b086d512d60d844a984cd0aa2260c347c3650d1d254e2a885610aba07ac09b848913021784683893086c324c42a8887b130622041b283610d1e256c266833d1a8615740998489152a01ac4b2494d829e14e44a5c62f1ab1212629c884382a2356236ac961096a15440c589531a9e07944ab82db126215446a781e510f6140c2a0855d0daa0cec19e8d6f12be192c0ba8311148e19ac333822109be18d41ef85de8dab15442a08d4f03ca21ec42185030aba1b5465d847d0192252a36ac87b129a154442184610346153c38a871b0f361e1c36a86bd195a070c069897508f224044b3896f108b01a408948438346153c42488431ade0d84199833b108a351c1bd49579262258425a89530aa2353c0f2818b05b621ec1a0894d0e2a1e6c36a8cad12b60d74627494d86f60ccc4a8494b8346153c4a5879b0daa32b40e180d312ae25a41ae80b51619252e38a86b706f60ccc4a6894b01a6377a4aec5ed1b61254e25a85030a8215442b081e5031625840d1854f126225fc43d8dab130a0d844ae850d067a1b543cd871506f60ccc4a94dab896a140c2a885410ac2079416d893112c221ec6d58db7108d36ae498887b0bc2341e4b285c718a125d64ba836112ad25fe4b0896b8d2e26024b1c5c712c925661dd83dc910714ec6e144b58316068c6ed89611bd2220c43f816912b21b543cd86c10d96341c27084f309d2258c4bb849b0c6e15146c1896b0a7612d24acc1a30a9e32b40e089590682378c4bf4d079b5606144bb814b12ab13ec68348838316376c4b08de911061a64480895491071a646f884e109c613bc6f788831bc6256a6f8c699066614d40d18df11bc6220c0b4814f1af937c619985351be213ec6fa814f02aa21f26facd4112b537a66f4897c9a9b14e46a64de99bb637a4271818b12c237d44a84df98a12199a6fac5090d3237bc4ad8de3130537be19985351a82052c6f74de99bb614240c589611bea192c6f18de90a6a068c19986990cce18b431b897b1bef05546a64df58a1237c44a84df38c8e199a6f8c5350666256c6a0814b02aa37be68389789bdb) (ReplayFast.packedGroup 6 0x26c0e780c298db31b45b882f717d50c2e273830a9e1b16841074513807605820ddc00f002236c20d9c1b30a2606ea785c44d0a22156a784c03f1e0f02640624f05813a0312003c00707453c0e02084b89e03010402284b29d7b3af43b24eff8db61d0c36c854f01a60eec3518efd8a2a112a77dc4f503093be60d681ec9a6b36146c081430086056a1fcc5210651094e27c8d34839f00ec01f84b281b3073c06c41798b2a094a06cc0d9039e074c0e8817907f13bde6d8869281bf036c06f80229deb00f475c4db59ada36d434844ad88ea12b2779c1dd069a0e22778c1ad03a13bbe3b38dee81c30f0c07084589ddb15ec31d4ebf807a3afa0e7c1a902ee073a775c5471b413ba617483029dcf0d340e84ec789c614e423980b50ab61de43b285190e6e335c20f8ec7095502b605880ac9dcb1aac3b94ee388a61242770c09d0066031276fc1af05c51c260b587089dbb038c0e84ed18a7e3b4276dc0b515593b660a884e90346024276bc4810ac52346320863f11a13b561ab80e303a53b4e1ab81d29b67152c6d9456589fe12242b248438a7205ac421496b834625aa768c4870ac53b3e27a80671c493b362bd8606894f14dc1cc84a6812305b40488dc69d970eec72646ff89561bfc17c4dbf899e15823c6c78d1d9636fc612828315d53b2e131827904ee2bc26dfc26b04da2bf23c6c78d17be2b541388bce8f1b1e34569827d17a92286131827b04ee31123c8c26b04de317a3c6c26704ca2b6a3c5c0410cbb169410944ed8a6236fa1e6c4ed11410f2624b83c90e8e1d4466b87530d4e1e340c383cd0cb912ee0b4809112d512b603382088793125c25d84ad0f16061c36086a70ea61e441e4478b87960f543a9878b0cb939360338e4c9143139c27a88a087d314dc25543df87d20f7c26f45b18b6616c426f4ec98a6212aa506c8a509de283275fceb90cf93af639b841e9d6f3adc4d44ebb8b2e3afa75cc5a104253ade4d18695135524460b581848e9f0e64254470982d2244237fc74f0e111be637c86fe9d5f332c73e437f86fe25e26c8c3391d8135a60a7818486ff0dfc440495d8d9a06e21bfc96106fe23140f081e9108e24146b2862d0a8236821bfc37f1101058e6b48ea682bf058c006815e86ff0dfc462896112fa3abc4be895d12b63af44be895d12b6054429c81ed120a05a475b864b0cca199c26785051d752576757816b02a214e44ae8e8d120a364475bc62d1ab1364675b866492bb05ac36c86e99b1e37321bfc8c50dd225840a8853913060d544ad816b06fe26046ac862f12a10dfe6b78eb906fe0e04482862d0346054429c84ab0f061d1c1978cf71b220e121a7c339069e25746d04d6582d2068c27481510a7237fc25587470ea233dc3698d65037d3b1e3168e089aa307046a884aa815b02d40568ec58742001e39480069d8700f40614ec186920e1275bc3391d6e3afe2ca867886ff35bc1bf86650cf2165433c86470cf61a342a38e549d7b05ec325835306220d4c19c8dab052a0e1275dc339069219e41c283110b2a0b646d24eb986b635ba75bc339035a0d346d083290cf2151c6844eb58a3e1572759c06712c93ac60a981849d5f1a544c04ead86061c343604eab80a6353a754c3950a590f261e4865c80d301a40884ea78a62156a752c62d1b413a8e26e81d49d4333dc6e34e9f807a084a74ec21b04a1175e2e985d70b05257633e859d1ada25743484e9b8bda160a74cc2d3070939660698e5908993a5e2ec866a9d2b146420f497781a6043243fc0d3037d21f61f18c728dd31ba443e84ef12ed1ba627484e310fd187639486e88c2f187430b85829d2736146c0867702b23a462cf83b29d1f0e640aa877e9d131a346b6860906763a242274e8d8346329a70cc1a30381129e2538e1908413a2e29b8cc91c32129a744c7450dbe070a743c6cb19ee1cfc72ece5d037d3a162d183ae9d070cec6554b3781a62cda740c099018539fe1de84569cfb068c0db4e7b89ba066273cc3bb1be110fe1da859f087d03b60ea80e901da008a73bcd690ab539d603f81969ce7191c3464e7180fe0672737c5fb0ced39b6170862a9cd7132c26d819a9cd317542c14e678b4e3482732c4730ab5398e26e819c9cbf397c2554e618952397e66b87650ab53976261844a9cb712c420f4e598a3206fa72bc3bd0921186630f86191a9139562f686069ca714fc6734e37816a38da728c16b1b9939161dc8e449c9f00fc1d94e4d82d2034c0c18e4b9b1e38aa724c3bb01a639247154dff9bfe12aa724c72f07b9391e27f8560831313cc31684b9072e06241ed4e4580be0fd2721c41f0e761b423c7c16901a61e3a720c3671ad90056044801502b538fe6b6868d067618240e2844d1c7b1d0c36d4e3b82a6356271ccd9b07e938de29d86cd0e6e06d428c841a9bfb00ec0614d579aae060221dc3691bf910166578405087538d612f83289c67026c063407d80fa0eb41f84e318bce16142e585ff0ebe1dc2717c1ad03a938b601a80889c571b643a0878e8313130c0c44e2989860f6a22ac5f308aa1032713c3bd08b138960b581889c470eec2254e2180720ec270fc797011119a62ce86689c3b02640654e1b8a02157270cc73b0e99037629b839901ba12a270bc4f71b5138561b78d6e9c27170c3344e118b460eca707c5410ac50b261648c9e9c1b))) (q (q (ReplayFast.packedGroup 6 0x1dbc16289309c7b0ff406981bf1c7a112a4a5c537129533a632a83c119d13f561c9849d09bd3f4e3c485951eed3f46146828b062105260b781489cf7133473d405d82e601727e7cf0d041e169433b430f840607fc1874fcd98b2316c2088c5e8f8b013c019808a8f871f0c3e280229f970d8c7784cab86c632aa6dfc1d103a614846df4e2788fe389a7e4cd6d1b6a133467a4fc78ca619341714fc582f60da40e9455f8902157c26584cf08b214ac0e6474f8a6e1d3a1b0c53b06c135a60b58d6881bb139406e47938b2a1e4a7bac1351ee9397e2988e5e8f23098c3c84a0d879a283203ec4f900f9389627a8e249cfb14d473e4bb58aaa2ed2755c2411d553f0e2d787889e4714fc7914aed813a2bb2789c0371e253b560ee8ed483ef14046f9403183ee00c2730c4e30a62398222ac17108a93e3627b8f8c9e43140c7904fc18a82386a6a5c4f91a9511560ec8d98814714b405184548ed311cc21087691d4d3efe0d6855707cd3ef60d681cc9f77075c0b8819d1a0e01ca79bc3fd1e6d2ed624e83930a12191c26f4373976a0dcc5d24fb998ee2c2c20b8c709f6f020c2454fb588be122a7d9c69510553ec627b853d1b013ebe1ca83930902039c22c4fad8c8e3cf20c6c18d09bd3eae123821095eb0e441c9850707e92b7e56f8af49f53081478e82851e593e9e7d28c3904f6308a7d2c26304de314a7d1c4e50f0d354629c8d509d7b14cc23283fd1d7a3a9a3b4c73b0ed13e8657d8b1504d22bba665c53119963a9a7cfc2491f013e76284849d0726192c0ba84de86b70d6c191416382c607026a8c155034635427cbc3331f2d3e6e05c81b29f33141474b417d82fa137a7cbc1550a7235027cac36b1add3e4e19c8f9186960e1a7c7c35906453e3629e84b29f0f086c1ae83109cd31744734478389d21e0a520c5031a8928d61a58384946728d45208a4504ee28ca520c2651f0d28d65278a3504d629024efc0090026031a1dbc03f0b3e0eda4edc9e113b61a544ef48ff81a623fa7c5c7651d4d344615682568e43013468841f983f21c82755c1271d553e2602980869f0f098c51e4f85807a3caa7c1c12b03e13e062cd8a57807a0842524ca490502295a7bfc07f03dd3df62cd824b1ef700dc1084f63848a3d8a373c6ab0dcd3de62ef8f778aea181a79cc2671e713dd612682da9ee711144314f7180a63dbe2dd82229edb0fac0454f6b853e0e1246bc8d711b61a5446e4f69824a066a7b3c5b504453d96029804f056d3d8e2da805304453d8647c88f10d2a23da7afc695140d3d762f385fe947f28f45278227147d3d6e02480708dc31b847a644eb89d627227acc8bd0d32230a7abc04b1e913d5604b825a9e7f154c2ab80991e7d3d4e1f584929ea317ac12d4f3f822a3cfa7a7c5a90b953d360268f489e9716bc2a985550bda18927a4c5ad042d347e09282588acf159c2b48d1e9e8f068c29a81b4927b11b449e4f458ec63a9a7a1c35106213a9e2718ea69e83172c3aec75d0de93cfe02780f29e7b1424335408d8a0a142404640bb805a0e8468280ba9e7700a464f4d019a0217fa79cc0950bd60b3437c825a9a230b34688821696e3159c2b485fe85cb0b945b882f117d50b9617382e516bd3b761ab8edc9b2f140c0f28d969e6f0eec234844a9dbb077476e4f3581e236aa799c4dd0d1a0ab46b64f2f8c520b8a783c033022a3c1a4fbcf2f13d611a44fb4f3197ee0bac6354f2f88ca11bc4f64f2989f6151431b8d8087cf151c29643b587ce166401c83b492ef119c4bb4f258956334444144a789ca129a334c5950cd102860a080a100453c6e57e8bdf050e317a5f6c0390b320f9c1d94aed807a032a56bc125026610f2191cd6f1ada193419c8bed15da15cc191867d0cf2151431d43238646151c5f68aed0afa15cc30343238aaa2fb457683951ada134c2968ad706463c6a56bc33917da2bb4008857315ae3a641084ad786722fb45768011003a2b5c1c380c302560e1256bc33917da2bb46b680211e4a19341aa8f2905c62b5a794cbed0fc62bb2618c5450a8e34825f6c2010672080c192401b801e006c0614aed86722bb41c24be58b3e168c33c4b0197d20a0c5824ae195c23004590827918b92b865f28b0104ee2b825f2c28304fa2f925e8c841117e25144a0893b08e6055472f4b098a8e181433e49639262258c4c04aed9b6a0ce4797859d0cf63ca41fc4ad795ae2c24618828315d92c26135826d16112b5e5e88bed04e22b5a56fcadf17fe09b458f4adf84e209ac56f4af598822bd41418bd89e5f0ce4348867d05220fe278ecf2f1e3a2bc41378ada9e3b09d478e4f2f9646300c1368c449e5b3cb4138828317b53cb657b826b15c53196115822f17bd315e21980c8837716840dd82109813315c6328c0904fe2fea632c27704f6322262bcbe118ca0a1462b4f2b8b42084272fc4e31cbd058e27181629e530a443484f27816a044a792c6911e4e0a447924f2785ba0ce41924f2586720e12791c4790ab93c860f38da88e1718bc38545dd9d76177278fc1511d8d3c761438bd49e370ce4348832505220e124aec95d0dad075615481d49e3317b42d081bb04253c5e131826904ce2fac6358ef5160d33d62a2863919ea3602665cccb03711c2e6f081550ea21c2c17d4f158ed6043a789c24704193c4600c8160930b14d40a789849e1f) (ReplayFast.packedGroup 6 0x74e325830c814302840e950a983c2357a30cc68d0c3237ca66dc6470c321a3203bc17300ee336a6e3c6030cf91b7636e8dc69c231e5c70850a78a7a1e5c7664fe38b2a19921b9c3731765393e16587010d423d32349c6470d2512e67f184b91b0a10dc27c8e4ea14b2ecc5ac82f517793d562f48f54942b11144d349ad825e03224d3c9d7140a1a645044995a11a285202cc05b0446016426f46e1935a265434d89a684171b8410550a38026002c04550a1974e089c5cd4f2d8026002c0434f1d9e3a3cb4144827315a5427e093909d8066338a373c02b0dce01c2002c217000a096a84dcf091e0e0fc23c2c3410f0942660ef85649c071224701509783ca36ea6d6c4f31b593ffe06984bd1ffd42560f38dbaa127355c3a7504b8e7e33dc0d1904a8abf12042af4e57a122395c24a43bf877e0fd2848c5050a021252847c40908bd28564f38a150d322862846d08d13d21a544f1508d8d2e1a6c50b508b83fa07fc12746e78dce00c2844c9470bc7251434a894883ab077c2f1419986ce06b46b6869109ba0752050c509033a066402780350141421e250849b02c13c6e2c481f907421c943764ea39bc205543a886d303652b6e78d8ada8147028c751508597ba2fd41178bca96bf2d7c1778bf89e37421478d827704f22c8a78dd08516060a0c78d5085850a0a1c13d8afc95b7421456d8ad505123c6a56dc27f15b542165f38ae304fa300a841c643060939760a787848d3f1cfc67b8e5c8aef151433b41418282056a2afc0e50abe077c28f852108b2136c0e6438f801a00241718577044502be1c786ed0de61c9434f86ab074202bc038508187aa0e82832c0f520ca278a83fcb7316f60bcc5af507d82aa0cdc55a4f0b8a8a18dc6d04e5982a212ea3a1c1510f090c3e0ba864b061d12f639f8cf71cb101a61638068889f1b6c7858743097a113a2afc1df0abd1e4e28287929d93138c7644149835e05223a7c4e50e9d1f1608a87c4879313cc1e44f258a723c92787c49b1e1d3a4e2a28e929dff11ac77f4e0789d2381a747c4e51d1d37fe2748dfea0f713ec31b8da29b37132c6cd507790b21a6443550398c42186c6a490389e8b11b43a2d0771e8911360698745089941e612f8326a0ef11b4835507582a6397a70fca970786387a56dc28115b541ce324866aa0e3166c21a506f843e095a12fc4a1093e0b8a054c25f015141b6661829d20a1411682289caa0d71cfc67b80d3038a070c2618e0aa0a70d748298d629d5312747545069858a043a833c19104ad3f767ee8326a0cb272c23a885882930b7c0a4506380ee3372830c0e708f6417e201845aa0bb05a477d501b8806406c22f505b858a256a82cc46d136d017610e805ca0af017c0cd4dc18aa6370282ac2b30572088430d8582a0a7088415d4e5981a63964261844ea0a3100c23b8e7ea09f0d946da4e9986a23a62826c28f065139962998e64a0970ff472ec0d31cb93c2e36d8cf70e861d8c785504982a613b21e0c3c109bd398e2668e629c6b349c71a8022a08f0544255494d815606ca2ebc169129904fe055813e803f003c00f815a8ba7026c06544058a8e12140418d83074e18cc1f985d3080a175a822c46913ad410e1378ba0a083351c2ed8cb10ced40fe1438baa8e9318bc3a4503d8e261bd2708c4b31c22361281dc041041940e6657867ea06f0e6444e4e6f8c5a39ba81ac16d067a0712023c50702b2011a09fc139027e033c230844aa0670d946a2cd45099a35b2818c1a3029e12ea736c6331cd940be1168f56a05b232c0a988eea057080c100832491bb0eec23183da80af015c11148cd91ba378c466459f8b3e16746c047458e8a1b7c0df50299a7e37aa676c47b19d9409e2fd8fa104ea0a046114cb982d232e40df5025840e2fba811c04f0045408605a83990efd10fe21f843ca03f14440dc4cfd890e33f267cccf9038524c623e89b68edf1dbc4988840a03b02cc0dc43ad839e0312023c3ad0f2e073c78080469cf3118c73c501b89a214b27f4c4871fd13a1e06983fd1d0e06e280cc4e70c5e4062721c0b51c860d8280cc1a3202f05541998d4ca02b0ff4802501388fa272a808c6551af9403e2cf83ae8d5f1a84357500d89fe37c2805c5f7081940262338cc8a00f322c20b8b1e9c8b0e5c722500588ce112a801c4d30d1934b627b8d2ca00313fc1de847d07e11cf635f873c9fff1adc0874d7388e235ca7fec4f7039e3b3267cccf9021d3fee329868c9be311f42ae4d938106176e2ca85da937f0d0419e89be8d5307e402586a8812305a40488dc705ce364a63dc47f19811d5e1fe873f0eae13046f84c6998f60bc45fc42e585ca2fbc63482eb16e534ce69982229fab15e42bf86571fa93fe62d885da9fef0f941f182591ccf011473343b187620ebc68680390b3209623acc6a30eb13fd65f283ae9fe7351c2ee4ff1808208427f7c3eb0bc13fb60208eb89fd7165412c4ecd89ee34b47088f8c87670f943cb83b2884315c4766441d883a14442104e0187c638027f4c4810819295e2d28a569a43168c01f8d209fcf05a443f4fe58ca61a4a264c4c90a593f8e2ce859f09713f862d282109fbf1cdc20d4fdd85c218ea7edc7f10fea008a72bc3f51cae0fca7ecc05301153f5e22d845f077a1252776c84100ce24e22b7c56f1dd90eae27c83aa9abb13fc23e8d5c9263)) (q (ReplayFast.packedGroup 6 0x1fbc20087790d6e1ae435d873f19ae363c25481a7072e16442618167200202b44db8e0b0369100630c888b00ce26cc030806300be13a446781510a7218b43f987ef0d961b3c39f8d8f0e96069c25484c302ce10023bcc1a5137a354c067877888030e5c2c89001136e112c1fe84011d891de642886191116019c4d988cf0ef202d4869477990a2416c08741a78c32222c032893500ce26cc46781511df637544e041a58c32222c25b89b909d2233c0a88d53019e21443f987ef1d4e39843b685910d7e42dc234810d0ef2018c0338061034a069c76250b7919e18644458851096e26e475387650d9a05446b5c0b503660cbc76344b79aa6033c6b580f1096d3cde23a8473217d12de30c888b137a18b44678851136e416485b8def0ece363c25b814b1e6e26d46c189b32193019c0c04f378c32222c4678def0eda1afc3b287370ec61cfc05a83fd1f26401479b810d072e0ee44d9805f09f20fc225bc6191116233c82c8def0ece363c39787650e6e1d8c39f89b70c5a06244da8f931e6e0e5c4d984f9096d062631686191116360c2a181889ad713dc6b590db20133b9c4d84d6b8c5a3ec4696814b072e354c46788511ad606cc69b80f1136d3b9e0f08da89b7711ac7114d538c5a354c6dd8d2d02963ec41cb853d119e18644458851035a3b9c4d890d721b606cc05a89b51b0640244d989b709e6019c23583bb07b61cb439986a72192434286dd0dd119d435e0d68fb1072e14f424d855710a21b4439d8d37136e40244da90d708c237ea86bc8cf016a14ec20d83fb0a5935ce30c888b07720ef44d984f31ae5402629e849b1b8134de368873b0d9e1cbc30c888b119e3e4c4da8d83136613cc033846b1a6d3e4e29d80b5201136ee6a985411aa626e486589b110a23e4c4e085010aba118446786191116054486d89b300ce424c4da8479136e435c6dd50db919e18644458151197626d405a90db036643761998986a1b7186444588cf0d9e363c6e690d782ca43461b18e2e9f273e4c4dc50cb83c215046738fbd93823e4e31789869aa721444de8d531372432c42889bd033a233c30c888b0a6a13bc2ad87671b1e07d47c98fbca19706744dc88cf0c32222c29a84ef0ab61d9c6c7834d1c5e3e4e0b28dcc831326cc03389670311354e7c989b1137a0d3471784dd1aa543260b284cf119e18644458d811b0a0e5c0a581831c6e019c85fc9b51b0626ca6a9cd53217b270c34a8f0b13813e4e4de861906e207d40d681d106ce432230ccf930c32270c85e86990d2e432c4de50bd9f2618644e190bf03b642f285fcf93119e42fc428898706660dc430c89c3121e07c41a081a30a06150434b855d1382118470089b90a7205546f686cb0d9e33dc835874b038226dc25f8f2308fa12a44da83991365380628185410aba18dc794895502b21994700842d0ced42fe7c98619138642fc86290bca19b33dc70c50c583ca357a85fcf930c3243144e1501b8a8e406a85ec699137906760ce847513653e4e4d890cd00ef436c4d880771da7078c7c94845858621126b5c851119e11a6059895a80ef01dc42841ab82e20764769407780ee1b344ad88cf0a6a437405990bd037101de46785350c32270c3b28695138201dc4288761136606740d5855a833b11cc82c8cc3136901de30c89c3119e14d43b286951382142403b890f03c606ac2ad84611ad64344040819d136601fc2378469136a26dc201845b08b213642dc8f3d1f77199c31a85de9ad70cec0e6c339070d06ae2718f0b137101de3b2861913861fc43fa817103b207340d481ab00ee214486b85091f7501de46785350fe21fd43b090bf136627042838d6b033a01dc01a8022a1bb233c0d18455121d06be19281af0651436e4d8834b06720e14147832507f20ca433d81af835e3cba86cc14b1105435e34a89c0a1a3233c0b28dd90c5a18dc4c38d51137142fe85f86198c3243441ad89b0a1a343444de869b1382385430c50d18c3229060ed8a408c33233c48790d1136218644de85030fe21fd41ec904f0c8e33d44e089b92032261a743c1a3016a119c74350d5a0961b2a869ccbb1369434630c90cd9e4226f230ccf8f219a26c43f887f50d3627042848618a19f0a0455250cd8c8e270434d8f8f1361432e6af89c0a1931a644e150c79abe431634b89c0a187038c7e550c18a0a19aa331c5990cc542fe34a89c28dd31ba436750bd866e261a840c4e30d361a644e089c31ade0cec25d50178c5a405a1fbc50507ed1d762d28ff08613080c0ff830889b7162484044d5835a0d9c19440058b5a17ac00244d189aa132c26d84d10b6209341f085de8b93085c3ae85c8a177068c0698cb8a17311bc7534e95816a3a543bc50b78922360c24950b58406080419641c79dfe071a3b7c76f12c224dc161885881770f5405d479582e61e525e7c275179d42ce0ff8201056d384e2a0855c9bff0f6c1cb8f289b770eec2a584f3092e054429c8dff030618b436086c70ea61cc431e8e1312b12f560b58d69029e0ccc36086c30ea61b3428b850f036d22862a08dba8f232f54450879118492f565ef8c0304d22f5283fc4e90346055425d4c698a8a19ea0c3c065030d1dd683f877518d142c61248d0aa15f0d246504ded8a7237b254ac1d7152942b62848e96a1570ccc29a8d409dcf078477344c5877613d426286a71b59) (ReplayFast.packedGroup 6 0x222c00380d102ca05a448781671daa26c20b3c69b0d32270470a89c281a3233c30c8dcd111502c63a3873f1cf102b60f48ce680c306b4296400790a2001c23080611bf626f40ce847508e641644d989b508060ef41d384f90a860fc421e87971d0101860038851137201844de8473136a416420188cf0c32222c0568d65121e05440d68fbf02be01f40fa8a2c80fb3efc19c834d20f1018630c888b015a233c4288d65121e001c2308fc10a8201844e0855d13621a5c2668e411385018e29c904680c3150400384610815001e03e89b1030a233c30c888b10a202c44da80b5000e270428089870666053c0d986cb0d9e1b44366873f1b1e1cec38b818100be019c03289b3126a17646ae89b707fa3e4c1cb83f50772401422480fd0c120dec19d86890d26270a003c98710a21864445858b00ce26cc030806300fa26c446780b1136a02d40c280ad0fe61fbc199814f1d4606cc4dc86cb0d9e1b446fd873f0e0e363c39d847d05f63bec4db84c302ce0ff47c990050b260344003458b80fa26c430c888b10a2233c05889b5016a261c19984b7829e0f7636a81b2816301f44d88185015a233c30c888b10a2103c65d89b3096e26e427b8f23136e1b144e089870776019c2798333029e060436186c70d9a1c1439881b305f60f6c1ee8ddd016202cc2c580310c3a0e92362c185197626cc25b89b909ee3c8c4db83bb10a21864445806709e6233c4c3814f03021b1c3988dfe896f214430c888b030a32ec4d9806709e602b4467853902a212be6ab904688d31a9c0c0440b815a214430c888b119e37ec2b189b903c2359448743c382a213a4792407d80fa06144678619111611a44878169095e102c1e186d91b1e1cb2205c8510c32222c033840a895f186444584f3081732ec4d943c3830a233c4288619111602b46b289b90a7a13dc0d1816910fe06fc4db80cf08f2330c70f8ce480fb233c4288619111611a448781a302d226d403e89b309e6019c1e186c4841302d429e84f706c21b3c6c781830296429c7fe8a7080fb11a44878851136a233c30c888b015a35944dc81850a7a13dc03e82091be226da104c0b520961adc4bb407d88d2243c25b83c30c32222c4288065126a017c4da88cf015a35944dc8185041202d40d188830d96412c4db847d081640041de807d018a12bc55d44b790a2233c4da80b50a76186444580ad1aca26e40d18169030a033c0df86d70d9a1cdc441814b1f1a0e5c7848cc912622c42234c18504a707846cc84cf1dcd061605688cf0c32222c42889bd0a6a13bc6f787650d9a335c82389b9096e26d43bc8185130e053c0d6834d0e3e26cc6c18253143611a40d94a1b865e18cc65083268e3f37bc3b38d8f219106163bc8619137a21444d881f5130e186444588cf1bde1db438f87671b1e1d9436684ef0666053c0d981850302040c0b28e8306f51de625b89b50c32222c46789bd1bde1d9c6c7876319ee13bc428890f02d2068c43f81bf136e033c66189b300ce1cb60c48182896f186444588cf137a14d42778def0eca214405a87370d9a0f0c74a81b30bf60cbc33e88cf0c32222c4de8def0eca13bc29a80ad19ae411c2a289b88787186444588cf0313053c4c340ad919e186444588510c5a02b44878169034612dc0c4806713660f0c4de85351bde1d8c3b28cf70d9a06fc07b81a5036a26e40a584f90a8a36121e1c8510c32222c0c480671366017c25b80ad121e18b486988cf0346186444580b5041226e40a884e90efe06941cb86cb2002412c4db4209919e02d429d81a30c32222c0b48fb11a5a0e5c0a58e3711061b5c3688d37037e1cec4db80cf08360fec65f4189896e233c056890f0346186444581690c5a21443bc89b9031226d429d80b504123ec46968397029638dc44186d70e5a1b0c3688d37037e060c39d89b7019e13cc20d8d7313660fec65e4209919e06244da853b096e02b44878619111605a410489bc83132144056890f096e1de44dc8619111605a431688cf1b0626cc27983c30306052c6968189137a1cbc77743c390a202b448784b70ef226e43168d83119e068c30c888b02d21b046c78cf70ece21fc0df8def136e033c4de8ce508f234b41e18e2d152d1de646781a30c32222c0b4853902a213a40c186c10d86363c67b86cd19ae1d9c43f81a5110612a46f789b7015626d41cb89bd0806164629f8479087912de46780ad121e068c30c888b02d218b442884b70b2226e40a884e903061b043618cf70d9a06fc07d81a48b23214431684611e6e37ec4de44b7919e068c30c888b02d2019c08280ff136606fc36b86cd034a26e479b8d83137a26d486c8d2c834b14e40a881b4815b214430c888b015a069402f806700ca24d44d98461096e38144de44b79366118482c83bd0802270434d869513620d6c4e144018bb20fda0d2c0ad08c2354c42881a5136210044de854103c2158a200c0f120b106961b880ad119e186444584b7137205446a98851034a26f40fa847320b226d407580ef08063efc2508a2d143600d47ed41a588c23f047de40ad919e186444584b7137205446a980cf10a206944de80ad219626c44c38333119e256c82d80b30222069e3b581b2815b06944de88510c32222c03389b309fe402442886191116019c4d9806100be06944de84b7137213a446781510a72354c067862d0fe6)))) (q (q (ReplayFast.packedGroup 6 0x14e466747dd908e378c1bc8077120a03440d186410a1a05b436b86d90d9a363c1b0896d197625942788ecf1dfe22044b985031e451e0e29d80b50346257428645e982da3bfa1b5c3791bbd007e0d18782801f003c00f8ecc810301dc1b88d5f1e42135c1bf407794fe01dc3ee85e90fc237e43248dd90cca14244be869912c2078c53a80810bbe0ce475d407792fa1f7403b8a7f0d322584785897880ef0dac4c184a312fa1f742f487e11bf21914324864b0d32258419c845500ee19e23f0c36b13062ab43ee86310c6e18b4462897d0d32258442387e10fc625e44a881551cbe11b42398475067225cc4b689650a8e40e48284ac38a3e2b0619c867c9577068c73e8d3d03812ab64be8a7f0d32258419c85e912fa1a644b081e315030b5c1c64a7f86d6260a181c1a3016a190c746816d06861b5c36c86cd0e1e3d1c1b082e7060501de03b88c512f21f843f18905108e32bc1a1816d034625b4239816291c70fac24a419f833e0cb23edc629194119b626e8ca9010a19b466e45e992fa17a44b0836b1bcd17a61b583710fb60dfc78588e289af151424d8f290c6e25543328d3907221664021801f09ae192432281410bd2160a3edc3390fb60e1c3ee888106763c2c1a68979120a3b644624a7d9a46108201acbaf1b5e2eca00ac03500291f761b588e28fb703443ed836b11c641ec4bc47db86e2128c1bf84a586720d241c3436b94f625f43ed87e10d3626046b786470fc61a0466d84a506d637e42e547db8fb63e3c6ed47db8c8e1f6c69c89788fb718dc3ee87db19b5136e01584da94f73e3c4b04a7583c639c2535c15b096528b660a8235181d286e0df8763097e156a4b3c9671f19270e0a990929383068c2748e58937313bc6b449b79e1a345c33c49b583c224124d2c1e91dad1d0e29c8742930f2314423896d12e6243e29d8e8691c726044be869513051e5e0d184ba898b152c26245e99a2a19da2e5c88112b613e446244a5920a0dbc4c1439f863210e2012c90f004a37dc5db4119825e10bc06440419a3207e2012c90f004a2ee45cf82750bf6166c8588796804b243c01283d5173e09a45d28f13150100965cf827504d2238c0128041171e346c5624041804a243c68d8b9f004a243c2c682750bd217ec252820d1e262b440208a6b155a264c3918d190eb607e45608293052e2b2c3778ace808b049c064402f84622692012c58d173e09d44718225008a0094015802f023226d42d585cb157e29ec5aa81270192030c740840f00322cbc67d86ed0e4a0e7c25181608b9704641238a80823309a45d24045973e09a45d280450b5626dc4874045973e09a45d28045023226dc471804502322cbc14a8b8a808b08944c3858d173e09d44718cfb0b961dc43b987250d560e842078045136a012403880f5137208ec0648abe937303245604045844a2e7c13488e3171e2e5c022823d01ea3d6c53f45cb844a16342e549b784762e624dac9b514fa08ec53d49b58482091c5c549878b1a3d0208cc225134a2e7c13a826911c604644c38247157e2cbc4d9c033024e3a024c3cb8f158a2cc401b8986823329ec53f8a6b14ea00f408c49a58b560f542c68f4103f1264e0178cde8433012c2d582310431166e2cd8e9e930f045474049778112004c06149358066428c06145c98b5601342e449318486369208cc0990231243e5c888e384de2e7a252c5a51d3e129456348dd971a2e541398b92919f0a6c346488b91160a14821488b974609ac5e248518aaa26523f9c5ab0b911fc601b8faa8fdf218405c88388c3b18745c6828317411876138826d172512965dd8275173d10d65de865b1771011606487ef173a2b141388ba70cea2b141368b8f04e22e9c33885a1086a2d5c75c8bad0c3a01145d484a510ca02cc05b88e28fdf1fbc06487968fdf1fbc140827517391fbe5d1826717551e5e5628acd04d22b0a3bcc07f19691a7e06981a301660b1408786b70d721a7c366901e8b8f077c2e3472d810a095238fc1751f0d13fe27f847d1d6a39fa36ac5051c711b16282864b1d2d02c6058874e8c3b011478145c781c63f122c5c1f503e205c471744f9867a3b62214c06708d60432205c64b0a123eec25a413f87760ff409f8cc8874f0b6403f8138838f05b43218343038d0d3e34c86971349067634a89928313054425441678a8a126c4aa86371e5219dc02184291d21034630c888b119e062400388cf01a226f42a08167136207a40568e031b52385c2b18ed1138226cc27089b908c212044da8539136e1d3c1cc83fd07761d1c3a680dd0e7e1cc439d85c7089623746648935019e017c05582d90271059e06889bd000e059c4e1819d121e07460ef83671a8906760b389c30c32222c46787f10fea067419d8d6f13823f244c385d71371067646781a30c32222c06889bd0a82001c70189b309e612ea0b3c8cf0c32222c06889bd000e059c487816903460d040e086d91b1e3bec4e08fc1090e26d429d90db0f09059e06889bd000e077c86340d182ce26c406889b90d32270c34d89c1030b18dc27d8df282cf03444dc85450fea1fc41a790bc81a3186444584ef119e14d406886c31b1e1b3466b87671d9212a46f7862d02ce243c0d18f472102104c4d88eeb1369059e06886c319ae3b24316800702ce26c40ee8da106720d3477981ad03a20a3c1fc40d18c32) (q (ReplayFast.packedGroup 6 0x1f0e1ca849d104e3efc40987d509de11b42ac87c30ab61d8c67b816910fe068c3e54af386b21a4a1c5c90114362bcc16b834b07161f543e587b7034613bc4ad85471b421f8c3f5862d066e1e1a579c82b0d32201a50dc395093a3efa227c535034611b4069844f097a286a568c1e91c2d0e2e0f1838a959702dc0034a7388ce2cda535cc41185209dc5ec49c38d2e208a4dac8071327209c4c3c69b1041260e34b882a930314ec721497383be33f24b6cf8d0f163ec2175c2eb18da0bb45af47ad82aa1eb20b0cf2902c125a60038fa91e3920b64168be117ae099c56e4965810a176457a49639cee38623e1c7c30f8e14e448247c38a6a14c43e145e9853635b20cbc1e3072200442bc85731e5217a473a8e7b032e365479e443583be357a0ebc1d70869257e0b88bb492b70e44794881892a70e44008802109f6150c535495199762022482c3911e5220523e1c3910022008400e80171e521f0a0fbc62d03ed23761c880110042056c7c648a18346222e6bd8dea9103019c539486d8aae06b4754484786720e44008857f004215cc33d815b1f1a18ea175cc6d16f60bac5fc483391162372416c82d04f209b4613482d95fe098c57947dd90d624bc0698a088f1f2b64577826f16291856290867c8c2700945dd45698c2615a430a4779a05206ca3abc12d01911d5622e844514111cce2c383d513251a0e15283848c7b2bec56c826315dd17ce0a78b588bd300840b045c3950a08b45e644af9e622de2234c1dd218510d60b88778839b0d340e6437f9b1e2b3a1b5c5f31b61062e1b28fc8827f18b433b40dd80ce270a040c17103ae32aa03bc735083d001e03b8541000e020431e869712c23c842f48965110232ec7238e0312da211c462813f02d21132003c0810cb2001c4af80770a820dfc0bf818b12c21f740f489b501ba25cc1bf816900ee11e44b688c5108e25440d1814f110634fc567418b80ee150403b8563010201dc70b80dd078e25e44b9847912da0e6421a40dd87760204278836b06fe0374235806707b61cac67b873f0f1e020432c800700ee23140c589791c2e12bc09fc9b500ed0376003898301021a5c4b0837f02fe0dac1dd83c70cb201dc2a087dd08c2231423488470a7607a470b896912f203743a7818b12c61d1c3a6805f05b21cfc39d813e8977150484b437f86fe22021b5c08100ee0e5c1b58e170a7a37ec7c684610296170c31e869712c207a484a89b5097621b44c3882c897701dc1b58e17010218f434b8961136a07a42e183971f1a052c6fd84610a9613c476588330a76068c6f584bb0d821a2434287568c7b001c4c145c380ee0e5c1b58f8d029637ec70b80071306020403b869712c207841bf846107760204278888108d23934482436b86fe0dac462437f80ee020432c800706fe079c257c95f12c10dfe450807686d722044bc839906d6019c2e1837f08d212ba2e1c0810cb2001c4af436b81021964003836b08c212bc4af837e895f383c03b436b86d60202234c07712da121c423436b82a214e4278836b12b2196c257436b88d21cca0c5c53909e6356c0c44081810226044a9854d00ee14041b58961118a241c44085c312da32ec791896512e613cc1dd818b12b6190c565418b86d6231421d818a8b8701dc1b585411f8223140c5840f0b860f8e31b8f290cca0f8c6f245c386d601dc4838881118a062c4bc843b12b605ac4248e070c5a37544b2443b82f6192c21d436ba15201da040c981010224120e3c0d3038d0206040836b12a6153403b8501110225b40b4853f19763c8c2ae896512e6118424384f30776211c03380d31c9238ac2e1866b0c7a145e77f86a30a2e21fa1b5c95300ee14041b58f2112c2211c4b688c51c0232ec79181a312f225944b984e501a6071c4ad864b0cce405c4a8436ba18a01da040c40f06d602044a9807706e2211c2a090c51c0623144408aad031637a44bc44c182a637aa1b5c36b02fe03d403b8d5f09ae2cba226c53b034615341fe84671c7a21fc22684c10dae1a0c3aa436b92a601dc5688b1108c211f41b58080930f068c86a888286d703d4207834112e641ac06986b7118a0dac4c34b2f83d60dc41bf4ad195a22592588cfc100ed2b4646280b51102068c03b8e0112f23a3c4a8408181022582567c4f31b392ab61a089c08b33034c23583bb02d2392c6d64435976e3a141d78599086929ee29f9094800f001c53d495d9e0219723eec0771bf60dfc2b145e980ee259480689728b9719042f49034800f231403b800703a21a044a980770a82001c84b8881130224140d185cb12f237ec243895112da0ccc0a7853b036e34fc82e45cb9102172c6fa89c0800f0dc403b87dd1102001c48281eb1c2e35144bc833b1381001e003897300ee29fc5568f230806131c7df40078d02254c4c087dd110213d41b880770a82152c4ae836d000e190453f8aad197625941dd8acb97aa2542556c84712da032405a8afb06ee0dbc5864a7f9c820dbc26e8691053a38ba4aec881108e01dc48281eb2176391c75947dd8d02254c423898100ee150448385030fba24142ae81a308c229d44b980d312ba259465d896d130e02d41ba8cf892bb13c44ae4a758c4625f61b2869092bb0eec0698e890c7a194c06885e90a191f7603b85410fba380c84b8377120a22044b281a309e612ec0a789508fc3) (ReplayFast.packedGroup 6 0x258e28283f0915702b46da86248df309a407e89630df20b321e6ca0d079a138c27488aa96ab1b2c25f90cc96a73bfc43f4ad395a62a2259bc23717252cd60aa814f11212cc61368960965f053c1eec06707b92cb60a988d49653054c3178b7a95ff2bfc6d14b1181ee2a22189c21b06252bfe2cb866a95a72b4c60e4af59c0607aa571c78d000d05e62d081788f231e440034add952208c462e4ad3846e2f3255fc5091b4503b61b180ec87cb0f9471046018bce1802530ca3b046a298202ec05d00451bee2f58f510b521bec389860e957b1a243ee4a998b5e2a6203ac3d500e92abe464815113392a6624f849d0b2a3a6a547c04901fa01c2543c03b210d1326019849d0942026481144c7898e1322539c5ad1e9a28b681e8610945309945914273945228b4575827315f928b61448275184928a65818c2b04e2317a50dd0271f42099c61c49c3a04e314a4c3c98704f20a041338bda930f261c571826315ed261e134827b15a51dd63ba831505d5260e2728db892ff05740f8425b8bd63d5c687825a8cc72c946028287193918f631e866317ba099c5e9466384f209b461143af875e3a1433146178c2e39ca1d1c3d5074525d64d18207128901d60158f1a80bb01d402e43a783c60e9a0c4c4e90311259627b90a692c709a47aa406389d2018a4adcfaf0159029e053900a92a742cc82947698a661da24a8c4fd1d250ec67fb83b0920b13bc6f5464f8c9e39b2423cd3d06c120b632485b51e79208e29a8962902b08841884813866a4072408c16d1575202e0198e808feb2b6c00347ed8066027409480c28fc70ddc16547df8b1e327a3ebcbf50cb62fe23e1c27b05022afa3dcc7b9150e303c11c8c148f731ee4116822f15311ee6547823118a11ebe3dc87af21091ee65168bca8f5f089c1158c508f4f119443147458b1e3cea227cab5156209dc557415d8a82158c709850303d502b6056815d089e3e3c3a28820889f05740568fb310410576056815d0f4e150432c88071e42211a0aed0330f5e378c3fa87cb089e057419e80ad0c8205b44c387a90342143436c870f060a085467b8715002200742b987b306f60afc3dc831f0632084c003882d0566045c06147b9889e02b40ae87af130e1ea40d0850d19ee1c5419e87b306f615042be85730cfa0f6426680070c0e384c16284870f491ece19a80068f5f113c3d3c9830159113e22788068e8b1a6c403444f815a113c31dc6951f1e20aa227c33902ba20842a08f2103d219ec46e87b70f961e943168d651031057622787af0e8a1ecc3ea80ad0cb200442bf80210ae61f1c39a881502ba05443d387ff0f7235841af8dab03ea04843f3863b0c5e2e241bb8b6e8f731f1c3d98735102a05441ca849d1f7e202c27a87ed12221b0c36687df066a3e6a3d3c0ad089e1ebc3a287b30faa0044010873502ba1f1c40a81510f721fb40d6833910da14bc1ca849d1f7e202c27a88131222210c361862d0e6e3b743d084670f4d1ee639a8815072a12747df880b0f8e1964008857f003a15cc6b081dd0fce18ec3d080c50c5e02d455e47458e8a1f523d8c4dd1c811ebe3ea8557015a19640b887af0f62140c4bf8fd48f631ebc3ea8455089e02b44e187fe8f5f1f54227836712ea2082227c44f0fa91eb6320816b0ea51e9e40983fd016a382420f47358a8a21b230cc367035a0f642b2c4dd1b9d113e056869b100e02b434a8395093a11541ad87cd0f723efc234886d067220443d385451e3e20720cbcf2111b902b60cb87d5089e1504056448d83d21592056c0ad091a201a056c44f212a237440c87cb089e209c05687a50a72113c41390950a021574230881301a618643d683fd209602d474386b70e6a043c20f827f000d1eb63d78ea51ac91866409844f0f6e13a40a88ecb12a11236246861910551236413844f0aa212347ce834112b61edc3e5907f0fd51ea62a88395093a1504296448d8022008400e8017091a3f6a30cc901104d070e0d181c2891b209c3e583911e5220647cb87ea8717001c19a869e832f065c413881300220e5424e801d0ae6155c1c586190e8a1e843d487b312be3e7441187ed067e1f1c7df880b018a119c05a836316521f7c24689650fae08443f3820715b91ea60cb838b0e8a18641b8882702fe07d43e3817f0f4200441ca849d0042007448284a302a23efc0ae880b018a3b6a3a2c54110d91866413844f0a023b9c403444f832e20821c5d0c3032e077c4104197904e113c1c5880f104e186448088130faa20ac34c88070e8a065c3db474588ca14cc6e187650d9a1f2c0d187e3017206944ad46198716209c30c87450ab2124400b801d01e6204c3d285590faa203c0f88a728e8b15642488017003a03cc40987a50afa15e46aa86250e8a034c3ea474588da2d4c3ea874510551866413844f889e06b41a6833906520c9c2bf80211b960b8a227c44f100d162e2c58fca889f209c70a869910550e2e413838b0f4a209c1c585590f52286c30c87b110561eb4409844f0e8b11b4344874512b5113e22787ca8f6335540f846199026186406987ac8c33005c1c5801d143603cc5148f9d120218643d680170716007450d80f310560d0c34c8b350696201a3d6ca1b0fa91eae0a590568f53209c3e18a1b1026254c3d88011004205743d4838b0ab2007400b80f30f5607b406987ad1659))) (q (q (ReplayFast.packedGroup 6 0xb644328473039a0ce40ba8349017e14243258abf096a364457f8311048624c459a80c91a2e0fe41948ac10a5214942fd8d4307be01dc56f897085b3073419c81e3134226741c3838d05b20b9a4d0c1cd03c612924a7c1cd1e42282a0e6c1cd11d501de05a853b07fa412c03b4943867207a4540492380660fd236dc6db0d7a043240ec1e106ae03c46df481b866e001a3b6c1ed1f211dae19c834b1b3d17ce7eb84908a5714ac19345658a3e19ea05fc355017d01f6207809100fa29ec505407d914623ac03e840f0122057c2f98ac486130d5c1c3407d80fa0c2465d89ee80fb1db403e81e1124901f63b6876b0806103c0488923035a0d3419c856500f91db63b58403061214fc0f48f2310ca132c67280cf114605a426381a1037e1b646c78acf114a23aa3b5c30903d221940f088a314061664492433581a60eec2358e888613103c0488a0a81b706cc3b58112817f206c5094091812223aa054c0bf080e06c406d80a8812302444ee83090d362842184c90103a50b8619a8333129d074e3b68a128373117c056409193f2024440e81b902ea0d24325831104421c7c0e982e10612151c6c88ac1081632bc83680ac837306e440ec81b1f1e284a40dc695142106e60dc8d55103620742a383391b422b045848007134218c43018caf066e363479e85d11a1640944a149b98166001a0dcc4550a6a151c19c8da115820344492881710322c2400386310c0632bc4ce816d03463a341a183371b1a1b5c55d8f3d0d9a052c2e88d0b0372251c0598c0e8123024447549279bc62652048c1cd114602442ac8dd1124d267e0a78b74924f15640f78de302be1db42f989a0914b053c4ce41cd839a228a2b2cdab06520ce41478384839b0ce4003899d02be053c19b8b72812327e40e68091114a1592476c19909a915962ac81ef035a284c72083670ac92296048876d8d322772048c8a3039a02440ee88650672057c2a381ad1582001c475899d066e02cc03e814f08562ad2048c0910eda3e3c00389bb11de249c4d08337179e26e469f8e7c839b22940e687b11425229e05981b2839b073434c889111aa057c47641cd839a22964538091114a267c6b7833b114626744ee892511d60ccc581499f9376249c47789a113c22f3c85548a582be229434d889111aa23b62f9898c914b057c45288ed0be6267a453c09102be3e3c19c800711de268419b8bcf16b51db67c788a68123249447588a301a2267429a81a309de190c1a180911cb91afe3b686bf17691ec63d88da696cf06b42ab83671c82028c3484b3582ea3f42596c31f014e14b2593c0671212044a580c2010406349257bc505011101862ab825f00c11ee63d787b915cb00dc795498f918e22144c5898f131226340a88bd690df2cd4596886e9537352433c46e184ea2a6a070c0e10806004a1a7cb6718aa0bbc625419d8dc20d3c0ce898e8f1f2e8c61c878f04da2fda535cb950a2509de5358ae504ee09e45934ae59602318a535cc0717d209f457245d383463a3a0e7c49b039e174a32bca6b0cae09ac57b465797aa2ffa313c6270cad311675c865d0cf1004e0048013019530b6092838c981b161c32d85c897f32a346238beba05e30325f1ca71164a40bc5744057847e16d402b4bd594d609945f14af79882098c62d4a4597262e841318ba685130e4c1ca8457015909ce139800684ff29141448afb04fe2c52144c28904fa314a522cc4d16160a0463b4a29854e0e124c1c5371305289e5138bef1866098c6264a27944e308c13b8bd2944f09ac1328bdc8dd31514319867a834b068c0b486e90349287e5138a4504fa287a513c26704ca289a139c27317aa2bdc1338a2895ef2f54622827d15ed2f5613f828104d22bc25cac019001a032a56ac671130d064e5fc8ad4831b064c843818c971f312c5f5827b18d52b565ea8bdc959b36343334ac59346385c4ce47c3958a1f0c5ca827915992b165c7903f1589261e4c38ad481430d5c0504c2b806e3df4614c65d0cc9309e2a2895d9bee257260ac26716cd2f3e0aa814f114d2cae5b18c3b05de30ba57ccc2d15f20a046244a1b84d22caa4e1ca1b138525764ae8d80960714d472e4aeb8c9637641884ad596062b541438bce95ab2b541378aea981f078c4324147801a051c6954bf99f4e2f4c1348bf6930b068c4c24bf58a1218b46d14be780320034061400b80163c42523c281148d2f861408bf697b7169474f4bd9847e342a5ebc39908de39825eacfa518452f2e6d180d08ef3053c27a87789773187c328868c976f191c860482382d213bc41142e7806a0b9c5db90a5001a3cba173c035215e1f6c2b88ff105e500d65d98baf006a0b9c1748b590eba2ef25dbd0a51fc2251e5d98b9105e22d62179cbb3177a0bcc5c845e3908211cc49d45759dda21e2191c9470646178a2b6c56d0aea3bda0b9c17320c5211e4238e8c814307640b880a11b6d2ed60598844975b11cc75381550eca1b346b54bab8a023c8a581c98717ce30ac1368b029753068c1854ba38f1e09d41438bd2973b026c69740a389a6028a5cccc5517ba0bb46254b979cd219925c6cfb11ae234b25c5c1551bda1d3e668874e9713163401683a096df09b41388a3a96bf15b47bb4b5793e20e6450549eb882627aa315c6310c551aa601386a8941b00945668ba304da2e5221ec5470879) (ReplayFast.packedGroup 6 0x150408780b106e2253c49280d1114627bc19e84f320622672054c52f0a7615842ae896f13f10176058805d20f60dc45058f9503a50176058810f02b225540a5818500ba1a64068892f215626aa02ec92909ae06144df81a31e520e444aa814b0c6e151433d832f000e03446a086dd0a760b1416089fb10ce2514054805c82b30dc448081d31415017603f82d5211613ec3338d8709b2055c0ac805c864b0c9476f8328821f02c42928513021e241c26b410f90ca3f042308907000e0b1405984f91b56033c08786b90d9a284445288a289f3385443289071426228c068899d029e13e2294c1db1c2d0f764fa80b507b9144e294851281db06b41b190b501d9149621a85248dd7077c70b45258a4a14a605883ab0d32282a292c4350a2702c470a851307560dc40e94513941e0eae31b85450936155c0d681670cee34541d544bf88b202b20b3c557035a059a254c1ff04020aca214c0b51d1d07061b48b7c83331a241bd40b18332149405885390a821bac0aa83330852140c48390971c2624b4434846103460d046f686cb0d9e33dc835874b0382281c25f8f2308fa12a428989fe88531bac0aa80b10a4a128c456815f06ea24b42948869000e2b1450885b9016603443688f351b561af450380cf1bbe10a44d046eb816226a20ccc0b1033228622dcc2c5000d14a60ef8b588a4b066405880de8a270e644f940df86e2265202ec0df00b90dd60a8837487bf03dc58543af850e2b22187c0631cde107a186c74f036502c60cc84a306e21bac7e080b1120e43143c383af01a20b7e55f86310c6a15447ce84b5061e05d432590c51f820d7438f8311061a088416f840b0b060f7c1f582610a5233746b1878b0a26001c16d8ad4875f14941d7815509f30ccc4218006875f14e448680db9026001a058cd5f0a823f0428084a306e2036c0f5894f0e120c1424084f901a2192c1d7835d0b720ccc4ba84a302be02c41a08abb170e40dc44d40b1923a247c05883990d122e1a2dcc887155a243227cc4f91f2e21dc48e8927123d036e4ba84a302be3f042a085010aa20dc421a80db0fba0344325843b02f60da40d68f350ede0b6c5b58a2f0d12137c5b685b919c11f7619f89750946057c2a08551035a0d8c3d98007146214b43ee884394220b14366871715e91f764178e5110861b0c31686cd0cee06cc21280b910c1036e21a89751f82118445789ab10d60ccc56280d10876252416380651372036a3c3c92f1356068c1998f971bda03443658abf19ee18b43c384bf09ca06fc4fa847d0fb913e644384f9121925d60aa8151110d1bae0cc899f12ea26ec34c892913460d0419986ea9377285c49789ab09c6068c1998f9713761e1a4bac99f0946290434c89a302aa1a644d1833302e214241b8821506c6020400380cf01e2219c05989a7058a06cc36886cd0d7a1c5c0858ddf00be27ec2a38af501a2192c21d830d03363f3c4ba82df0a262b6257ac33f06f529064cf89ab02aa0ccc50b8371042a020400380cf01e221ac05982c5134e06cc2368f14933f267c384869912522ab44544709915e24bc38489aa933f128c0af83710c320d8c0bd80d114821a6419f88a9133e268a520c17b01a222bc5208842958b054472889c19a7e28420d3c1a7021d0dd64e083751577068c29c81b70d9e363c2748dea950338ec520c62d1bb124263168bca8dd73e5c4dd86ea8e3f192c38f411192120442508c7b3114e001a4f0c0f1042926ee5fa80d08e13068c27483330e1125ee321854d1d1a05b4679492782d6381a30cc1ad06c6373a0cccde3137625ec48086190332241c4964199937624040cc8371125a249c4bdcf9701a106664f089bb02aa24041b881991c8219344bd836d053a0aa44348007102e0b140598fc719422f9c55849e1952a18624ddc9011351204e0d18cad1a7a204a4d0c9ff197627ca424c4e520411d7e23980b5199517f63af85fc8e13130469f8dec8c33378c48088ad1202054430c853913421c246e688490d8618b43668d79065e06dc0d1892c9343034430c88430c5a0c0a30cc619120222b44d0833b138224b24d0cdbd0c32240406888ad09f224b230cc3710c310486090892092f70d9c348497186de0ae2490ce4106ce1374717481786ce06b4196407788ce01da38ec1a3066902c6486891f124224740aa80b08dd7068c6f68b550f0d162e33485410c6a19da292c83f1f2e2132286c0e519d90c162438cb68223019c235811085cf152c27a8ecf08d60eec360873f1dfa1eb216cc16b067e1c72035ca1100fa2774182806b05ce0b64520892485b30b9c508807d13ba01ac16c83058d2e284a16cc9dd034615046f1909701a2219419e897905c20b1436e421582e243420ccc3670b1501ae16c82e70a82205c40c8a1100d61a5c5098e4106ce2d9c26e86911b6a0c0c3028e2f000e06642d2829d032501ae16c88a314220b9c2a0807d124a068c0b486971426149406886410a1a0cf436c8cf71b1e1c3c38a86eb060a017c10a894f13de4104035894104ae0afc3d9837a929f2bd4723452594221a5c6f18a12860706b41b190b50a8221b45b3904f0c0a19da173c2d914221a6c50542d980fa27720e6c1df218502fe1138bfe80fb23ac0e68455124a01f44a78f8f067227e416c8865016a02fc068899d060603244bd8337161502fe03e89f9129e)) (q (ReplayFast.packedGroup 6 0x18cc17f80a7033e029c0de800f137e017206dc6551029029e31980db02fe003c1b8820507b2137430c892880bb029c06d84f5001e01741b88697033a40c449541a9846a2e4a0bbc1770352373a06dc63301b50c0e5488c5b07a2316217fcde30409036e06d800f125208140cfc00f00ba0d944c9881f13463f240cf418b952203dc5a040db8c66036c102818b152a003c433418b81b6001c102805d001e02cc17f806b0316268a17fc363035a42d44f080ad0a25081602e8371001e2652085c0b3021507962f5804b03ab16b410b903d0c1d070e36e80991d86093a0c5c0a706663a8a090c1210f61036e053869b1152003e007805d0316150406d909703a9036e053869701b5056629c853b13f1036e06d81591099036e06d8de30385036e0c5800f00ba01ac068853901b50756035815906ea221a0c5c2ff03150736742900f0ced062e0c581591219062e0e6815903161504007855100ba0dc40e18365177240cc1ec869103d61334269864d10da0c0c0d68a7f16ce2484709852d055242d41968caf000e109c6788986838705644d541b1880e10fa0acc00f00ba05640cfc6b900d505662a081b1033e241c0ac41b1814e003c02e806b09ce14e40aa862f06661bfc16e870b040a057c7518b7316f619c40038287095d067e053800f00ba01ac0aa8de10ea21b4c508418b920e24320acd097107d003e0ac800f09ee14f424d8551014e075434b855d212e33d40c580d11bc6193c0ba882b135620a4435892f14020ccc05a81c312a2123c1e0858304c2102430d852d0bf206c433883ad1615062e05386970a7a003c84b819f0f461e940c5886a833f07540538697033e07941c587eb0fd2062a1c5c1d5014e1a5c0cf81e506661e0c407880d031507964d58a0106661e0a0cfc0a70d2e05643ea819e83ab13dc0ac853d014e07540688de303ca1a5c2ae8f23125e11841c58a0883cb003c6cb878483ab13dc0078d9702b2029c34b8f230f6602b4003819f03aa21ac3d1818a83ab068c16282e0833f24bc3e9818a82b314a4007c53d06e2003c4a7815911ba1fa41ee4159801e14f41b8894f0f0e029c29e800f03aa079446e84f70aa22d9c34b81ad029e029c27a83331a96126c4148a0110d602d40d986cf0e0e363c6b48efb01a20594808835f0c9e056416e84f91a69003e0cf81e5001e237417f818b13550f7628987aa833f0f7419987b5029e029c0f287970d2e067a3cbc1e5001e23740c5419f814e13d44978a010346067a1eec4f70f2e1ed405381e5001e1f7434b83dc8fbb237428943dd8666053c50083dd10d51ed617f81e5001e237445784f70f5b33d4827479783be36a20f2c4f7060a0dc427b81e50f2d1e1617f886a83cb1e140f2897311ba1e8c2894785814e25cc0f2869710d5079665d84f706e203d43cb81e506da1e143d5c2ff13551e160f2878506da053c3d58067138206023d5c2ff13e91e160f2836d0f0907960f284f706e203d43cbc1eb1b511e1e46e87850f6a144a3c2c785014d079627b853d0aba126c7df81e501a11e1634b88ae802b00544b246118b5a18423a7c64b16690e8e2c483a28e13105c5c4462b8c8a18aa36ec1151015062629c81888d734064053469f80fa2352319c69b014d017632c805c8413103c10440af804e02ba254c4a920a916e631b8c688b5340ac71a43e38a8a0f8a297ca871945149627a87ac897729f433c44b38aa6406a244c5a91c61108e04d83ac867b111453942ff8d2e029a0e1ccbb201a28044878a08834f033c80a40b19bee25b2053c0b100ba029c03540e986de36d2053c52f1bf6118470b84f70386069c0ed80a700ba034449680e913fe1ae43c140e98a5e017479180e8834f070c02e81a7014e14bc27b853d1bf60dc42a8849b01ea385c0f581ad0a5a03440f289ff016a0d8c7878b0d067e28620f2c423084a109c0038c271b0212cc33e82c501661e3c3198ca115f60c5c1458b07161a0bfc57341c380ba14bc70b81c303ca21a20e1c05d0a5e37ec43480a700ba14bc0e6848901a224b419e88ad13e61b742798796834f01741b286910c4602b429240a781620174035805d0a5e070c2e384f7014e21a429e855d08c2126c6d58fbf0b72033c21187b3000e12cc059814b034d070e053852f0a7a13dc02e83710aba385c1828f2308c224b40f584bb01d30e2c50340a78a5e070c2e3853d09ee126c2a88f35035a36ac29680e90192001c61380a7081a17bc3c741c38d7201746f1852f0d3e0dc470b81eb097624b40ba8a1900ba14bc27b8cf50c9e0d740d183710682209441389ff121e0d8450386cb19d233dc2c181c30c36098406782bd0572086c16d469f8a5e14f484b805d0d3e01746f18a1900ba27fc49688ad0a761e1436ec8ad029e26a225dc4bb10d10f062a986550781042e08587ab03651ae602e869f866626a20dcc393072a06e21b5c54506d514be02e8371132a02c402e806b06ca264c292c8251f91144e1b78fc889f318b417c42e1867a1b720cfc53b111505660cf85828153086c12a405d80ba02a4700815885bf42b4247415989ae02a2087c08310f502a602e8501021e02c40ac80a906e20b7a054c54106e202a44a789250346228c4ce89ef02d2053c199895682b3017408780b102b24314432892501a20b847e084610a021e0c4fc8f2314061a7c4bc415980ba) (ReplayFast.packedGroup 6 0x16b646088bb0d3622f22d3cbc5177e10445e043a5840217d454d410982120e922c9c593044e08bc6004593979a08d460e458f8b5e16dc335458d880e001a269cd11070904260848103163d10be3908aa1020229da20bcbcd167230046068c0687431a6473988f8868f201c41586991041031601b8f8880030004626408787aa3162000cdc9000100b62cc88b680030004062802d11ca00dc7dc867d0b4e30c2016c02d068e00b40628273010e3dac12b40bd804e01c2043c0c50002021c07a83450cf218dc73380bc810f031413983a1107100b60008f7d005901460288087031e0e32166c9cf13ba272c5eb89e284ff147c33e402d8002031416680f5005a340c05ecb0b04fe2a4c63c8c771f7231c401380bd0b1a1ac4352860087ff2e0c55a841716fd00b616680f5018a0ffc1e388e5161631dc016841510f90d1646c834511ed0ffe000823f059a03d40628d0d15262c2c13f8c791f72304c013902f0d5e02f21d0c3a101f90f4e7f98994805b2c2c63b802d18e10f2e5388aa5082e2a7a1d2ca71020e2a5a166c0c504e620e41d280fd81fa29c407c8a76858f433c53840fd81fa040c55540cb82062a9a062c2cd01960b34000803d1e0a03147838839056e0ae411e88bf058e23641a8835700b622dc66388e701a62d0a180cd491b1a19ac26585c08117022c04785090f290b3600080c9059a2bb41808347841622fa180c22506010d1634d842711e10c065d9811700610b36064800115da00047c0823f1766045c15b4239847208b460e42cb90ce21a434a886a858304245e04005951a2a9c54482cb0e021bf435086f7000908ce689902e841731d411c8a9280632a4c5a18c770df230ca000cc4d00021fd40038031046619fc113820b0fea00cc671879084670004003803106020b0437187f50f220a8484e81290466417c16688e7167211145ff43018fea017c16086e30f220d140928b93044e0b34119867e859b08d413d8c9884671fd40928f63053e30241c48fe50d1227a2105c1251725035e06b8a850472300206bc23504662a8a018cbef000208cc54940298b8608cc1138a88800300a40008c61152200c41058c5b01ae0c02105c7f50fda1e42018c7f500661e447828003824a2e9a000c0290062000400180070dc6082c5ff80d720be134c59c420b800e1b8c01480310002000c13d8c9501ae417c269868e81af1b743fa40038416001a000c0290f221fd40008345041604945c9827b1789000601487f50f22000454280cb1dc1000600087f50006032e0928bb280071fd40198654800300c40148aa1154a2a9c0658a770202111416687010dfa33fc35987df0002000c06b40cb80522a9455380cb0c9e2a22065c58f0bce032c3ef80010bfa3d22018cc790fea00a43c88031068e1fb454243478fea1e4413d87ed154900c63fa8347085e103c3c8803118062ff42f3858d0bfe1ddc3528d190e061f8c5fd82a516723d3414f8bcc80630d1c3fa842f081e31dc37f877b19fe00c463843a58d060e8646c8377054a31ba1a3c0290fea0d1c096812915050d1e01487910fea0d160038f050066082e542827b1549032e2f386e480531fd406580290d72316c630820b174e045c180cb4120be134a105c40f17be317c63085e704160c0462f85e70f220a842d68c108603318462d8b4101fe1a3c82f8f72805300a4626420b8b1e34043a2402981961fd4217840f000e1b8c1808bef000e1fd4217840f005209ec3478c8f009203f42c98345183e40bc10586ed0de61c9435583a500da128c0bf815302be2e0a1a2c7f5000e09ec38380fd000e1e4414f8c09070a0ddc41a4301800e1b8c23087910602300c15085e70b5a2f32180c0070dc61e44014827b14ce299464785930542307c81786f50dda1c941d083cb07a640bc3788711019e001c15285ad18120ffc30583771c461d041a3834502da0c0435146ff8b1e3d722fcc3d50bf1032e3fa86ff0f22027435c8c5b18be032c472803f08223162390c10901fa2d2a389c11707191b8e64e827b180916b62d682a51eae1b8c604470b8b5a28b47ab46f5800e1e443858c9d205e1bd43898569054a1a24604470b84f630142f385128bfb17f437646ff8dfe1ae635c8bee8cff19fc5e64707825a2f1237fc757174d1ae6003827b18ed1a3e5a0827b169d19fe608827b183d195678287908c9f0a843c846338b2a08040298f63054200cc69389528c370fac273461182021c841668d1d16e1183e15688aa8bf300ac2c48a8f1dca3d3a09ac3eb0269167e01981291ed914a63d388608a2740bc81e861089f316843f8402d805a0a0420b87091a0a02f2273c5af04961a3a09ac135092902ee2c284170175134e22288e6895f02dc472443f9072237c0338870884f150433e43e982a613a41f44423806638ca02ec06709e61cbc6c7805c8817003c41e80b51229101e0128bc484d32e0c205827b050209a42a38b61080e41f2205cb8304f60a045b0907d17b619fa204cb0b17de09b461943af978a0ebc5c940b1816213dc29e8dfb1c2e0c140968137033d101e5768b6487bb0a0456343c184f22f821d6c82d08150bee10382fa871718b455f884e86eb262c1cc89888667272c1cc89ce85ff003c05980b910a908166028b2504da311a0cfcadb0f1a167c684419d8936108a053c90f13b101767148ace801f))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4164cdc9092a21846868410850f091c04e827304f61a0c123809d04f60a1c6268b0b031703e45a140fd81fa062a143cf8f05950276143809d074200cc622409d850e09ec12383af04961e4404e8033071a04940614287848e0ebc12b859b050d09ee1238001075e09ec3fa82c90736372433c87b3001e273c31b89dd1cce26440aa8bad07fe203403f815e8737372413d82c9048e0ebc12b8001001e273c3fa82730b8617442ec8d0d08220f2c24584430002003c40386790c6e0e9454d89dd0bca0ccc62c851319210b2612387f5000219f42a385451cce003c4e7841108c21ecc03586790c5a397c007867d0a8a01ac0aa899084f70b2413d82470002003c1d78225100e1ecc37a8083022a04a409280031396197c5998bc1208a11bc4e7861120c2101c31083a4859309ec12383af049e095c2ea8e9e84f7091c000800f0cf219f42a385451a42159c13d8129024a169c4e7427b848e0ebc12b8567048e00044ca867d0a8a01ac2a386791a42147c1d782251a8e32c413d86150cfa151c57685450cf233c4195427b8c5a000407a80ab001e1ecc4e784e308ca1184096847f13ae3a2c1cd839d178a2e4c5d3827b059111960558fcd08ca045c2d3446589c60f1c07a8e2713ae119475e8e8b15422ffc025827b0dcd159e33e8547048e00042a2806b001e1ecc4e7880d175a2642163c6c9058d10c63648430842f085c64e42c788620b1c140902f193910c6538902f1649085e2b382168743091c12883ae868b17fc62d4287875e093c123cc13075e0b541d782d30dca0a3c37a87b3101a1b941488007048e2c8c059834507422362123c3af000e1b9414682910dea10c411286610b0a1c0c12382868e070ebc112870700961fcc348908c8cc32d340268c9b0cc2321a372cc770dea1b9400346f59b920322372cb0b04ea30ca218cc1318ee10c400346638cc62c7c07b8b4a8cc7041407f8aaa88630ebc218824912d20a44331428797de0a1c5854663849209343c2804b044a198c33086f504920a344b444318dca04bc06484310cf91b961d782490dca0a3c13746e5875e0894124824d0f7e207c14887030dca03fc16988330256203240fc3af044a092412687bf104a012c112881f192e19841468c84903f012c112881f16a219841468b46904b1c0c372881f81fe0b4c16a880d9072003c42c47bf95421c441488aa70bce0cf41478a768f0b2a141438a70875f0ebc3c287bf101920563248f3c902700dc7f04195949e29340ca480d8f0a0ebc000800f101724dc3f8cf8f21111efe000800f126e251433c86370c5a24cc4a0838d02aa138c3df81dd1a9a068c47e47bf800219e4499862d0c6e251429a8dc917a119862f3868903a908be1178c748cbf04945e2408b8cbe19840454227844e2f7a045cc4f011508b656e822f045a2a8a3c2cc130f7e0ebc3c287ec832b06545d347ed989a08b454947bf98260ebc5f78227844e313232ac0290caa2f7a05ec04b01791e1601b8fe10cf10ebe1d78f8f0f090ebe4db8dc9075d1be622f8492875f001c3df89690df21e141d7828f05222b0c2f945238a4616c23f5c4110ea91be64db86f88eab27fc4fd869514011be600387bf0fd61bd44b48291051e198c37c868912921ac43bb8c731d7613443aa47eb8f0a1fa61c08bb28f0b26dc3c247e390de22123efc00f10e11f7650089cf0d3227ea114c13704511e163df87b51b921e143e988e48fab0f4c11585ac8fa7003c4e7422b846204c4115411f823e1dda3e6c9d3139a1a544e847bf8f7e0b5c3df80c90a8e2b023dfc2db0256049c3cb879504511ed649b800f117d1ece4f1800f11e11eae49988bf128a055429c84e30366334425547978c021e9c2d6c7970b591e9e739829b1add18063008797801e24da3caca570cf11e1e416866b0a0a023a3c2c6b10eee04d45f6841084ff0a5c14a827f0be51e0e09380331fb109be6198c7704de2fba3a0c741154108a65cd8a8304522e4a3bdc81f10061a64414477798262a4c1148bee8eaf30846028229154d10066cd84008d631ac463a4745967208a459d474197fe08a460d472f980a09bc6234721954229c407d8a768e0f2a245528aa714ee2a742f38689009a0752352c70715090f463528c8e879f0f3c1e88aa284572e4c5cd822b17851636095858c8e232a14552870784de2a32358c6b118251c0e3478c948dff2fbc63a823715251bf661e8bfb04de3222358c22b17dd10462088c950d622c8a118c23115a51be65a78aab050e2ce237acbfb19120a1c58d43af826e0eba2b6cffb052615b411146b9980209bc62142318d7208ac1188a848de308c454946e5969e1b8e59c826f167d1ae66008aa304523072359cc8d153e08c460c46b18826323a208d007082a104458e46af98362a2407f8b3a8d4b2ff41378c3e8d1f31041378bfe8cff0a9c6da45c98546304463285c88177024c07b80ba8cab08a4548418b83162bf2327c23d09a517fe07f8b408003109c00086790bfe18dc47588c90c6218d447887cb0c5a170c327867d0c2e151c47388e508ca3eb483a88708c9f23c447c8699146a2362300cf59117517063e686990f7d06560ca818f09bd000600086790c0217043c88bdb04e5180621385ff9ec23e3c1a245fd91ae17f434d869911f517f6479869711e9170e0fe82010f2117062d787cb0749) (q (ReplayFast.packedGroup 6 0x93a15acc2518c20794548426986b20ad20f9c03f00620adc0e18ae2807f00c416a803e83971e943d18b971cd20c020e4c3d101e500fe0e582990d22072c14c8031000e0b4c0008995007e081420383a10d1209a456f81f3084a0d140f885470aae072429641f38922125407885d9068a1cb40f9426987da285c134847508da27d482889a6807f00c416989950396000404c82bd0866124424a9091018e11442ec803f12450af60e58031057a00c436e8254858f01d464942bd85120b4c4ca83d107be00020e5c33d0f4e00c400382c7080e0af41698001073a0ffc066842503e2151c2ab81cb0a59101e5218b6f14490ffe01882d3000e0b1c19e81b900022b7c3bd83ed023209341d28d9b0cca117418089a70c06119c3ee43eda0ee219a1cec007058e0d12066c5f307ae147c06642c780020e741638031067a0b4c1e881b900020fb40fa881501e50fb60dc83df8ba203ca163c031044a2f1c5cd8ba1058e2f021e8c63109750cf615e8031000e0b4c4ca836f067a0f421ebc6070bde17ca1e8c1f106890f2e42c88690d36219a19ec2d3132a06e4000868d0c9a1944079c01b195e0322018c0f3067a2b8c01883af8e260ada079c33d01e621045718001000e032457184330cae251423a893d20a224e2131ca3b149a098c52143a58b3a3f8a19ec03105ae0cf40188007040a03cc3f88af3068a0e041d0868912910e865fd8c3d04da2c6a19ec001067a0e7621989ac867b03cc639832b928a178c420893d08ea41b449c42c78bd60cf459940f3858e2b8c01482a500620b1c5718029023e3d942cf80f2858f0cac16343458c3a2b22195c777026304c45d942c78d6200c416387771ce619641b88bb3070231bc63c8689142e1a24435869d0f3a1d6c2b4844308da3d4c63942c78d62000401882c71fe61ddc7f785e1000e3f4c1028adf20a20b2c1648a170d122ecc1c08c6e859311b47af8a08858f00c43bb89b30fd20af2152c125050f42845c940f3856e0ad41ab8f6501321f1407983ed07c2414484d40318062180473985ac806300c457182b700520454113c76f044e304205fcc5b017e306a08fc5931822319462e40298caa00a460840318f2e00c408f82da84ff09a43d942739a9219ea134c4730fb900c63cb8b430d6209a401841358b2a134409a42698f66003c34c823711f100c601886b0826b04d41f584250df1024e5888ae880630b6c0188757180a311c0938b31164900c600082db009a001c01880931eea08a211bc7a71fe5024e3a0812715bd01362ca906118f63de2018c44513ad0006026809300023dac1348679012609cc52b8001046e024c0268269071a09cc08b823d044a00c4626427b9a3e0e32134c04d01261e447b5800083af422407f8c2d01ad000611b80930002003c02689e303ae09a413d864704fe08fc5db86791b363cf4335862d112a13ec4ee8151003e397c16689190a1a411213fc1d704f6191c049804d04fe09cc151868c84ff1e54134427b84d2024c000800f0cf2185433e85470a8a399c4e78cf11f722bb4195426981261e440eb804d054609a414f869284d30134049879105460a7c0ea41d78126000400789e3046e01344ca86790c6e18b44ee899102aa3b243a886d31cfa246413d894d04e60a8c13f8225047e08f40eb889502be41d45b48b83170a29e455a8b8104d210541eb848884ff024c000800f13c6265433c863713ba26440aa862d1d921d44369827b129a37243ae8d0307fe1f7213dc94d0fe908de02680930dea09cc7b58093000208dc33e86f50fea151c33c85a5001e01340ff880710b2273c05a8ac901d207c211bc093009a1bd413980011ed6003c42c800f13c609ec4ca420b8416313206bc0d717be2a4411b8c5c84f719e46e486370fba09be4c88bad13b9091e156838484670aac1c242239b1a3cf20d5c42f068a2a42049c04d0516024a08cc6630e4103fe2da85dc81ab0f7c5a14093812601344b4823b136d027601b8c44812731dc02682970b1a0134049823b0f29024e026809d01fe07fc00380c90e5e024c3888eab00a609043c186dd20a206e43718293035615b406a4093800e1ae4003872f0bce03242078293052a1bf404986ef02321e041e8872709b503fe026829701fd062e0c58a8281ff013414a80fe83ab1a444ca40ff8b1a01340ea82410476001c06486a501fe024a10bc4b5105a088a0eac58d05b5062e59b8bc281ff372413f40d5957a1bf204ec0071f3e09ba049c72f0dc61a3c82f80ff1ee501b609382da809b304c123809d0fea09ec1d78093009a092c33285a503160e340998385010600dc19d81dd03c600040368d0d082222744fd891f16062662049c18b048e02743fa827b075e013401b8083071a0e1409986790b4a01b41ac809280db01b422040939a1a1faa026c247013a09cc13d8385054a0132036cc310cf901361d78247013a09cc0c5827b070a04ec1538461067603d4000800f044a01b416382cf0e021a84119804d1c9e085a036c0011496317c5488afd168231840498027009608947a685e70de629cc0ea86ab0d6a111c05e806d01aa13cc411897b1d3226f2119ca7704662d420c5c27b048e02741398683189a2c2c0c58247013a1fd416483af048e09ec1438385071a02141cdc35703d90a1e13d8247075e0a1c1c2809d04e6095c2ec82a50fea) (ReplayFast.packedGroup 6 0x10b40918079026a03dc59d8075169104d6546826d1509048e5748b2114e201d458e4055800200fc04980050bda3c3435888410656048c49a8055008a41b479e81318c921892091c0050002048c1d28e548247103c21b843319162a8416386ae80ab3cb401980c7086e10cc02a40f98126000478682db04561802049c001000a17b42ca85af1aee18948368e54807f00040028fc3211203e44ca82d721123f0c165829d007e1ac427c8d3b00f21bc40498b3a80f32a8c07b8b4c807f3e14358403d807e01e401e411d823e02667bd809882030ac41c240f9845e3132052cae10f1a047c07c8277023a196c2c385c91681006e019801b014a030a02ac08f1a9e141402a83ee81f702646088afd18ba1aa454840f9823e03e4570407387260e5425f403f82022aaa002c97d000900f65a080fb18b5001601f8a35007a000400285f1040226541a38072823b09e420b410195fa040458f40f981f209da01fc123023a0b4c01f4123823a0b4c08e800500020a3c0dc803d0be2080403983710d62202a08ec00500020a3c0dc803d0be208044ca8073874a01ca083c7cd14021a5c34c89fc81f32ba46068aaa814b00741118f2c80e70c04332403d800a000401e8073146a16544ca80710ba23c32039d0b1007b01cc51a807305ae001401e807300020a3c0dc909f0b2a17c43be824d040204d414680a507a2160c2e7808f0a1216e41c383b5031e10f42938522814b0014000803d051a0a3c2f8877d026a417c1658c6f18e631e41648689142d01e608380f9169501ce4ca803d0002165400285f10402001c30380710a8e15e42e885cf0c9216cc3008131147e06541528123023a14242d8807902de10940528072832b1dbc0ca808e8263265400080050b2a01c42e8803d02620b6a0c6ca6914be285451540798a1201e42d986490b9e15e42a3818d0b6225540b781b100e50476143811d03de0d8c15d4109928a24cc83a8878807b00f451a8108824728ec52682791449042601e8029049e1802081c86f131d01c62f882010c0e0f441a38cae807b00f40008595000a17c4100828f0efa06e41e885831cd2173c2d980710206109422f82d70925040e000800505ae0a3c82f8777051a0cac4208a5d192e2d2c64281190d1210ac49f8fbf11fd01c60028201000217c401e83d1051e06e473482db0c0201343ab8071142a08a43a040718e8a29da01ec03d0052093c844403d932a0b4c3bb908880633cf47cc8088800b00c40008005004f00dc75c400580e207cc00282d304ad001600280f503e600c41248071044a0dc40038027059e3132013c071006209241d7400583e600142e885d900620924038822506e200042d0800707a2009c01e84950926180c22181cb04b6042201ec1fd051204142dc8caf10be0b3c7338302804f00f401381b901e502563ec8d8c80e30014018809500e200dc6144071800a025473980710132095c30040cb820a0fb204cc22d0246304204ac071056e00147398001006207f40038f7d07a202542ec85d10132032c07380ad0b7232bc733848b0fba040c0f282671865079662c841318b5040e2458b1d163e27dc5ab40cb83fa00f408d8289195e387204cc09903fa0fb41a38105195e125204cc03d004d025603880051ce60e743004071800a39cc03882d503e501c6002803103e609246cd86650002001c27c85a103fa3bd46228df700221b5418086030bde125422b8cef152e2c7c6498c1b191601d405b83ec804f07f404c80c708660a2465740058062027411b80310002009c0388681012a048c06580f502060dc40f282cf0009079612b8f848207009c11b80710d02025409182570b59032e11b807104d2009c11b80710d0202540918031056e0ffc1e582bd0196040c54682d1154502566088c2518c22a4411681e480e3009c11b8095024601c2002c123000a0a62091c22d04710256608822d00e3095c8444027804e0f5c0188237012a009c1ce82b70b5a351c675834502462eca013c09501ea08dc4ca82b70e26009c038899506e20b3c0034071846e0e72013c031046e265404a82b70e2603d46088c6115222bf40258027073a3d5c37986ab071a01c409183ce812b0ad41eb8094856b0cf404a868107be089411b82b507960af40818a92868b1a3426c84cd1bee0fc219ec09500620004064833d08660a2219ec5a103fa1a341a280c88197032c5924095812a00c411b82cb056e0ffc003825b867a2c2a04ac031046e0f7c15b83ff044a30446128c6115222bf404a825b059602cc7b043ff807a3a021efc2371fe626541b8839d101504ce099838c847308e454443d7846e09a2168c09504ce1bea002c2d1000a1c0435083d7184207e464d43d79e722faa167c2cf0e021a845f1826717f10f3e6fb8302873b1fb4609422f845e304a19ec26702062a32084cc11184a318454885eb0e1504160848a9115fa041462d42bd964a2ba457881e514e10ad615a8c1085332bf42188ae8846f0af416b8237132a0a64348423780620af416b800109f2265434682d5099a13640dd8f851a061e5c11b8603211e0fd4359848b161631cc1e789ea857b00c415e81f305a60cf21a2c6031b610cf600084f90b4207f44ca86910d1a0a643268651037232bc1eb811907950af60008ef5006107ce018803f9e1a0002018c1f3007e2b8c01882b7022a))) (q (q (ReplayFast.packedGroup 6 0x78c7b085950bb6160c3038405097610ac1f3807d079a18b40d089751a99017e0dc8007000a07fc00083d100be0e3465785f10bde16e40968125076e116c43d803f1dea195a036c027000e0014000806d0be2180c2f7878d1bee08fc11e813b00ea1d547b080b9161501d636a8d9b1f6901b60028f6b000a07fc10f80270372017c1d380070436087400082b90f1a0d5c2d0823d0b06181c09d849f0dd212ec8308485189a197431383c5143e003404e405f87a2013e6a48b96804f00141568385068e001410f80010bda18940ff82ad0546009c5718385132a0f440038d490b061594027845900ab04b4522404f89961364334403d9a921992013c23f043e07fc2f6864f132a19943378086803700f41f580fc800b009c0278001000a3e1402f83d30b5a047c0368230800b009c027805505b60004002801b009e009c02a807900ea1f5203cc5ed037617a203ac0550f4e006a02ac027009e000402a83d300ea16b202ac0270036000400280550c0a26dc0528ae280ab0004002801b1ade39542d082a715c5009e0028027053a0004002801b004e015403c80730206187c14d8d6d020b1934079410385aa009a03cc12f086601e2080c9e7001e23da04ec50b02f90156013801b000a0004311861f05220a6c0148409000d009e01380010036001477a809d056235bc02a81c2813b027400d8001000a181405283650565029631180ad040219fa04ec001004e3bd412880051afe000203cc623092100fe4fb89f113f6118c5024027809e006c00280010c46187c02f80790796009c248803f007a0ac401440278c3e188c2f68605004e00a4455820115c5009e15882a701fa009c5714079800a006c311861f009e00042f68079013a00a45718201055222ac75d859d014a001a04ec36f056204f47bf813a80f3001400d861f0c4600042f6807915c6080415388ab0c0a3edc0bc407980be001400d80010b4239542a38485188a410401b825680bf240400d405584a2093c2d78d92809f3e3c00d403f95c60aa401e40298bda07f42d088aa803700fc014801b009e040412b404f809e00fc00d800100aa0e3403c812500bd01e602a804f007e006c0008005070a0a9c2f685af0c4a039c2ca8ae3049604ec23d8e5480ab01e400080050b5e006c0148595007e0154125809c80ab01e40008005009e17b42d7862501ce006c01485d9007e04ec845847b07c6015432286311bf21ecc081800f0209040e08182cc820b1a6447c40798002001402785ed0b5e00fc014801b00f2049412580010b2a001c0388a4480f3422c1e88054809f00fc014801b000a013c1c2838d05620d5c153807915c6041412b8385054e30ac571410583fa00041d285ed0b5e092c07e87a501f7160c6c686311bf207b203cc001003600fc03c8001003600fc02f80fb0866238a07dc001000a00a401f804f070a0ac403985af0391017e77a824e809f00fc014801b000200142f683ed01f60aa402f8ae303fa041402780370496199433780870b6e19ac79e8af6820b17b408284531dc61894249842d0b5e14141df40fb807e0fb402f80fd0052006c0008005074a03ec080cc2b04a103ee2d785d909ce02760388ae281333524566405f800a000400d8029007e01e42f683d100aa160402f40799dea094202fc02907a2000400d80050bda1dec734403f800a0a74014801b000a0b4c16a803f00be001c1f68291000217b41d286651caa19bc03c840903fa13e404381190c42124a043c34704e5017e00d82d300520f4400280010bda1dec02ac3471cd100fe00d802905aa001401f80011dea0b542f683a504aa366c72a8033085610cc03c84590c4a16dc79e8976807f0f4400085af1afe10cc03980f280530154014803f1329015602a809d00bd020e77a800080bf017c01482510035017e02a8029132a006c00080050b5e176c1c2838d010a020c1cd40558052006c002800104ae05e42f685af0c4a176c6618e5480532654169801b8052006c02a803f82020012014c01b00aa001400086010052168404c80011f0a17b42d7862501ce114c1f68f7d020900a630085ed023e16bc31280e7044d006e0008f0d0052180400d8055007e017c0438133027a251449981e303ba21e445f898511f9021e014860100360154616403f807e00041d2808681f3251447e8933127621e445f853309de156c0a78eae811f18dc1db40878052180401f808f003603d402a80050002001c72a840f012a1184219842d02722b8479481e300fa048c0438279179a2ce46068108810f03ec0438a90812b1804000813b086e3ca403e80ab0cca18b43d54029811e015403a800080370154000801b1f0a00a44208ae501f900a6000801b0b42023c02a811c8037023c01480550002001408f8095003502fe77c852c812b315c5148ae2803701540008841007a001401f808f012617b449a87930035024e00080fd035610cc72b8cd5076d023e00080050bda16bc3128d77198635fa014c055000218040148075823e168408e402987da0154002800100523e1407e861b007900a600080050bda16bc3128d7719860fb430080550052238c13f80be80ab001414e80f905ae0004002803f012617b478686b110820154003829106562b7c03a83a51caa2c2c0598079011e3cf43dd809480f3141483681310cd501d61d28e55081e) (ReplayFast.packedGroup 6 0x6c00982d3000a0a5c0dc8009000607fc000832b019218143018437086636341f98aa11e7a15d200dcf8f0026001c1698005052e0a2c149800300023c3403683a1040a1a2406a886a80270024000804500623e14013801b0b5a004c06b40318006009c00d83cb01fa0114009c001132a2b94009401b86e201140138009000600140008f8f10160b2c01c805300363e140198d4f00623f640288507009a3b04699404d94c2293200dc005000200240228371004e3e3c4058003059600e400d8ae5000101160028045047a087c0138003000201344ca805515c601640dc81050d1901664ca85ed00be26d42b880f280ab0a8c14f8690809b0014022823d070a0a7c0274045804e000c0008045132a0f2c0d580fd0866124431180cc808b009c004800300023e3c16581ab01fa10cc26980cc8063298c52782351479009e0028003001200c40138053008a085c6a740458002001400180090062009c572804503722b8c2f881ff074a00f46c68786808b014c1518f6f096a353c0628ae2807303f47c280d68063002400280271b361994000823d043e000c0ff8031007206e4739803d0cde18c465785f1211e001c0668ae3031a098c2114039874a07fc2f6805f00fd00c60048005004e000411e821f043a000c1c282ad053e06e45718033006219140794027946a000c00080271ce601541f64027800a0ab451a8009000635bc04983ec80373dac57140098012001c00282970372000401385b50f120a2c0ff83d1136e32bc00d80450811006e0028009052e16d401380010b2a177c00181ff03721e241e88caf019a33044db80070516032408c8adf0a52219a004c001004e00142da87890b2a177c0018009007206e473983ed003601340d58cc100a618cc0198f631a9e063415c8307157e022c3b78a4c807316d43c485950bda017c1a380868013000401380050b6a1e242ca85df1d82016c7b38f63001201644b18c310072023c33d4059800a000401380031d823d9c01c843313bd00e601c85b501061e2201ccf67002e16d43c485950bbe14140ff85ed15323d2c6c68058804f009c00282450486000c000807300720f2c02ac05501f900e600282450486000400185d91ce60fb401c80fc80e7009c0028245048600042ca85b5000607fc2f6805f068e26541f6809904e606ac2a39090804f00141218385055a0a7c1ac8357000a090c11f8ae3071a09140008003004e0b2c02ac1ab009b10cc0664039835600a62198494804f06e400280010b2a16d400181ff01f6180c06440038052000c09581270002009c7c282d70f2e062c000802900060b5c002829705261a44097812b004e01345e08bc7142a2cca001c001004e00a47c28003002715540028f8f1e66004c8018ffb1ce61a342d683d3099a035c0298d3280273e3c00280010bda0ab402f8d6f1ada3aec2d686531ee2035a001c001004e00a47c280050006075c4ca4003800a009c0148007002600047c28003000a009c0148007002600e40008f8508d2364402d834b1da60e24092812d01ae0fdc22e8095128a27dc07c4039800a009c0148007002600047c282ad00aa00142dd80010bda189415680290546009c00380131f0a0f4401c860101ae014c01981291ede0234039864b0cd212a201cc2ad1b220e247b7812d01c1004e0008f8503fe16d42ca85df01fe14141e880390372160c65785f104c628cc15c80790026192c183836909be16e403a8a6b07c239aa03ccd910027004c7b340398b6a17b401c86248007180406b8003024a06a45e14055932a42241c4812501ad00e62dd81ff1f8601e46bb40298052001401c805505261a42038c9e9001e23e202ac039004e0014000805500e22652043c1ff0b6a177c282809880e30e941458007041e102202ac2d700730004002802900721a4414f8ae30b423fec01380f500a900e603880270c02265401481b9000a07fc00083a501061994105866f00a6204c57185f1053e00f46c682210cd6023401c838f0c0e14ac56b8bb281070e940dc81ff0b6a177c28280990be22f645714071870a00a401380f5000a000414f835115c6168402acae30422002401b8f6704160152014c029052e0012014c005004e000403882a315c616842dd85ed03fe0ab402f8029132a01e46bb807f868e00f203cc47f1c4e01cc28f827280e3091c002402785aa009a036c13514e101566268c7916163ce4619403f80560e8a013c06d0002001401380550d1a16f40ff81b90c9a32bc00384d9099a3ccc3488e732006155414f897100e2181c847803f15c601d403f84d9099a09642ed8e63033604b401d8b9d18620fc203ac1ef148900fe1128005047e08f46fb83f5189a00fc2458aa119162d2c64985f9192d01c62d08a2680db3e3c013405f8b7607fc311860e80ab009c00285bb0002188c15182ad0052013e5138006804f000402785ef0be2001402f8995043e009c0368ef503fe06e41e88caf000e16e41db805508b6195c087803e80ab017c0278005004e001c000821f00da3bd42f88054809f001410f802700be26541e881b903fe013a036c99500da2b8c1d2807080db07fc0dc83d1195e168411f823d0b0604ec2f78df700e9017e03680070002017c2f88083144d017e002821f004e01b402f81b9000e00041c2829f1dea28cc1318001000a07fc77a838d04f6)) (q (ReplayFast.packedGroup 6 0x1f8a018c00f111a00c42eb89888027004c4064009801223da036c53702a60e6466684c080130ce4004405b83be36a42678d070a82158c70b81ad098e3fa42b785ef0ced002600488d880270ce4080801313d2004c02d8503065e241c709807511b201b4039891903460d8442386d10d7a00b428185411b5201e424d8e1308c2154467a8961184e272c0688bb502ea24dc7fc80a880f30644708406d802601b203ac05b120e004c016832f11b201d405a803903460d84367874b13223784035403992163a8c01c407593f2262c5d4891480e711f448c890f13ad01b601689ce80b7040402d889500b600b4197854112c2273c05b88d909ea26440a784b70ef206cc03389190d961b3c4e5873f1b1e40346b48efb13ae034426181a71b55016e009810080a733d45c6402d80da016c0078053005a14fc53d909700e6240442d4073997600b453d853f1206140c791805300b601b400789e71232272c4eb86470e3901b602d800f00a614fc01685031e4629ec84b8cbb065e01b40d180730052215c42e885b077638044258865092e13947d1897b071501ce02d800f005a140c7918a7b13ae01b402d81a3001e014c0168a7b1976279c4f489cb00b203440e384e51c022772036c05b001e14fc016890314f6246202dc06d00a614fc016909700b6240441d405b80da014c01685031e46016c48088e880b701b402d80530a7e00b4281855d08c229ec65d80d31bc6040446f80d10c8e05b419a85191c7d01b60168a7b11b2016c29f802d0a0615742308f2314f6425c1978007101a017e16288f911ce0d04835871506f5016e016853f120622da02cc64b02ea1c7c1ae83ad0621014e02c805300b600b465d853f212e29ec2818f230aba1184007880d1396275c0698de300ae034202dc05900a6003c01685031e4602b429f890314f6425c197890b001e1f3c41e896101663a8c3d6891680b3014c65d853f005a425c53d89030a063c8c02a81a3001e19642ae84610aa20cbc40689e91396275c31f84f101a62d4c0e3816501a22644026830b0e561adc365806b1bba24dc24d800f12c2309c67a810b1ff20afc74e4053805a29ec02988d880af0eec278854f02da190428b8e2a80a714fc01685031e46240c53d90971976002440688b711be239c0298de301a1014e27880d30b9500b60168ed1060a07a4280805300ae21cc007889680af014c01683050a023b440ef81e9090e37ec1978057001e01ac43a8ba91109015e4388053805a014c18285011da207a40804053805a0c1428084871bf6014c0358ed103be07a4197802700ab003c48c4053805a121c6fd83050a02138426784cd1da2077c0f48cbb000e014c00188c71162234c0a9862f0a9e05a41e4863f0c822332029c3d9065e014c02a869711dd015602a862f0d2e232a02ac1690a9e1a5c47088cb205a0f243a484c111a20cec361870505f60be446182dd0625014e34b88b8805b0ce4016404d897a1a24835402d805a013429f85010ac2014670a81ea809b0134027c7df11290136026800f1976203402789ca809b2364016832f1976014402688c480a3232465d843f0a02203429f856103d632ec46f85011e46239c0b38dab000e23ac06782c502a60442026c80d11b2237c47c843f01a20b1427982d8805b0ce429f802d08f23c8c2b1897f099603c4672402d805a003c44a880d197600b4026804f80ce003c1978961132202cc25b404d801e272a016c8d910e2013465d883911be00b4473404d809a040427b801319ea02b43e480e8809b21c441c804d0202019c009836d11ce23ac068854b0776125c29286c11c49013665d88de808b13a40a88182807b1fe400787c08073245c00788b4806720f400788308063244c00788b28053214c0078836804f05a40d1853902a235ec6e6401b8752258a009c00f00131a5c47c400594de1b84545400380d61a7a000c00500060a5400280090002004c7c280030542013a009c00500060a8457180011e1a0026001800503fe000415082af0556087c0098009048a08f457183851e7e00cc26481d50d2619941a386310cde32bc71940098006001415782ab00360754002800305560abc349801b00260a84000800904b22b8c2ec802907da0a24013837320ca2a841608c5a804f000c00282a115c600041d28013043e0aac013857b01e5009e10f81ff04e635246c680fb0a4237646fc8dce8013001411f866500060abc15586930036004c10f81ff00020d1c31b8ef50c6232bc00480ca8037001411980028027001400182a10036039c05682ab03fe00040098db50b423faa009c0050006004c11989948037045411e8ae28027001400182ab055e1a4c119821b0542004c33286310649004e07180e704360aac15080570bb22b8c08d811706e603444f189e9123241141a18c8480130ec472b40038026001400482410036000c16d40098002004c004801b000a0a5c0dc829300061a4416d8995043e0722004c01b000a004c14b82930012000c0008691132a0fb408c82db052e06e40ff821f007a180c066401b800a004c14b81b90526002400182d30036009c00287831d56141c00081ff019210dc21983ef0b7e016c6578dc50c5212ea013c0050026006c00084f9000e0a2c204401b80260b4c004800100363e1401386ff0fe1009e000801305a6006c7c280090dfe) (ReplayFast.packedGroup 6 0xd2c580838507a20b4c02c864b02ea0c443a7804701b60a5414b83f9029606e45608ec7195e266202cc3d1064a0a3c13082910372016431a8d491b1a3cf42e78007126602c44cb40599bf2199475d8d8c808f14243258175096a052402c8311033605cc1f5829700f60a242d4402d867200a407a801f0ab21db2014c76b0ab20ce4000881b1099008e85c8cd91305007e04985570036007c0d683670046126c27e86911c8233d439a836a804700a40118095001e01ac4f389911bc21d44369808112c100a600d8093012a156454a80230795009e2ac89948047385400dc01b012a00a200dc095001e1a544f3809300361514011804702e23ca44aa839102ae03b2011c00f012a1a5400d816713cd006e011801b012a038200dc695012a003c4f38091004e008c3408095012615640078803100e1f740d6801b12c2269c4c8846d005a0202013c0950046035c00780271cca1d9466b87370ec61cfc239809301c608544f080cf01a9038e05a840f001e2eb44c4837513061da4652862d0bf6146433c832f0ebd0386007826e81af008c04880950ab2003c8328ea70eca258436680811321008e3408095004641da040c1550139008e040809280370ef42a384771986370407780eb0942008c03d801a81ab003c4ea80911c1a2722066c02107220582058c53508ea1afc3b040a38c9235f204ac455012702542ac8093014607d43d84095816203340a785590126028c06a83ed012a027400340d58ab2024c05181f51ac10336051804e8163003c4c880a386b6156419c8001103602c40518093109a02a4785807d02be05441a681ad06720ca4193800707a202cc171800d17ce32cc622828f089d025627786cf1b1e0252065c339018b206c00040b186a60ce46c881ad209a36aa054c5591d6d029e28289308147156419c8001000e0cdc443409d866e229a049c09301c62482049c5350ab2003c2348093132a264469889b102d618641d58a8103a502660078991012b35a4068409388d2013a047c8970d2a2262046c3b307c9014e0078052811700240584075801235e2039c0090411006600c814680ab155c0514051844a1ee201ec5d9080100e672880d080631f1c00787fe805b1b347c5402789c613aa00fc2030402205a009c16b0c821312004c0131f1e0022009c013001200b41978027006210d486281851ade0cec00781591bc600e402a8e5d003e224201cc00f01322632018c02d0012009c01885010c8e162c7e08e731ade15040038319062e0c5406487a71caa1ea4315898703fa3f3c30b82de806301446af4027805a009c0048541212e140c70980930a820cbc00480130072009c0189097011d00e60138013120e0152018c32f005a00240098027120e150484b8503006233d400787fb007a413a018c00f00d600c40d1808b06162642018c00f1236102c01c402780260024016832f012a01cc2a08e0300d6057c03a81d1011a00c40138399039a2dda013c00f004e245204cc00f12161d0c44240958a82004c004802d000e2d9c17f80c903d62b1a00fc1a3001e01d400f81b711123a84365409394ea123a045c00f13a229d4045401f83ee007a047c00f101a243c4eb862309fd009e0078027111d0236007891b004e225a045c00f014e216a009c0091f1e004c48080088027004c2a0800903a2378c84b88b7005a2324068816d11ca01cc4388101129623aa039c0070a8200b42a8849b1bf6385c27b8c27039e120409b8b2d0c79004e00380091f1e004a02fc46711cd004e40688d9002600b4004854116ce0574230805300be02dc1b28a750d2218247ff88e680bf0024016854116ce22da029c2c5107100ce0b484f3034614ec2a683fd07761d6428e86870dbe25aa004c33900a60024014c00f13d100260048fc108c21504029802d00e600a484b84810fa600cc794863712aa010c7488676806714ec007832f12c202e404589dc8053017c0048d5f03d63804004805300be01cc046800f065e023c019884b10ca00a40d18b8a811f0024029805f00e6023400780b5132224644e585d313b902366af81eb001e00b41978915138a38040d189f9131637b47d186cb0c5a33dc55f8e8d135d01ce02f805300121504701880d065e00b47e0800f00e61f4a045c00f00ea0c340d9888d138e1b3c36883fd0e961cec187405f920e002426b8009086a203402f80530012241c0af802d02b2003c4ee80b5086a241c7e08461065e01d40d986cf0da21d2c39d80b5120e1504007802d0aa206b40648a1d0a5a0fec20f88950bf604fc031405f80a600b43e940538012017c2808435218a1504701802d11ca21c446488b711be016c475863700a5020e1cc81531571017e47c88d9101a022c4388907116e0d0400980091c0223ac29b8907116e3f04230832f000e02dc162805f08fa237c1cc8083108a22fc38f80d106f60b8438b85191fbd022e00480131192357c0bf81eb005a0eac064800702be23ac05b82c502a62ac416d836308762adc19f80d0810f1bb47a640838d7a1c6c1bd407f81a641ac35b80b720d101e6742879b0cc901b639e841c80b713cc0364013805a2392004c33902020ce42a08009001e00b4009909700b601ac70b81df139e14ec007832f112a246427a8991029e228202dc0130012150484b800f112a26442eb805b123101d6251800f02a2)))) (q (q (ReplayFast.packedGroup 6 0x1c05981a3019600b202fc3370059008600a8cbb0006001c010805f005a05a4059814f066e02743bc86cf06fe27ca02fc007000600840598015197629ec016814f066e0274367874b00be13dc7738b2f1239017e003802d066e0024035815f1bc22d6c0f0892c80430054001894310d60084129883e804321a431f8cbb10be13c40038169005a053c19b85d71df6228403e86c10a1e13dc6d98f2310c500560018943004221ac72981e1107e068c65d885f1756218c1dd8a7b105e13cc00a8007005a0cdc02f87e1036e01f4287907b12f6034202fc82f10be13cc81440218a7e386c2308e5303c22eac53d8003000e002401088af10ee227c026802d0d9602042dc807c8043000c65d8bab1ca6078429f8e1b08c2001c05980150042019c0168337096d008600389f5123a27b4026802d0d96027200ac14f0059000e4a188f9000620e4790854121523f0443888b7005a118400a88e50042005c473804d0e8e3684785862d07d201f2010c0c9000e01b4472802d10e2237c26b807900fa057c0414015a15222dc79088711756008447340039286002447b8003002a011e0f08308802b32ec46f8f21087e21c427a8541107222dc2cc88e71e4611e420184cb08b2033c26381a11971000e79088710a82250c41c88f90f92001c00488e500da026c45b8003002e239c02f80d3009a2b046d086b716be10842ce804701e622fc2f8834b1d3206ba001c00700da03244728f21001210fc46f8003002a29ba001c0c9000e01b41b880031fea0e64587409b9286078440e80d4801737f4543800b0a86026a06cc007005a23c419b800106721eca066c339136d030606080d88187030c5e9407b84da0332008c01100f503a600880e8820b00446da41038022413a06cc01101b103fe0088cda81fb00446a440fb802236c207cc011195d03ce0088582806b00d417987db128d03c618b81928087056c0af80431acd03ae0f880e196b22ef417b8b90818f28dc52c82ed14a101ce5958073018d033658c82ed160d01ce1778072818f305455940c398760bb461740ad87ba2e92054c2ef177902865bc8c6b05de320a049ca49144502365cc8b8f07822c641768ad881132a1c5ce40739e2e312a036c7ef016612ba018c0a910060ce4580402d806200b4486802904a6268a016c031005a26ac01489a31192068c044888702d2024c42680a10a7a01b44cb900d1976266c226899880db028401489a3015a052c6968f8d0b460e5c4648dfb08c213dc29e895d000e068c044888701262134059816900120f1c27980670186266c791899901920234039819f14da0afc142806d0225030e06986db1fcd02b601489a3014213dc46481a30112221c049884d015a220c4cc8cbb1e46265c2cc899a815b05a401489a30d961b3c67b8d8f037e21fc56780cf133633144cb40a19192001c0d18089110e024c42680b3034a2672049c8c9000e00a44d18ad103d212344ce8aaf1da2265c2748999073202e43bf408980523c844d1402d805a3e3c4c84029805a26447c789ab0d2a26a47858029119100c64c8802d801e2322010ccbb0b32237a00ec01d11ee00443e480a0803b156432c809280230084413801d01e2065c008401d804226d431d8820802f15048064011802e203c008801d0f96003c403802d1042256c06180f8802f103c01880ad0722004400e8017104220642a0900d10120e643e5800f100e001c4d28f21018e02e43d2808911021eda018c0210ab226d401687ca804303c40188021015a12047e040bf82a60602010c0f10022007406183950afa12742b9802101f63efc19c860701f90086008801d0186001c2b980bf0042033416980e0804302fc008801d018600842be857f0ae6181c07c81ed06960ce42528324817f004400e80c3000e00840568553072a15f424e8573069603ac07d80f30c0e0ce42a3838901f202fa07dc0110ae6084a079c011003a030c07e800903da1f0a070c21101fa0e0c50640cd800e00442b98213130d00860108d5f01e200c61c88f2901c21f2a010c02112be076c0ec8031003e1702010c0fb03ce001c07980ad0aa63e741c880110afe00842b98f29067201f41718213019a03fc01682e50f7903fe3d087c70fce02cc83e40fb81f607c207ec00712d203ac56d40fb81e603e40568fc108fa0e4479487cb001e03ec0d187d081f7003c3cf87e50ff61ff421487f681f302b41c883950b2103ce008801d018503c63e5800f100d036e0b58eb0818b200c054c00f0f91029e1ae817501b5024619c80a702ea0d542ac8001015200b403e8f610c96129428484b5157e078c46487cb0c5a20e40488f430a8e07fc4168dc71a9102a61aa855920f602a40628f6081df0ce400040a781de15641aa8f6106720d246e980ef06720d24078907b1b2201f405388c9116e21c40a9862d09d903c6077855906aa3d82077c33906aa156401680c520f602a2076c2c3107103ae148828f0371039e1748ead1209038e2e8906e81c300b441040918122397c0a582f103363df44718bf281af024475340d58a82383c723848e814f19945758da31d76029a065c5391bc2055466940b182d6061a051c5d120e5025628280a281270d6c7b0409188e6239203dcdb11ad901662b882e2808f0194086402d805215647c780cb015100a62ac8339018a0ce4014807d005a) (q (ReplayFast.packedGroup 6 0x29aa01ec031020500e652d82ed147100d601880ff000500ce06c869b020100a607d83d8804f00244ca401d986e31fc13a8b1280370dbc72080e90d22181402a401781fe37ca00ac99501c603f2009caf918ce09d458240038026000c2ac801511f2005c03e801b1ec203bc0148ed31072007445b809101a20d0c7a288e702da190c003832f004e00cc45f80cd01da081c01a8bdd07022fc2019c0850bb242b401e866508ee19b2013c8391e8a239c29884e3092e15642a488df0ec211d43b1816319ee1e643a981a10a36071434583b9019e182422e84b30929006e00a88c90026000c04880d1002a21c40b5801700fa23e4321855902a63d8419c801b000222dc1a180e72091006e2ab887102a60244068816b0a62138c3e4834d035a0ce4234832707a220e412f82e3095a036c6ac814511be363c31680950ece19e407c80d6802f004c00180150ab23c2c7b04015800e017c00980030ab2000419c80138026264446c8071002a03443218017003624640d1816d194e0d0c34a86d70db2279c366870f004e27742718d511dd237b2013c54512aa18dc0a5867b065e204200ac0170026236400a801b1232225446c84ef0a6a26440a78007066e228200ac01313222364013862d002a18dc4ee801702aa3b2400d875112321b4c0d1881b1bd9009e00b8abf004d00564ca85590029004e03880130d3200ca009c0710d32004c06c40178006036400ac0330027004c0388015037a03d40ae8461002e273c23c89d7009a1d1c03a80f5037a057423c89d701a632ec4e584610a82031400480390042385c31b86e903d6040402b867d01a2029c07c40398c5a236429c84e509560554016401781ea004c0de815d0a8201c400a88d9001201d43168017004212c405a846100ee129c80989d6802f06f446c81a30c5a005c2a0840f01ea140c0048551033a00b440d80b51615005e07a804f03d60f0c70b8020802b06f406280f5001e1a5c1a081011abe011c0f58021002e005447240179f8211842808541001e002465d847911be239c069906b0d6e01a445f80a31af2371c07e40159f8211842a0800f0012005446f8399002e034455f862d130619f43a685fb0e762b2c20e4017873214dc33d867d0c5a17ec4c187470e9a33dc39d8ca70a32106200acfc108c20d04007847d11ce01fc003401380e20024009800f0d2e04042a080151f821404023804f08c2008401c80451976005c47288e70a6e0ff4016815300a61ce472d405389d2003c6c78067122222fc36280d0808b00e403880130d2e04040238021001e005402788b711be011447280dd0059011600788df0d2e04047e08461008e002423c88e7077600b40108497009e13a40a9815f164e016c1bb83790382034201cc07100261a5c08080470042003c00a804f09d23f04230854101ea002433d862d005a054c01c88df087e037405f88e50d821b0c6c784790e7e335c38c88e7000e12ac1dd8053066214440cc84488073004c0078071002a013c34b81010012150433d802d0c5a011c0108fc108c232ec00b88e511ce14dc1f483fd1c761d1c3a884c30e7e1a9c22580f7017d004e46c8919002601144dc800911b21504483804f0072054429c81b500ba1b3a01cc4a3034219ec33e862d0b3a018c3a886a700720d7c7ee405d91b204043a58de10059011602289071129011628088d9002614e424b80710a9a13a402e89cb1976273c00b89d708ce0ff403285d90d8a0344321816b00da363c3a586a3008a39140c4406d816a002439c841f0bf6109a032c46711b2054429c80f50f6a019403386bb0ede3c9a033c4e91b1e1d2c0588909095501760a885010a720f1c03389d71e46273c19980b5109211c402e85190e72106a033c06702a213a424b846b0776016c068864b0cce18b4031874d0e6235d44ac405b8a9a190c0b58d8b159d004e0108013008f18dc03a4013893601c40808047139e004c1fd8fbe802714f44818dfb08c2013c24189cb08f2275c009806700da01e402d872a80f30eec27a8dfb08c20f6c1cb896680db1b0402dc73f1b76033c6d540138776019c27a88051002034476782e702d6004c36086c70a2a1264386873f0e6211246ee89590d12183430585c5210615ac043404780b614f4481804f020213d400486e91bf6118427b849b11b2031403689cb08fa275c1fe853b016a00242a8802d00f2020404c81ad0d8614b439b8046810305ec808407980121544079867d000e17ec68a833703422602036c8d9016a14f4481804f00ce00b440d84b680b700245f286391f61011e1fd8e5a8067000c06c8033101a01c4023805b12321bac010405b892e153402388d91232077c2af90991da2275c4e58333077610d40808907009e06242e387470a4a0342023c00f0d2e22dc21a8100806701c4406806d0a020c140238021092e06f486285411f82013c4a78481005a016c007907f1396273c4eb86850065016e472805b11bd01b602380210202150434b909711b222542eb802c808f022c003402191d6003c4ee4015920e22da001c0d91286001c004801500da0324585800300be001a00ac0031286002453d8cbb002a0084457882f113622b4278804709ee37ec7918ee708c2227c43b81a3038e0134068872b1d32377443c4047800629ec010801500d622b44a1800900f2011c43b4079905e) (ReplayFast.packedGroup 5 0x460018011002a00c400483171ade35b434882a30ca219342fa80f30b2e1ebc128804c80230ce418b807300a20104008831b00863fb4036802c808700445768041062e017c03080068083004418b8009008241c481d804300be419c15181d48083014402080ab0022001c18b80710d2235b478c8291009501c60048107017217f2028c011062e0024028404180220c5c004804100a301c46eb404180220c6c0168aed00810046008831b062e00244ca8691000e0a8c14880450b2a014412885ac808b00b417580450119004618b80310012265434885f50021017e148805e80e735bc0014027804e011e4808002804f0d941be8026806b011c28480350ccd01c62d081fd132a180c008404b802a00b4025831b138501be5d88b5d05de2f22030c0ad1775010e00481ef02ee1864267804280b33584018831500c20b8c77880c1013e0162036cbaf01522d62034c14300cf0c54032cfc71ad9007e00480df005a01240328b29003d0196047889280a700b400480ea809f00b400481f501c1012e050804105020d3a020c04115650126016800903de038201cc03914a5010658c82ef160d00fe07d80a50d1900de2ce810501f6233a017c509014500ae3488d6d0bda03ea00ec053081100163c7801d138600ac7898004805700fc02089c30f1e00ac1ea802f006e09d43848c0b0e5208ec356802d20762d8c14a8b3d01ee012405d814f00dd00de5738aef0476345c81d8b1915661ccc14a8723052e2aa437b8037162d00be01f802f00831e3c02082751bee30d2020c78f1bee2c3a01fc9c30f1e30e458a81fb005a3c4c6fb800518fa0f542c480411906345c3c5822504762de460b804b03f21bb40578725029a00fa020cdf718fa1624016862d008240ec5bc80a10e66013c39182fd1a321bdc10c8c17052a0a5c5a28037190101061ea802d044a08ec60b85ab00ca1734317803f00821c8a032c3d50ee21dcc39286ab09b602dc05e40578012109a029c05304e2015a031c0731656018c1338c5480c701cc58c405f8d22000a02ecf8f0005014e0298b0a80b72ecc5cf8271158d0166072857b0819015e5e98aef050630ca02ac05504fa09c4611405595f60994577405395de09ac56c404f841a083c0068058809b0c8c2d64029840200a2019c371006500662508018806f17ac04b825c803f236c00f89e4802b00543388673158100565ed86711386024c027804d0b4a07f400a8053005317dc014401597b619c432e89c30126013c02680371a2e00240fe86730a5a17dc00a40538ce614b2027ca21148e2952026c67117b60c7c4e1400b80160322023c6470005011633b8dd70a8a))) (q (q (ReplayFast.packedGroup 4 0xb4033806280272be400982671435006e012806e800b000c0058031000a168408140058016006c16a80410016001c85880110009006e0058007216200447868d1b0009006601a818502bd002e003800b002218f400f801b0ce6009c0448019003e006c0058671019200ac0788d6d0005009e19c8019006a0024428401b803e2e5400d8027000500ae26684dd1ed239ea013c02d0aaa14bc3ba806505d5007e018801f004e375c302802b0005009e0058011004d007e0058011062a0c6400f80278ce2064a00fc00b002200b4022863d0072031c21c40198672002c00880190325006e00580110325006600d8011005a19c400c803b150e34a46c48141065a00e41cf40198cea19c400d802d001212e417580490eea013c2ab80730032016408b892101be007c4ed401b802218f4005c01100161e3c02183390016002401381f50035009e01381210005010e19c8009006a265453f8027867200247c1800b00370044309400b804e0b4c00187a70aaa19c4008802d0012010c1e5801b05d6030c005804715b202cc004803311b1006e33a867100620c7400d806900a5011e01682eb001601ea021c2d5004f011c19c802d00121e5c10386710066009c7e187d713cd009e0048339132a009c348404197b63bd46eb80c88023001c008831700bd) (ReplayFast.packedGroup 3 0x237c00f802c8047017440d88d8803f008c17a8bd6800b001402d401d800a0f4200dc0050cf900660028b08802b001475f4013800a19ea006c00d000500460028dc8801b3e3c003800d000a289a006c005000e003401888330c0600dc179802c801b001426a800d03e20014003812b00390036018805700ea180c01b400b800a23b2004c0050a8201d433e859d00790006000800580060ce4003800d000a002c00480150aee006401988d900d60404002800b002a0044016832f0c5e3a8c0558012803300140058015001a00440168009006a01cc70a801903de0c5400d400d8016001c7f686711d72003477a80050022)) (q (ReplayFast.packedGroup 2 0x3c00c80110c0600fc005c1fd04020032002c007001e151c00e8003006235bc739801b01f2004c00c800b000a0c8401484c70b1d001602e800d1e1a2f6c01781ef0009003e001800f003e141400b401f8066007a00bc031002d003e007801f8002008c016400f8006000406c803300ba061400788e50042) (ReplayFast.packedGroup 1 0xc004805d000a003c4ca80110c06002c2a38013006e003c00b800d000e000402a85470029005e02e8005132a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24848 : (runProg 6 (evenMask 217) (s24848,get4 s24848 0) p24848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h28 h56 h64 h78 h86 h87 h90 h92 h93 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4573 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5834 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1905 45),Z7456,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R Z2759 u62 62)⟩,⟨⟨Z185,(R (R (R Z4962 u56 56) u86 86) u120 120),Z185,Z185⟩,⟨Z1111,(R (R (R Z6769 u16 16) u28 28) u92 92),Z1111,Z1111⟩,⟨Z2084,(R (R Z7763 u28 28) u92 92),Z2084,Z2084⟩,Z3211⟩,⟨⟨Z363,(R Z5212 u86 86),Z363,Z363⟩,⟨Z1378,Z6977,Z1378,Z1378⟩,(R u107 Z2274 107),Z3547⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5503 u56 56) u86 86) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1659,Z7260,Z1659,Z1659⟩,(R u113 Z2520 113),Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4696 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z980 87),(R (R Z6062 u28 28) u92 92),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1969,Z7536,Z1969,Z1969⟩,(R u87 Z2832 87)⟩,⟨⟨(R u65 Z231 65),Z5042,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),Z6850,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3322⟩,⟨⟨Z387,(R (R Z5294 u56 56) u120 120),Z387,Z387⟩,⟨(R u93 Z1506 93),Z7004,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u109 Z2317 109),Z3620⟩,⟨⟨Z618,(R Z5642 u90 90),Z618,Z618⟩,⟨Z1754,(R Z7323 u16 16),Z1754,Z1754⟩,(R u113 Z2555 113),Z4032⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4795 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,Z6404,Z1021,Z1021⟩,⟨Z1995,Z7599,Z1995,Z1995⟩,(R u43 Z3009 43)⟩,⟨⟨Z286,(R Z5085 u78 78),Z286,Z286⟩,⟨Z1212,(R Z6918 u16 16),Z1212,Z1212⟩,(R u43 Z2216 43),Z3432⟩,⟨⟨(R u65 Z437 65),(R (R Z5404 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1582,Z7109,Z1582,Z1582⟩,(R u126 (R u109 Z2358 109) 126),Z3683⟩,⟨⟨(R Z747 u16 16),(R (R Z5702 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),(R Z7364 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2626,(R Z4158 u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z4879 u56 56) u120 120),Z146,Z146⟩,⟨(R u93 (R u87 Z1083 87) 93),Z6582,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2049,Z7657,Z2049,Z2049⟩,Z3092⟩,⟨⟨Z333,(R Z5164 u78 78),Z333,Z333⟩,⟨(R u93 Z1293 93),Z6941,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2242,Z3488⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z5469 u56 56) u86 86) u120 120),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1611 93),Z7193,(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R Z2484 u128 128),Z3756⟩,⟨⟨Z813,Z5778,Z813,Z813⟩,⟨Z1873,Z7426,Z1873,Z1873⟩,(R Z2679 u120 120),(R (R (R Z4354 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4608 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,(R (R Z5849 u56 56) u120 120),Z906,Z906⟩,⟨(R u109 Z1930 109),Z7464,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787⟩,⟨⟨Z189,Z4992,Z189,Z189⟩,⟨Z1115,Z6797,Z1115,Z1115⟩,⟨Z2093,Z7772,Z2093,Z2093⟩,(R u64 Z3220 64)⟩,⟨⟨Z372,(R Z5221 u86 86),Z372,Z372⟩,⟨(R Z1407 u92 92),Z6983,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u107 Z2278 107),Z3569⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5608 u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1675 u128 128),Z7270,(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u49 Z2525 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4718 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R Z6108 u16 16),Z992,Z992⟩,⟨Z1975,Z7572,Z1975,Z1975⟩,(R u113 Z2928 113)⟩,⟨⟨Z244,(R (R Z5047 u56 56) u120 120),Z244,Z244⟩,⟨(R u87 Z1190 87),(R (R Z6891 u28 28) u92 92),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2177,Z3351⟩,⟨⟨Z392,(R (R Z5303 u56 56) u120 120),Z392,Z392⟩,⟨(R (R u93 Z1516 93) u125 125),Z7010,(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,(R u109 Z2324 109),Z3641⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5647 u56 56) u90 90) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R Z7336 u16 16),Z1770,Z1770⟩,(R u49 Z2576 49),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4812 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1028,(R (R Z6456 u28 28) u92 92),Z1028,Z1028⟩,⟨Z2017,Z7628,Z2017,Z2017⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1222 u23 23),(R Z6923 u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u107 Z2227 107),Z3439⟩,⟨⟨Z455,(R (R Z5414 u56 56) u120 120),Z455,Z455⟩,⟨(R u93 Z1599 93),Z7138,(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3708⟩,⟨⟨Z752,Z5755,Z752,Z752⟩,⟨Z1840,(R Z7393 u16 16),Z1840,Z1840⟩,(R Z2650 u56 56),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z4898 u56 56) u120 120),Z160,Z160⟩,⟨Z1099,Z6592,Z1099,Z1099⟩,⟨Z2054,(R (R Z7688 u28 28) u92 92),Z2054,Z2054⟩,(R Z3102 u92 92)⟩,⟨⟨(R u87 Z340 87),(R Z5175 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1314,Z6950,Z1314,Z1314⟩,(R u43 Z2246 43),Z3496⟩,⟨⟨(R u43 Z519 43),(R Z5481 u86 86),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1615 87),Z7229,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2495 49),Z3761⟩,⟨⟨Z823,(R (R Z5785 u56 56) u120 120),Z823,Z823⟩,⟨Z1880,Z7432,Z1880,Z1880⟩,(R u49 Z2688 49),(R (R (R Z4454 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4648,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u86 86),(R (R Z5857 u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1955,Z7503,Z1955,Z1955⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z193,Z5015,Z193,Z193⟩,⟨(R u87 Z1178 87),Z6820,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2099 u120 120),Z7779,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z378 u16 16),Z5255,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1411 u92 92),(R (R Z6995 u28 28) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2299 45),Z3610⟩,⟨⟨Z602,(R (R (R Z5613 u56 56) u90 90) u120 120),Z602,Z602⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7297 u16 16) u28 28) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2530 49),Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4751 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,Z6202,Z999,Z999⟩,⟨Z1984,Z7579,Z1984,Z1984⟩,(R u126 Z2973 126)⟩,⟨⟨Z258,(R Z5063 u78 78),Z258,Z258⟩,⟨(R u87 Z1194 87),Z6905,(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2202,Z3380⟩,⟨⟨Z396,(R (R (R Z5323 u56 56) u86 86) u120 120),Z396,Z396⟩,⟨Z1530,(R Z7056 u16 16),Z1530,Z1530⟩,(R u45 Z2330 45),Z3656⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5668 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1779,(R Z7349 u16 16),Z1779,Z1779⟩,(R u113 Z2603 113),Z4100⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4845 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u92 92),(R (R Z6494 u28 28) u92 92),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2029,(R (R Z7647 u28 28) u92 92),Z2029,Z2029⟩,(R u107 Z3042 107)⟩,⟨⟨Z304,(R Z5137 u78 78),Z304,Z304⟩,⟨(R Z1227 u56 56),(R Z6930 u16 16),(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R u107 Z2232 107),Z3455⟩,⟨⟨Z472,(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),Z472,Z472⟩,⟨(R u87 Z1603 87),Z7142,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3715⟩,⟨⟨Z774,Z5765,Z774,Z774⟩,⟨Z1850,Z7412,Z1850,Z1850⟩,Z2663,Z4216⟩⟩,⟨⟨⟨Z164,(R (R (R Z4917 u56 56) u78 78) u120 120),Z164,Z164⟩,⟨Z1103,Z6722,Z1103,Z1103⟩,⟨Z2062,(R (R Z7734 u28 28) u92 92),Z2062,Z2062⟩,(R u126 Z3202 126)⟩,⟨⟨(R u87 Z346 87),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1324,Z6962,Z1324,Z1324⟩,(R u43 Z2250 43),Z3503⟩,⟨⟨(R u107 Z545 107),(R Z5488 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1625,(R (R Z7238 u28 28) u92 92),Z1625,Z1625⟩,(R u113 Z2508 113),Z3794⟩,⟨⟨(R Z827 u78 78),(R (R Z5807 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1885,(R (R Z7445 u28 28) u92 92),Z1885,Z1885⟩,(R u113 Z2714 113),(R (R Z4498 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4680 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R (R Z5870 u56 56) u120 120),Z960,Z960⟩,⟨Z1964,Z7532,Z1964,Z1964⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z221 65),Z5020,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1182 87),(R (R Z6843 u28 28) u92 92),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7787,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u64 Z3274 64)⟩,⟨⟨Z382,(R (R Z5273 u56 56) u120 120),Z382,Z382⟩,⟨(R u93 Z1495 93),(R (R Z6999 u28 28) u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2310 45),Z3616⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5628 u56 56) u90 90) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1742,(R (R (R Z7310 u16 16) u28 28) u92 92),Z1742,Z1742⟩,(R u113 Z2551 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1008,(R (R Z6312 u28 28) u92 92),Z1008,Z1008⟩,⟨Z1989,(R (R Z7593 u28 28) u92 92),Z1989,Z1989⟩,(R u126 Z2989 126)⟩,⟨⟨Z267,(R Z5072 u78 78),Z267,Z267⟩,⟨(R u87 Z1198 87),Z6910,(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2206,Z3393⟩,⟨⟨Z400,(R (R Z5386 u56 56) u120 120),Z400,Z400⟩,⟨(R u126 (R u93 Z1549 93) 126),Z7073,(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,(R u45 Z2336 45),Z3674⟩,⟨⟨(R Z695 u16 16),(R (R Z5694 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1784,(R (R (R Z7357 u16 16) u28 28) u92 92),Z1784,Z1784⟩,(R u113 Z2613 113),Z4120⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4864 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u92 92),(R (R Z6562 u28 28) u92 92),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2044,Z7653,Z2044,Z2044⟩,Z3052⟩,⟨⟨Z328,(R (R (R Z5153 u56 56) u78 78) u120 120),Z328,Z328⟩,⟨Z1244,(R (R Z6936 u28 28) u92 92),Z1244,Z1244⟩,(R u107 Z2238 107),Z3463⟩,⟨⟨Z500,(R Z5449 u86 86),Z500,Z500⟩,⟨(R u87 Z1607 87),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2435,Z3733⟩,⟨⟨Z809,Z5771,Z809,Z809⟩,⟨Z1858,Z7417,Z1858,Z1858⟩,Z2674,(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,(R (R Z4948 u56 56) u120 120),Z178,Z178⟩,⟨Z1107,Z6755,Z1107,Z1107⟩,⟨Z2077,(R (R Z7738 u28 28) u92 92),Z2077,Z2077⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z356,(R (R (R Z5189 u56 56) u78 78) u120 120),Z356,Z356⟩,⟨(R Z1330 u28 28),Z6969,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u107 Z2270 107),Z3519⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5495 u56 56) u86 86) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u64 Z1640 64),(R (R Z7253 u28 28) u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u113 Z2513 113),Z3811⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5824 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,(R (R Z7451 u28 28) u92 92),Z1889,Z1889⟩,(R Z2731 u125 125),Z4558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4574 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5839 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z7457,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u126 Z2768 126)⟩,⟨⟨Z186,(R Z4965 u86 86),Z186,Z186⟩,⟨Z1112,(R Z6770 u16 16),Z1112,Z1112⟩,⟨Z2086,(R (R Z7764 u28 28) u92 92),Z2086,Z2086⟩,(R u64 Z3213 64)⟩,⟨⟨Z365,(R Z5217 u86 86),Z365,Z365⟩,⟨(R Z1383 u28 28),Z6978,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2275 107),Z3551⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5505 u56 56) u86 86) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1665,Z7261,Z1665,Z1665⟩,(R u113 Z2521 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R Z6064 u28 28) u92 92),Z986,Z986⟩,⟨Z1970,(R (R Z7568 u28 28) u92 92),Z1970,Z1970⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z233 65),(R (R Z5043 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1187 87),Z6851,(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2155,Z3327⟩,⟨⟨Z388,Z5298,Z388,Z388⟩,⟨(R u93 Z1509 93),Z7005,(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u109 Z2319 109),Z3632⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5643 u56 56) u90 90) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,(R Z7328 u16 16),Z1755,Z1755⟩,(R u113 Z2556 113),(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4800 u86 86) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1022,(R (R Z6410 u28 28) u92 92),Z1022,Z1022⟩,⟨Z1996,Z7600,Z1996,Z1996⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5087 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1213,(R Z6919 u16 16),Z1213,Z1213⟩,(R u43 Z2223 43),Z3433⟩,⟨⟨(R u65 Z440 65),Z5407,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1591,(R (R Z7128 u28 28) u92 92),Z1591,Z1591⟩,(R u109 Z2360 109),Z3684⟩,⟨⟨(R Z748 u16 16),(R (R Z5704 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),(R Z7365 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2628,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z152,(R (R Z4885 u56 56) u120 120),Z152,Z152⟩,⟨Z1096,Z6584,Z1096,Z1096⟩,⟨Z2050,Z7658,Z2050,Z2050⟩,(R Z3099 u128 128)⟩,⟨⟨(R u87 Z334 87),(R Z5166 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1304 u90 90),Z6942,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2243 43),Z3489⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5476 u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z7217 u28 28) u92 92),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R Z2485 u128 128),Z3758⟩,⟨⟨Z820,(R (R Z5779 u56 56) u120 120),Z820,Z820⟩,⟨Z1875,Z7428,Z1875,Z1875⟩,(R Z2680 u120 120),(R (R (R Z4356 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R (R Z5853 u56 56) u120 120),Z907,Z907⟩,⟨(R u109 Z1931 109),(R (R Z7491 u28 28) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2801⟩,⟨⟨Z190,(R (R Z4998 u56 56) u120 120),Z190,Z190⟩,⟨(R u87 Z1175 87),(R (R Z6808 u28 28) u92 92),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2096 u120 120),Z7776,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3237⟩,⟨⟨(R Z374 u16 16),(R Z5237 u90 90),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z6992 u28 28) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2294,Z3570⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5609 u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z7293 u16 16),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u49 Z2526 49),Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4720 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z6136,Z993,Z993⟩,⟨Z1979,Z7574,Z1979,Z1979⟩,(R Z2942 u125 125)⟩,⟨⟨Z247,Z5048,Z247,Z247⟩,⟨(R u87 Z1191 87),Z6892,(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2178,Z3357⟩,⟨⟨Z393,Z5306,Z393,Z393⟩,⟨(R (R u93 Z1517 93) u125 125),Z7032,(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,(R u109 Z2326 109),Z3652⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5649 u56 56) u90 90) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,(R Z7339 u16 16),Z1771,Z1771⟩,(R u49 Z2579 49),Z4056⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4828 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,Z6457,Z1031,Z1031⟩,⟨Z2018,(R (R Z7633 u28 28) u92 92),Z2018,Z2018⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5126 u78 78) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z6924 u16 16),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,(R u107 Z2228 107),Z3451⟩,⟨⟨Z459,(R (R Z5435 u86 86) u90 90),Z459,Z459⟩,⟨(R u93 (R u87 Z1600 87) 93),Z7139,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u45 (R u43 Z2393 43) 45),Z3710⟩,⟨⟨Z753,(R (R Z5757 u56 56) u120 120),Z753,Z753⟩,⟨Z1841,(R (R Z7401 u28 28) u92 92),Z1841,Z1841⟩,(R Z2651 u56 56),(R (R (R Z4176 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z4900 u56 56) u120 120),Z161,Z161⟩,⟨Z1100,(R Z6715 u16 16),Z1100,Z1100⟩,⟨Z2056,(R (R Z7693 u28 28) u92 92),Z2056,Z2056⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z341,(R (R (R Z5179 u56 56) u78 78) u120 120),Z341,Z341⟩,⟨Z1315,Z6959,Z1315,Z1315⟩,(R u43 Z2247 43),Z3498⟩,⟨⟨(R u43 Z522 43),(R Z5483 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1616 87),Z7230,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2505 49),Z3763⟩,⟨⟨(R Z824 u78 78),(R (R Z5792 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1882,(R (R Z7434 u28 28) u92 92),Z1882,Z1882⟩,(R u49 Z2694 49),(R (R (R Z4456 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4660 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z5859 u56 56) u120 120),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1956,(R (R Z7522 u28 28) u92 92),Z1956,Z1956⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨(R u1 Z195 1),Z5016,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1179 87),(R (R Z6839 u28 28) u92 92),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2100 u120 120),Z7782,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z379 u16 16),Z5268,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1412,(R (R Z6996 u28 28) u92 92),Z1412,Z1412⟩,(R u45 Z2301 45),Z3613⟩,⟨⟨Z606,(R Z5614 u90 90),Z606,Z606⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7298 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2532 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4753 u78 78) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,Z6300,Z1001,Z1001⟩,⟨Z1985,(R (R Z7588 u28 28) u92 92),Z1985,Z1985⟩,(R u126 Z2978 126)⟩,⟨⟨Z261,(R Z5064 u78 78),Z261,Z261⟩,⟨(R u87 Z1195 87),(R (R Z6907 u28 28) u92 92),(R u87 Z1195 87),(R u87 Z1195 87)⟩,Z2203,Z3382⟩,⟨⟨Z397,(R (R (R Z5348 u56 56) u90 90) u120 120),Z397,Z397⟩,⟨Z1531,(R Z7059 u16 16),Z1531,Z1531⟩,(R u45 Z2331 45),Z3660⟩,⟨⟨(R Z692 u16 16),(R (R Z5676 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1780,(R (R (R Z7353 u16 16) u28 28) u92 92),Z1780,Z1780⟩,(R u113 Z2604 113),Z4104⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R (R Z6496 u28 28) u92 92),Z1038,Z1038⟩,⟨Z2032,(R (R Z7648 u28 28) u92 92),Z2032,Z2032⟩,(R u107 Z3044 107)⟩,⟨⟨Z309,(R Z5148 u78 78),Z309,Z309⟩,⟨(R u87 Z1232 87),Z6933,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2233 107),Z3458⟩,⟨⟨Z475,(R (R Z5440 u86 86) u90 90),Z475,Z475⟩,⟨Z1604,Z7160,Z1604,Z1604⟩,(R u109 (R u107 Z2419 107) 109),Z3716⟩,⟨⟨Z775,Z5767,Z775,Z775⟩,⟨Z1852,(R (R Z7413 u28 28) u92 92),Z1852,Z1852⟩,Z2664,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,(R Z4918 u78 78),Z172,Z172⟩,⟨Z1104,Z6724,Z1104,Z1104⟩,⟨Z2064,(R (R Z7735 u28 28) u92 92),Z2064,Z2064⟩,(R u126 Z3203 126)⟩,⟨⟨Z348,(R Z5184 u78 78),Z348,Z348⟩,⟨Z1325,Z6963,Z1325,Z1325⟩,(R u43 Z2251 43),Z3505⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5490 u56 56) u86 86) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1627,(R (R Z7248 u28 28) u92 92),Z1627,Z1627⟩,(R u113 Z2509 113),Z3799⟩,⟨⟨Z828,(R (R Z5811 u56 56) u120 120),Z828,Z828⟩,⟨Z1886,(R (R Z7447 u28 28) u92 92),Z1886,Z1886⟩,(R u113 Z2719 113),(R (R Z4499 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z967 87),(R Z5966 u16 16),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1965,Z7533,Z1965,Z1965⟩,(R u87 Z2829 87)⟩,⟨⟨(R u65 Z225 65),(R (R Z5025 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1183 87),(R (R Z6844 u28 28) u92 92),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7788,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3283 64)⟩,⟨⟨Z383,Z5274,Z383,Z383⟩,⟨(R u93 Z1497 93),Z7001,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2311 45),Z3617⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5634 u56 56) u90 90) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1748,(R Z7311 u16 16),Z1748,Z1748⟩,(R u113 Z2552 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4765 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1016,Z6314,Z1016,Z1016⟩,⟨Z1990,(R (R Z7595 u28 28) u92 92),Z1990,Z1990⟩,(R Z2996 u90 90)⟩,⟨⟨Z269,(R Z5078 u78 78),Z269,Z269⟩,⟨(R u87 Z1199 87),Z6911,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2211 43),Z3394⟩,⟨⟨Z402,(R (R Z5393 u56 56) u120 120),Z402,Z402⟩,⟨Z1572,Z7086,Z1572,Z1572⟩,(R u45 Z2338 45),Z3675⟩,⟨⟨(R Z697 u16 16),Z5697,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u43 Z1789 43),(R (R (R Z7358 u16 16) u28 28) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2614 113),(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4865,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1065 u23 23),(R (R Z6564 u28 28) u92 92),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2046,Z7654,Z2046,Z2046⟩,(R u64 Z3063 64)⟩,⟨⟨(R u87 Z329 87),(R Z5154 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1253 u86 86) u120 120),Z6937,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,(R u107 Z2239 107),Z3464⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z5450 u56 56) u86 86) u120 120),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1608,(R Z7179 u16 16),Z1608,Z1608⟩,(R Z2457 u16 16),Z3735⟩,⟨⟨Z810,Z5774,Z810,Z810⟩,⟨Z1859,Z7419,Z1859,Z1859⟩,(R Z2675 u120 120),(R Z4346 u86 86)⟩⟩,⟨⟨⟨Z182,(R Z4957 u86 86),Z182,Z182⟩,⟨Z1108,(R Z6764 u16 16),Z1108,Z1108⟩,⟨Z2079,(R (R Z7739 u28 28) u92 92),Z2079,Z2079⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z357,(R Z5191 u78 78),Z357,Z357⟩,⟨(R Z1333 u28 28),(R (R Z6972 u28 28) u92 92),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u107 Z2271 107),Z3525⟩,⟨⟨(R u107 Z557 107),(R Z5498 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z7255 u28 28) u92 92),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u113 Z2515 113),Z3813⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5828 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,Z7453,Z1890,Z1890⟩,Z2734,Z4560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4575 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,(R (R Z5843 u56 56) u120 120),Z883,Z883⟩,⟨(R u109 Z1924 109),Z7458,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u126 Z2777 126)⟩,⟨⟨Z187,(R Z4981 u90 90),Z187,Z187⟩,⟨Z1113,Z6784,Z1113,Z1113⟩,⟨Z2088,Z7770,Z2088,Z2088⟩,(R u64 Z3215 64)⟩,⟨⟨Z366,(R (R (R Z5218 u56 56) u86 86) u120 120),Z366,Z366⟩,⟨(R Z1385 u28 28),Z6980,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2276 107),Z3564⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5507 u86 86),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1673 u92 92) u128 128),Z7262,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u49 Z2523 49),Z3825⟩⟩,⟨⟨⟨Z35,(R (R Z4710 u56 56) u120 120),Z35,Z35⟩,⟨Z989,Z6066,Z989,Z989⟩,⟨Z1972,Z7569,Z1972,Z1972⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z237 65),Z5044,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1188 87),Z6852,(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2175,Z3328⟩,⟨⟨Z390,(R (R Z5299 u56 56) u120 120),Z390,Z390⟩,⟨(R (R u93 Z1514 93) u125 125),Z7006,(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,(R u109 Z2321 109),Z3633⟩,⟨⟨(R u45 Z625 45),(R Z5644 u90 90),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1756,(R (R (R Z7333 u16 16) u28 28) u92 92),Z1756,Z1756⟩,(R u113 Z2557 113),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4801 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z6416,Z1025,Z1025⟩,⟨Z2006,Z7601,Z2006,Z2006⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z295 u78 78),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1215,(R Z6920 u16 16),Z1215,Z1215⟩,(R u43 Z2225 43),Z3434⟩,⟨⟨(R u65 Z446 65),(R (R Z5408 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z7133 u28 28) u92 92),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,(R u126 (R u109 Z2361 109) 126),Z3688⟩,⟨⟨(R Z749 u16 16),Z5753,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1833,(R Z7366 u16 16),Z1833,Z1833⟩,Z2642,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z4890 u56 56) u120 120),Z158,Z158⟩,⟨Z1097,Z6585,Z1097,Z1097⟩,⟨Z2051,Z7663,Z2051,Z2051⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z335,(R (R (R Z5168 u56 56) u78 78) u120 120),Z335,Z335⟩,⟨Z1312,Z6944,Z1312,Z1312⟩,(R u43 Z2244 43),Z3491⟩,⟨⟨Z512,(R (R (R Z5477 u56 56) u86 86) u120 120),Z512,Z512⟩,⟨(R u93 (R u87 Z1613 87) 93),Z7218,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R Z2486 u128 128),Z3759⟩,⟨⟨Z821,Z5780,Z821,Z821⟩,⟨Z1876,Z7429,Z1876,Z1876⟩,Z2681,(R Z4432 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4634 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z5854,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1939,Z7492,Z1939,Z1939⟩,Z2804⟩,⟨⟨Z191,Z5012,Z191,Z191⟩,⟨(R u87 Z1176 87),Z6809,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2097,Z7777,Z2097,Z2097⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5243 u56 56) u90 90) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z6993 u28 28) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2297 45),Z3572⟩,⟨⟨Z593,(R Z5611 u90 90),Z593,Z593⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7294 u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u49 Z2528 49),Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4736 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R Z6170 u16 16),Z995,Z995⟩,⟨Z1981,Z7576,Z1981,Z1981⟩,Z2946⟩,⟨⟨Z249,(R (R Z5051 u56 56) u120 120),Z249,Z249⟩,⟨(R u87 Z1192 87),(R Z6901 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,Z2179,Z3359⟩,⟨⟨Z394,(R (R Z5307 u56 56) u120 120),Z394,Z394⟩,⟨(R (R u93 Z1518 93) u125 125),(R Z7037 u16 16),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,(R (R u109 Z2328 109) u125 125),Z3653⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5651 u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1772,(R Z7341 u16 16),Z1772,Z1772⟩,(R u49 Z2588 49),(R Z4072 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4834 u56 56) u90 90) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1034,Z6458,Z1034,Z1034⟩,⟨Z2020,(R (R Z7643 u28 28) u92 92),Z2020,Z2020⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z5128 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z6928 u16 16),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,(R u107 Z2229 107),Z3452⟩,⟨⟨Z469,(R (R Z5436 u86 86) u90 90),Z469,Z469⟩,⟨(R u93 Z1601 93),Z7140,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u45 (R u43 Z2394 43) 45),Z3712⟩,⟨⟨Z772,Z5763,Z772,Z772⟩,⟨Z1847,Z7402,Z1847,Z1847⟩,Z2652,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z162,(R (R Z4906 u78 78) u86 86),Z162,Z162⟩,⟨Z1101,Z6716,Z1101,Z1101⟩,⟨Z2058,(R (R Z7695 u28 28) u92 92),Z2058,Z2058⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u87 Z343 87),(R Z5180 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1316,Z6960,Z1316,Z1316⟩,(R u43 Z2248 43),Z3500⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5484 u56 56) u86 86) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1617,Z7235,Z1617,Z1617⟩,(R u113 Z2506 113),Z3764⟩,⟨⟨(R Z825 u78 78),(R (R Z5798 u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1883,Z7435,Z1883,Z1883⟩,(R u113 Z2708 113),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R (R Z5863 u56 56) u120 120),Z936,Z936⟩,⟨Z1959,(R (R Z7526 u28 28) u92 92),Z1959,Z1959⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨(R u1 Z200 1),(R (R Z5017 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1180 87),(R (R Z6840 u28 28) u92 92),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2101 u120 120),Z7783,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u64 Z3270 64)⟩,⟨⟨Z380,Z5269,Z380,Z380⟩,⟨(R u93 Z1493 93),(R (R Z6997 u28 28) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2306 45),Z3614⟩,⟨⟨Z609,(R Z5616 u90 90),Z609,Z609⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7303 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4758 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,Z6304,Z1002,Z1002⟩,⟨Z1986,(R (R Z7590 u28 28) u92 92),Z1986,Z1986⟩,(R u126 Z2983 126)⟩,⟨⟨Z262,(R Z5067 u78 78),Z262,Z262⟩,⟨(R u87 Z1196 87),Z6908,(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2204,Z3388⟩,⟨⟨Z398,(R (R Z5359 u56 56) u120 120),Z398,Z398⟩,⟨Z1533,(R Z7060 u16 16),Z1533,Z1533⟩,(R u45 Z2333 45),Z3671⟩,⟨⟨(R Z693 u16 16),(R (R Z5683 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R (R (R Z7354 u16 16) u28 28) u92 92),Z1781,Z1781⟩,(R u113 Z2605 113),(R (R Z4106 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1039 u92 92),(R (R Z6554 u28 28) u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2038,(R (R Z7650 u28 28) u92 92),Z2038,Z2038⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z321 u23 23),(R Z5151 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1233 87),Z6934,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u107 Z2235 107),Z3460⟩,⟨⟨Z478,(R (R Z5442 u86 86) u90 90),Z478,Z478⟩,⟨Z1605,(R Z7173 u16 16),Z1605,Z1605⟩,(R u109 (R u107 Z2420 107) 109),Z3719⟩,⟨⟨Z776,Z5768,Z776,Z776⟩,⟨Z1853,Z7414,Z1853,Z1853⟩,Z2669,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,Z4927,Z175,Z175⟩,⟨Z1105,(R Z6732 u16 16),Z1105,Z1105⟩,⟨Z2067,(R (R Z7736 u28 28) u92 92),Z2067,Z2067⟩,(R u126 Z3204 126)⟩,⟨⟨Z353,(R Z5186 u78 78),Z353,Z353⟩,⟨Z1326,Z6965,Z1326,Z1326⟩,(R u43 Z2252 43),Z3506⟩,⟨⟨(R u107 Z548 107),(R Z5493 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u64 Z1629 64),(R (R Z7249 u28 28) u92 92),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u113 Z2511 113),Z3800⟩,⟨⟨(R Z829 u78 78),(R (R Z5813 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1887,(R (R Z7448 u28 28) u92 92),Z1887,Z1887⟩,(R u113 Z2720 113),(R (R Z4500 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z968 87),Z6034,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1966,Z7534,Z1966,Z1966⟩,Z2830⟩,⟨⟨(R u65 Z226 65),(R (R Z5032 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1184 87),Z6848,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7791,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩,⟨⟨Z384,(R (R Z5281 u56 56) u120 120),Z384,Z384⟩,⟨(R u93 Z1498 93),Z7002,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2312 45),Z3618⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5639 u56 56) u90 90) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1749,(R Z7320 u16 16),Z1749,Z1749⟩,(R u113 Z2553 113),Z3887⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z6316,Z1018,Z1018⟩,⟨Z1991,Z7597,Z1991,Z1991⟩,Z2999⟩,⟨⟨Z273,(R Z5083 u78 78),Z273,Z273⟩,⟨(R u87 Z1200 87),Z6915,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2212 43),Z3395⟩,⟨⟨Z403,(R (R Z5399 u56 56) u120 120),Z403,Z403⟩,⟨Z1578,(R (R Z7097 u28 28) u92 92),Z1578,Z1578⟩,(R u109 Z2356 109),Z3679⟩,⟨⟨Z724,(R (R Z5698 u56 56) u120 120),Z724,Z724⟩,⟨(R u107 Z1815 107),(R (R (R Z7360 u16 16) u28 28) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2616 113),(R (R Z4140 u78 78) u90 90)⟩⟩,⟨⟨⟨Z139,Z4867,Z139,Z139⟩,⟨(R (R Z1068 u23 23) u29 29),Z6578,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2047,Z7655,Z2047,Z2047⟩,(R Z3076 u28 28)⟩,⟨⟨Z331,(R Z5156 u78 78),Z331,Z331⟩,⟨Z1254,Z6938,Z1254,Z1254⟩,(R u107 Z2240 107),Z3465⟩,⟨⟨(R Z507 u78 78),(R Z5451 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z7184 u16 16),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,(R Z2482 u128 128),Z3737⟩,⟨⟨Z811,(R (R Z5775 u56 56) u120 120),Z811,Z811⟩,⟨Z1862,(R (R Z7424 u28 28) u92 92),Z1862,Z1862⟩,(R Z2676 u120 120),(R Z4348 u86 86)⟩⟩,⟨⟨⟨Z183,(R Z4960 u86 86),Z183,Z183⟩,⟨Z1109,(R Z6765 u16 16),Z1109,Z1109⟩,⟨Z2080,(R (R Z7750 u28 28) u92 92),Z2080,Z2080⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z359,(R (R Z5204 u56 56) u120 120),Z359,Z359⟩,⟨Z1360,Z6973,Z1360,Z1360⟩,(R u107 Z2272 107),Z3545⟩,⟨⟨Z559,(R (R (R Z5499 u56 56) u86 86) u120 120),Z559,Z559⟩,⟨Z1653,Z7257,Z1653,Z1653⟩,(R u113 Z2516 113),Z3817⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5829,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z7454,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2756 u56 56) u62 62),Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4576 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,(R (R Z5847 u56 56) u120 120),Z894,Z894⟩,⟨(R u109 Z1925 109),Z7459,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2783 u86 86) u120 120)⟩,⟨⟨Z188,(R (R (R Z4987 u56 56) u90 90) u120 120),Z188,Z188⟩,⟨Z1114,(R (R Z6796 u28 28) u92 92),Z1114,Z1114⟩,⟨Z2090,Z7771,Z2090,Z2090⟩,(R u64 Z3218 64)⟩,⟨⟨Z369,(R Z5219 u86 86),Z369,Z369⟩,⟨Z1403,(R (R Z6982 u28 28) u92 92),Z1403,Z1403⟩,(R u107 Z2277 107),Z3566⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5594 u56 56) u90 90) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1674 u92 92) u128 128),Z7265,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u49 Z2524 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4712 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,Z6068,Z990,Z990⟩,⟨Z1973,Z7570,Z1973,Z1973⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z239 65),Z5046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1189 87),Z6853,(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2176,Z3339⟩,⟨⟨Z391,Z5302,Z391,Z391⟩,⟨(R (R u93 Z1515 93) u125 125),Z7007,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,(R u109 Z2322 109),Z3635⟩,⟨⟨(R u45 Z627 45),(R Z5646 u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1768,(R Z7334 u16 16),Z1768,Z1768⟩,(R u113 Z2558 113),Z4048⟩⟩,⟨⟨⟨Z87,(R (R (R Z4809 u56 56) u86 86) u120 120),Z87,Z87⟩,⟨Z1027,(R (R Z6454 u28 28) u92 92),Z1027,Z1027⟩,⟨Z2015,Z7602,Z2015,Z2015⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z296 u86 86),(R (R Z5117 u78 78) u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1218,(R (R (R Z6922 u16 16) u28 28) u92 92),Z1218,Z1218⟩,(R u107 Z2226 107),Z3436⟩,⟨⟨(R u65 Z449 65),(R (R Z5412 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1596 u23 23) u29 29),Z7137,(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,(R u126 (R u109 Z2363 109) 126),Z3707⟩,⟨⟨Z750,Z5754,Z750,Z750⟩,⟨Z1837,(R Z7367 u16 16),Z1837,Z1837⟩,Z2648,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z4894 u56 56) u120 120),Z159,Z159⟩,⟨Z1098,Z6587,Z1098,Z1098⟩,⟨Z2053,Z7683,Z2053,Z2053⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u87 Z336 87),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1313,(R (R Z6949 u28 28) u92 92),Z1313,Z1313⟩,(R u43 Z2245 43),Z3495⟩,⟨⟨(R u43 Z516 43),(R Z5480 u86 86),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1614 93),(R (R Z7228 u28 28) u92 92),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u49 Z2490 49),Z3760⟩,⟨⟨Z822,(R (R Z5783 u56 56) u120 120),Z822,Z822⟩,⟨Z1879,Z7430,Z1879,Z1879⟩,(R u49 Z2682 49),(R Z4452 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4636 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z5856,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1943,(R (R Z7502 u28 28) u92 92),Z1943,Z1943⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z192,Z5013,Z192,Z192⟩,⟨(R u87 Z1177 87),(R (R Z6819 u28 28) u92 92),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2098 u120 120),Z7778,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z377 u16 16),(R (R Z5254 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z6994 u28 28) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2298 45),Z3575⟩,⟨⟨Z596,(R Z5612 u90 90),Z596,Z596⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7295 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4747 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z996,Z6186,Z996,Z996⟩,⟨Z1982,(R (R Z7578 u28 28) u92 92),Z1982,Z1982⟩,Z2962⟩,⟨⟨Z251,(R (R Z5053 u56 56) u120 120),Z251,Z251⟩,⟨(R u87 Z1193 87),Z6902,(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2201,Z3375⟩,⟨⟨Z395,(R (R Z5309 u56 56) u120 120),Z395,Z395⟩,⟨Z1519,(R Z7053 u16 16),Z1519,Z1519⟩,Z2329,Z3654⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5664,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1778,(R (R (R Z7343 u16 16) u28 28) u92 92),Z1778,Z1778⟩,(R u113 Z2602 113),Z4092⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4839,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u92 92),Z6460,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2021,(R (R Z7644 u28 28) u92 92),Z2021,Z2021⟩,(R u107 Z3041 107)⟩,⟨⟨Z300,(R (R (R Z5134 u56 56) u78 78) u120 120),Z300,Z300⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z6929 u16 16),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,(R u107 Z2230 107),Z3454⟩,⟨⟨Z471,(R (R Z5437 u86 86) u90 90),Z471,Z471⟩,⟨(R u93 Z1602 93),Z7141,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u45 (R u43 Z2395 43) 45),Z3713⟩,⟨⟨Z773,(R (R Z5764 u56 56) u120 120),Z773,Z773⟩,⟨Z1849,Z7411,Z1849,Z1849⟩,Z2662,Z4214⟩⟩,⟨⟨⟨Z163,(R Z4911 u78 78),Z163,Z163⟩,⟨Z1102,(R (R Z6721 u28 28) u92 92),Z1102,Z1102⟩,⟨Z2060,(R (R Z7733 u28 28) u92 92),Z2060,Z2060⟩,(R u126 Z3201 126)⟩,⟨⟨Z344,(R Z5182 u78 78),Z344,Z344⟩,⟨Z1317,(R (R Z6961 u28 28) u92 92),Z1317,Z1317⟩,(R u43 Z2249 43),Z3501⟩,⟨⟨(R u107 Z542 107),(R Z5487 u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1618 87),Z7236,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2507 113),Z3767⟩,⟨⟨(R Z826 u78 78),(R (R Z5803 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1884,(R (R Z7444 u28 28) u92 92),Z1884,Z1884⟩,(R u113 Z2713 113),(R (R Z4497 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4678 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z959 u23 23),(R (R Z5865 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1962,(R (R Z7527 u28 28) u92 92),Z1962,Z1962⟩,Z2827⟩,⟨⟨(R u1 Z206 1),Z5018,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1181 87),(R (R Z6842 u28 28) u92 92),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7784,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3271 64)⟩,⟨⟨Z381,Z5271,Z381,Z381⟩,⟨(R u93 Z1494 93),(R (R Z6998 u28 28) u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2308 45),Z3615⟩,⟨⟨(R Z612 u92 92),(R (R (R Z5621 u56 56) u90 90) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1731,(R Z7308 u16 16),Z1731,Z1731⟩,(R u113 Z2550 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4759 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R (R Z6310 u28 28) u92 92),Z1005,Z1005⟩,⟨Z1988,(R (R Z7592 u28 28) u92 92),Z1988,Z1988⟩,(R u126 Z2984 126)⟩,⟨⟨Z263,(R (R (R Z5069 u56 56) u78 78) u120 120),Z263,Z263⟩,⟨(R u87 Z1197 87),Z6909,(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2205,Z3392⟩,⟨⟨Z399,(R (R Z5378 u56 56) u120 120),Z399,Z399⟩,⟨Z1536,(R Z7062 u16 16),Z1536,Z1536⟩,(R u45 Z2334 45),Z3672⟩,⟨⟨(R Z694 u16 16),(R (R Z5689 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1782,(R (R (R Z7355 u16 16) u28 28) u92 92),Z1782,Z1782⟩,(R u113 Z2612 113),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u92 92),(R (R Z6556 u28 28) u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2043,Z7652,Z2043,Z2043⟩,Z3047⟩,⟨⟨(R Z323 u23 23),(R Z5152 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1235 87),Z6935,(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u107 Z2236 107),Z3462⟩,⟨⟨Z489,(R Z5447 u86 86),Z489,Z489⟩,⟨(R u87 Z1606 87),(R Z7176 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3724⟩,⟨⟨Z808,(R (R Z5770 u56 56) u120 120),Z808,Z808⟩,⟨Z1856,Z7415,Z1856,Z1856⟩,Z2670,Z4296⟩⟩,⟨⟨⟨Z176,(R (R Z4933 u56 56) u120 120),Z176,Z176⟩,⟨Z1106,Z6739,Z1106,Z1106⟩,⟨Z2076,(R (R Z7737 u28 28) u92 92),Z2076,Z2076⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z354,(R (R (R Z5187 u56 56) u78 78) u120 120),Z354,Z354⟩,⟨Z1327,Z6967,Z1327,Z1327⟩,(R u107 Z2269 107),Z3517⟩,⟨⟨(R u107 Z551 107),(R Z5494 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u64 Z1634 64),(R (R Z7250 u28 28) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2512 113),Z3810⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5819 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,(R (R Z7449 u28 28) u92 92),Z1888,Z1888⟩,(R u113 Z2726 113),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4694 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z969 87),Z6052,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1967,Z7535,Z1967,Z1967⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z227 65),(R (R Z5038 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),Z6849,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3319⟩,⟨⟨Z385,(R (R Z5288 u56 56) u120 120),Z385,Z385⟩,⟨(R u93 Z1500 93),Z7003,(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨(R Z617 u92 92),(R Z5640 u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1752,(R (R (R Z7322 u16 16) u28 28) u92 92),Z1752,Z1752⟩,(R u113 Z2554 113),Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4780 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,Z6368,Z1019,Z1019⟩,⟨Z1993,Z7598,Z1993,Z1993⟩,(R u43 Z3005 43)⟩,⟨⟨Z277,(R (R (R Z5084 u56 56) u78 78) u120 120),Z277,Z277⟩,⟨Z1201,(R Z6917 u16 16),Z1201,Z1201⟩,(R u43 Z2214 43),Z3399⟩,⟨⟨Z405,Z5402,Z405,Z405⟩,⟨Z1579,Z7098,Z1579,Z1579⟩,(R u109 Z2357 109),Z3680⟩,⟨⟨(R Z746 u16 16),Z5701,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R Z7363 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),(R Z4152 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4872 u56 56) u120 120),Z141,Z141⟩,⟨(R u93 (R u87 Z1082 87) 93),Z6580,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2048,Z7656,Z2048,Z2048⟩,Z3080⟩,⟨⟨(R u87 Z332 87),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u93 Z1292 93),Z6940,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u107 Z2241 107),Z3467⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5453 u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1610 93),(R (R Z7192 u28 28) u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2483,Z3741⟩,⟨⟨Z812,Z5776,Z812,Z812⟩,⟨Z1869,Z7425,Z1869,Z1869⟩,(R Z2677 u120 120),(R Z4352 u86 86)⟩⟩,⟨⟨⟨Z184,(R Z4961 u86 86),Z184,Z184⟩,⟨Z1110,(R Z6767 u16 16),Z1110,Z1110⟩,⟨Z2082,(R (R Z7759 u28 28) u92 92),Z2082,Z2082⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z360,Z5207,Z360,Z360⟩,⟨Z1371,Z6974,Z1371,Z1371⟩,(R u107 Z2273 107),Z3546⟩,⟨⟨Z565,(R Z5502 u86 86),Z565,Z565⟩,⟨Z1654,Z7258,Z1654,Z1654⟩,(R u113 Z2518 113),Z3818⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5832 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1904 45),Z7455,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2757 u56 56),Z4572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24848 ok24848)
