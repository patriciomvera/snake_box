import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s33195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 2080612369) (lf 123154966773776) (lf 2080612369) (lf 2080612369)) (node (lf 105016045559979) (lf 1004399484933111844) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728667) (lf 9445498659048394145812) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209030) (lf 3309875) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532266470469812234) (lf 1008893184392364062) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 105015642808479) (lf 1004407183125233724) (lf 105015642808479) (lf 105015642808479)) (node (lf 8929278100447367282850) (lf 9445588739837034741796) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 3228003) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524510351) (lf 138550008840236) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772278987) (lf 801715505831755784) (lf 15772278987) (lf 15772278987)) (node (lf 1135035764260307116) (lf 8560090984400371990570) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 83417800140907063963435012) (lf 12080930868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412517) (lf 138553498501216) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 6567833600744187363340) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007273) (lf 855787288662622268) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1335431) (lf 3178773) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 102264782405656) (lf 1466531) (lf 1466531)) (node (lf 9224227824150620029098) (lf 950352991003951142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 855765298430066708) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3277117) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898341) (lf 139648580960286) (lf 33538124898341) (lf 33538124898341)) (node (lf 55531042086981) (lf 1099005867393450088) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 9445498668943998795814) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574581174406) (lf 3449251) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 100067638165556) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758931085) (lf 1098953083654373384) (lf 13758931085) (lf 13758931085)) (node (lf 140203773255855) (lf 1153014971685797930) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691241495) (lf 16912769148) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573461) (lf 950363984107126792) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 8560136003903971360780) (lf 581655) (lf 581655)) (node (lf 17114816699) (lf 8560172060188781084734) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 327708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11658617006051033448476) (lf 950362886877184042) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 8657838169) (lf 6494019616045590200356) (lf 8657838169) (lf 8657838169))) (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 954862082686615592) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302198343) (lf 9445399573259522048008) (lf 5302198343) (lf 5302198343)) (node (lf 1621353597059530792) (lf 7010609516003201613862) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3288473613) (lf 878285499884830736) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 116560447045686) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 999912930287337614) (lf 9445399575458545303564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 9445579739234849751088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893321) (lf 900799095143366672) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578646) (lf 950367282910494732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002143725928598) (lf 9445831921022773657612) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980549821))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 954865381221548060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 1044957720908464176) (lf 69823216705591) (lf 69823216705591)) (node (lf 106994141370981130044981282) (lf 9445525689442251440164) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891447050372) (lf 3539285) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61027123601455) (lf 927853678659469352) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135754527527676485877768) (lf 6936741458422261956616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 8781695105466144456742) (lf 16040943787) (lf 16040943787))) (node (node (lf 96766755176584) (lf 1597468) (lf 96766755176584) (lf 96766755176584)) (node (lf 102816619602099) (lf 116561655005256) (lf 102816619602099) (lf 102816619602099)) (node (lf 696403) (lf 7010510422517748121612) (lf 696403) (lf 696403)) (node (lf 139104664330421) (lf 9445804919216218685488) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1946329101) (lf 1134986279256391696) (lf 1946329101) (lf 1946329101)) (node (lf 1499289) (lf 950350790772703252) (lf 1499289) (lf 1499289)) (node (lf 1777817) (lf 6272631656766815633428) (lf 1777817) (lf 1777817)) (lf 9445881521099734106302)))) (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 6509813777) (lf 8265042144118633463824) (lf 6509813777) (lf 6509813777)) (node (lf 103916399648923) (lf 1004406082002976804) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956932425629850) (lf 9002803822876323872788) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370119) (lf 3522869) (lf 110511187370119) (lf 110511187370119)) (node (lf 129204361732267) (lf 6641611579735509680158) (lf 129204361732267) (lf 129204361732267)) (node (lf 860289795624386718) (lf 1071972722408276028) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7047258149) (lf 1098968476817162276) (lf 7047258149) (lf 7047258149))) (node (node (lf 113811198713999) (lf 3342697) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 100067235512366) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 7231970428395444469768) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 8560136020396645777450) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516071190675) (lf 12483584058) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299797) (lf 1004379691844468744) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406036) (lf 792710505600253964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1908953) (lf 882808886426894396) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1597579) (lf 3375385) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 116558433779736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224227823600260169882) (lf 1004406082137194534) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 1044916484390387732) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403029131) (lf 3244351) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 11543085096) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 5239505895649074839560) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 7231916401692590342182) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973581) (lf 3391869) (lf 1140973581) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 112162266251316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 9445831918823750402056) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958065) (lf 7231925414389403238448) (lf 1958065) (lf 1958065))) (node (node (lf 12282175639) (lf 954873085252239432) (lf 12282175639) (lf 12282175639)) (node (lf 12148056213) (lf 1044951121154342920) (lf 12148056213) (lf 12148056213)) (node (lf 1777863) (lf 855760900383555596) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 1098986069003206724) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 783720896249823260) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 103916399665325) (lf 116009885892650) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709958095064) (lf 765702101975515172) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 81000834017453136196747268) (lf 3359055) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 12482723880) (lf 11611185293) (lf 11611185293)) (node (lf 15503843527) (lf 6936714436824497684488) (lf 15503843527) (lf 15503843527)) (node (lf 1908965) (lf 8781496947082539794470) (lf 1908965) (lf 1908965))) (node (node (lf 5435957257) (lf 878304191582781456) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 9371954895824997842998) (lf 11879702701) (lf 11879702701)) (node (lf 44535523156041) (lf 6567779557548658819084) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 9445588746434104508464) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 972861642219094152) (lf 6346391609265000529936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282388631) (lf 950349690858405902) (lf 12282388631) (lf 12282388631)) (node (lf 6510288969) (lf 6936723447322287325198) (lf 6510288969) (lf 6510288969)) (lf 2089087))) (node (node (node (lf 10134610055) (lf 3457327) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 14227767324) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638307647519) (lf 1153037514895786032) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 9002812838871671652388) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3359067) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049810471) (lf 6641611587432091074604) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 8560054936911655288840) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925325) (lf 9445804913718660546598) (lf 1925325) (lf 1925325))) (node (node (lf 10403094675) (lf 138551552344092) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 113263388508236) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 9002758782482003574796) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 8781496953679609561138) (lf 2089207) (lf 2089207))) (node (node (lf 85837127663780156267462668) (lf 95667175669776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638710399027) (lf 846758099376635924) (lf 34638710399027) (lf 34638710399027)) (node (lf 614427) (lf 7010501419716539875348) (lf 614427) (lf 614427)) (lf 9408965512754617893054)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509764625) (lf 711652306692849688) (lf 6509764625) (lf 6509764625)) (node (lf 105015911276715) (lf 116009483239460) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389402717) (lf 801722102901522452) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187435657) (lf 3506487) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913991695816810658) (lf 100066161770526) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1144019320927797406) (lf 1153044112770859068) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1908965) (lf 9445831934216913190948) (lf 1908965) (lf 1908965))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105904807) (lf 113261375242286) (lf 105015105904807) (lf 105015105904807)) (node (lf 12248998395249496195084) (lf 9445579717244617195528) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718439) (lf 8560145027595900534826) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 13691543628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716799950764670996) (lf 1004392885984198664) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 729159) (lf 6936777489418304241676) (lf 729159) (lf 729159)) (node (lf 8389615675) (lf 1044938474622943292) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 7822320290746845429784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860085) (lf 1044951123167608870) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 6272640672762163413028) (lf 778319) (lf 778319))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 11677319208) (lf 97318390292621) (lf 97318390292621)) (node (lf 125908377247941) (lf 7010393326728413020168) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 9445525690541763067942) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 3506557) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 6567680478356856487948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753462165680) (lf 9002812845468741419056) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 12282224791) (lf 1135030264486920288) (lf 12282224791) (lf 12282224791)) (node (lf 134702322458773) (lf 950340894631034892) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023635) (lf 9002893890470824935436) (lf 2023635) (lf 2023635)) (node (lf 14020102025499227422780) (lf 1153052355081388112) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 954857684640038940) (lf 100617059360903) (lf 100617059360903)) (node (lf 103916332548268) (lf 1153037514493132842) (lf 103916332548268) (lf 103916332548268)) (node (lf 843877) (lf 6567833613938326896676) (lf 843877) (lf 843877))) (node (node (lf 112711552835723) (lf 3490127) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349415) (lf 14227767336) (lf 26941189349415) (lf 26941189349415)) (node (lf 1646665) (lf 9445471630853560107016) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 855775194034716710) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 878301993096364056) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 116560715481146) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 738667310071709708) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662517) (lf 9445615768031868780592) (lf 16443662517) (lf 16443662517))) (node (node (lf 3959676955) (lf 9371657637358869921808) (lf 3959676955) (lf 3959676955)) (node (lf 16577454263) (lf 950362884998135822) (lf 16577454263) (lf 16577454263)) (node (lf 14564368585) (lf 7010555459613533536270) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186097745982))) (node (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 918844280247222300) (lf 57727649128485) (lf 57727649128485)) (node (lf 11732412989545260630046) (lf 846774592856358962) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892547) (lf 846766895268331556) (lf 1892547) (lf 1892547))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 6863008545114027376684) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044945627757707400) (lf 6936768480020026228744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2072805) (lf 7010555475006696325162) (lf 2072805) (lf 2072805))) (node (node (lf 7748434236364146507923) (lf 1335336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 139651667968076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 6936741460621285212172) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8560172053591711318066) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 98965710602256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064487963) (lf 1044951121959649300) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810643) (lf 9002749779680795328532) (lf 1810643) (lf 1810643)) (lf 17249067261)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 94568200896536) (lf 417827) (lf 417827)) (node (lf 138001528610987) (lf 1071972720797663268) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 846758099175309332) (lf 6241820701) (lf 6241820701))) (node (node (lf 900803497552822404) (lf 3440955) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 113260301500446) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 1098994320306765886) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 7010528451209908797478) (lf 1876165) (lf 1876165))) (node (node (lf 6420178585566483398790) (lf 3277173) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458746027) (lf 139649654702126) (lf 131404458746027) (lf 131404458746027)) (node (lf 13758980293) (lf 8781505937789120135176) (lf 13758980293) (lf 13758980293)) (node (lf 17114718383) (lf 8560172049193664806954) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087049461892) (lf 14228414548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16443154611) (lf 1004399483054063624) (lf 16443154611) (lf 16443154611)) (node (lf 974931) (lf 9445534683447366664204) (lf 974931) (lf 974931)) (node (lf 16980599019) (lf 9445777904215524180028) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 2483134469) (lf 2483134469)) (node (lf 810742502000967812) (lf 10603446300) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 33538661785629) (lf 1153044111294464038) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 747687703466000420) (lf 1827023) (lf 1827023))) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 12684992683) (lf 1144009971319816232) (lf 12684992683) (lf 12684992683)) (node (lf 8412634141899923931268) (lf 6936615357632695353352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 801731998506172454) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398543) (lf 3441023) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941055115281) (lf 102266795671606) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644899552838074382) (lf 6493920523659648335884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 846773492338098224) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677893641) (lf 9297843639466133225488) (lf 1677893641) (lf 1677893641)) (node (lf 34638307680279) (lf 950356287794053132) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826967) (lf 1098955282677628940) (lf 1826967) (lf 1826967)) (lf 17249050869))) (node (node (node (lf 1105927) (lf 3162411) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 12080021532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 138551150149804) (lf 1004407182319927344) (lf 138551150149804) (lf 138551150149804)) (node (lf 876647) (lf 792723699739787300) (lf 876647) (lf 876647))) (node (node (lf 774698310208405636) (lf 3391829) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 918844280247222312) (lf 34637904994343) (lf 34637904994343)) (node (lf 57730333810761) (lf 8560036922513145774088) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925323) (lf 9002893904764476096550) (lf 1925323) (lf 1925323))) (node (node (lf 79724123619464) (lf 107214866432028) (lf 79724123619464) (lf 79724123619464)) (node (lf 92487031319406406334308386) (lf 9298167921729048674362) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395921) (lf 9445471633052583362572) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549813) (lf 1153018270220681264) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627475) (lf 900799095143464976) (lf 12550627475) (lf 12550627475)) (node (lf 105015642742935) (lf 1044951121556996110) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843417) (lf 8560136005003482988558) (lf 1843417) (lf 1843417)) (lf 141304358985919))) (node (node (node (lf 40133852274697) (lf 3162419) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747504683) (lf 810734797835272222) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551866551) (lf 1044957721042681906) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925283) (lf 9445579732637779984420) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3473761) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122137102) (lf 112161729380396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302231115) (lf 8560081958509419560968) (lf 5302231115) (lf 5302231115)) (node (lf 2072749) (lf 9002803834970951778346) (lf 2072749) (lf 2072749))) (node (node (lf 46731190542357) (lf 878301994572759086) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 139651802185806) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726246480931749908) (lf 8560054939110678544396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105591) (lf 8781695112063214223410) (lf 2105591) (lf 2105591))) (node (node (lf 999903581552459918) (lf 109960827043856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 67624193450035) (lf 1004393987374891044) (lf 67624193450035) (lf 67624193450035)) (node (lf 2056415) (lf 9445480644649884631060) (lf 2056415) (lf 2056415)) (lf 2105597))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 6509813789) (lf 138548129792016) (lf 6509813789) (lf 6509813789)) (node (lf 105016045559963) (lf 950357388916310052) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056395) (lf 6567833605142233874452) (lf 2056395) (lf 2056395))) (node (node (lf 79791760605869320014209028) (lf 3326259) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90068884532267569981440010) (lf 1144001175226744862) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200551833775) (lf 950367286131720252) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 882795692287361060) (lf 1876069) (lf 1876069))) (node (node (lf 113809185431687) (lf 3178857) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403519221931) (lf 139649520484396) (lf 131403519221931) (lf 131403519221931)) (node (lf 13893197963) (lf 8560090965708674318344) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 7010609518202224869418) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 13087703092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 139653010145376) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 6936768482219049484300) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007257) (lf 8560145037491505184828) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029082) (lf 1004399485067329574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305037) (lf 9002866873271107174420) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885787659) (lf 3309885) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 9371873817837565493278) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 1153049062921994344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6567833615037838524454) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 102266661453876) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 1152996279988125704) (lf 14832738445) (lf 14832738445)) (node (lf 9372022478413690945710) (lf 9003056036550084984874) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893331) (lf 16913031292) (lf 10268893331) (lf 10268893331)) (node (lf 12685058213) (lf 950367282642059272) (lf 12685058213) (lf 12685058213)) (node (lf 974871) (lf 8781496932788888633356) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 1044939574134571070) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 112155286634524) (lf 1368103) (lf 1368103)) (node (lf 11658900734477227950124) (lf 1004406082405629994) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8657838161) (lf 6567806592340562624548) (lf 8657838161) (lf 8657838161))) (node (node (lf 80999653353768227677749252) (lf 3440973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685025453) (lf 12214255656) (lf 12685025453) (lf 12685025453)) (node (lf 13893181639) (lf 6125057697579801018376) (lf 13893181639) (lf 13893181639)) (node (lf 1621353596925313064) (lf 7231970444888118886438) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5435957261) (lf 107212047613968) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842846736) (lf 123157516910646) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1071978770998050958) (lf 6125057699778824273932) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 855780691592855600) (lf 2007157) (lf 2007157))) (node (node (lf 10268876937) (lf 918813493921284112) (lf 10268876937) (lf 10268876937)) (node (lf 11437512784544503480342) (lf 1098994316951322636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 6272631653468280750094) (lf 6510288981) (lf 6510288981)) (lf 139104664395965))) (node (node (node (lf 10134560903) (lf 3326251) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 13422362652) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576082975) (lf 1071979318672736304) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 6936777502612443775012) (lf 1892581) (lf 1892581))) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026184060943) (lf 954875276826345512) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485861384) (lf 7010528434717234380808) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250155) (lf 9003056034351061729318) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 116559171977244) (lf 1204243) (lf 1204243)) (node (lf 102816485367955) (lf 123158724870216) (lf 102816485367955) (lf 102816485367955)) (node (lf 1745107) (lf 7231871351402665394188) (lf 1745107) (lf 1745107)) (node (lf 9298262528114529304756) (lf 9445831940813982957616) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 4093878293) (lf 1143993478645350416) (lf 4093878293) (lf 4093878293)) (node (lf 1482905) (lf 950352989795991572) (lf 1482905) (lf 1482905)) (node (lf 761931) (lf 6493992585651732906004) (lf 761931) (lf 761931)) (lf 9445881521099733975230)))) (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 1946361873) (lf 9371846788543219826704) (lf 1946361873) (lf 1946361873)) (node (lf 138001394393267) (lf 950363985986175012) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 9445525680646158417940) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432581) (lf 3359031) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082649227) (lf 95668115193886) (lf 102816082649227) (lf 102816082649227)) (node (lf 1144019321196298414) (lf 1098994320172548156) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7852564549) (lf 1153011673150914596) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3162479) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155279) (lf 102266258800686) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 846751502105542664) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718443) (lf 8781496949281563050026) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 950337595827666952) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 8560081960708442816524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153056760913527000) (lf 8560172059089269456956) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 123155503644696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548349) (lf 950363986120392742) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1098959680724140052) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350157) (lf 1144008871808172072) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713432342661) (lf 6272523563778688778248) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 792724799251415078) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854093) (lf 3416479) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 113261777895476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556295) (lf 6051171644292049518604) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105577) (lf 801737496064311344) (lf 2105577) (lf 2105577))) (node (node (lf 10671546515) (lf 1135017070347386952) (lf 10671546515) (lf 10671546515)) (node (lf 16443154597) (lf 1044957718224109576) (lf 16443154597) (lf 16443154597)) (node (lf 2023641) (lf 9445588726642895208460) (lf 2023641) (lf 2023641)) (node (lf 70926889558077) (lf 1153029265336959044) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 810742494416699420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139100906021045) (lf 1044951123436044330) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564942040) (lf 8560054952304818077732) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017453136398098436) (lf 3408207) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12684992653) (lf 13422362664) (lf 12684992653) (lf 12684992653)) (node (lf 13893165191) (lf 738665111048454152) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 9002857875967457067046) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 10939924496) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702673) (lf 109963645616186) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 6936714439023520940044) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434676543674628493180980) (lf 882802289357127728) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269787) (lf 6420178585559972954128) (lf 1269787) (lf 1269787)) (node (lf 16577388723) (lf 950350790370050062) (lf 16577388723) (lf 16577388723)) (node (lf 6510288921) (lf 6936741461720796839950) (lf 6510288921) (lf 6510288921)) (lf 70927023726655))) (node (node (node (lf 11208351879) (lf 3506479) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 15033171996) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216672815) (lf 1153044111965552688) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876131) (lf 9445534696641506197540) (lf 1876131) (lf 1876131))) (node (node (lf 43433863536651) (lf 3391835) (lf 43433863536651) (lf 43433863536651)) (node (lf 34637770743823) (lf 95669054717996) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595131529) (lf 8781415865796572561416) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925293) (lf 9445831935316424818726) (lf 1925293) (lf 1925293))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 116561923440716) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 9445480640251838119948) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 9002857882564526833714) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 8264925050528321617936) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 950362885400789012) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 7231862348601457147924) (lf 1007643) (lf 1007643)) (lf 2105473)))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 105015911276699) (lf 122606553006116) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321693) (lf 9002812830075578630164) (lf 6510321693) (lf 6510321693))) (node (node (lf 684626317392527492) (lf 3522871) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633859947400709554314) (lf 102265185058846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9371806279240076607646) (lf 1044951124778221630) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15638241477) (lf 6494019617145101828134) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3309935) (lf 113810124955783) (lf 113810124955783)) (node (lf 96218744414351) (lf 116559910174766) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052440094493458444) (lf 7231979435594699227144) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040911055) (lf 9002866885365735079978) (lf 16040911055) (lf 16040911055))) (node (node (lf 954846693886673028) (lf 13691805772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685058227) (lf 950350789967396872) (lf 12685058227) (lf 12685058227)) (node (lf 974937) (lf 801717704855011340) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 1071960072789819452) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 8265042148516679974936) (lf 99517413499013) (lf 99517413499013)) (node (lf 33539064438813) (lf 1044957720237375526) (lf 33539064438813) (lf 33539064438813)) (node (lf 1040479) (lf 6494001601647080685604) (lf 1040479) (lf 1040479))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 11879686315) (lf 927837185984806952) (lf 11879686315) (lf 11879686315)) (node (lf 117111747289221) (lf 630578719991365640) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 6936777503711955402790) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365801) (lf 139650057355316) (lf 26941189365801) (lf 26941189365801)) (node (lf 100948774286038799349235726) (lf 6936615359831718608908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 9445534703238575964208) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 684626310882066448) (lf 12282159239) (lf 12282159239)) (node (lf 9002857884217955877012) (lf 950349690724188172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728663) (lf 9445615748240659480588) (lf 1728663) (lf 1728663)) (node (lf 14020088513050675216444) (lf 1153055653616320592) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 1144008871808172060) (lf 127005875364007) (lf 127005875364007)) (node (lf 1135011022429913260) (lf 1004400585250062384) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 876645) (lf 6936768495413189017636) (lf 876645) (lf 876645))) (node (node (lf 95117487743109) (lf 3539279) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637904994347) (lf 15033172008) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729796874309) (lf 6494001586253917896712) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 9445588740936546369574) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316511015049) (lf 10939990040) (lf 97316511015049) (lf 97316511015049)) (node (lf 32439284441139) (lf 123157785346106) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412305) (lf 8560027917512914272268) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576181) (lf 1044931877553176624) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671579283) (lf 774698303698042896) (lf 10671579283) (lf 10671579283)) (node (lf 12282290327) (lf 950363984509779982) (lf 12282290327) (lf 12282290327)) (node (lf 1777877) (lf 6936777490517815869454) (lf 1777877) (lf 1777877)) (lf 115457138711701987074490430))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 954875276826345500) (lf 57727112224777) (lf 57727112224777)) (node (lf 11732696719070832476190) (lf 950363986925699122) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1892515) (lf 8560136017098110894116) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61027123585063) (lf 100067101294636) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262138234951729288) (lf 7010555456314998652936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876173) (lf 7231916403891613597738) (lf 1876173) (lf 1876173))) (node (node (lf 1220629) (lf 1597480) (lf 1220629) (lf 1220629)) (node (lf 8929061900174174208146) (lf 116562057658446) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632900) (lf 7010528436916257636364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 1044932977064804402) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 100065222246416) (lf 105014031999119) (lf 105014031999119)) (node (lf 67624059232307) (lf 1071972719723921428) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810635) (lf 9445471637450629873684) (lf 1810635) (lf 1810635)) (lf 2105599)))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 95667712540696) (lf 1351843) (lf 1351843)) (node (lf 102816351084699) (lf 1098994318561935396) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 8560136008302017871892) (lf 8389369933) (lf 8389369933))) (node (node (lf 900803498022609030) (lf 3506491) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131685) (lf 116558836432926) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 1044951125180874820) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 765703201487142950) (lf 1876133) (lf 1876133))) (node (node (lf 7600770206283894702214) (lf 3309941) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403384971407) (lf 7600959373956556062766) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 882780299124572168) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 9445615764733333897258) (lf 16040714415) (lf 16040714415))) (node (node (lf 954862087250813060) (lf 14228676692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996995733) (lf 950357387037261832) (lf 103915996995733) (lf 103915996995733)) (node (lf 679959) (lf 7010609501709550452748) (lf 679959) (lf 679959)) (node (lf 16980598971) (lf 9445804925813288452156) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049378) (lf 95660598951964) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 68723570810925) (lf 950356289807319082) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089183) (lf 8560036937906308562980) (lf 2089183) (lf 2089183))) (node (node (lf 24740957921293) (lf 3408201) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234445) (lf 837768490630152232) (lf 11611234445) (lf 11611234445)) (node (lf 8412670170696942895236) (lf 639585919246123016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 8560090982201348735014) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 3473791) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 109963377180726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 113813078204559) (lf 6936642381429482881036) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 8560136023695180660784) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 9371630615761105649680) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 65425170161715) (lf 1004399483322499084) (lf 65425170161715) (lf 65425170161715)) (node (lf 2023623) (lf 1152998479011381260) (lf 2023623) (lf 2023623)) (lf 141304224719037))) (node (node (node (lf 1006706695) (lf 3195179) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652258) (lf 837769590141796380) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1564735) (lf 950367285326413872) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 8560081973902582349860) (lf 942183) (lf 942183))) (node (node (lf 918813498284261508) (lf 3424597) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 927851479636181032) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 8781397851398063046664) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925291) (lf 1044926379995037734) (lf 1925291) (lf 1925291))) (node (node (lf 792713258540826760) (lf 286748) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 92487031301390908245950482) (lf 9371954898024021098554) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 6494001588452941152268) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547861) (lf 9003056039848619868208) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627467) (lf 918813493921382416) (lf 12550627467) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 1071972719321268238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 8781496933888400261134) (lf 15101272217) (lf 15101272217)) (lf 140204578824383))) (node (node (node (lf 40134926016521) (lf 3195187) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 819741997224230942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105015911243935) (lf 1071972721737187378) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990851) (lf 7231979450987862016036) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 3490145) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943849737030778894) (lf 113261241024556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893214411) (lf 8781442887394336833544) (lf 13893214411) (lf 13893214411)) (node (lf 1679533) (lf 9445525692740786323498) (lf 1679533) (lf 1679533))) (node (node (lf 46730922074117) (lf 11678277678) (lf 46730922074117) (lf 46730922074117)) (node (lf 33538661834773) (lf 123159530176596) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307415701) (lf 8781415867995595816972) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023657) (lf 9003056040948131495986) (lf 2023657) (lf 2023657))) (node (node (lf 999903581552427150) (lf 112159850332176) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 94905178124558541550665754) (lf 950352990869733412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826971) (lf 6494019607249497178132) (lf 1826971) (lf 1826971)) (lf 17249050849))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 2080579601) (lf 139647641436176) (lf 2080579601) (lf 2080579601)) (node (lf 138001528627387) (lf 846766895469658148) (lf 138001528627387) (lf 138001528627387)) (node (lf 1663131) (lf 6936768486617095995412) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 3424565) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816082665643) (lf 6641602572536254922782) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551833759) (lf 116011093852220) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852597349) (lf 1044925280483409956) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 3211625) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155303) (lf 98967723868206) (lf 105015240155303) (lf 105015240155303)) (node (lf 8634004080183119200394) (lf 9445534681248343408648) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 7231970447087142141994) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83418980840616371454885892) (lf 12215148598) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 139654889193596) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406084) (lf 7010555458514021908492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105577) (lf 9002866895261339729980) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 112160387203096) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150619963546) (lf 950357389050527782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 882786896194338836) (lf 16980386013) (lf 16980386013))) (node (node (lf 2885804043) (lf 3162431) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 9371900839435329765406) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681115941660810297348) (lf 1099009165123027054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 6936768496512700645414) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 8264979113515059462196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990904631520952460) (lf 8781695088973470040072) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958121) (lf 9003083058147849257002) (lf 1958121) (lf 1958121))) (node (node (lf 10671562903) (lf 17046986878) (lf 10671562903) (lf 10671562903)) (node (lf 12685058197) (lf 116007604191240) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038938879508502) (lf 9002857861673805905932) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846250171) (lf 1098982770468323390) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 116553870016540) (lf 30239724216359) (lf 30239724216359)) (node (lf 95509714816837451367415836) (lf 950363986388828202) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 106390194929471084095537232) (lf 6936741473815424745508) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686285) (lf 927841584031383592) (lf 11879686285) (lf 11879686285)) (node (lf 15503794375) (lf 6272631650169745866760) (lf 15503794375) (lf 15503794375)) (node (lf 1908967) (lf 846767994779959334) (lf 1908967) (lf 1908967))) (node (node (lf 44533509398541) (lf 878288798419763216) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369121227708629008) (lf 138550679928886) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1071978770998018190) (lf 6272631652368769122316) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329169461) (lf 8781505959779352690736) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14563877013) (lf 1008885487810871312) (lf 14563877013) (lf 14563877013)) (node (lf 12819292339) (lf 1153044109549633548) (lf 12819292339) (lf 12819292339)) (node (lf 5973385289) (lf 6936714440123032567822) (lf 5973385289) (lf 5973385289)) (lf 16980353213))) (node (node (node (lf 11208302727) (lf 3457325) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 13690830876) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705583) (lf 1098994319367241776) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925349) (lf 7010564478907416199204) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 34637770743847) (lf 1008918473160097832) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595147973) (lf 7231889363602151653384) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 9445777892120896274470) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 116561319460892) (lf 3422724115) (lf 3422724115)) (node (lf 133603213615283) (lf 138551887888456) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728707) (lf 747674509326467084) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 7010609522600271380530) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093878285) (lf 94567664025616) (lf 4093878285) (lf 4093878285)) (node (lf 12215287960) (lf 950356288330924052) (lf 12215287960) (lf 12215287960)) (node (lf 1007699) (lf 6567779561946705330196) (lf 1007699) (lf 1007699)) (lf 9445881521099197104318)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 6509797401) (lf 9371873810140984098832) (lf 6509797401) (lf 6509797401)) (node (lf 103916399583387) (lf 1004407181514620964) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 6936777493816350752788) (lf 6510321749) (lf 6510321749))) (node (node (lf 110510650499205) (lf 3408183) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167055019) (lf 8264925058224903012382) (lf 129205167055019) (lf 129205167055019)) (node (lf 1144019321196298398) (lf 1153024867290472508) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564517) (lf 8781695104366632828964) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124955787) (lf 3211631) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458762415) (lf 109962840309806) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249052440094493458500) (lf 8560136001704948105224) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943823) (lf 9002857878166480322602) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136283283) (lf 13423108168) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716799950764785700) (lf 950340894362599432) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9003002017000365523092) (lf 9002803818478277361676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 8781532987974186729532) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 950367284655325222) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471756) (lf 1153002877057892372) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 810743593928343592) (lf 33538124849165) (lf 33538124849165)) (node (lf 125908377215173) (lf 6493884492663606050824) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 8560081975002093977638) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 3441021) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 116560312827956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556239) (lf 6272532573176966791180) (lf 61028197556239) (lf 61028197556239)) (node (lf 1908913) (lf 8560090987698906873904) (lf 1908913) (lf 1908913))) (node (node (lf 12282159251) (lf 1008919577168183374) (lf 12282159251) (lf 12282159251)) (node (lf 16443154581) (lf 1071972718918615048) (lf 16443154581) (lf 16443154581)) (node (lf 1777815) (lf 882782498147827724) (lf 1777815) (lf 1777815)) (node (lf 14020102025499227619420) (lf 9003056050843736145988) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 819749693805658140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139100906021037) (lf 1071972721200316458) (lf 139100906021037) (lf 139100906021037)) (node (lf 140752589668572) (lf 8781415881189735350308) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95117487743115) (lf 3440975) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 13690830888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15503777927) (lf 8560027915313891016712) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 9445579733737291612198) (lf 15638241481) (lf 15638241481))) (node (node (lf 5436219409) (lf 13087408144) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 112162668904506) (lf 11879686289) (lf 11879686289)) (node (lf 44535523155985) (lf 7010501415318493364236) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980549875) (lf 8560172052492199690288) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080612379) (lf 6715326490739862650896) (lf 2080612379) (lf 2080612379)) (node (lf 12819292327) (lf 950352989393338382) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 8560054940210190172174) (lf 5973286937) (lf 5973286937)) (lf 115457138711704186634747998))) (node (node (node (lf 13355835527) (lf 3522863) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 16912449564) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672799) (lf 846774592051052594) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 7010609514903689986084) (lf 1925351) (lf 1925351))) (node (node (lf 43433863536647) (lf 3440987) (lf 43433863536647) (lf 43433863536647)) (node (lf 61027123585067) (lf 9371729710346070769708) (lf 61027123585067) (lf 61027123585067)) (node (lf 1044953874296258756) (lf 9445498652451324379144) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16980467885) (lf 6567833617236861780010) (lf 16980467885) (lf 16980467885))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 123158993305676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610133) (lf 6494019602851450667020) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023607) (lf 9445579740334361378866) (lf 2023607) (lf 2023607))) (node (node (lf 2080595983) (lf 9297942718657935556624) (lf 2080595983) (lf 2080595983)) (node (lf 34638710399003) (lf 950363984912433172) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608356753915930) (lf 738671708118220820) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023841377)))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 10200875032) (lf 319523) (lf 319523)) (node (lf 138001528610995) (lf 1044951123033391140) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241820749) (lf 9445534687845413175316) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379382255801213173892) (lf 3359035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913990596238000266) (lf 109961766567966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 565315) (lf 1044957721847988286) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 6567806593440074252326) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198697607) (lf 3342703) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403384971431) (lf 123156980039726) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052438445024641036) (lf 855758701360300040) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911023) (lf 9445588743135569625130) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087250813074) (lf 13825761358) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12148170917) (lf 950352988990685192) (lf 12148170917) (lf 12148170917)) (node (lf 729111) (lf 8560090967907697573900) (lf 729111) (lf 729111)) (node (lf 17114833147) (lf 1153024867290447932) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 774706000279355420) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860077) (lf 1098994318696153126) (lf 68723570860077) (lf 68723570860077)) (node (lf 778271) (lf 6936723459416915230756) (lf 778271) (lf 778271))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 11611234469) (lf 1008901980485435432) (lf 11611234469) (lf 11611234469)) (node (lf 8412670172896167502018) (lf 8781280757807751200776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 7010564480006927826982) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 26941189365777) (lf 7822338320538517733428) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929465358) (lf 6051198665889813790732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 7010609521500759752752) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 83572547584016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1004392886252634124) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 1044912086343876620) (lf 1827015) (lf 1827015)) (node (lf 16980599029) (lf 9003083092232709718120) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427527) (lf 11677319196) (lf 127005338427527) (lf 127005338427527)) (node (lf 138551150198964) (lf 950362887279837232) (lf 138551150198964) (lf 138551150198964)) (node (lf 942181) (lf 7010555471708161441828) (lf 942181) (lf 942181))) (node (node (lf 112709673787525) (lf 3293521) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189349391) (lf 16912449576) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120437257) (lf 6936723444023752441864) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958123) (lf 882796791798988838) (lf 1958123) (lf 1958123))) (node (node (lf 97316510998665) (lf 13087473688) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439150206995) (lf 138550948364346) (lf 32439150206995) (lf 32439150206995)) (node (lf 53331750395977) (lf 8781388846397831544844) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549861) (lf 1071953475720052784) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671579275) (lf 783705503087001616) (lf 10671579275) (lf 10671579275)) (node (lf 16577388711) (lf 950367283044712462) (lf 16577388711) (lf 16577388711)) (node (lf 14564368537) (lf 7231970431693979353102) (lf 14564368537) (lf 14564368537)) (lf 115457101795695841518534718))) (node (node (node (lf 1122313) (lf 3309873) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 1008922871206674460) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309487) (lf 116010422763570) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990891) (lf 8781496945983028166692) (lf 1990891) (lf 1990891))) (node (node (lf 81605370723245044590043146) (lf 3408225) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 61026049777679) (lf 102266124582956) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 7231916385199915925512) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1876141) (lf 792726998274670634) (lf 1876141) (lf 1876141))) (node (node (lf 46730922074131) (lf 11544059948) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061901273685835922) (lf 123159127523406) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 7231889365801174908940) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 1098976173398556722) (lf 17114783927) (lf 17114783927))) (node (node (lf 999886538786652302) (lf 9371765723749927010320) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576115755) (lf 1098994317488193556) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 6936723450620822208532) (lf 2056413) (lf 2056413)) (lf 17249067233)))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 98966247473176) (lf 1368227) (lf 1368227)) (node (lf 138001260109995) (lf 1153037514090479652) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 9002857866071852417044) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803498022609028) (lf 3178813) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538393350187) (lf 123155906297886) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 134155384815696) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 8560054953404329705510) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 8265042160611307880494) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980237) (lf 1044909887320621064) (lf 13758980237) (lf 13758980237)) (node (lf 140203773485231) (lf 1044928579018293290) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 134702859460787) (lf 950362884595482632) (lf 134702859460787) (lf 134702859460787)) (node (lf 778311) (lf 7231970430594467725324) (lf 778311) (lf 778311)) (node (lf 17114816755) (lf 9445831947411052724284) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 98959536488476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 68723570810909) (lf 1004399485335765034) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826975) (lf 8781397866791225835556) (lf 1826975) (lf 1826975))) (node (node (lf 42333143965709) (lf 3424585) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 12080021544) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 6051198663690790535176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059760168) (lf 8781451911086266007590) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 26939175837705) (lf 3506559) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227842879528) (lf 112162400469046) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 131405532684431) (lf 7010429357724455305228) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 8781496952580097933360) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 79167521783824) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437260579116744491030) (lf 950362884863918092) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1630359) (lf 9003056020057410568204) (lf 1630359) (lf 1630359)) (lf 17249050813))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583015338118) (lf 12214255644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 34638576148527) (lf 96762593935408) (lf 34638576148527) (lf 34638576148527)) (node (lf 942187) (lf 8781442902787499622436) (lf 942187) (lf 942187))) (node (node (lf 7527046280383705464964) (lf 3473749) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060967) (lf 954873077803057192) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485877828) (lf 9445480638052814864392) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846282987) (lf 1098969576328790054) (lf 16846282987) (lf 16846282987))) (node (node (lf 96766755192972) (lf 1335324) (lf 96766755192972) (lf 96766755192972)) (node (lf 92487031319405306755432466) (lf 112163608428616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396576851988690042896) (lf 6567788564747913576460) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443547829) (lf 9445777897618454413360) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402512576650) (lf 927820693310341136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12282405017) (lf 1098994317085540366) (lf 12282405017) (lf 12282405017)) (node (lf 1777865) (lf 9445579720543152078862) (lf 1777865) (lf 1777865)) (lf 140204310388927))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267570048622626) (lf 10603528222) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551866543) (lf 1098994319501459506) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990819) (lf 855774094523088932) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431691) (lf 3514795) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524510375) (lf 116559775957036) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 9002803816279254106120) (lf 15772262603) (lf 15772262603)) (node (lf 16980418733) (lf 6936777505910978658346) (lf 16980418733) (lf 16980418733))) (node (node (lf 46732801155093) (lf 13087653934) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299827) (lf 138552693194836) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771093) (lf 9002776796880513089548) (lf 134704738771093) (lf 134704738771093)) (node (lf 2105589) (lf 9445831941913494585394) (lf 2105589) (lf 2105589))) (node (node (lf 8191210140077751713934) (lf 113259361976336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550600218) (lf 1004396186398179364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728715) (lf 6936741465019331723284) (lf 1728715) (lf 1728715)) (lf 2105569))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 6509813785) (lf 7527172381168909221904) (lf 6509813785) (lf 6509813785)) (node (lf 103916399648939) (lf 950362886474530852) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 792714903646765076) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499207) (lf 3506485) (lf 110510650499207) (lf 110510650499207)) (node (lf 96218878664843) (lf 94568603549726) (lf 96218878664843) (lf 96218878664843)) (node (lf 140200551768223) (lf 1044951124644003900) (lf 140200551768223) (lf 140200551768223)) (node (lf 7047258181) (lf 1071946878650286116) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124972175) (lf 3309929) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 7822230230848925761582) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 7010609499510527197192) (lf 1679437) (lf 1679437)) (node (lf 13503584176538450182190) (lf 846770193803214890) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 83418980840616371656237060) (lf 13087719478) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325524299813) (lf 116009483362340) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 7231916387398939181068) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105561) (lf 9445588753031174275132) (lf 2105561) (lf 2105561)))) (node (node (node (lf 1335435) (lf 3293461) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 113259898847256) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224218816401005428890) (lf 950362886608748582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 9445615752638705991700) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3211583) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 9371954882630858309662) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115943859833552900) (lf 1153052361456877678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 7010555472807673069606) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3375485) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 9003056017858387312648) (lf 1695823) (lf 1695823)) (node (lf 2105583) (lf 6936777509209513541680) (lf 2105583) (lf 2105583))) (node (node (lf 10268893319) (lf 17047249022) (lf 10268893319) (lf 10268893319)) (node (lf 16443220149) (lf 122604673957896) (lf 16443220149) (lf 16443220149)) (node (lf 1777875) (lf 9445579719443640451084) (lf 1777875) (lf 1777875)) (node (lf 9372081034555501134010) (lf 9003083069142965534782) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 139646432772124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11658900734476825231388) (lf 950367284923760682) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1153045214564942040) (lf 7010528450110397169700) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992677) (lf 1144014369366392872) (lf 12684992677) (lf 12684992677)) (node (lf 13490512007) (lf 6493992579054663139336) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 8560136018197622521894) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473609) (lf 89619861667856) (lf 3288473609) (lf 3288473609)) (node (lf 97318524526737) (lf 139650191573046) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781650092016033906830) (lf 6493992581253686394892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 9002866888664269963312) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14563877001) (lf 711647908646338576) (lf 14563877001) (lf 14563877001)) (node (lf 12282388647) (lf 950340894765252622) (lf 12282388647) (lf 12282388647)) (node (lf 5973385241) (lf 9445471634152094990350) (lf 5973385241) (lf 5973385241)) (lf 9445872513900345000124))) (node (node (node (lf 13355786375) (lf 3440943) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 13825064988) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705567) (lf 1099000916437008432) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 801730898994544676) (lf 1990885) (lf 1990885))) (node (node (lf 43431850270727) (lf 3424599) (lf 43431850270727) (lf 43431850270727)) (node (lf 25841409253391) (lf 1144027563506122792) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 765686708812726280) (lf 110514274869385) (lf 110514274869385)) (node (lf 2072811) (lf 9003083055948826001446) (lf 2072811) (lf 2072811))) (node (node (lf 10134659219) (lf 123158389325852) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 139651399532616) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 8560036924712169029644) (lf 1990867) (lf 1990867)) (node (lf 2023667) (lf 8560136024794692288562) (lf 2023667) (lf 2023667))) (node (node (lf 33537050976269) (lf 6715398548333900709904) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 950357387842568212) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 6936714443421567451156) (lf 1007691) (lf 1007691)) (lf 9445881518900173848766)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 6509797393) (lf 10200776728) (lf 6509797393) (lf 6509797393)) (node (lf 138001394393259) (lf 950367284521107492) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321741) (lf 7010564470111323176980) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370117) (lf 3424567) (lf 110511187370117) (lf 110511187370117)) (node (lf 6862972516324592599178) (lf 98966650126366) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1144019321196232862) (lf 1153037515701092412) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6778560549) (lf 9445804912619148918820) (lf 6778560549) (lf 6778560549))) (node (node (lf 113811198697611) (lf 3244399) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221903) (lf 112161863598126) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 8781496930589865377800) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 9445579735936314867754) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235077) (lf 13423370312) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716799950764785684) (lf 950349690455752712) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 729171) (lf 9445525676248111906828) (lf 729171) (lf 729171)) (node (lf 8523849851) (lf 9445615774628938547260) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 139648178307096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 33539064504349) (lf 116009617457190) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 9445831925420820168724) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 11068316686594672459788) (lf 819750793317302312) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 117111478853765) (lf 6936606350433440595976) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 9002803832771928522790) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973577) (lf 3473789) (lf 1140973577) (lf 1140973577)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 6493893502061884063756) (lf 61028197523471) (lf 61028197523471)) (node (lf 2105521) (lf 8781451916583824146480) (lf 2105521) (lf 2105521))) (node (node (lf 10671546503) (lf 1008922877850550356) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460757) (lf 1098994316682887176) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728711) (lf 8781532961585907662860) (lf 1728711) (lf 1728711)) (node (lf 114852675792889672658288700) (lf 1099005860212703312) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 11543085084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100905971885) (lf 1098994318964588586) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752589668568) (lf 9445498667844487168036) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 112709673787531) (lf 3457359) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 13825065000) (lf 1433647) (lf 1433647)) (node (lf 8486430125394151096454) (lf 8781388844198808289288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908937) (lf 7231979452087373643814) (lf 1908937) (lf 1908937))) (node (node (lf 79724190736521) (lf 878297595049787416) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318457409680) (lf 113262180548666) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750412361) (lf 7231862344203410636812) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662549) (lf 9002893910262034235440) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959660571) (lf 86871082516496) (lf 3959660571) (lf 3959660571)) (node (lf 12819292311) (lf 950357387439915022) (lf 12819292311) (lf 12819292311)) (node (lf 15101272277) (lf 6936768483318561112078) (lf 15101272277) (lf 15101272277)) (lf 115457138711704186634616894))) (node (node (node (lf 11208417415) (lf 3178801) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 17046683676) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216607263) (lf 950362887414054962) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990887) (lf 7231970443788607258660) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3490139) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810447) (lf 98967589650476) (lf 61026049810447) (lf 61026049810447)) (node (lf 972888033719779464) (lf 6567833598545164107784) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15772262573) (lf 6936768498711723900970) (lf 15772262573) (lf 15772262573))) (node (node (lf 12013756563) (lf 95662008287272) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273753084066) (lf 138552156323916) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045589) (lf 6567806579146423091212) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114783987) (lf 9002866889763781591090) (lf 17114783987) (lf 17114783987))) (node (node (lf 4228112399) (lf 9371729694952907980816) (lf 4228112399) (lf 4228112399)) (node (lf 33539064487979) (lf 122605479264276) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827037) (lf 8560027921910960783380) (lf 1827037) (lf 1827037)) (lf 17249067261)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 1008889885857480728) (lf 352291) (lf 352291)) (node (lf 105015911211163) (lf 1044957720103157796) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369941) (lf 7010609506107596963860) (lf 8389369941) (lf 8389369941))) (node (node (lf 900799099506311300) (lf 3391803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 112160789856286) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1614019) (lf 1071972722542493758) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 6936741474914936373286) (lf 2007269) (lf 2007269))) (node (node (lf 113811198828687) (lf 3482023) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904783) (lf 138550143057966) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249052440094493409292) (lf 8560145008904202862600) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 17114718415) (lf 882798990822244394) (lf 17114718415) (lf 17114718415))) (node (node (lf 7822230218758660702340) (lf 13826023502) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170901) (lf 950356287525617672) (lf 12148170901) (lf 12148170901)) (node (lf 680007) (lf 8781451896792614846476) (lf 680007) (lf 680007)) (node (lf 16980599027) (lf 8781695117560772362300) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 783713199668314140) (lf 125906229436549) (lf 125906229436549)) (node (lf 68723570860061) (lf 1153037514224697382) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 7010510435711887654948) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 1135002771930857512) (lf 103915460059277) (lf 103915460059277)) (node (lf 7822338331541218279556) (lf 6493893499862860808200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 7231925408891845099558) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957263) (lf 3408255) (lf 5435957263) (lf 5435957263)) (node (lf 26941189333009) (lf 9298167918430513791028) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929432590) (lf 6272559594774731063308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 7231970450385677025328) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 8264825971336519286800) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 950352989259120652) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 1071933684510752780) (lf 2023647) (lf 2023647)) (lf 16980598973))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 837768490630152220) (lf 127005875298439) (lf 127005875298439)) (node (lf 138551150198956) (lf 1004406082808283184) (lf 138551150198956) (lf 138551150198956)) (node (lf 827459) (lf 7231916400593078714404) (lf 827459) (lf 827459))) (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060971) (lf 17046683688) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259970569) (lf 747672310303211528) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056427) (lf 8560172046994641551398) (lf 2056427) (lf 2056427))) (node (node (lf 792713258540826760) (lf 900827138058944536) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 92484965266054652776169490) (lf 139650460008506) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388905489) (lf 9002749775282748817420) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549845) (lf 1098975073886928944) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550660251) (lf 9664004112) (lf 12550660251) (lf 12550660251)) (node (lf 105015642841255) (lf 78070896263182) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 846754800640425998) (lf 15101272265) (lf 15101272265)) (lf 141304358985967))) (node (node (node (lf 22541666230281) (lf 3326257) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 783713199668396062) (lf 1400875) (lf 1400875)) (node (lf 105015911309471) (lf 1044951123972915250) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 9002857874867945439268) (lf 1925315) (lf 1925315))) (node (node (lf 81605370723245044590043142) (lf 3440993) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 61027123585039) (lf 109962706092076) (lf 61027123585039) (lf 61027123585039)) (node (lf 1044953874296242312) (lf 792708306576998408) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2072781) (lf 8560081977201117233194) (lf 2072781) (lf 2072781))) (node (node (lf 29139004497941) (lf 13087637548) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 138552290541646) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 765688907835981836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 1153019369732309042) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459926) (lf 102264245534736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576115739) (lf 950350791846445092) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810587) (lf 8781397857995132813332) (lf 1810587) (lf 1810587)) (lf 17249067233)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 7010609527555859234970) (lf 1153044111160246308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369885) (lf 9445579723841686962196) (lf 8389369885) (lf 8389369885))) (node (node (lf 1138699) (lf 3244349) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 138549069316126) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734412161093) (lf 1099005866588143720) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 9002776811174164250662) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600842271574581174410) (lf 3252619) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131404458746023) (lf 9371954891426951331886) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832738501) (lf 1071931485487497224) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 1071950177185169450) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691192343) (lf 15033983072) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573477) (lf 1004406080123928584) (lf 134702322573477) (lf 134702322573477)) (node (lf 974919) (lf 846753701128798220) (lf 974919) (lf 974919)) (node (lf 17114816747) (lf 882809985938522174) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 102258474024988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 68723570745373) (lf 950357389318963242) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 9445480653445977653284) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3375437) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686309) (lf 900818886352863272) (lf 11879686309) (lf 11879686309)) (node (lf 1630279) (lf 666607517010395144) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 9445534697741017825318) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361882121) (lf 3539327) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215841098488869093392) (lf 113261912113206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978770998051014) (lf 666609716033650700) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 9002857881465015205936) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893333) (lf 9663905808) (lf 10268893333) (lf 10268893333)) (node (lf 11437512784544503578662) (lf 1004406080392364044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023575) (lf 9445777877827245113356) (lf 2023575) (lf 2023575)) (lf 16980549853))) (node (node (node (lf 2617368583) (lf 3260715) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 12482723868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576148511) (lf 1044951123838697520) (lf 34638576148511) (lf 34638576148511)) (node (lf 876611) (lf 9002803831672416895012) (lf 876611) (lf 876611))) (node (node (lf 918828891648401546) (lf 3490133) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637904994319) (lf 1008916274136809512) (lf 34637904994319) (lf 34637904994319)) (node (lf 99135164195684672269221896) (lf 6494019600652427411464) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1153012772662542374) (lf 16040943819) (lf 16040943819))) (node (node (lf 96766755192968) (lf 548892) (lf 96766755192968) (lf 96766755192968)) (node (lf 92487031319406406267060242) (lf 113263120072776) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1728595) (lf 6936723446222775697420) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 9003083061446384140336) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944730714125) (lf 1008885487810969616) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499317) (lf 950349691261059092) (lf 1499317) (lf 1499317)) (node (lf 14564270233) (lf 8560145012202737745934) (lf 14564270233) (lf 14564270233)) (lf 9445881521099734106334))) (node (node (node (lf 79791760605864921497911300) (lf 3277107) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 927828389891735582) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551866527) (lf 950363987596787772) (lf 140200551866527) (lf 140200551866527)) (node (lf 1597603) (lf 9002866882067200196644) (lf 1597603) (lf 1597603))) (node (node (lf 87420906365063) (lf 3195235) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155307) (lf 123156845821996) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758980235) (lf 9445525674049088651272) (lf 13758980235) (lf 13758980235)) (node (lf 16980222125) (lf 801734197529428010) (lf 16980222125) (lf 16980222125))) (node (node (lf 46732801187861) (lf 900827139535339566) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 139652204838996) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 9445498654650347634700) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443580633) (lf 7231979464182001549372) (lf 16443580633) (lf 16443580633))) (node (node (lf 2080612377) (lf 116557896908816) (lf 2080612377) (lf 2080612377)) (node (lf 105016045559987) (lf 950356289404665892) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056403) (lf 765693305882492948) (lf 2056403) (lf 2056403)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p33195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x332c01c8ba5174e08748388d1d0d5e41d4680907b06ee1e04690838b197e0f1c12f8fb900de01c483fc73d20fb1e242e0507b8d5e08741cf8ccb042608c4341868d0d1e348468d873b092e41e63758680a0eb41c468e8843073e332c01c821320ea41de118868d20e541d68388d1d073e332c1c090738f023482838c843073e332c01c82130d123edc118827119ee0b0c48e506f80e2097a836c6b70b8141ae02986de923b0ddc10e839f1996342c6758379070e340469083c70e763ee2407c80f123941a60ed81d9005d419e10b83eb2021419610b884f10b2092c004827e902f249440b504d90ba40cc41d503f82820cea813c6d31a3d4026095833a9ff30764211489d90020042410c73b1a41202610a82cf0492092c1db805f1a2a0c5c65d48078d4a1af2401c7c50f6e02b21a1d02b06851ffe2b585711a36147e24b85198a4212f2253c4950d1615c425344478a3e1464304439f9ff233dc10d839f05321a6c11e823b009a32cc15583a31a150e7e34d904d1a160e7c6909027002e00c40268cb300aa346c0288cbf088e1eac69181e71006086c3ff87330e6a34041ca837304760f9c15a844119ce40fc44e47ffa04e014465f839f1a42015468d8571209a342c0268cb303ce00c400a8803100e08cc1ca8d01043205940c288210ffe21e41ae83ef2012339a403d04d1a160e7c69090270062013465980551a36014465f84470f56348c2b881e71006086c11d82b519ce40fc10b889d101234544038d0102ca0fbc0c2835d104240ee491887890130fac2204807a04e005c15a903f19ce086c1e2836d07ce40ea223c1e710063fe467b84470ae2227c45088071012208c40d8185001a416282fc74b030a246e406891aa04f417c65f904d1a160e7c690880304361a6c11e823f056a0e54673903f1a02085c1f7873502ca0d74813906390fa247c42e50618f0a3472827d04f10f1417e10d83a90d3608fa82ec31f1a29416e0f28440a0b30504061505780da170244ec0a3042e22743ff885904fe1b4c3938d1ea0ab125c25e505380e21702459c495094e1d2c459905192222462827c923113941361d1869b04360b1c11d504b80d60972824c341102e411e4928870a08b096412d801d0cda0a5a1cfc39f056a410e34f821b2085402610d83e720110e7e34f821b073e410e1d5823a873f339c34f821b058e342c82183e707de34041cf8ffb002e08fa821c3ab208540fe6738ff919ee3f8c16a903f00d632ea821c2c919660b1c6858ce7042e1a7c401821b047e004c0288cbf207e4042820c77d1a4540fe6738ff919ee086c1678fe305ae09743598d1ea0770b2465982c71a16014465f82172022200e10d83772076200c1f3903f0d3608fc00b90411a423fec15a82c71a02339c1f78d0aa0830ddc10d869b047e014465f903f07120b1c685503f86ee408e10d90229a33086c68c503d9246213a81dc21719ce0ddc816c21b0d360ad411d50238d3608ea401c3771ff233dc10d869b047608fc16382b5002e006c0288d0b19ce32fc1c4837b1a42340439d8371076a40b41e3902719ae216c4018851204609ac81cc7811a3940de10d80550d4208fa81ac24b00be32ea7f6cfed109d40ce4038852a0631df4398453d893201b429e86b1099d3fbe7f78ce6a05f1b5c36c8608a04f3fe48138cf6a05b339c67b8fe305a60f5c68a502b909e248c4375029880e4022813d025059232ca812c0a3053e09ea811c2490d461aa434090218daa347a7fcc2bf1ff1407e492885aa03b004c00a825d0cda0a4a80dc2fd052140660b28356a02f028c14190158da6404e3948d1e9fd30b9467382cf05e60bc47f4501183ce028c152844104f6401444e500fa00a2052806c49700aa1a8425c500b892e015435084baa0131b6c14a50078ba6162a406c80d104d40164918858a0072144800c92510f53ffe10c800b00b20d6c1da825e903b23c440e4ffd903222c648f88b09ff71cec1b94ff984363fd468d8ff7002a00c40268051196632fc34d823b06ee0e541d583a31a023484685821902ca1cd42b881e7030a20843ff887906ba0f9c1f783e919ce345417f828e9fef086c34d823c9feb086c02a86a104793fce48f88469fe31b9405a82949fdf101c6854fed8ffe240c35e4feb900e24043304fe99976347c05786e1052534661b6836f002e199c1204cfb8c42173c324483b842e017c173824a824324d441d411f823e00740904ceb9996342c1c28cbe939307bc4e44ce399c633ac67982ed19f533ae16b82d31a31338e66f8ceb05c2338a7f3c7130d013f9605786db052d3f8e66b8cf705a2339a666c26b04c633327f0c6370bb21ff43254fdf8c723f1a274c4e909ca17027eec6e305253f6e2138fd98f4a1e8c3404fd79f8207f47eac1d5005d3f4e26284c704c113de353824c89e313dc2d484f08dbf125c2c1869d09791b7636f86dd0c111b0e49588d88d831b0c32886c09fa3236c49088329f9f24ac47a4fcd89f2143a408c81111a13f2e31c84c309f615027e4c79b050a11342124fc7898615127e2c7a10fc9191e31b86230c8d3f0e37082968843073c21783fa881b10340598294883f1084303841e8e131a9436987089f8306ac0e981fc9f7f0c8413046fd8dda1bf43404fbd83ae07da056c0a9015a18227ddc21705da0fac13e4fb982d60dc27dbc2130459) (ReplayFast.packedGroup 6 0x84c67380a31fc6405413f4fe399ce0ba4809400d99660e5c65f83931a16079c53c839f1996084c1cc8d210d1a0ddc01e8231109224444128847123e2064421892310b2213c3688a890a0e003436d8ce704fe0ba4810400d8cee19941cf8ccb007a08841098009001a028c0c28ce70ad615c43708d1b1a3e12f43548017049a0ed41ba4a898192028c36d8ce694f30e646908377072e32fc1c98d0b0792077248cc2b105291d1e263802e87931ccc1cf8ccb04261a3401e82311092244448c87470f561cbc69141dd84420e7c6658ba5174e33dc0ee826304e2335c68e83c70d5e097c00f807100de0f2483f8374894b12542b884a4879333dc1cf8ccb03ba098c66b83c7044209c468e86af04be01ac65d806f00e2008c00f825b059e2e945d383e720fe0dc41bb8397073232fc690803d0d1a0f24673828d07971a4434043c984260a6c052827b10ba247c423823083bb33dc11081dd078e0f2c1f38a8919ce0f2412f839f199619bc35986af1a3e34743448fe287930f9c5d28ba70026007c038806f00d60f2465d873d0e760d942e08a791a412a2667b81dd07962a24167839f1996101c8424a89878e088454483c904b13f8e110839f1996084c14d82d70da609f442e891f108e08ac1168377007a3ee465f43c987ce0f1c110839f1996004c00e801f00d60dc465d83931a160f2442188451246249442c88711fc6339c16a905d814a2ab27f1c39f19960a9c2088d1505be0cec092812b21112a261f383c704422e945d3866f06d61cf439d836504c23484009807100de01ac2e08cbb14f2339c20384110836247468a81fd05be07bc5444a79873e332c346821305aa0a6c052827b10ba247c423822b071632fc0e28190879707741e38221079629e4337825a94f308841e38375003e09621e5ccf703ba0f1c1e5822114f2421c00f806b06da32ec1c98d0b0792210c4918859211641746734a7999ee077453c83c707960884336866f21220dbc1c98fe31a15422e052851aa10f07741e3822104bd3eee3698fbaa0bb33dc0ee8a79078e0f2c1cf8ccb20ba421668582a71fc54176110839306de19d415c82949fc742341e44a79878e0f2c110839f19960074012809f06da0dd41cb83930cde32fc6858261007a0a9c1e48843108e248c48f88591032146c6738313015632ec659857f83ce425a28dc39f19960a9c109827f155a1b4c1f5905d1a3d0f2e11082cf0796007401282610cde0dd21e5c2cf04420f2c130801f00d60dd465d867505aa422a1e5c2cf0cda1acc14b8d1f05ae339a0eeccf70442335c0ee82cf05b63f8c16e82d91976347c68a80af0dc2104414b41dd99ae33dc110839f1996084c5d28ba714f2248c42183c91a160e4c1e59029045a00c40008003008200f401c8d1b197e32cc24b816b032206640e281bf0afe4214333873f0e7a02b42e0802f098e01b425c851b0c1210240ee836d078a07ea842c16b04420e7c66582131f720dcc1da83e7080e091c6738851203e09ea814c39f210a332a1e5c221073e332c14c82a9053632cc67380ab20510f261cf8ccb08560a9c8438d2104421cec1e48399073e332c1098ba5174e1a5c28c8229045a33ac34786891f72346c68e83cb092e014c2c184e90975146634b839f199600c4020803d0072346c65f8cb3092e160c28c508784261a341c3822a94f3335c67b908714f20ddc1cb8393197e0e7c665821319ee342c153908ea13302ac15d8294a12f028409580c2a11f00f48468228a10f213c1cf8ccb04260ed484382470ca21aa4000805f1a3e32ec8479095a11a08b2847c221073e332c14c82a9054e0a6c6598d0b19ce02ac203831b051d29e666b8cf704420e7c6658a7906da0dc439d8d21211e0e7c665868d07ce084c5428ce7080e342c1c3822b211b2114492887106792a1642c884f04fa09ec32c8009049529e642c8cd719ee08841cf8ccb0426009400b802d02c605bc0b6816b197e00f453c908d06de199c33a87330e7e1cec690868d071608bc4248911104a42445428295212a0ae46855095873e332c1c5803d174a2e9c15d8cb303ce06142b585712127346c22384bc950b0e7c665803d04260e2c346822f1092244448c882510b2213c673906504fa09fc35480090146029468f8247196632ec54282cb1a161ffc3a5843703092a165d38ae90646345422f81f7150942461cf8ccb05320a6c14a8ce6a11b0e7c665908d211f0a9c14d8feea11b0f9c1cf8ccb197e00f4109827d19ce101c6858ceb0452211c48f889f03c6110253cc39f199605ac65f803d002e009442c884f19ae33dc10986530cb20924125800900be32ec53c83e7155a339c2038d0b19d60a9c1178845108e249448f8871113e0cec220812503ce42266598abb85760362556c213053609ea53cc6530da20e7c665816b197e00f40b6816f004a33dc1108213174e0dbc39d8d21071608bc422892510e22ab455d908919ce1b4c68f83231a2a117c0fb8a78a1170a5c6735089852a0a6419e5087873e332c10983b5078e335c1318248a0e3210c1cf8ccb0072084c8388231210b1a34840c68920eb40e469043c987320f240b68370a0e341c466b8843073e332c01c839f199641d469090811f6e420e3449038a1030e7c6658267207141ee2e885c0a0eb0e7c665868d070e3edc6858263058633da838c843073e)) (q (ReplayFast.packedGroup 6 0xe7c6658cbf14f200f4690838b07d50bce08c800d03ba10242058361073e332c5d28ba705322aac659856b079232fc53c8d2107160bcc070804f1a3615c422c87c50b1a2cb21e4c04b01c20bce401845882c740144214119873e332c0b188151a421a3400683e703ba0884109841505e6076c204841b03ae104c6858ce71a2a208415083c915da08c4421892310b23eec13d8d1f014602946598cbb058a054418780d900260462576c39f199600c402080391a3632cc29082c501c1205611083990e760dc21e4c2eb05ca0f2465d806b19ad10560b1800d03ba08841cf8ccb04261cfc205841d082a0dc46858ce71a2a0ddc1cb8399054232fc690803d0d1a08c4421892310b23eec80942f382c600340ee8221073e332c5d28ba705e6141c223856b1a3632cc3478041123a2aac40a81e51a160e4c16186f708b122d647888b495570e7c66582a3055a3fba40ac3e704420e7c66582130192206440a891f1246211c42c823106ee20841b88d0b0cde101c1ff8ce71a2a09ec16782e504b6335a48ec09f014602846738cbb05661b6c222c30105250bce00683e703ba1114179482184420e7c6658377070e20841b844458566339c1628cb301460e7c665803905860a6422242f3801a0774110839f19962e9c179840708221b6c6858d15123a0a4c05580af196632ec156872f0e52348c68f8fc505ee1f2c576491d801a10440ee82fd06061f8466b4823a07a210a3f0cd1f1a2a0e7c6658ba70e5a1cbc68e8d231f8a0cbe13387cb15ad0bce0b1800d03ba08841cf8ccb174a339c1978013002a0bcc15082a31a1632cc1c983ff009e012c1b88d151a3632fc33386750e760f243808d210f8a0e2c2b880df0b1a0d2c58342f3865e00c40098ce7001a0f9c0ee82210fc20e7c66582130e5a1ca468e8d1f104e1b4c421892310b209f416782e905e51f860b1800d03ba08841cf8ccb07260ffc1b88d150cce19bc33a873d04be1c0466b87bd0e5a1ca469187e11a3a347c3e5826715550cbe6738163001a0774110839f19962e945d38823003a24741c983ff06e23454333866f0cea1cf41e4825f0e021f143de88030e52182469187e11966347c05887cb05460cbc576491d9046027c673800d07ce0774110839f1996084c68582a10e5a1ca468e8d1f0d121b4c352828110ba247c4238901104e001c01e8661197e1ccc1cb8fb8904f0e7c66586890426209a411cce7104603846594823904600341f381dd01460e7c66580391a160a84222c2130e5a1ca468e8d1f088a1b4c140885d123e211c413c231045a247480a4823801a0f9c0ee839f1996084c1ff8d150e5a1cbc3948d1d1a46347c07087cb0d4a1b4c1768cb30e0e0a8c48a827d1156218a0b1c00d073e332c5d28ba7004a005c0b781630532209c68584070816339c15188231965209e14c800d073e332c5d28ba7055a0a846598ce7083a208e070856b8a3a148c3044445873e332c34481858e5a34720b1c39f199605ac65f803d001a0dac1b1816f02c600b400b83e704262e945d390211a1633ac0f190851a421a5c41387a90f36111444f891f108e208c11881850d1e15ac8494827873e332c01e82130ec61e042b58d1d030a1a24413823111e2212a842c39f199600f4109868d046221244888825030241fe0db83e4a06b131427a5021873e332c0b58cbf007a00341b1801f07ce07741109029080e0ffc6738d1507920fac1c58a791a4140561338cd694f30b0c48cc7c108b10fae1cf8ccb042608c4421892310b209f413d86d3014a0b0c68f8cbb061e2ba21e4c2cf05ca0bce12c8cd6801b077400682f307d6342a179c1dd073e332c006822105e60dbc39d8d2106da05ac65f838b12320f22179c00d03ba0bcc1f5c2c308a10bce1e38cd7078a34541da8919001a08841cf8ccb1a160fac6908ffb004a05ac65f8ceb007a40e41cf8ccb04261a24353826704620bcc491884287d7342c1e28d15123200340ee839f19960e1c52c8d0b073e332c1c38b2315de0fac67382b103ca32ca179c39f1996084c4278859049213a416782f319ce3f0c68f4919801a0774110839f19960a641268ce705422462126c299049a24662288d0a849b0e7c66582ad049a32ca006c1dd04420e7c66583931a16003415682a11966339c126c0ab0db62462006c39f19960e64690868d072e32fc01e83931a160ddc0ee8221042608c44218923109e216453c800d049a0dd41da83c5078e345466b84e919ce0ac40558919051e3fa43708fe38602347c65d8a898d521ffe02f824e89d30b941f5827d04f61964004824e849b0e7c66582130d1a0ddc01e8231109224444128163049a078c0c2424d8ae2346c34c80170ffd003653c839f1996084c1cc8d210d1a0ddc1cb8cbf007a08c44248911104a211c48f88191086248c42c83931a1608845d28ba71966079c1268cd7001a099c68e83df06ea005c016816302da06142b585711a362a2434984bb09d21ab63568680951319945448507097909360ee8221078e0dd400f825906120c1417e8d1f1a2a3eec673400d872e32fc53c839f1996084c1cc8d210d1a0ddc01e82311086248c42781dd044200347f1824d0d52347c1818297004a0f7c1ba424d84420e7c6658213202a0a5c01280af06ea32ec1da805f049940561cf8ccb04260b3c18090349fc732cc42c839f1996) (ReplayFast.packedGroup 6 0x217c1e48cbb061e347c36986a901c50f26052805f082a0a0a1d7c00d1a0206146908735073e332c1c080071a2a0b3c109830105fa0c0c65d8cd71a3e0edc02f86a906b2400c12742278caa1944109885310fa09241138358830b0e7c66583af210606121d7d013001a34040038d1505e6335c1db86590cbe1b44167839f1996084c3698ce7043e0c0415985191976017c1278851124a20041e483e707d20a54685809f0022059465f83af0dbd0f26167839f1996084c1798cd70cb2003468080071a2a0edc3698ce7060232ec02f824f10a2249443d82b30cba0d641bb83791232342a179c2fd0612409c6734185830a0bcc68f83090802335a179c6a5207106160038d15059e0034680839f1996084c3c08d1d05e6339c1fa818519ae0c241838d1f19760294141885b124a2434820830d8f961c1a0c2c0071a2a003468087811a3a14640c28d0b05860bcc67383f5059e0e7c6658213076e099c124884f10a2248c492884310b608bc80b828306fe32cc04f80a5197e32ec025815101b10bce0038d15059e0034680839f1996084c18082fd060632ec66b8d1f00be0edc133872f09ee348c42987cb123e243c3834185800e34540068d01073e332c1098379030a0a84673830105fa32ec66b805f076e099c27b8823045d06160068d01073e332c1bc80071a2a0fa416782130462210c491884f10b209f43f08ce719ae0c041db87ff1975038e12780090505001e1cf8ccb05e6038c6738007053633dc182818519ad038e179839f19960bfc1888cf704c6335a003c2f3073e332c1098007123e21740718cf704c6335c18f831d1041001e179800d1a020e7c6658847120240a41e48305061a335c68f82670da61aa468e907304260e0439a800704610f26814887d108e0bcc1cf8ccb19ee09c468e800d1a020e7c6658213174a2e9c3c08d2107021cd41188005008200f401c835d1a3632fc65983ef0a42342c1d282cb07910bce0068d01073e332c10982f319ae0c14188831f063a33dc6738d1f19760a6c401885d123e211c11583811a42420c0068d01073e332c11583811a42084c54444538426211c429822d0002091a200c6a720710bce47f8d0b0802339c167839f1996084c22983e705e60a6c67b830b061a32ec68f80a50da61aa4826828285e723fc6858453080a100c1f3840119ce0b3c0068d01073e332c10982f3150a0dfc1c08923197e348442188a11513146411648ff8802339c0068d01073e332c1bc82a105e5114e0068d01073e332c22982f306ee0e0469087c108a90bce2008ce7073e332c11584e9108632ec491832305e6347a229c40119ce0034680839f1996084c14c829b19ee0c2c1868cbb1a3e1b4c354883b109e21444918925108623fc2298a891a421a3439a822f000f001c3304a898f82115a229c00d1a020e7c66583770702114c404c7c11a4110060068d01073e332c10f82ff063233dc68f86a91012213c491884315120aa41538cb31a16100453c4a89801a34041cf8ccb04560ddc1c083791a42342c20086df85721f04229422b873e332c1098229045600c4020803d00721a3468d8cbf1966348429086de94f31b6c84c491da08e2112454c7c10d2e1c02450c39f19962e945d388a0914f02cc30440e3861a409c1cf8ccb04260b3c185827f014a32ea06fc0df002a038a3f0c2cf05fa1f8467348a18d1e346c02984470dbd209e36d901a85e71b4c17948219a3e32ec401c6d305de029413f47c5860e1abc82544e980be0b9c10984e90496194432c822b02c60faa274c213109e214449189251086216c115865307d512f648888a088e3083c50744458402283a209c9bd041a277a1f5c0a505ce09fa179c2e90d5241920eec07104b904660578444801b0bcc08c83c719ae0f1468a800d06c20ed40ee822107d612f4673841305322aac65980ab0db611c41494413897a339c1cf8ceb1996084c20988431246213c1598fe915d20c0c7f14413873e332c65f803d19d6084c20944bd873e332c65f803d19d6342c10982a109d2248c4218413900608c21f5c2f31a1604641e38cd7078a34541da81dd073e332c10983eb05320acc1628ce7196613a4491907087d70bcc685800d03ba0e7c6658ba5174e1f1468d84bd19ce0a845d38ba503ba003417987c51a3612f4673822102320f1c66b83c51a2a3fa468583b507ce0e7c665821309d2248c42183eb0826200e413868d20e90fae1cf8ccb0426000c01c827b1966216c2908925114e0faa25ec0530d32125c20d841d0db6111c38084bd0dbe18a439787c688270bcc20947c585e6342c08c83c719ae0f1468a83b5073e332c109868f00821f1467382a10826210c49184e9909e216427444139a160e7c2098cca8fc30e7c66582a104263eec13d8d1f014a0c3c65d47c5844204641e38cd7078a34547f4800d076a0f9c0ee839f1996084c5d28ba70836107436d87c5155632cc2b5804b01560fac06e829311520544181891f1976347c4298a888f8b34547f48aeb08e30c0c3f044158cb2093a209c2130462209c1c3907487d7012c20980dd014e0faa209c15107d732ec0f7847085e704641e38cd7078a3454006836107ce07741109029080e102c2048ce705ca0bcc1cf8ccb04262e945d382c307d6104c6598039123a09ec42e891f108e08b40c2c2670309104e2b583c887d7))) (q (q (ReplayFast.packedGroup 6 0x19224e4c6d10c8924a630387c692330e1c735490f87822406490888e91ff23dc416c921105923ee3b587670d01236e38b853e91771e7c3ce8680914b012c0c888a1804a038244fc5670f3a1d02449c563200d21fe1778f3c90f718ec3d0847f0fd121e6083854090b7158c313858890b3158c2c445858952161242ac5630b09214e47e88fa909f05ac1b648478c76121c38c87e6813b06bc26385c08137026c009809c86af1b241ab483f86a63db238fc71d0e3e1a02418c7510eba1a02410c7f30ed218ec3a687550f2a2082415c361083d20863ef88098e161c443404801836207da3ffc1d501f207d23f0c8ad11251b7e36d82928da323cc341c93512651986319876508da1f3a32fc28d0d01196e367873085e718dc179451b898613d228cc92b125113de49684150aed138e46d87af124224b2239c4e308a72364221c92b1175105649088da881f11dc0d88fbc881b24a4200c92b126d0f2646c892b10550bce2ec82f2875f3f3c49443578ed218ec36286810f3e1c2c3ef43558e9a1d54340430f91fa20fa181c92b10610bce31287fb0c950ade3c787ae84fb06947de424f8c6e33ea126c1d503ed08b6020822c848f189c254858684570e8c11c42278f4207763ba87e2830b1a1435e40e3843a1adc837400d843a00341ea85c10d6e0772006c21d04b6001e3b5906c800b0034680839f1996084c5d28ba701c633dc0c2800505320a6c15482a719ce32cc685821f0db629e4055840d081e15ac0058cbf007a0dfc0b28007044e08bc421892310f20d7439a88a91a41089e5d38ba501c633dc1cf8ccb000a0a6c67382a71a160a6410f86db081a0aa46598a79081e15ac341868d10121c02003c0e319ee0e7c66582711a3a1c940718cf7073e332c00282711a3a0a645d38ba50536339c1538d0b043e1b6c20682a9196629e4207856b0d221cac69187010896003468080ab001632fc1bf80071a2a347c7e287cb1665002e02580e0800b091c0718cf7073e332c0028d1d04e208ac422892510e20b3c19e4005848e093c0c282b7197e002c0068d01073e332c109822706ba001483b4227801a340439a90728017038c67b8227048e093c1268d0b0016335c09282cf073e332c109887f1222217c13e8653046200c400180390a3632cc1798ce684fb091c0058cd7044e04940c280e319ee0b3c1cf8ccb042609f46738313197604ac659804b05e702ac55d42b7848e093c1cf8ccb042600f483b424f849a342c0c28247108e247c44f84430f0a348c3d59072849b091c0c2800d1a020e7c66582130f0234843468735049e0e9465f803d02ca0932127c781048e002c66b86af043a06140068ba50ef62c8c57789830d923f6437587410d01091e0068d01073e332c1c08d2101c633dc16782130a321e0468e82710d124252005c0e319ee0e7c6658263001a34040038d15076e061416782130456210c491884f10f2091c0058356849b08c41ae8249a076210a113c18501c633dc0038d15059e0034680839f1996084c1248cbb044e335c19083131a3e339c369827d10b624944388340844f0edc131833b10e6247c11384528493038c67b80071a2a0b3c0068d01073e332c109824919ae0edc131805f067640ac1234249801a34041cf8ccb0492348c126891f049e0e043be8d20849b092469180e319ee0b3c1cf8ccb10e6093419d424f81c633dc1cf8ccb108e08ac126c27120c109260c280e319ee001c68a82cf001a34041cf8ccb049a0e04690824910de248c42c88a520ba339c18a8d1f0f9607bc239424d830a038c67b80071a2a0b3c0068d01073e332c109824d1a3e0c5467380a5155a217442d891f124a211c43e8871049234843468735046200141ae424d84261f2c1a0887310de247c491884710fa242c1268231000a0d7432e865b0e0d093632886530e0d09260718cf7059e0e7c665833b04e240e20c2c0071a2a003468083f519ce061418980e30492056c67b839f199632cc1548cbb025609341388d1d0d5e32ec68a800d1a020fd4673821f07d2342c1f38ba70db60ae42068295003a097c1e981fd139109360718cf7000e34540068d0107ea339c0c2831319760924659812b073e332c154815b07d2342c15c89d28493001c68a800d1a020fd4673821f07ce29e20c2c0071a2a003468083f519ce087c1f380e319ee0b3c1cf8ccb0426335c1db8263030a32ec18d8d1f0d52092442789231086093453c8cb2849b0e7c6658263001a340410982a9007208ac1168381210106160718cf7073e332c66b8263001a34040038d15076e0fa468583f519ce0f9c167821301ca017c19682470dc2213c4288923124a210c400818504560d541268cb30072028411686570021093610f80ab056e0a520c2c21f073e332c1549091015632ca071c0071a2a0b3c0068d01073e332c10981851a420e04346873501c60f9c1fa83e919ce342c10f830105fa0c0c65d8cd71a3e017c1db86a9049e213c4288923124a210c43d835b000a05941188cbf074a0932071c00d1a0206146908735073e332c3468381059e084c5d28ba7075e339c0718cd7043a0c2418382f31a3e32ec052828310ba247c43e890106b20d741da800f0cc21a8c352825f1a3a01c4037877b20f9038e1d78ce7001a34040c28d210e6a0e7c6658381000e34541678213076e0d6443f891110aa) (ReplayFast.packedGroup 6 0x319623b8cea913f1dbc44f4a79843e29e23e2c21d0f892c0e10f8ff09603175c3234aff8c7a3f0257ec1a303912bee0d8848103fb18f40fe4af7898a170257ac57103752bce20783e495df007c0cb4aeb8bba1fe4543c6cf0f1528663ff802e93cb04144e9c1d708f607e631e81f892ef010c04949758dce2bb2443c6390986170241fccaf1abe09b46d0427d84da38d2115c8870456093c57f422b910e174c2b1822b160225d44bb820d041e080c50c89e5150e18f40d287ff07c60f8413e845915de2bcc57b843d200e062c0c7802f01fe02740fa87790ed21d9c0eb8b0306de2bd43f6883e84fb08ac580820d14320f8c577843d07c22bcc22c8203150e069431e820f13ca221c2e985630c3e25d44bb8aa9202e2bac006824504fa2bec368c6431d8909f62e487eb0fe609f4581878f0da11ffe31e87fe91bf15c463244f78e8a13da443c887112e3ba246cc63713a5193e31b85dd0c9d225e31b85dd0ffa193a443cee915fa08ac5808aff0b8618bc2ee85610c3e0834107820314322794543863d034a401c1f0817315e60f8c577843d0e8a15dc46c88df125623f449b8887071e0d4c57a8ea71f7a2c0c22d878f0fda225a774cee90bc2176481c4ee995fa411c77448c791fa231a27bc5610c3e10f427b50478ffa404e31b864e888713047e684df08862302774caff041a286457f8af704562c0482e85c50ac2187c107820313ca2a1c13e8af5086e1e441f1904715de13de3d7817f09ed2bee6478aeb15520f840068af31393091476646d195ea18bc58190131dd22bec2a787050c8a1b443e8427d834a18f43178ea704fa075c2078b0308b607d4579878f020e1d944e48afaa0bb2c043f68b0307c62bbc0bf9047087a15842e2861f0aee237c47e8887071e080c5438ea707c22bd41a98af2a08f1d141f18aeea08303e407f802ea07328641068afea05318dc13e5027874a0f92270c54f09c12a2610d8a888f331e643cb8680917b248445e50218d020d543b3878aa0371bc480d4839915a20e280dc6e70d01401e0d2809103913eee38d8fba9da31e54243859a99f70e942284933926a18cc49987ce90fb247c43e422b9da208ac67d4a858f2618cc23088978eca1f3a200c401112d08ae4ba8977150a08ac768c2f315fd2a163fc85e10c761e543b488210fbe0936392878a845708ac10789e5049a401a468c79308c22aea126c1a50c7a17844ba897711a21b3c04884f109ea405c1f081c900a6131c245824d150a07da468caf711a20f845798af516063ba40d2863d12ea25dc554901715d6122c12281fb1da203fc12c5017834a18f41a5810502be07d4042808b03a63f52809c1a50c7a041c0fd81f50c0a150c38d83e10915193631b864ca00f080c5434fef8c761c5c3ef87e50b761dd424481090a8921e631e84c310f1077631e848503b93fa631e8717020e1f7c2dd85449fc7232445c4fbb8c7a3eea468c55511a13f1e06a802e9f77045c7e345758ac215d2774c1a50c7a116c23281fb020a2baa325c6370c95138626084e084570bcc1154ee582e616262e9858890170044478880a9bef0d2c0af42278c76089a115caff040608aa46dc4c311b508ae179822a9a3f23f446f4d1b8c6e176c3254ccf9a4a333c1338cda919324d446448918086036236fc21f0dbd1f0e2358d1e845708ac54346dd8ed21fbc41086418f16227c1ab459b8c76166a115c22b112116262b185888b2b16542c983c28b0b158c2c242478ac6091a115caff1f7608aa2cdc7f10e321f92115c40f15fe08ac6908cfa88f31dac362878a8457112c0eb847b19f62aa45798aeb048a116c5818765034a11e4115862f0c7a083c0fa89e501ca041c68d8afa8457116c0d28af312ea18f410781f513ca041c07f8259045511e62f081a515522bcc5758245160625d44bb863d066e27943fc81f5020e03fc57d82590e0a08ac61b8ee908f21dac3bd87231dca1994138823b1c7d11e63fc85c10d621c8c26786dd0d9e1f0c3c5422b95d62c0c57d870501ca1784554824515de1d94309862f12ea190c320888f07860efc2cd85a10a6e232449a88d708f23f8c7738383070237dc71e805104553f8e57784790ff225dc7f1876b0daa1c8a7f1c78b0d9e1b142678c2f0b8111e63a1875708f22bf2448c891150e3f3e3cd847f0c761fbc3b487e29f7733ec753c47f0c7609f2448c891160516263ab85889a4733cc75382651ca9348631e827c95f318f47de489195522bfc54381d70c7a1e6c106820f081e28644f28af3034a09f40fa845b08f603940838aeb15f60914448854b11a31bdc57c48918e0a1d94319888f077e0f0c1a885a1084e14dc13b88d305f621b6456886c911f18cc448888f11fa248446889390a6a179c3ea4d1f848a0f0a68dc7050fa6340617c893b10d3245c4344cfb841a2862675c63d0362075c0fe4cd789f6182265fc4310f5d11e60bf8576881f18f4207422788f2089a65dc5d510b520062fb85ef100122360458085005d0fee1fd888d174f24ac44b4ba58f1e1982583c04301b9222e49a888a8e3b1c7457648e3926a238c2d24aed8ede1dcc3404ae99276233e48b88ce95770d4c2104aad8c7a11fc7de465f9fb2197a555c5670c11197e23a8423084a0d9c32f49c98f9e153c4e44a898d2a08ea542c1d3005d16263148588908322b442049d38c46)) (q (ReplayFast.packedGroup 6 0x29c08e471d8fc61c743f2512391da2132890c1e11f99447e3c9819aa23b075c0fc41038996040c2a0501183a606ac0fb43c186fa0f0245bc8b70945241e0e9901091a3204c483440191a21004542511b83a6182288cc04301b5445e27c8534a22b030469d506789f2419a889c17f1c394446142841ea21f1e6c211505d835e4172886cfc50599442e3c887b09ecb0d4c22f84311ec93dde0778dce8ae7185424f85729adb3ecc7bb83811d1535166a2910d22163bbc1568d6ca21b0a6c15482a71ae1442e15082a31b0535166a28e531a8e0a947204d45a21635141558e44a2170a7c14e8d4aa213059c0da51079e7e36341528ef895df004c577510580a2440e34f8240a203014c82a50ff8212057a87ec6150aed43ee3068576a1f3085c14d822c9efb0a841538efa92333df487c89191ed943e61be83811cf13df67488f7d1f3943de37b86f901b943d63b2819b83361912879c69b21e51f863f088e0a1e70b2412050f1820e07d2249c63d0c76124a877c49f0ae943b62118fbd083d43ae05282d504f543a615d86de9efb0de47be50e78fc224fa487ca8508c2067c1a98765121e24e2872d01f10e124ce38c87e6833724cc47941958336005c0ca50e38bba1b3c276506f8b8a41ba870c0af005d437e08b8546a1bb02bc7de50db8f1e13da86cc6e1062a0a4a3e7c79308ca1f3a86bc0ab0525435638d8542a1a701944bb50d189361822867c7191f71433638b853e997f1d1465f50cb893e3e22128c251005d432645d87dea18f013412050c58d2e430e36a8680997f1e4465f48b7916e2132860c699097142fe0ea810d03e941b626785c08ae715cc8368516a17b1bdc37884b8a177029c06c50b98f421fa285bc5bb09e942d6261853e92eb1bc44ba50b389f2239a858c7670e8142be34e84baa15b13047f850618c1a170c2aa849f20c142ae081802ea1531a6425d50a783fa04460858111005d22b603588aca14b1fbc3ca90a38ed21f7a850c3670e81427e3b2904aa13b1a8482a48f9919e23e284dc6cf09ea13c42dd906b15d54266261811aa12b12140fb4473893e18542398574a127013c25c50918eea12143f4409580c20252847c47f2115423600f8190a1171e843f150898bd2143a843c04b01b142162f387cc924b173c492470d8d021406280870d0a7d420e0eb81fca10300940c8445388a615ca83ec4c30a8141de23c90758f321f1a27fc4ff0a49411e260853289fb13f430449238bb2411a0d9c1b3124541ce2ec88d8a0e32ba4298506f893e15d4286906d918a2372833c0e50a69419629b8ae90fa141862ba86c311ea191282ec1ab005d412e3c787cea08b07ec81cc1f503ae122a05bc0b7005d409634e84b8923b3edc48e8344a03b13e429950198d123eda808c1ab02e10fce1f988e6a00f02ac0704fff80aa1a841204ffb8f2a1f7a7f8c4f90a613fbe02984b89fd313ec2a04fe78d2612d2008c0111031293e26184ec845708ac5274fd7808a01242c34fbf8366333603385c0896312c442a49358bea2152495c6970d321e2c2dd84ec924b18843254923835a00ba490c6d51fcd247e7f48fee91671a2c4594917843a3ffa48ac2172021244631e8fd68f871d943e143578fe60d5a186c6a506191116102844492170b4c833422d8d1e08b204ec63d0139209e10e882687d7087c8224215842a0faa484c269199923f610c901891e3085c81248ef843e4072456c21d1f7d0d7e10c835e86b708641ad435984320d621aec21906b9092e10a824a84ff085c13f427b842e09ea140c21705010a0e10b8282894712542514231842608c2299c6310a6515de2b085768ae715842b945798ac215e2322c62f0c891f3e31987ce83e318d40f847d18c661f423e6c6330f991f5631987d48a7318c429c45378c6214da298c6310a6114d63188534845f084c1174229842608a2444c8ad111123a647e88e8906f23f441b4011923e004244ec925113922be49288ae908b249442248c5922e2312432c91710c9169649085a4910b248444248e592562392460c92b1181239e49a88e6912b24d444a48ab91562452476c8ab121122de45588b691ab23c446a481f91e2207a409c8f110252096488882491d7248c48545ed91da17b2474c8ef0bd9239e47485ec91cb23ac2f645a591ce1692402c8e50b49004640280108b0b174431385849fcb06940fb47d38c661f4a7eec5df200d166e3ca859a909f088442744a7807e129a401c2171005046610f81189fa708748254fc5843e3f927e1c2211ff53f0610e8fd29f7b087c7ee4fb98c763f12774c21f1f85090610d8240847f086c11f44b5892e12d225dc49709751d062b3874082e315a40b8423b843608ea11ec21b047908e610d823884bf087412f4261843a0982147c21f051d192631b864884bb087412e425b843a096a12cc21d04b116362b1858c8b0f158c2c3458b8ac6162a282c49b0a0912de24b84b68973125c25c45418c721502267c499099d0a5e10f82968523087c1484295843e0a52149c21f0525150e31c85428a7f18e429f45458c7215122a3c6390a8d1fa631d87e88fbf18ec3ef47e58c761f92665c39f19950dce110837286eb08841ba437184420dc21b6c22106d90dbe110836e9d4f08847dc41fb8c7a07ea0fac63d03e907de31e81f68fc718ec3f147e78c761f9a675c5d711b1) (q (ReplayFast.packedGroup 6 0x236e0d89094845b18ec46d4213842608b2413c2b3104d3b861d891049d5b15142a184cb22651dbe3b9876f117620243f24e8d8ac641ea298c54f098214c2033c06709ce133a315c1d70c7a1e6c31586089a4b075c0fa4cd989f2460a667c565093217843b485c089c71d1427185769987330c667826d04e638f2661cd251dc20994746490999863ab44848e3b04de33628b1d16522c548ae1018942882f105c3045229892e126404885df09dd489e2a490caa44b126c24c90cc9d5b330c67c8e5b04ca3ab2871c4970932438a911c5d30b0d48864aa820d12c1487e4c9849f1335487607e85030a8148363f990a2a317170c3224c3d815e1b848c54bfd987a483462182a717f9483614e920c987b315c60082a11879305e60b8c56a437004c00e80dc8a3f013c34c851ea433155c5b15217841226d2635cc1f19220a9c635470f8e2a1c3c340463787c618da5dfc2a3177d48565c08a9f040e28b2874c0ab21d1484e110821f084d40ae02f902a849309241ae50d382aa434a5ccc06501252e465c88b98a42319b4149520fa2461af2906c29b1811482e00c80e09fef01347fb52098d2a481e026823ca40b058c2d15203879a47f6357825a97771cd41ae4bb5a3fa2eec5df82a7176947f68fe8c0105563022900c27123ff0aa455451fd85520ab462b51fb8d2a47e6023823ca31f0a7c8c751f7840626fa8e5c68d239546de1048a6a982f2e7c1378c0897570a2414391ef236e097a5c8cb91175609bc60b4b9184e22e428fac6b304bd15fe01b857ea3cf25b410189608c6f18dc8f391f3a3e629ac1038a0ea3e707fc8f8c203145547be3388255005d2e666008b9904e631828f6c6af04bd47ae0328061065109461438250a3d3080c5c151e78c6e18f48f2ca9d1472083450951e396a6080c52f51e18c7618f48f091b3235b46b455051e18c7618f45488b4723bf119c59c51dd87260f6a8edd005100547660b18230a3af1abc8eac06504bd474e52a91d1962a080c54551cf8c7a473c23784651525473e31d863d1542118c5ab51cd94da08345164b9184ea2e428e5c03904614726359825a9147207445151c780d609628e2c6af23871acc39851c1952611bc5ab51bf8a521c228decb150fda2c62614cc0918ae098c61451b98d5e46e2611c06504b92fe60328258958f1abc12e4a8395062b1c5fc827118652b1e1358263182d2a0e6008c6104ce308a53dc14106890fce1f98a8308d22b1a1f9c46f08d629ea1f8c3f107e546ee2e48b60a37309748dbc0230d0146d61018a7ca36711b42308a92a36318ec31e8b0b1516119c58c51af80ba46728d6c45f16ad46ae359825ca353083c54e4a818c7218f40538a80a34f018409151a58da609fa540c14f1501468e35286bea343160c880519f879a1242557c05f05ea467253bcaaf14ee11b455c519d8d52092a56fcb83040629ba56dcadf15b6152c56c519b94fa2b4c10489d6a33326d44e781ff137d465e53e919584062b4a7d3c0af1dd13d1e5698acf0a962b32540c0610235285e2a589da9423285c5408a110422271a50bca17040e08244d94a17942e08144ef4f25872a109a789c6b31fa5168e01c8228877f0efc7a38ef905da3d7a1dfc3bf1f4e0b5c78943bf85a60b8479243bd877e168c1de51098bba178404c41bd837a44228c9c0af06260a4a062c03b09463ff4062519180e201ac2a041198db60acc08c518f814643928c6c0391f6d439636982d7067e439413f518980be46228c5c31b05254626353902b85b60cfc815824aa30f028c168827e91b3176c46c51858e0a1f428c1c4c10a9e14ca8c0c73b06e14506021814f228145fe03181bd1c8538a62e986290eae2152389c713099214fa275c4eb0d26012425d45738b8a15ca70cc2991c0e386471482c7059637b469f803904e240628bec6910d2e1e2a8bdc5c90a9e19128bcc5c922ef18443225175927624f446788530a62164432251738baa022c0c781c8a2e3012434984eb097145461ba83b299a718a431590549987334c138826b04ea330a669d15104e6099c6695151a2a2331a8b7ce61055a363a8b6ce5f055a36328b5c01701b545a68b48f091ce60a6c79d5169a2d20a741538e4aa2d3396c1508ef6a2cf459c7398da105523cea8b3d1671b160a9c6a95167855a0aac72d4e43808a02626a4cd491c863bf41568d6e9c870a841518d909a93390c73182a51a9145968b28e710546367a8b2c2a5054235428b1cf071aee0ab47245161802a00940c9515f84ce09ac729515d8052006c070515b9de239541508f34a2b3011c7fb5157862a096a8aacda705463c3a740ce711b3e0aa479c4dab9e2a3d2414d829f1d0243cc6d551538dc20a428a8c26d1c65453e0128198a29b02b489680d8a297012c0cc51498c3a03040f448ad8d6622b28a3c7e50fce1dcc45d51458c1e19128a1c60f0aaa19128a0c0a701b544fe02880550b0d44f62e8851aa1bb4374211513b90aa21640298190a27317d42fb8424a26f2bfc89a81fd122218142658540a26b16f40d785412267140c01751318a8a150c2de860503f9091e2e882468db31b64282512f8ba213d2896c04b009e161a838c705098213e483887d4a0834044820512b99be06e46fd5041a0823f5680881fb03f206bc7ea512995da1f9a893c0fb020200ba879c04d21e51ebe3c887aea24b) (ReplayFast.packedGroup 6 0x4d5e0839356a6db0184892521783a607d227fc117237112a60d380ff03e9091e04885df0c4e12a4123805709de062c3a380cf09fd246e4f8820f165d060e0b285710e6a060c48d874a916715c439a88b2830305940c04f6d84ca09bc7584e6b9426485c5154e159eda38546f9837b1cd538561c283791c293db673c8e1f06fe3db29b5cd1109ae3e3a9b4c4c509e54d9e1d08ea6a6cb0db4427816d0391444e3a29112a6c7498c12d86af1721422e05782969f7311fc0eb908b1f7216fc61e81fca6c324c44299104a6bf011c34a823ea6bb02bc147535b8ad2158c0cc52358baa063c91a53598e760dba9abc1a50ffe07d40af81d311194d560e881a108be07c29a9c7950fe20772934c3b124d122be25188af10a14d463718294a69f23243418534a69b091417c534b8e2e42929a4c01d04b94d1e9118762a68b00dc0f380c2a4a30eac928534384e246329a0c05f05b6092a99fc06501312cd62b8838b16694cf6003906ca6771d941e153398dc60a4299bc6310c1e42ca0c8c16903214cd62b185670ec514ae2cb852b11c914d629b85350b3e4212999c5bd03e94cc638d92fca65f06940fd532d8f421f7a995ca59165e080c5475329802e004c1b8866f04bd4c9e26b84a2a64b0ad411c532382fe10e469d53218bb21fd432546e58dca0a4a98fc3e113094c765be87ed16fd4c6e5b287ed16cd12c63ad85d3096124ae2ee892aa1f7170c87d50a18ee24282877c5c521dd258e0a78962a267074c8994bab843a2eaa8a6c563229941c62a49070a26b06ac89a509b8bba426a221c54908854c663ab8584a1731cec3b1447d88fa42e298bc71924194c5693082cca627014412053118d2e1d8a987c78f0f614c362b4856706e1089e3f98226a6171fb451652f786964bda984c5d310b54c1e36784f0a5ef449c0ad465f88ea4bdc32f53058d961b1c3405303844a39b2868c56521a14c061528efaa5ff154c5af52fd82124be297dc253064d4be627d8542a507158c31c84fb0e264a0a66bc63919ad12ce2598586a45b13ec91650d58c7213ec38986f30dd22aaa08ac4fb21a9043e0878114a5ef094c19652f5915e241285ac4fb21694bce23e871ca5071bcc9414aab8d023f6455552f189864b12977c6c709e1347668e8e8504ca3b6a976c43316a54b469688936a5d7080c4ae52e98e060ca2973c4c90b814b9621c9148a5c710ac22691490455496e307925aa5c30d1c11552df913e202296ec8cd117a4afa96dc43304554b660bc8576a5af02e40b052d5803200ac0c8491f8f2a247a969c0ad01c1163642c858d0ba240323b7c76f0fc54b465d383fca59f2c3c966c55516194b2e0288198a04b161c8128858a49b11d49265231831248c202bc5df031e015a257c361095d46be13491aea593088410f841ea58f1a6482a52c582121c6c2a252c384062d8a960c0b924dd4afe260854909bd4af61018a64a57711f47dc52b9864e4ade19592b580d6097a959cafd005d4ac634c869710a94abe1a6822aa55b1c0c856446388c62c62955ca5f2553083451052a78406298a952c1a103e14a8e2aa8b60a543214c8bd44e38c2e138a94fc4a90a494a760ae816101f64a6e030802ea5330bbc141523183b248c23fbc7f70c9d42a68548524a52f02146e0815ca25b23a444d51118d1208c27ebc35d0caa08c2257c4750892444202bc4af1fae44b489f8056a52b02e40ae50ad8a9242b2949c4a909e14a462ed8648a51f1ba4340528d814e058280ec54b20394a2e39390b8a3bf11b48ef528989f22caa48fc7f1123d49be1a6926ea50f40cc40c52858dca1412941cfd90c11433e23e90ce8e8f12643a345158bce1452940c6990d2213b293fc775090624ca41ec8e51079138e0be84e2a4fb0a6c73c527b8f1e1e445ab527989f2137293bc61b248549d646788dca4e701349285271869a05825a4c00704bd2c7e5a48469163d49be0488160a13b015484e45ed8b4a17b2936c699096949ae1d4926980a208fa933c051047149960b58372a4c7096412d806f000d178e36d82948a2f086c10f82cc8a2314442f18516a4c31a6c11f525f80c2024a827d04f08810f5e1eb8374a4bb1dd43f34b5b8f221e3c5ad525b89f2152c38291750fa5496638280e9222d495e36d8290a157152c8a240fd81fa42aa92ac10902b9494e81b84f0a4a31a7c11f524f9e1e3bec1538e4ea49b0a14195524b8e3604242a14e8d8c72130c7465249850a0c9a08ac115005d491e13c8f0ea48b131435c52438f22490a128c32d04a20caa921c4350f61490605f8512a47f1e3c0cd51018d32440291ec4c3243948ee0328096a473107c1e38326a46f09e41fe52359fae0722919c4990aca17026e0c0cd01a600ba57ec5d503162bf26cccdc107023662918c3631f0948be2d385b3039143fe6c685711a713e160d181709eff0d2c87f4e179e6e3cfc2b88e0492cb385c7bf85711f09258e0308043012d13762b0861511c9114e4b18965005d020e22984dc810302040008082a45b1c6c85a4ae98fa62ba488b51ef88f62be28e7c5f70c9146e60d8848103f546c630281f4a1df1854877518b843a46e28c4c26b2311442e30d910a88e71714239492b8d2224aa8c3c21d23dd45968e791b0a2af0a7c8c35133835607d2667c63b199d4416306918aa12b1acc8ab41bd80c606f283dc0470471))))) (q (q (q (ReplayFast.packedGroup 6 0x268c207898713ca25844d3897d0eca18fc2299085041a43d44aa49a393461fb44d354278ed21fcc84753a1a7224fec08e5337841e27fa96ec24506663a4a910cf071dea0a9c724521f81ca46e2890c1b103f526c624281dd03624dc24d5c9ab124648844cf49438a9e4e024a0c941041a250a4d5c923136225344cf8969841e25824b3c58f11c9114e22989670c3e18644b449a9892e26a471489aa88a7184422949b19246265c87a899f092e26c44d18e29133615844b081cf0c1a232434191210fd61bdc4c99337215a1e343c987032146269a890d2dd0bc248cc0d28987150a4e82306c99f0a9e266c30688bf11ae1bdc4cd8993243e448487749b1933e48a44c785c90a9e26c44b052dd840625b287ad229131d26c630887910bc2080c4b69233034a261c9d0846121e9114e309860d08a526be24f85c7279242b40dc92dc92d3125c4d88e29135d114e24b801b005a00a401184531c5225a2a12c7690fe6211a868c79b21a1333e0d28ccea84717542c350d18c7a075c86852338eda18f40d89232a84317fc2fc85c089c31724270541f811a05828c9c6db232550768f48aa0a837083c50254198c52215283cc6f520f1505e34b8680a82b0c1c7e954139156218aa08c68509ae12929b0c61126c232fa9ffc63109f2239c9ff43c98b8a0f24877540fa4a21e2a274c26309d150366789077826a32e27f1c4c1093e13e495f8fe30a65233683b84971c51201631885490982158430a849f100a238c46088b9119941de2e99076a81733241348e34a81311ac92d540783ea181443c54059276233c8565403822e0452997c4870187041499740118022030aa00c0e518c94ffe45f8512a7fb06940fb81f5020a122a9fdc1a523dd41c608b89d29e231d943e948a1809622840c948cda57e01d44664ddf8eca11ac838483d890a49720e8c1d1107a4d526e6cdcd05aa0b7c7884dcd9bbe0b4c6e65103a27e440a99ed0532679020e2e2849f0a921304041511b8ad2446a9b3c73b26cd4fe68628730a64f067c3e14035806a4c9a9fbc5f526414fd67528dcf05ce3bba221c49f08854fce31d91c924c64fc62ff90a29c6f09c471b4eb5848a3ad29f7c3cd23914fb602984b6a507189c94150779c521d5c314869920ed0fee1fd83bc8ee7096c8e487731ff54fae12d91c704b219c40098fd49d6b117475a53e9913224041de43c9879206ea913c705279120ee268926d244d0d7e02d84d700fe2344360428387fe0e4c1b740f185ce017c41d80f1103e215a007c2170506217443e8feb001e0d7a9ead3d516611a4e3499092a7cf0c248d553e58086055485d44a5807e12925ddc16517754f8e3538f16a7c316ec3c54a078a1604fc50353dfa5ea1b029eec6750e01417e2b8803f02ca1cd41c1905ea7b7044448853d9903a031a9e4d3c921dd424646d860721214b5e08291b89f9b41742e048cda5ae3f322bbc8cb119a1b0c48085950aed41963829064a7af1e4c3e8524189f249029c0d38122091b762f086dc8c831da432053d58fda2cca9e9c5e10ed21fcc9c1878aa7a311ec814527589f249d2842d17b0e0a23cc4648683210a14c29e7c1790ae94f362b185891c52014c22390c0a797119491b53c991ae232485652d98c324b629e3d1230d814f163b4908ea7871d7c98453c188f6420a9dfc7050fa94ef630381f4a777127c7a553878c1e152c9c353b98c0a17dc25580d50a494ede23287050f261f529dac5dd09e949a634f9268a767275455a820f14754c9e34393268d53075c3d0847f084909fe35486d305d209fa7f6cfed1c7209b468e4fed844609cc68e4f179fda092a673cf1709ae339a9d8c5d920254ebe7cd8f0f05d23b329d6c487022e1fa430186070a8e16f40fe53ab94021fb450253a99a8a4e9e166822aa74b044418b9010a74701ac1898258a743333c4d34b0396061b6c4538294a73f088410f8428a73b159c1b94ffd834a07d2058c0b1023903267fe80c8995b04bc0948cac834f069c666539b84be07040034d2f843a087c1944cb7996e04ec69753998ba612ea9cbc15103e94e560ea81f4a4a71b3c9298908a727021404881c120d9221e43c85fd110d42c63408fd90ea20d94858400da4c60f4c0065391834a34929c7c8c90d063fc42cf87cca71b187c21f87b0a4ef01140cc43af8b92155493b83af228948de0e78433246d4e2e4ba87291ff54e263c88435246d4e1e38284f922ea46122cbc8e5119e165c29c538580e209729c1c3570f3a48329c0d34f11e54dfe5768ffaa6fb1bcc340504d836207da557c33d10e640cc5574215a09a08529bdc7690fcd0926329865d049208c290cc3130d5e3f4a8dbc693097546a62ed90128abb14a42ae50398b5a0f4c7b54fd790ba3fcc43e8fd6857b0af41d1823a9ed7038c12f806f0b8139a681c84909c3b486450040a981b202a40fa455196c615445ba4e139c2638748db89be9c3b08041018a009c2728e48d489ce9c1b007400a80969be30ad48fd4de59bca3dac706838706f2384a6f2cde51be239dc1c18e629be30dec1c48e689bcb37946f3837d1be138367b58e0d070238727b5c38b070a0dfc7b553798c8628029bbcf371cde098c76147378e6e1cf41d953758e6a0d6a9b9c01d002a0974143823c84ff092c004827ea6e3181c0fe5275a1de49d4299536f80a6149287ac7ed21e9) (ReplayFast.packedGroup 6 0x97c04983dd13e11afe34482670d4e1afa0c3c22f053200f44068c4b0d120e2c118884b116a2124412805b0ae2129c25284d10a0e158c0c389fe901b016c11782990ac613ac62380410d1e29cc5088be30f02313c2b889ff071608c442588b5101a129c252850709a2061e04d8e0d036e061c05e9119176d2846539805b0ac613ac623868f008208bc14c86010ad216cc2f885a7038601140cb809b0126497c1bb84d100ca08c46248c21109622d4251850b176e0b1461d864903ea098c5084a7380b6158c2758c470d1e01041178299044604948978bb7235e2f8c5398c41059a0e140a98231179a312442580a10a164f62539cc4900b644bc8d78be3176e158c2758c4703c217f42f8850b0a4a2cd453983a720dd46be2b18569038601140c9512f80b608bc2b185690be2169c021864918920b2c620912f17c6070c0c9512f80b6158c2758c470d1e01041178299070a078c118884b116a44bc53ac571094e12942aa8a74966b016c2b184eb188e1e0459a8c4ea2eb2f34861d05902862eda02dc05b21861cb461d512f8f02313a02dcc4b1892016c5ca90c3187608bc09f82c5176d016e5ca803304e642b442688ed1096204c34490c31876312426d807f00b601745e68c21282a1a8c35f50c3972a00cc117829904de42b4421884d108a40f447688711892052c8618c4d22ba0cfc61082cf05c231149018c4b0d12136c8d150c3972a3124019826f215a213447690c3225e312a861cb951892052c019826f215a212c40985630d56430c10e80191842017403f84d109aa46dc623515d85ba46ba897c26f09b61b02856c22f05323edc3468689189e1e04625505f8d56430a1d2c5630ad20e9493b422f845e1cbc82f8743045e16c42d390aca1eb190c56950e387ce2eea856c72d0f15417e627905320be310411785630b5e169c624872d189608ac1568bb70a3e311c27684d3075a2f8c0f18a62a0bf08bc8568c4f0f02312c2b1869720a6310411582ad176e147c623905f266a16bc2d390e3008643dc2768e0ca1c7311c62585af0b4e2e5427984d7164e310430085ff085a43d42128b4aa0bf04940a88155179a2e54139835e845f30ec871822f189e414e1d39052845f30ec11582a9176e08bc138826304de312c6108b95043a1abc8eb8c2320b2430c3a5c3cd065508be3a5822ea0a315c45f1474b86ee0e2c82f8be2845f158c28f8c47215a1a34871822f1086212481d90510e961ea48ae8393074a30fc8978be28e97158c28f8c4722ea0e4c1d28c3f17c61cd42b8874aa2eb158c28f8c4722bb417c5f18571165944be5dd90ff87ce115a87ac56906ee0de41c38c3f189e0f148c050e398820a9c11550c38ace159434890c2a15b158c0208039188e428628f8bb6a0df15c4627505f80964d6a829c7c120a50cee16d833aa0b3010c2b28569014e4a6a079c857103e03ca829c69726691f762dd87dd0a7d281e26a8a06a07318e42d7853b0c11105e20c84168d5b1dc43564ff794563fc6500820b14d53f2687f8d869f871e84979459d8fe24e2a295c59d0a5522ce1c188b2916f010445b494f8c36253a466c7f911993e9e345905e810718540414eb58b8e4f3a742c2a9268534f618f93ee97770e0c5dd4283878a0a0a66cc5c725b1129634584a4997f011c92849e385923fda4f0c0b525091b9605a86e48963189c25849b3a44a008a4d5c3350455197e697865e84a334bc128447588ea48e24d4c61520dd185e30b8cbe932f189c94f4493892609840379052932706948b99040931f010c85d497f8f46428245bc68f116e084a4bec06527cd25e602883a9047125a6027851f0a4244bc860432186423c4a1cec39d081205bc7e144b38c4e12ca4acc95912d239641358e8492d3099c1318f5292b33b6c75582711c71255e082935c91531b6c4544029843e005401480af1fa925469ae828f03aa07e24a7c54d2481104e20989b28ca3278c4ef87ed13c10cee1318135067621cc7f990331f6e19449a0494986363e9a471c10506591c860f090588c1b47cc8f245e58e424eb22c3c5c309ed1376167825b1d690ec642a83b10b0d114e24b849909d9077e31490d0833b42b446588c10c3a13e4318849f279213740ef850e8047008c491899e8047479c01190f5284e269a011c02321e900b62df903880471f24011845323ce264c4cb819d0bca075c3e48497003600b4382897d27f611ec4aa89a312c238a47e4899b032608ac8ae817901821f2c69e45e58c7e125c4d18e2921c625844c790ad119218320cec9690eca25644a4854b0c1e18c40ce85cb033e19140cd88f30bca238c26089e512a106764ac894912ae1724260854b0c1e18c4322819b11e623dc2f288c919b21694072819d2722420c23d894e92af25e49fd90e312ad25e64a7922912fd25a64a4840f13ca25e24acc45b1292152c30789e5223a34844a780e50b96191447988c919b22546871897e9293152c307870512821e3c4a4925b210a116c235911d01ca4d3c9c088f3135242ac2ee85cb246634844a849498a96183c2c9859f0c8a23e47f849458ed21fcc99649418c1e13e48ba938f0f9a23cc2c9864488a725a44a6402392d2114c011922b1289008e4a484530052008c9d089409293114c4d58959041e2522229c45321eb26ac4c5462b8c4e488a229d1e7132e126c2b2862b284e)) (q (ReplayFast.packedGroup 6 0x8bc1fa829f01460ddc1ae8c7f074e0c8c64c435d81e234f41ae43738302168a1aec039053e028c1bb8c89074e3294191c68d046206060c0884a830b159c2b290c481e30a7c05180f1030a0c8c369805b10ba218440e829f0146085c1bb856307460eac5f58c8b006e05941ae8c83213a141c063814519090d7639a887d092a1a2c4058feb0d46245a191c22f07ea0e8c63f8d3d19110616078822f07ea0f9c14f80a318160f340c2848b06460b5c16a8c19115a2f22191d203182a1f241e682bd2392306215ec6d300b61a9443188ab0e0d061660582cf063e0c745e480a3053e306402d900510de04ac1a040f1853e028c0788bf7180e2f7c1d38037183606141248c18830b00dc14f80a306b2455c32c82bd120a06143928c14830b09ac0c242bd806e0a7c05188170e410a061358c1481e308bc1fa83e707462fac1ef83a3184e00dc14f80a301e209261ac805a81e331fc10d85670aca322412482350daa417c3408c870d4609ac40480a30916123419181eb17a204ac0784249853e08aa117c29f014608bc124828107460eac5f58c2719160b445dd906304f50a065fb8c0717be0b441d3827b1836217443e8bba84930a7c0518377044600e41248165057908be117829f01460ddc15e803702ca09241408c0710ba0e9c43e8bbb18350a0613d90eb059e2f24789805b183109261248fd705010af614f80a306ee2fac5ef83a700722fd434682311086401415e805b17e508be11783a317d508be14f80a3006e08bc0b28037053e028c1bb835d0cba0a041acc18110c10c361d18b9c857b401481d828104f643ac32e82d106b20d741da8165178e22b45f0422f9102060640e8720813f403c063405b85ae469201ec03d17f6016c023809f0746498202dc03d17f6027c1d1805b058e2a2202dc03d17f6027c1638c4b007a2fec04f83a30b5e169c7ff84f320a6499c6278be3172a00f45fd809f07463ffc62384d700b630ec13a85630ae22b7204fc09f007a278c5fd40b7a09e23f204fc05b187631045db82ab016e00f45fd809f01a308cc115409f8ac615a404f819318822edc5f181e7016e00f45fd85630756313c0688c47213a1bec7fa40d18ae229a204fc05b187631045db82ab016e0ddc01e8bfb0b66169c0db80d117c600dc0f38395187e0604412881b212e2f340e4803700b630ec01e8bfb043615942b48061005e027c39040d1816e00f41d48bfa816f18042ff85670ad202dc2128427078a0dc205bc0d10ad200f45fd856325962edc62085670ad20dcc61f80b7188a0fa45f181e706f6295a05bc5670ad20dcc61f8c4100b630ec01e8bfb016e03445db83cd184208bc0238051172a2f8c13481e706f628f2117c03d24c22fea05bc0b7176e034601e90f317f502de01e8bfb016e2e540239260816f02e42b3856906e630fc620805b007a2fec0688c21016e08bc028931512f108be02d8c3b18820aac05c8be303ce292c51e931504ea004c8f68c4a81a331042b3856906e630fc05b805b187609a40688c4b00ea00f45fd85af0b4e40dc62384f309ae2afa068c03d17f6158c34a80d10f0249ac6238ac120a2313a068c03d206e2fea065c4d12015016e01e8bfb057e016a05bc03d17f60dec1be8be324d2313a02dc03d17f6410c627805b007a25e45fd405b807a2fec30085ff0ac62f8c7fa8c470ae2016c625869524122a2415e8bb7072a310461f842703ce3e9c530843514a1016e5f1803d17f63fd4623857100b616cc2d381c90b5e169c02d86bb09e62e5462384d70ac606e4518405b807a2fec8ac803d057e2fea01ec03d17c646bc02d403d901a312c344805b045e088c30085650ad216cc01e80b7189e03445e681f5061a30ec0658271026a010c8568843109a40f447684a518420874032802f1b8238344e384d103de468c6228d3d18990c3601e880d18961a241868c2104ce1a9c90790ac861b08bc1a4805b01a22f344be8bf9189a0f3462282f7188a016c4be8c4d016e313c01e880d18961a2411782990c0217fc1da83c7187e10a40b2837f0462210c81d88eb11fa0d6c1f4865d18820c341d38c510f761152252c6a7268103462528c47016e313c4068c4b00b617f42d785f10b4e312427684d301a2010c5db852503c2142c53840d1844608bc02d80d100c2025a252c223045e016c05b8c4f01a200f44068c4b0d120a642b385630ad2012434e90551892141c252823106ee0dfc1c29335187e31042268372894b016c024880d1896212c40e84a5043a30841338a11128d129602d90c320dd03460a9814f0197414c16640b7807a2034625868900b608bc14c85630be2169c1c582311096207445a80d1024a02dc0a78bb7189219240f08a750196311c283818780924b1a05bc0d1045e0a6401e880d18961a241c58231109622d405b8c47094a134c62440b780b608bc30085fd0aca15a40248b35184208740328dc1016d03461178299007a20346258689071608c40c38c4714e6034459a8c20a0df016c11782990aca15a40309059005e2edc04f80c6966b2034625805b0092213447685630d3212ec26886be9423158c62481432141034602d821d1892034409b917481a315942b4805b00920874032802f013e08bc14c880d18961a24118884b103a158c0638bb701a241543318a1094e7016c02485630a0e4b1a508c05b00ca) (ReplayFast.packedGroup 6 0x2ebc15a85631fea29442b88ba2842f198c078823500790616078803d030a085c33186af17e209d45c68235808e0ad411e421781e200f40c2821f0ace159410b8b8d04ea2fc434a86db0d01085e10f85650ad2011c032802f0d364dca0c2c21f0ace15945ef827117e21abc065c6db07950166078803d00b2032c5ef818504c609bc5f08b8d0d660c54611418581e200f402c827b01962f7c1548185178e0ddc1148849108a12f4438832317c2086411a83e70892416c5f5418580b2032c5ef82a904f603c401e8377187a252419083e708922f845f58263042d032e02c80f1007a032c1908185043e30f44a4844920be07841ad8c26830b032c0f3805901e200f410f8c3d1292417c13d829907ce0c840c2835b94820a061318280830b0ddc0c28bf7042f08a410b8848830b0c841cc40cb80b203c401e80cb08560aac0f3835b06ba06145e48bcb04de1acc18a8c231715061602c827b01e200f484b88191fe6087c82f8373030a1acc1cccbf704e230c21b9c377076606045fb83c721290d761ad82ab00b209ec078803d06ee0d7484b881910363fcc25e85a317ee08d41f3844086bb0ddc5e48bcb045208d442483e7097a11021adc0f1007a016413d821f06b6098c520435b85562f2484b88192066417c60a823384d61292065c05904f603c401e80cb04660d6c15c8c0686b70a641bb826304522114438832305722f42191c2db201108ce065805901e200f415c8232846b1acc18a93491dd108ce10f8c270d660c540c283b3078e096a065c05901e200f4065821917ee0aa411542198d660c549a490d88197016413d80f1007a087c065826304d60862065c21f019647fc10cd05f1829032e1bb86a701960e4c1d3821924022f2210cc2490d4e4d04428884520023a146018c1b02ca2eec1b983e718160c648a940cb980e2f44154822910464d0202cc0f1007a1b8410f835d072a0eac1d18235063234f41918c6f19162fac6438c270432059401b826b0d4e01645e880a105b6017c9a0885112de227202cc037043e1b841ae8c870aca158c2b480af187a252411983e7005e2eec02c806111020c3445a8813027a504403f80cb19050c8e11a80f1007a0aac191839906b6087c370835d17e21a9c1358bc7025640aa1ccc2ab06320eac10f86e106ba158c0f3835b07320ad45248a5105b615c47fa8bd487332f7464f82db04d628ea191c2351a7a03c401e831907560e545f0832306b70ad461e432383ce0aac19183e7006e30d46128bcb1776425c40e888086470ad48a9423587460eac1ca80f1007a087c370835d06ee18042ff85b10b66108c4a4823507b60e64155835b18562f846128bcb006e079c1f48323212d0d6e15585ff0c02108c1ad83d717ce0ad41f483b715e10d6e5e98c9306b609ac94384a487af079c1eb8bcf07d20edc52d43d785b2079c01b82ab212e206c40e84bd10ea110480483e904d631da1cccc6f19162fac6438c7f17a20e6461342358dc2087c2b385650d660c54340823522a50e660b28373876e09ac252900326e90d762b385650d561a54340435b98fe2fb42bf8bd2867b0aa41558c0683034444118868d193d03c60788393030109ee01c803717bd08be2b185af0b4e08ba124c6890d0a306a117d2c724da012427a418184f603c611780f1053e028c13b83310172159c2b28be7030231bc63a8145268a207443a86d504560b3411a821b0d02417c3598c77184a0b44135833e830300dc14f80a303020cf2117c0f1053e028c1178c7b04922f9a1acc03706b108be1ca829f014608bc5ef8c19049300dc124422f866202e413b822f06ee03c41ae8393059a0a7c2b1839906b60dcc131827104de309c61a8c311726079c2758a510ae230b21b9c29f15510d7614f80a318f63094601805b04c64812117c35b045e03c414f80a306ee00dc1ae839507320e4c6448c071916016c34691d886bb0a7c0518c7b18de016c42e8ff3067b0ddc1d183a718060cf463e435b81e20a7c051837717ce2fcc02d8395073221745ef8bf51fe6472a19ec68d046108be078829f01460d74357822f17ce2fcc5f882d700b64014437833d04e20e545ef422f853e028c1bb80371216079c1ad83e706e6016c117886118e6207484b8bcf079a0c748e343738ace15a41eb435b885609dc1bb86010bfe0d6c48a842706c20b3c16b82d5238e2f6a1aec601085603c413b83770bfe0d741b983e7084e0d8448a82cf05ae0b54130806b17b50f5e63d83d7192d0dce0f38377121600dc14f80a3045e31ec639805b10c220749a29097027a2f3c5cd831d18450d7621580f117ce09ee13b833101720e549d4422f8ace15a41e3837481e303c41f78601085617fc13b8351084e0d6c14f80a306ee09ec5f0822f059e0b5c16a8bf31e262f1a1adc29f01460ddc0f38a3f122a0cdc9a283239146110213dc377053e03c41f780a305a208be13d885f042f12f482d40f1853e028c1bb822f07ea03c401c821717d62fb41d38bf50d1a08c44218845200a21c402d8bf31a7a2f8413182d1207d085e0788039053e028c10b837702ca0c8c02d885d10c23fcc43e8229046209c413186550cae1a341ad880b076a01641b983a706b90dce61391ed190d0d7664f91ed18690c8e078835d00720a7c051837706e600e414f80a304e2098c6188781064630d21aec0f10072))) (q (q (ReplayFast.packedGroup 6 0x2d0a1fbc3b507c90fbe492819487af05fc0bb8a28877300548404201a332082c1008a12876f06942548a18873308a41af87a1164610f43ca84550bea1fcc9908b53041a083c1018a2115260e642f083e1284a190c56493f316722c2c1228ec487331e543d086070bfe18ec22a8a9313ee288446d84a9034a3f942f08b3915922d243ec84871d9a0914585435f94b208a43d08a5f08620d7c507896112ba1e5422a879d0f3e17fc2fa863b0ed217845208399076e0d5c32083e114ba0d4c7b383b90fce0eec33187630796398c89f92508797099c1388eb31e4e0c1400643bb8d023dac34f8eb304ce398a1dcca5d14821e8452f87db0e221c6426e8a5487330d7c5078a5904521e8452f879508aa181c3ec83b707c20e621dbc7a10f3a0f841b7439994ba3d947f28a3886e749849d4435f8bea4c840db86070c1a236c1f2417d82fa29a2173c8db0c1908a6114879514d908a61b983b7034a181c114835f0f2a1e845aa842f08aa0edc1cc879d0f3e1e3441e836f168a0d4c7b483b908b6121c21082e7162d0ee61db827b06e50ede1b987950bea0edc5c08d1b0f2a0edc3fa8b80876f1e541d1c203153d0dce1b9879514590e661b987db0f2a181c51683991fca2a7a1ccc7950732080c5c0439986e61f5c3ca85f51a3628b21b9c20d0f2a4fdc5c0435f8f2a2cc21aec3e10c190d6e0038492867b3514115430d80be1a9c16d8f1685cf06149f4416582ca3b1a170c88d03910ae64568ecc850307dc306427b8c0e3f92124d0370d3e4d1a11ac2e705de3b22114c7d903ed061617a82e91ba6422c77e418199e209b479d416584e638d2078cec11e6a098c13582691cda3e0c9af8d06816f15a49ce407f88f6429a02cc791039e44b41fe403786ee02dc01b827b00fe0164114884510e229ea02cc03700b22f7c05b80f1007a059415c8c0703ce1bec608822f1486142c607416580fe02dc5544059806e01645ef807f016e03c401e80cb0d5e2fdc0b28c0703ce1e1460c82dd147617fc2d887df183a291c3e58aaf18160c5c5e4416585722aa203fc03704f602dc02c80f1007a0a64154833d17be30640b2807f0302303a03fc0cb0d5e2fdc2b184eb171e04f48ae805d10a2215c800881300fe13448db8393002a0e9c60185e321c6306a0c0c0cb017212740c085fd0b5e17c42d3872b0d8e192c29f8c110a4a2b94570854f15b10596078803d006e0164154833d053202dc05c85fd0be2059411a8525030908d6154803701e200f402c80b7053205946078bdf0ac61a5c60d85710de62b8c0608a44830b1b6c2d885a70e0222a43de878a82cb1b6c60c821f0c0217fc2fe85670aca16bc2d885b30d321a0435c91930a8e2f24171818504a60c443f48c0b03fa05945628ae708da29fa0c2d1931792059455940378746061405b805901e200f401b82b5155100de2d785b105320aac7fa8beb190e1a6c11a8c83006e08f435c804723262e745e8813d06bd061634a80b701e200f410f80b90bfa159c2b285f10db60ad46f8930515523fd411e82ab0a4a005438085e308962e746418c8509aa142c56c40b781e200f40c28217016d08c615c822a816f03c401e80b705021b14065418585560a6405b826904c603c401e8563030a09ec5ef8281171e0cf41c983a71806306c27586910db602e42fe85f1181e060445987a90a4a1c020c2d159061902de05b818504620aac1d18c2684630614078803d042f0ad41154185816e158c5fb82a904e209bc6188b9309d630b40c2850b185d06161bb8bf717c200dc3478231109622d42538781186902de078803d016e1abc065c21f0ace159406541818a1630420b2c529182102de05b8217030a0164078803d06ee0c8c0c0829905520ce48c98c19182a2f241c983a71806306c12481650e6a0b849ba888111062354407835d181e1a641ad42e18e6a16bc2fe854717922e1c60c80650c0217fc2d885b3076a2fe412f83110cc61fa460581fd05c22eec440888311aa203c1ad8c0f06bb15c43a4435b8ac6012425d92c709a2141c2ae8c1085c30ee41dd855f0ac6117c1fb83f908c22a94551856d0ade14b429785ec8303085c19180b7030a00dc078803d05c206041ef93a317f22f241678372830300dc1bb827107260e9c63b8181193e0594421884b207620749ba9097076a4e8c5ec42e183c2061205bc217030a0164078803d06ee0cf417086630d5e0d6c0f38323006e17fc2d880b727462fe416783110fd20d745e483738256412484b435d8b664e8c3008bf9062207f42b3856904e22f64649909706e620645d58ff3009208c43478c9a86b7301c1388c86816f0ed41ad83c7079a300c05b8c0a86b70ed413883c7079a31dc64980b787d202da191c32304e209bc5d44323971e09d460a42e1842e061402c83231846096c1ad81e705c20f341ae42e187320b8460c439984de2eb4170c2e114a90c8e10b833d0c02061402c80f1007a17fc2d885b306260c443f481fd07be097c032835d06460dcc0f3835b86b6301a191c5670ad20a14191915086e72934529846d14690d76605826f17410d6e1378b9c8647087c2b385650512505a10bc0f1007a085c11ac21f0ace159436d869b0d01085e0c280f1007a158c357821704ea0eac1d18c9f190e0aac0f382b51fea29442b88c9a842f0614078803d042e0c3415581e70756) (ReplayFast.packedGroup 6 0x29262f0942507c61fcc58993f315a211544e4422996fa2c4c56883e30f2208a45964a47a02e4cda32ec7650cb929162fa86030a49290e1018a9a947f19e40174a3d8866491a51dc43716f90be617c8a689463061490642f996a22dac4b6820314620be251ac6e926f928c69fd8a9a85f30be42078a9a85f30f8c17c4a198f1e219a17cc2f90c262d045898a9b165a2df4a138a1916fe4c74435c78f08d6427c433c937102314643d842f996822c4c54d8fcf16fe1bfc11593370eca11ac9c88ad101ca041c122833316e61c1417c886b10ce21a4408890112761f0c3ea85a10bce14e250cc43d16f928463e790e9102527862a3802293531c149a74987819e3f1a4bec20d145125be7dc86a892db28a41068a68922f02ec19c8d82922b1fcc1ef852e91674a8449e47ad93c2105a1e0c78f0eca06842368661126e24e428c89010f5a0f043d840b180da16bc3049039016122ae4c489a1086e2572451c3711bc90f5e6a282cd155109f613e8cc882fb0f5c0be8a0e90f32c8c598843714b10b066888e7904e63e620fcc107115207e439488fc83f3041c16088790b7a150430187d71146181490981b111521c6c38b848b03f121e608387d7114622a438d871703ea07ec30288791cd222ac394815e8583041c3eb88ad0582228c47e834d1166069408387d7115a0b0445188fd069a22cc485c1b107c923f60af804302b923ae8e480e30a89236e517930b1455235698e8b7a916b2b5c3f68ad2915b1c5c45442c18032041c31e88ad02b2057c16088b30b6616f42a085f30c0613ec96948b39a4a1142456c8ad036206941f248ad91521c6c08381f51a4a07ec302848b10f222ae00c802107c20262454c1070a86151430293329147041c01791352362040a2b9c5550ae522763c6914a91371f6413182650d0922662fb84269107220c44c82a70552369244cd16d1e7d220e73b8e5f0556355a440c8571e7e0a6c786487d9bc60e2472f481ba5be4dfa40bd22110360a8440b481b903639c20e3c1c7272521d61c58f3090e31bc437b8e2911f6014c57590c090c7004c00e80e08d0b33c41508cde861b1a14186485f9c0a0a6c6fe485785420a9c1c28dfa90a33c2c1718dca90931e6c21347d789361f5a423cf371b0e0a947794825904a3c3c1558d7e904b0a7c14e8da690471abc95a42d9859e47f41698efb1d620b947a442d385b23b4c1698ea085b30b4416c8f1490431eec193481ba4420a7472c48179e0e0a6c79c4813a49e204c93e8f4090273df414e8e60901f126424d853f00450d8e1b18ff88d8f1c5436387308e9302ac3a4480d81560a52405c5a927c11fa69da87e3830e13b23a9c0af02b91cde3cd83650ea61cdc3a047db9c6238cc14e8e348fb31f6474b829b1d491f6615382a11d251f5e24c854100451f3e3e7916f054e0aac6ac47cf9b4e39e41548f408f771c6c011870e804f009c90547b78c6249e23cfd1070f3e369414f8f0c8f3f0aac14e8d7c8f1b009400b80e08e93010c07042db85b63a5a1b4c36907b51cd602381568e3f1f043db871e8e43006401581988e3f1d0480d47078ee64b72368c1111fa902a6021898f01511a7e147935d0d3b02cc0fa465d8f2609e423292d10f9d19663148fff2206506232bc29b055235fa32ace611df60a8c6c746498dee037a2f6c015229d168e6ac8e61053e393a2bfc6c506a915be34f90c68adb13e44d44565a1220c840fd455f800e308a2aec02522d514be3b481850fc50fce1f98a768a5b0d943a044f381d24192275ca7d232a290226ec4b90b1512f62ef851a894f18142fb80d5020e14940248158894b041c0ae445f90421252148d13f04710816735845f0422081454e41db85261b9414881db0c1102b6056800a892b17743b487f3150d124e7e890ee88bf39ac5008207139d1106057811c884317741f283a70f150fee1f1819887f31a241398fb687ef041c30643cf85460a9460343cba54e2a521ccc74d0e810e362e985c086bf0f3c2e0435b8626055a187c79d0f3e1c7c89442e78f3a1e7c404912884530d4c114427b80264232114c45d048a0fea0c2c7f327ee0fdc17387950f4211541af8229073210dc0c283e1168609ec1018a9084f717fc31d85e10ed206942e0931f07c2261c3d0879d06de1e5430385f5108e19041ab80e315862c241248fe50f3e1e842ff863b0fb609ec1ad837f061e386c76381c304ca34321adce751c6a0bd41748dc521163912187c37f04e6099c6fa81c319a909ee7b383cb1cc506161fb82e70bc21da43ca87a108aa0d7c1148399086e1e743cf878d0bfe18ec1da835306de0c3c66781a504f6116c3ed848715763da41ad88991d6622140c2897b0c820d5c55887431ece099c1c643bb8d4e1a2478b430f86be08a41cc84370f421e741da836f0f2a11541fb835318e231b49fb82e7039e187c301878d0776080c22f8f6515761f6c44d8f69061e23a49aa80e50a5a150c5ba43bb8f421e741b785e10ed21e7c3ca85ff0bea18ec4b5896d0c820d5c53e8f6707761c449bd83cb1cc60926934824882cb059466a43f785ce17843ca87a108aa0d7c1148399086e1e7c30385ff0bea18ec9908b2f2656246c0d288db1fca12a43ff8b210fb21f6c2438297157a2d2458293af048a1b42173c3f70c0e4fdc1fc82e7143d0fe69fb83f706be181c306820d11b6)) (q (ReplayFast.packedGroup 6 0x1f0a5f4c1791c3d165e1a981b70456248c5c08b2f153a2e0c30f878f02ee18cc2718b7b0df62db46168ff718562d0c0d8876d25ae103c7468b1516a611545ba8465039e13e48c28597126e0d3407288e511fa07d40c88be8985b1bec5b68b2f17022e0c3c78b63041628046158b4303624b5c20787ff162a2d4c2328ba916ea041c5c34c2b88022d4c613c9e5162a11ac84f8b8d927224049938ad294af12fc2608a5716e92ba62328ba886a70d4c55dc6f904551c363868e8c91b3294c0c5902490031c142a680e915d10e3e20089f286a7309c1a9838f100122163c884f690032cbc5158b8316a61004311c3e11685176e24081a5100248d43bb438f984e0d4c54e93fb14550d4e1a9838f08aa0f845168a1d049e28a40ca817d22261df470f438f98560d4e61f8c2d0bb630d41a9838f049e188c22d8c2e8c471e3c30f8633034a22145908b23165a427c0e78561126e239494885f70c4607d45948117251122164428b39171a2d02442d09f080224dc5a885190c2f1d1415b438f96aa3104598435396662e145a38b5706a623645bf8617125a22141c748d9968e2ccc5ab927b134e26940d28621246a0be422d8abb112a249c88588d916e131062008b44856f187c15b4c3f987e4f445478a9f1542093c54d90db0b8a225c54a4c3f945a2874517824f1452436c2e288971445309e613892318770f845154b8da1b6185c2c98b8d124d30ae1f0840f1425309e6138b81162a2d0c6158b82986b2a445498aa108022a3a617d1cf1fc930b65108a1d143e10045174c2b8eca187c235878f10ce412a613c8d1145a287450d8a1f145e187c3b2846b209624dc28c82b70e8a093c5144c2589b63ce2610c2631cf11dd60d884850eea477215ccf9b0572377260dccf11e72135479b4c159e660dfc7304c118046041c3eb412799e2049c6e7407f83ae01fa607d1732565302e06f862722992fee7ee818b0e8d2fde30c861d16d52f2e94b815e928304240ad41838a96250201fc03f030529de4078eac8e6f126480b466988961cda016c5b30059126624c866887370e6c5e543f98f4229da019c03307f114b63d1852c87331d9c1cc498f829e263a5f9c2bf20852fc630c8eb497db1a2474244b38baa12ca5f1c7110e161c5c01186809077429438587112696008c1aa468b8a0e20ea320c7f30c81060e3458182833b15240ce4be1843a4faa5eec2ef237d2f6e03a8fec97b3087c9d244e38b8e138a5e4c00710411c362dd87710e192b9617783fc93c341745d747778352120417c471d920e0b8233dc6390eee4b9a1fec4f917910b860d287ff05c1090e3b287931116225434183c307fa090c3ea46698cd219ec57245398bd214e22cec9b30b39126e24c849b13c10c3e187871c90e31d5c2c486e710e12f563f988090c812e865d091b897a742f47144243848609dc9744bd1820e349447e913490131fcc3b4875b0ebe1d3c4048a3089bb0f8c2f0836f26b24d94427866701224c2426e4bcf830a4c5a5e6c7570ba61da485287ef04992f2e1ff884e8eb7174c3ad86c90f152a8e1428aa2979315248234bc78d9e2bc2259c18f09652eee18a8722976f1c146614ac583ae18f45624baf83ae11ec9cf807e975b1c5c9064ac58eda2b125d0c18b031e044227ec76b11f63f6427e47a599ae1e947ec88fb25cd02d63b685d30ac602d204ec1df013928fe3ab8ba10b0a28fa0fcd21d03f102760eb85630c7a1e6c04e84471c512ea63829405230928fe2c48e2900a618a42b1809d07b600ac1cb92d487b716243ab86290ac618f40eb902f10e10e5e0d287ff0c7a075c3cd8ac30952182451f8504813b1e6c0eb844b2426027205ac00d07b5027631e862903ae158c3cd86090b1238a402985d308960634860902f256223ec04e802f016a0e5c4244ba38d8a1cc25d0c63d03ae1e6c9e64b9d830a07741f24b9b8d9e4a4a5cac21d043e0c925c9c5c50a923f8a5c6c68320952e2e01191268c6318c48594b87a42e07e259ac6cf15d616ec578c09127692b9e3b5876720f12b963dd849b21be008a571c4c10a9249d2468c7fd2351020636088d10101250e3828942949f1b3c5274ae19f2239c41338ec48e1f1b3c57587310ece1bc43874add8b5a16fc3c54ad98d9e17745274ac598ca02c42e04ac3820e4e421b2c79b0ece0d941cc4ac193ca183255fc5c1000e4e12557c11714a12aa6240904c897b02443c284bc954b1c5c7ef4aa3a56e4922543c153223929fe149801504791106030844094fb2bfc1b845e5890e179480880230da1179624385e5022e16fc0fd4a7b904a3d0243fcdcf10fe3bba3f2c7e70fca16fc9b84a7788fe075c21440db8086383406d469d9dd2252434e4a7587c2008c2f087f30ed218ec367878106ae19042b3836d14e7007c0d1906c922b121448a48bb9176428a1c7c17f0e8a0e3a530c60103e9296e2ee878a94af041c7f44a53a17e044c017407381fe01ca528c1a5278129365218b7a9497098c7384a49a51a057a523c4c50e4528ee2ab80048b2f18cc27c8705230a24dc2cb893a93371d94a04476f8be6180c3e342e785ce1dba4bed3392145197664785c0845308a41f0897c85f3404408881fa84530be4521897d16d6292c0e78b410dee28ec11483e70456266c589865d14922dfa4cdc99b1332291a114d31d284a08a2525c6fb16d5) (q (ReplayFast.packedGroup 6 0x1fb45374bb784ea09a4763406980d2046a5d4c5a90f1509fe802827e965b46f458b4b01828e41da443c6af0f12221a428c85105ae0b546ed4a5794ae332413a8e7294af09c41378d0c94a7502c137826319a91afe347804109464bd435f487789a212e21a2c8ed10ee0d12457c21f1fb24d4202ec68f0082099402e84d5115e4672158c2b121ad194e32991569467148c28e8a79082e43a432f898f0659197e348821f21d201948eb9219008629e4834865e935f134404b49ad8386390a125c2d10495253e1ef9022925f142c26a8a708d0f0a6411e423384e20b4434486a70d7e240c482903d108a092c0008fb681e70f542e040c98d360afc8fc403b8076032425140a1814208cc02f80f2818b134c28586870189231e34c9092914b249484e48878ef63daa432cb43162a091456948058b8a201241acb6d16f6127c5b1459394aa164c52f483394ca298c53389af14d11f9624387190fc91f362a489ac8f4b010c92f46e394be29bc2308a5c8cc3297c52a845d14b919669b58f988c971b8c8454623a496042438d85450be616a43254617936a288c03d8a148b2709e41154579936e01ec5194539a2aa39e228ac2a31b4d0ae616882d505ae0ae2271ca5514be119453744b18c364c3a222ca39088a26fa1dcc6e30f4d0ade01485e282ef187430f8b6e8187030c0db83b902ee12c415b8194896305dc1dc82af0186387c0bc8b2d056f24945974177856e0abc1dc80c3036e05da1dcc7f903230ee40c882af018606dc5978925032a2fa459643b9856e030c0db82af032205de0bb8e1f07de05dc70f829915a608944bc8e7883231ff459780c302ee0adc15787fd036e0a645c08b830c3e1e3c2718b7b1fee14541dc860d03222294933857883230ee47fb899f133a0a6425893130af202e402581912082417422d81f501ca0414083814f162a2dd45cd91850e0a2d8c49b893b14ae0c0c467853903d115e614c872f02ba35142b7c1050dbd145628a88871bcd14562e982991ffe18ac2c58b6d0ade44521a9c2691c7d0abe06181b7056e0a642288353055e1366207860c86a741fc06142af85320bcc22c42418cce4f72089c46b213d030e4918353056e28ac597824116da044c1578a9d039a030c5bd817f229220bc41981210d0610548778b6301220f845a181a108da1d940f887d301ca1c0c7ef8b7501de37dc58a40c396da07340618b810b1205cc8a4882f106a1a0c46286231c521274060861d0a2a1982157cb2f15a60f845a1876508022d4c69093fb158613649c840c3818218743c7938d124e24bc341886501862a741e0862281872b4c11282af06662c5406192d708b6427c5a141139246384c15b82990482037c4918b6d01822cbc51583530af22dec08984510b26499c9914113834a280406082991a424fec2078d2508b62c545a183350eca20045ba811315a60d3c12c85a5848a356a2bcc579124628ac0d28a0104822db44cf899d06a60adc14c85d50c5219642c981d71fca07d491a93fb081e116c58a8b430eca20045ba8a53031616222c9c29901be2db40608b2f08a22f2a2bcc2b70532090406f892314022db40608353170211643c78da7271a24c439788c71b06367c4a783350aae2dd458a8fbb16c5090637b824089b3116c58a80e516ea0ccc122870505f334043e9424192462cbc515835317020be454e824116f6185c4938683174a188a120c92305f20adc14c8459165e28ac1a984b30af212c41208b0109660a642588241153a2e0459784d926622c5423783e109224c0c56944d989660a642588241133a091c5b18b2f0c662dd426083e10f0a2d0c56981a10eca2e941128939180a39c473984d90b4915e64918e1305f30d4c4918b810f1e187c597899f133a28ac0d287a516f605fc86d86170e8a164c2e2892712622d8c3418d1f20961f342bc845b0e06127485a8b750e0a2c5436784f1011e0be23d2c9231456069431e82b705321164597899f133a0d4c2b185d50c4e2ea412384b107c22b4c1488b43044a100473c8b530f0a1df43bc93fb03ae1e94692885b0b824cf458a8b750a7a070c5db4ba9924628ac25985d5034a0adc14c8459165e280405d84b104822ea45e5c8871a952ea631e8c0b21764ef2580ce79110f0894569440d881a4e3241bc0bb018227ea30cce751b460a8c7854353910e2e0a15bc35303fe0ada2cbc287065647d419242b7856e0d4c1158a2b0df2165a1a3c347224e2f2a2cbcb83165e2e042cb86228a130d3406b815c856f0bcc1a982b7143a2cc459985090f1e187c4338ba48a130f8459042b78c320f845d481cd0c6a28b430f878f0ffa2494514817d0ac2436c3a285c5056e288c49389311602239c41b8d1f144a07a4284857897530f845174619910e1ff48d48618910f23445174619945a287c2cbc61f07810d4e2cb835305e62cba1a9c22b0b2e0d4c0db82f3153a2e0c61583e5036230bc5bd876d0dfe2db42078b5317522dd430c8b630bba221a30cc1070c3205dc87788e110720d346164ba98f26073c3b686190ac218c446b8cd90e864b5c5d48b14985f06dc1f281b11706267c314876d0ba61d5c51f913b16a6074c5548b150dfe2db45d490f116e92ea6232879317522bac5b14c2d839e05dc94a81e898570d4c2cb82f31fe101e603c89d700fa27e203cc07900ee2b2a3e1c9391202) (ReplayFast.packedGroup 6 0x15c46d2439f830220fc6398e9685d30e7c58042dd85d2330c14f82dc98e70a7c75247dd828e32ba29fc53f0fba132486442dd9d2e0b747854ba996c615245ba4b07820a18324d5c14d18fd25d65d486b8879f00f41e78bbc92e325d47fd43579ce636841518f08812f39b478182a31b35017e02f8097101e26ac45a920d0f3a1cc44b883569357017c04b86f70df208ac398881707af1b3c5698acd0aaa2b2a11ac9ab13ad025e11a805f14a60b344078097160e0f5c16a814f27512c1e04b805f059a1a445298c29046a1bdc37386f9160e08ac16a8d450086203c4bd86cf0d8a15fc47d85f10be6150c43181c70131025e02f82cd101e08d404b83d705d20cdc623894b27050ba67528eef05d23cf21ebcb2d12f64e0a04bc05f059a294c37b86f904563514021921b0d9e025a11ac05f065208d41eb880f02121cc463988b512e24e0a639c6f70df208ac7a3881687af017c11a832707ae22d4243919a87af017c11a83d70dee1be406f457f8d8a15fc83a4a4b9e72292c76242cd98e63a948af8f3a846b017c11a82cd14a60ca437d914094a73ad45298ea4846b017c194822b1a8a08d432d8962960f1bdc37c822b1a8a029c11a814f160d08d675a889b1c69050e1628151069d017e396823500be39dc5708ab080bf017c11a872d1f020d3437d82c502862b4c4eb8f838ab22b320a1c72d1be2190c0a18a009f0308ac1a7815102a6458c0b290f48b370d5483a423580be0c2c1a582351cd61bdc2cd8ec995a6275c5668ad70ab23e043e58f92846b0d24115834b0e5a0c2c0b28ae127ca08d49bd8df10286311a11acdf10dee20dc0a189be80bf08d402f83bb95621cb46438ae1077614a46facdf51b910eee3968ae1162a2c4497c8fdf259d017e396834b00be37246e28dd71bb2099c5698ec913ad017e1a5872d022a08d456989d71d923b147388f9100be0eea764c5590aa62b3497c8ace822b1cb45708c870a520452643cec91f2e099c73a41158e5a2b841a58115190e4de208ac72d15c205941a58349008604dc4a589fd14ee045401280dc9efb000c02d487f87c2096233bc66d0cee22ea428c85110fd3da635a92b494af295c7298cf104e63cea7b3c3e311b53d9696b835c988311945c1482387be208a17bc3cd05ed199633186651882097279fd109281d15e62bc8d0a9a1f190c6e945799972338468685791a1e2f76a098bdc9a7b0f3469e82731c8a0bb47364f3185da2cb2602d383188d049e602812686870b741a1915c825f04bca064f0d841a26d2580cf0d19e104be580812f1b9d00d626b93df00693c5e7c0813f1b3511c62388ff69e2b018c66642d585aa4fd2789c6a3136d3c3609d8d8293b3277c4ec86510a9e1c5c4ee40d9853203620c0c18104d609a46864efd9f0a2232774c20f14053ad65298c811ca504a60948eb49be337c46af41fd83fa1832769c7cb14de28141078b82937318ec02389b9034d3ad66578d330266367a759c3e30c192ae60b2834f05fe39aa55bcab5156e1fb455c4a478bba4ed428d8a469d5b190c7fb4ea194822b4c10789d69d1b0c24182937a9d0b0554021923a9cef3b1478382e91f2539ae9bd88b49c3713ec8c84c999bee386a17acf8d1d860bd46ea44b7896e12d4009866304b932166428ec485ef32647cb8dd905ee3e0a2bcc5791a1d398e6fb8f8b1c37136c6844adb95b637de26984d51a19321e6438df1025a37d66ec82671b8937c66a582671b41376e32189de9ba73e4473882731a1535c61e2848a916b22d456a4d5785ee0bac7854d3d9e120bb47c14d019f2e3c241778dd8825304a409d8cb899bf368c6b882ef1a65333e12d82590cc6004c11e4cc39b46357c1748d70994b1d8c23c4c9b8bc20f9264ccc9904e6343c65c82f71a0d326673a8dc505ee39b2132c6a70d121af4891918c82cb09940b24c899912099c7cb82f51bb1192e4a2864b2145282612c825b003a48423efc7df265a4ce24bec94512f90996132826704da33224dbc68904e6483c019457999c2200c65c407780ee26dc03e931b141101de03d8077263615e264bcce11a1e0bbc65c42659ce634341328ec6871b158c1c64c939f1634241368ec28fcf4fc431d925d0fce16ac9314c899cea0bd46e24c879abe04b46e44235846a3b2474b82ef1b9108d6643823505d2376a643cf0b05ea372a642cf9305ea375a641d15f27c532061328cf0824f049c6c14c7f829233c263ec21b11f620c41ca874098f7007400a809897770e5496f439f97760e7a63aca5514820cdc4df4c7398e6098c1358e7298e738d41388ec693db3c1c1688ec493d726ac19c8ab0937727bc4f687ed13d526e69288494936f26ec4dc87ed136d31c6617849f11a931be5bc87ed16ed31b66ce812b1ba9314610d883124e5313e65f878a989b18f47e64c4b8456311c19a8b2c989347846404c47a756280a622c9a3133d310600e829285b7047c847894885ab0b546e582d11b910b5616a82da9777052c09e8d9e8dc31b843598bba987f011c5cc424987560922034c0af023601a482b44838906497261ac5a90b561ae48644c2fa6362d8a616c037177930ae5b78b710fda2db2041ca6514c6299c0418a6898173b2c76185711be90e7e6578145073d30166028caf025632e2602c131027a34ca5f4c13d1a1d069e04b809b0bc2069a5e5ca6b14da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca40ae47539e72375c7c891891d891afe16a8ab08d17053c9b645bb93da3ce22a1c1fb0c1911c62d485bb22f90ba62ee9368850322ec23841a79f22342c26b8f888273177402484ec823b33841518cc881fb04e40d3854281bb0a7c6cf40a1807e1c9405080dd0df2311407e806108a600fc06e86f90e4a1ca416688b481fb1be414040dd81fa028401f87250e5230f408e915904564ea48b48817014e053c02190f701ba312c28385211d4a394c79b84d30d7d047601f87250e52060445a803f01fa1b543928a470456028461e868b0d36086c39486f713c6233416e926d05d2004c00a801b00a2058408e89ff12421d3441f8837137d1a2e394872503021b549d49169102e22d437b8a47118e326456540fd814200fc392871b00461a2c030845301421a2c01f80fd0df60c6c394914127511a2e07e86f90d1503f601f80a106361ca407e9159131e4ea207ec22b007e1c6c01187150e4a1ca40c080fd04361a6c3dd88b50ddb086c3cc8399072a08ea08acd091f16136c7c440fd807e1ca439281810e36028418d8817116a1bdc7a340a1807e1c9439486d50fae03f410d869b022a0b2437c82b50df60b5461588fb165a1eec1dd909d0142177462784f0814302846388dd4822b03f434d91f9022a1a2e01f82818e4a1ca40c088b4822b03f434d91f9022a03f401f872905ba278c00a812702b61b7c16a89e8822b03f434d811523f200fc3eb87250e520604140411581fa00fc36a87d70e2a086c34d87990f761c94394832505ba278c47d83550732011c0ad878b072a0f1468c85e10229028646a8c2f18e21a2c79b8d9d1d863e2c63680a08c9726944ce856f8fda26821ddc5d30e9e1e2a18bc68919050bd614d8f04827304e469940fd807e1c9439482cd116a1bdc37c80fd05ea1c6c011828085eb08ac16688b521d22ed45809167061a29043df8883159a030417a4281916a1bc436a821f11f61c9418c871506aa166c3c585f70b5a178414040fd807e1c9439482cd116a1be411586f7102e0b54558871b1e8d00fe07e803f0776192c18b937a8777126c01f80fd0776087c9c187308a87373c0968f38877700fc07e82b326f60bfc4be430d8db61bb492b41399b0604e46cf411588f6081207ec0fd022a1cc2158d1ef0c19045601f8115056a1a6c36d82b1069629fa158c80f007e046408a80c901fa278c81681291986311a08ac115056203f416686f71169045615886f701fa00fc08c92f9022a0d2c45a8b2d190e2b846448dc90c8614a45ba411585621bdc37d80fd116a04541a742f59b06357c1868d32856303f415882cd077622d2158c03f0db60eec15987010d32046407e892b0a860d2c61588b505622cb45708df10a160bd22a1c03f056603f42a18e0d0dbe045445a4543807e0acc07e8ab8877703f4398880f007e1b6c10f86f101fa23ec46681190df215bc1a586e50dbe495c1dd8543003a00543cd8c8520aa0bd43a991090f161efc1aa86b90b5e16d40ed475382ca13c456d456f807e03f437c834f05fe3b2408ac03f023204546fa40fd807e03f440783d7856a1a4436d821f0d8a23ec816823d0d0220c400a852d0bc5069e0a2812b1bad03f63ee803f0db6087c362872d01960f5c6148a4b01fa069c2b782bb0df645c461593770a162c1a2b7c0fd0e5a30a436d821f0d22203c47d86c501961b3c3808a330ade17843a9821f111a1b7c97e8a72834f1b3c6178691101e23ec0d38043122e1bec6158557188d245e407872d04562f2c48b8c0481fb1cb461486db043e1a4440788fb0d8a1a0406586cf0dee1be43cc839918161d2460d808b038e03f40ae4c1b8dee1be43a4856f82ba1834057856e98171be404d8e0d03821b7c2f191ef1c252ede37b86f9200d2c1e6c18d5f04c6352a580cc0718aa0aa45de40fd843e042407e836b1f891f7601f872d14a60f5e367821f116a1bdc4668acd07ae49b456890cb15951bb63cd81da849309240a08b0084931f746c1422393664e0a02fc0471e7d00fe02f8249008e1a6c10d803f0ed2203c9c18c35281d00fe02f8249008e00fc11186ed00c21cc4367935f12e70f8c04c48bb84223fda229c0470d36086c11e910915ce503a124c03f0446017c229818104911bb616a83291659092634d821b116a428c2fa879d12e622ec61a824908f1114e01f822300be1a6c10d86cf0d8a203c45d88b5185e49ac3c0878908a61bec615900d1836162c46a8c71181609a468444538d3649ac45a89e304563fd48118c1b0b160f8c46a88db107e01f4639403f80be00fc02382dc873f011c34d821b047a498488486ed07c6503c04c845311f50b7634d86f9047906060c08bb71d4900fe02f8c9313c6088c37c822b073e00fc111805f13c61be411582dd20462ac41f18b07065100fe111805f1926278c37c822b073e1bdc10d88cd213a1ea434d823d204601441bb875914820e5441b803e9927017c34d821b0dce1be43629023101e406c3cc8c7c8447017c6498222807f32bc6ce8d3b1b4a36440dc803e99271a6c10d87690e5a203c61a8bf30f15088e02f80c9057e1a6c111872d047a3fd4811801b09e2330c61788b5192637dc66584d71f21330e34d821b0dce1d6447d83950f1616a435c901b18ff1e641cc4c2d985a31525dbc181176d2fa65f48da298e70a7c6704bb7976e335241fcd3b1b3a) (ReplayFast.packedGroup 6 0x4be6868caf19c2341c05187cb057904a600b804b1145049e6388c2a822b398c0d34035807e00d4032818703fa308c5fc8ac701971adc1f0809b0272024a01ac18703fa032c01a8129058a0d3a01ac03f019604540fe8187046a00d44a2882721461e74396849b043a0d3c4f48299057e41e464b82d51e26340201ac72d024e04a409990e913c60b140978ab7192e00d490d825d047f198c220412f9ba6052409b8cb8824f1cb432889bb069e0a6415982bf0af2340413982d48197045424d8235030e07f401f821d01964e0c097812705b643a44288ab0825f045401f821d093607f40c3823501964e0c4a289e910a209241f58a5707c2104a065c12f0936087432889bb10a21b6c1248c1714ae1abc3488ac723fa462c06586ad003a01bc55f82970efe25fa08ac729007e061c8e481fd07c204544d88204847b136c8b141339bb234340998f90822b1f5c392803f0d661b5411a818703fa291c6178115189633c46128f3a822b30bc01f821d0df62b9c83c8c2b077631c49368114846b07f437b86f901be1be40c381fd069e061c01f8235158e470c12e42358df2004c00e82dd0dbe4ea20c3c03f047e0c1417e823d030e08d486982f707c217e42fd8425189108d611f803f047a061c1a4822b01920bf40fe9163059a0bdc7564187847e00fc11e8235043a061c8698e850bbe0f8437b88cd01c61f8a0c3c23f047a032401f830909360bf411a81fd043a0d2437886f70dce23341158187059a0f3c18b809b0bba13b435b9020847b08f411f89e3046a00fc18283090a8639ac6e98e8d0afe14842788e63185d15fe11e823f058a07f406f4543847a08fc16281fd0c9108f601f823f06120bf4182823503fa08741a4812904563a344eb8543188e233411e89fe8a8704a41ab9163023a025c30c827309b61f2c6e28a0b0a523f7c506423d8dee1bc4811823d1fea0f7c3ac8051072a20fc4b2841f106e1b8a079c3d301e50bde03283e10bc2097c331847907c64cd415a423f807e07f411a823f0e62019418a91f507c225dc61f93a880db02848b484d700d908fe11a823f0e610b6e09389e314ad08fe11a81fd007e087436a86b30e321f5c09789d714ae1a6c3408c470d361be43764235807e07f4367823501360f848eb423583fa1cb40978725093600fc10e8c050e4a126c348803f03fa0874373857f0bee08d41f08aa9040908d601f821d0e4a126c34886e70afe17bc357901b0ace221a050c0a119e107f60fe8729007e08fc2a182350fce25148518607079a0964244806f272d08d60fe8729047e05542a1872d21d2278c11a8b2d116a0b6c16a423583fa1ca401f823f02aa150c39690e9058a278c10e86f7119a147c278865f046a374c68782f70b3508d65588d01192e08d426b8aca8cbf218c12c459b9cc62c722a1c34b03fb07f4398859b007e1abc2a1459b83fa1cc40fe87d7047e00fc2cd815f0cbe1d2a2cdd1d702bd07f601f86b303fa150e611815e83fb00fc38c8725047e278c0fe88b514ae01947b291f483fb00fc18f87250d661b543eb821d0de240842cd85ad0bc217dc0fe44b789da0262151c065221108fe01f821d047e126c0ae834d0e5a0d2c151897108471f9c9f8863b214617d430186d7079a038c12d8bf904b2498c33193b50026174c8548700854708fc0ae834d06961a2c115872d007e108c59688b505461b6c3328a0911de1b7c372870107c20bdc00e8c7b132e308c88483df0cde3292151c35719be0b5415182731b96325c6ab8bf9079a025a211c15d069a0d2c01f84b7104e282436f879b079a0f1c0598422896f08fc01f821d119a1bdc0ae834d06961a2c115872d22c612dc1f083cd07a6150a25bc0e317f223ac9da84b71cc62d7435f8cdf0a1608d235fcb1d0a962c6a345c03f0b77253c66744418cda1c0218bc3e105690bd60eb860c85b734041398c9685ab39d46e282ef1c890b366048bbf18850ad603285e12735092636d82b50d3629fa11fc03f0d661ca43eb872502b60194611831508a64ea201ac5070a4200d411acf8d1baa0bbc78241819b960a8c6e2411d823a32ba073cba90aaa152c5af40a199c20a6c664406d9cde0bd479b403f814200fc38b87190302039c3458725047e4494036896909e2029c00990f70e5208d416690e9156216ec4d589d881cf00fc3928729046a0b340508719030243a411f871705aa275455a8ab30aa6375c7c88e711d8a039c18b423593c6060611f80a1007e1c5c38c8729030209249d48441007e1ca412493a90e4a0b3407e82348493028401f821b0d362f8c2b386d513662bb40c0823f1371060611f80a1007e26cc38b87190e4a1ca436a824903021afc9d48947046a0b6c61e86f515d908d6050803f0e3208fc4ea871713ba277c39287290ea6454c4b782351eee271a3a9c2990df6285c3a946bf807e1ca43928181049208fc05089b30e2e1c6436a821b0d362bb435f82db13d2376c2dd46bf8d3600fc39487250302092411f80a10e321b544ea82d5056a29fa11fc0a1007e1c643928729101e08fc4f190e9029e0b3435f423f901e028401f87170e321ca43ee8061047e245c9d4423f901e028401f89b304361a6c023823f24a22eea407c0a1007e1c6439287290302203c8748ab121ea16ea48bc949015e4f1409148bb961e4b3458a480f807e1ca40b047dd807e)) (q (ReplayFast.packedGroup 6 0x3fda036c9230c1a248c0ce8a2b07be2d0c3c7806d16a61d944f28b1508d6032c5c687d481971c0c38288a916e901b6491819d14560f7c06581cf00da187c3c78011124610ac3a1875f11aa336420a892d0f6501b61f38457069a248c5a184611456067c4cf899d0fd6004421588b5074e0414284824316da22e4414806d0d9e2b9c210406d92462d8c2e6807d00da06ec2e981730b16216424e85f3257e0c221d3c34d07ce2d0c3b2899f133a2c542459327208224040698939094a4edc5ba40cb882606741d389230c3e10ac1ef80cb1685104e0ce89231fee0a6422b8923033a18344918a2b12460f7c6138b42833b0f8c0ce42498aaa2a520cec2e907c606741f1848507c6104c1248a5f141e0f7c52e87ed13ca2954235909f12722404233424988261e3c3f689230492083450f8a21089227941158a1b08d61036206909e88270f8c491860d033a104c242c923073d104e1ef87ed21fe1e441f38611002210ac22985cb041a1b8c52e8765150a066c49c893d1202214c2098a63090a0414978850914ce152c532448594ba2954233d3271481114e3f683e70c2208d650c8234882745ec2aa8a6714ca041c28443f58caa195c2d143c986960ed639886c514690e9e491822b08922d4a124c60d081e4aaa0cec01114de0834517401187c600420bdd2eb12d505e62e191ba82eb2a441228a8a81db087c870891081434a8c114401192461834050801081d7158c2e98abe80230ba4491801101d6509c5a940eb9246004451587690fe60e4c1d3892315a62d8c03e83e71686067c036c92316c62dec535824902f20f245b640358fe6454c4be40118ed2248c03687eb0022287c1c983a70c1a28a42b08a23145a184450787eb0c5e1da4215908f284a288450d8791039e11741248a25041e26d44568a27033a13e43db805911962b92008c06d0fd61da44918393074e18342e587eb0ed2423ca12845705320834531895b12be29745208a6914aa01f40cf8211137e22b4533824914ca2e4c1e4803501da03ac0bd817500210e9e367842080db248c036860c87271fcc3b4875f0ba61d6c24a902707260fd2036c3a7076a2884224876910f611fc03643b588260e9e1d3876908560ed45168a0f0c221fcc2108a2308a645ec1078a27115a26d2229c79108450ed61d387690856172c1da86110fe61084221820d14ba29a45208a63033e01f410889bf115a299c2a7917b098223d447b8519117a20b43d78af509bd110e3af84418ba61e2a211c81111e9104ea1383ea874f1e241c983a7082625544a9864088270e4c1d38789041a25744b0864087eb4f0c2c584970972006432043eb841a297a1e8c1bb11fe19121dac20d14d90e7e1408f0d137d0d7e2ad855916b90c868a9869f0b7e1f7a187c92314d50c269258b74860f248c70942e99246183216ec39310350b6e0bf922685ab319453e42cd91ba238446288390a1e17a40f442c58b8a00d215ec1730b1205f2159c49f02f22fc47e8914884931bec22b423d972a165c017423594422a1450f41fd8f262ba209ac135195a32da09ac147026a050465441a788ce1194545413b827605040a38cb08277361409d8cf2830f28842308a1e825f04bc8d68b46825f477c09741439a7e0dfc6c9413986fe3dca099d0110da104be8d98a9081972864542406d80da4472050c775036212142b24077926e1464258406d987a0e4c1fc405f87a20d7a01fc4ad0e1900d630a844280370584709400f807e00d4035800f0f8a0c1c00d81531846032c5fc401b807e003c01a94150d6e0c1c0a191c70e52017c00d81190f8a0f849da806d0846483441e834d0c061c4c08f406d916a30bc6e9806d079a0f1c1e98e6304560d3437d807724da2e7c05a406d823a08f41ab405f803600d40078119007e0c1c3e287290df208aca0a91c702861adc08e83570c32458c26d8643276a2b2c69e8b1c803700fc01a800f060e0afc2dd400f807e00d400d800f00be471c03683e1275213647e2405f9fa61ad40358ac700bd006e007803f006a0c4c00d93a900db053c3d283e1029e1e9410e905915020ad200dc03f006a003c18e801b00da49fc7b4893280db011c930806b188a208c229401b801e011c930803f006a01ac411839e801f00fc01a800f00d62b1c099400f807e00d4190821d06260c7400789e30036120c0978e6b188a295c3678c2f00da04e411580a100f6301209cc035007e0c7400789e300360c84241812f1cd601b452b86cf0eda3114129821d0df641e446383c707c21e043c481fd126a1d02097c01b001e00d437b86f901be01b6082835c8037003c4f1803f006a0c74189806b043a4ad48f686630ce2295c18788b5119a1be428f822b00da0ba4565400f82720f7c0c38139007e00d4190848306264ea4129801b0eda311418e8e6b076a0b3c10e902324c240dc14c86fb20f201446158733078e0f840d383bb11aa04bc7778f351b063cf479d8f271e6e028c36983f50d4a1284007412f825e311a0fec077024e34220d3c6cf0f021e2403b858b18e234220c3c13907be00d40848139007e0c8424183132752094c00d876d188a01ac10e902320f20f1c1e987310d9e1e043c484cf28421d0200dc18700360b720c3c69b007e08741e383df18fe1bf48114139806a00fc03591ed02670c84398412f97d204bc09e82751b41) (ReplayFast.packedGroup 6 0x2dcc322840111e62dfc46492ad14610b7601a85e10356008c1f388850a860b74427854720c22cec5b284010dba2d9a2a3cb3d16de100436e8b7085bb0b741704543931a41844c8451182e605fc16e899905c1132e01a85e10356008c0d2863d0a0e1bec114845102fe144439087370a861da451887f3099619722a1c72127fa122c2fb860503a641048a5936e8a23178401181a50c7a0b7470f81c917d60b843bc8673038d143e01a84e9035613f40d2863d0c26260c4c08b21164e17845958abd22f623cc3418a8516661da49978a310fe64fcc58284cb048a30dc2e045098f0a242227ec3e100690e3e31f820f12360e3c50244e987c600d2039c02f0e8e01ca265c1a50ffe14f40fa81d3111a0b848a58158894f041ca034497886e10bc1f18b3086df18f48e38a6124c50b760d2863d03a6241c0fa836f020e19bc39e82dc83cb078c0f28d4083f31dac57b40358c7e0e7c01a83e503f200d40c287f303b907e601a81f907c9114e082847b065507e610681f888931fb45bc4415845611441c9c43900d90d96227806d10f210f41a6c42f16a907e60fc840f0c7e236c01a8a1d144210bc03686f908a107e6106840f03f200d45108a2f0f2606ac96b8a2714361c140c1839283f328bc51081cf006a28b4510879303564b5c5138a1b0e0a11943e88183126e28945d386fb271208aa0d5c34d0b7a06ac0fc434d820e1ffc5c342b98eca11ac9df4035841a00d211acb7d086e2d4204ec7ed168d01662b789a4806b18fc02c8035013a004403687eb278a288421b86f91459027631f86f911b50166106863f073e01641ef8a1f12aa254c01a84a714360d34a138a2f0df628944cd8bd1144d016602c86f9006901661068a2d14420f7c02c9425013901665108a1f1436117421b80350022184c31f862f073e0d3437d8a25013a1fcc4568c8d1e82289c15c84f900b1027621b8453145d00d6008809d006a1fac4b7822b002218fc01a806d08664aa201ac01104560274a1294270fe600d41068a21147a286a04ec20d0139061e608894c813b004431f823500da061c115895312aa236c04e86f706ca28a451285dd0182288c24f85550a22230c20a81e321dd0d8623b8360846b061c253823486cb1fe43ac836508f2406a11ac18707be075c00882350ff21d643cd83650dee1bc43b79213041a1b9c3fc8955143628bc50f8a25203623ec235876524b61b1423c8a270b52248435c91c70a8d08d61068234881b2c5c2358b44846b0f7c1158a1b145e287c516846b0f1e10320cdc3332699061e1068497089208ac00886130c7e254c5108a2f08661e4c0368235145a1fe43ac88cd0de212e451486e70dee2aa42e188fb144a287c0c38aeb0eca066c2aa8a22846b004431f822b144210cc0368613073e4b5c11a4497841a08ac008863f143628845178433092e1e4c232806d174e24dc3e891850e06289c454839e897317dc49444b1912a125a22bc43f08ad129e31f89e5073d115e2198b5486c3075c008845718ca0d8486e44a583ca3582250c06d087e08aa132c26704c912763f8897084670a6c119449b8fae44d224cc7d7226d125e3c993ca850304941404485853227aa157c011055d119e14d84e887771d9c1dd4459829e1e9222bc011105500b62dc802c876700441d9445580221162228c01108a1113e00884548897148446344498cfe12621ccc7970731090e2308242884306c45624397a1a20e5a1edc5b109f90e9e3628a7480b310dc02c425189360942184c1df147d0b762b48a728567077c1ed40b18b6a02c20eac7d90fb5044608b8023022106762f18d44801f003c7a0406d8fd6003a008c011124601b4535410389f6040c66b81d503a6129c017401187c60674008844b00da248c5a981cf089e08ac4ce899f085628ac37b8b6d05ba2dec159845f16c50b7600887f1124601b44ce899f0ec21bc437382dc833b0f8c036892307be18347fb8a2b002201b44918b43033e2e0c2258b5308c2073c227822b133a267c21587590dee2db4184834b020a06741218b63105e0acc8a48ee516f50c265c18b53168611841158b15091621944a8827906110c862aa89f881970d2c31c9331258a492c08485af0be6180c0ae88fd25a501b64918eb3124601b41f1839e80db0044190806d25ae3b441f18a5d14de1d94507819f002201b41a5895d12c2113c2258759033a032c5318a6708420e9c5344421900a104e37b8a6486430f8c106801100da0c847688a2e86430834008806d12460e7c2258a210f26073c4a989550c26113c1158759069606740658a23144e153c19083a799f61622190ca290ac20c821c9c6f714490c8637b8a2501824ffa0cec34b0ff21c3a036c3e300da0f7c4918011073e1834225819d041a29bc4b0895d214a1c0c48f86f708be0e4c419419d8022113c115844b145e286c5108a1f0fde0c8413c891f0dee289c5128773142a152c1228e9a80db0044225844f124618341ef87c9091625441cf8c11033a08344ae84e314aa164c52e9041002609640368a40833b0044225844f0f92122c4a88c110456061c50d89531442287c13c90410026096450a806d848a3a62008c01112462e041f191cd002301b40088923033a2e0a036c3e3033a01b4187430997c23a620ddc34b283e4a72065d2c502123dfc47e84cb013101b6491806d033a))) (q (q (ReplayFast.packedGroup 6 0x1c148338d2481bf27a44f9850708f21be412d822b01be275c1a780c106661692050c023006a0b7402cc09106e63f7202bc05702f200d4011861307c601644fc89ff13e2155424f817f0aea237447088c510722aec060908925c9016631f803505821f2400c802303a60f8c02b80a1158626344cc818713020b6c4ca40578f92015c4fd89910141015e37b802380321f2402c81e88033083c00c8035004605cc11481df0336141c02b894b10e108a600c802302e61f2401a81e91296061c2078ac3012226144ca899b1736264202bc62900ae158c0488afd072d066e31480570ac6162498c818b072e27ea0c3d3fb12f50066107801882070a6406f401980461f2401a8103003200ac4a583fb1fb9008e10781730f9200d40d280231586061c4a581e90206349401a8ac303ae252c94186290baa069491a88d8804705cc01a81a50c26008c0cd879b045200640158995131a2ebc2a7917b272225ec47980e5135108a60cd80230f9221c4081419b82e61f2401a81e9132a26344d0854f098234849c893fb0f1e116c072906512f505ce10782c113121f240f4803513ee040c4c48589031e01cc5e940a1806a0b041f1863f03d2040c0e98ac3004606ec0b98d2108b64e4407293fb07c2075c37b93ed033608a45a08b7316c202845898ad11bbe0ff43b28705111e09142f588cb11a60ef4181886d06a24b8c17d82771091066e01a8d2108b60f849fd9391238e0394561863f056a0df41c7870507224f242a784c1159a066c29b439186fa2d745658643222e066e469886d03362aea1c7cb5f16d22b3c073849f048a3b521becb11161a2b8c58742b5967e2cec58492271679074e1f18b230df21052081c4e903d200d431e85e10206074c5578ac3030e27a44ff89f102fe0df420789f30ff21b3c086851b0ad2070c15a89d7048a37e21bec17f006a2b0c24b89f883a707a4081803503a64fec4fe89ff13d21c1437b89fb0a96266c9c0940113e5074e0e9802303d2040c01a84e9037602441b9c6f72135074e0f484e9020600d42f081a507c24e4469093fb06de039422d837d03a60dcc4a18b2b167e2b3c12287f90df2408c71f822504550dce5888b051562153c3fc86f9204608ac1128e8a83a72c345af8b3b15961c143b287d312761be422f41bb8bc206949c88d210e3a0b840e483ff0822005c0a9814f06e5040e01a85e109d207a416081a5131627dc5a88b2307c205fc9fe8b390bee180430381d305c206648a581bb094e040c5a59061169906ee0e9898b169e0e3c5a593b9169a266c0dd8b0a871f418437b8b4c86fb103c26e42b996ae2b0c50241e983d2506c1c7863f09d24f540f48b85087a01b422a89a306ca00d430983e12722348456193fb09521bec45a8b4701ca116c6378b2d263a30ac122817f0e8a152c27c90fb0aee235c299888b0b42167c1e141e9871e1fb4774838f0fda13a49ea89a30c7e0d9401a83e127222b0c9fd84a9116a10345a280e518de2cb4321931d02fe170c3828765048a00d4309863f111e0ef499d85a10a6e232c46988cf0aee0c0c361886d12760df42ba819b057208ac2f586fb03d24b04093438f841e0e3c01a93fb058200d439b89f6871f13a401a85e1058206943098187071e2d5c5c28a0516662c641f093911a422b0c254843d15ae0dbc5a380e508b62de45bf824502fe161c3a285e721f615dc8c188e116ce2224048839124a60894957438f89d200d41608613071e10042678ac313e2280c4f4843d07c221ac4f944cb8aaa45e2200c2c1006a170c2008ac313e2436c501438f830e13a401a82c10996133c26580350bc2069431e86131a42103c22d84dd0ac612a450189e913fa27cc3c793870eca27ec84289f903f20e3a26ec4dd162512a60eb84a9034a1ffc6928d2100e645cc6078963005e070c0a9890707fe10441b944dd968208a44cd8b72899f061c4fb8b5107c2122c4c944cb8582170c2008035034a3484692840f08b603942678b1716ee2d14382899b0eca2b543e98b6f099624ea22fc86908bd133e01a81a51a4a0394690845b081e170c3c790db160a2cac5908705230a266c55e893b1652132e43486fb08bf066c115440196aa436c591410d8bc21b3c28d808f011200bc086850320f90e9e2f0883b0ed24d2c1d3878a858318fc160840107ce13a437c836488030f9c22892db00d90b0610782c0871f16143a78a3485830b0401a81a50c7a0e3c4ff84fd07c610021c7c2c109fa170c4a5894d099600d41f189f1071e221422f8a02899713a41608035034a18f426584fd041e10061f389f113e610bc2008a05179e1fcc5e6876913d203ac4eb844f1391132e27482c1041e05e44f889f913fe22140bf8a03092f418416ec6f713f501ce7ee818b012248a40d291730baa1ffc03942c1806a0b7416083e3092d01ce4c9873700e60f341b74497834a45cc0488fdd0ffe2f1c3678b9b17f613c4835931f1302125420089a4858300d416e80911fba48a4268812507ce06dc1f083e30d9e1c84278873700a640dc820848b08be1fcc22784971a223e64160808085bb00d416e83e30356008c0d291730baa0f9c31e83e109ba132c8208bd5006a0f9c39b848a89970084339931f1302133c200838d0ed2269216ec4fd09d2143c21780350356008c0bc83e70c261784265851105ba02845a08b610452) (ReplayFast.packedGroup 6 0x22723c6c2990f19009e14c802690470a6443140ad853202b20edc29903b5206e14c898e90230a6458140a9853202a2407c29912ad178e14c85e290130a644bc468b8d1608aa402c2992325200614c91f88feb0a6454447ef85323ee23f3c29926a11f8e14c93388fbf0a649ae46e585321b923eec29921d91f6e926822a8fb349bc11544af895e08aa3ebd27104551f5614c925684a3094411546458c8a08aa3e9c29923f51f465d5822a8f8b0a648a947c39c3208aa3dbc29918791e9614c907a8f3f0a64811479985323b82005c29900151dfe14c8ff48eef0a647de46ef8dde08aa163c2c704550b26164822a857f0afc11542c3858608aa165c2cb04551136226822a85770aec1154289851208aa143c287045508ee14c823a84730a6411c434f85320d3a147c299051d1bae375822a86930d2411546fb8df608aa380c2990e01038614c80e0852b0a6414a429385320a4a37ac6f50455115614c845488a30a642284285850a08aa066c0cd0455034e069822a8eeb1fac9d845c58b8a08aa03bc0771509035e06b822a8ee701b478744f38a9a20042cf84f28ec34e54017475b807a1d6c14e829b180d1d6e62a82a117fd0ec61d483ab0b150e9e3cf83a71c2e20fc14f8dfd0ae23c121d3c3a707623f2226ec9df003226f213fd03d04fd10b626e842c821f1374087471d89ba1c72086c4dd021903b626e80ec879313741e443b589ba0ed2099c4dd02650d1e26e8346807f137401f423d89ba08f21ebc4dd07ad14fe26e853e8ea71374810449d89ba12723a5c4dd18f91d1e26e8c508e67137461a472189ba451a38fc4dd115d1c3e26e8c4c8bb713742ed470d89ba21c2170c4dd05c11bfe26e87768dfb13745d046f989ba2022376c4dd251d1b7626e93da8da3137457343db89ba0f6a361c4dd130d1afe26e92de8d6b137451a46ad89ba1c7a34fc4dd11f501fe26e807e85cf1374173468b89ba41e2340c4dd26ad19fe26e901a8cf713749fc467189ba4172332c4dd17b1197e26e93d28c831374320465d89ba3f0a32bc4dd2161195626e90d48ca3137497b464989ba2aaa322c4dd1b8106ce26e81b28c5b1374834461589ba1e62302c4dd106117ce26e888c86ab13741aa45eb89ba2bb22f4c4dd1fb1173626e8fda8b8b137437e45bb89ba1a02017c4dd005d16d628a8f0f1afe0ab472745a5853a33122d1cb911ed5168643e8e5288c713740e18efc887710ec53641a7834e118c55045798af2103c8c0459b95fe31948c0439f873e3fda2cbc6972171164e5208923232d163619382d91561161e95c83f28aff316c46f8be48af340441ff89068aef39341568d7a8a2b15dc15085148aef39e41528d588adf1604316417b8ade05ec2bac01912b905ee0bd856f9246267228bce150efa379219ec21f0436145c19e456589ba087c87045438a862cba2a3c63f2655150e00c932a8a6f1e6c99c453380da3e1a288c2ad1c950bb677d8f6105da3d2227ec4fd14f5137649184dc8a1f1fd49d844dd933e137460891e68a1317248a1450589a6345a27ec8252602363a274c185175913764a689611246083c4cf44cf9ca2397c1c18de289530aec80344a7a3822c2a24bc50903bd117e308923e885b0a2c4f0441580e203ca206cb2f085e2d4a200c439085a297a1fdcbdb1a3a405466540c38032030a1e8c66d0cf614121dbca5514de11bc51c43b1853a34dc2b88d74874f0aac1528dfb0ae23bca1cbc3331caa39041728e3287231e3c0c1438f815e1b947de860886fb3fd41d843738b9645da1b1c74f12fd0d4e0848b8a85bb0734952419b86a60b744e5846b03350d4e4fa89d108d227ba184c55b22f10c0e2ee81f885f7258c19642ef85de11ac2368a8c85df2c7c55342af88560aba16ec46d03350b6e30885cb07a10b060368f9885733bc47a282ef1ba10ad61bd8f328567061c1598b59085e2cda159c43d086e2c9213bc053218107a61d4858c83bf07a40ef8f6d06a508a612d91fd24c6198c3b593350f1507a60ef8cd104c633720efccff1eda39820e9c66706e106ee12d82590cde007c1b8419b93ce11bc4e6418780da030a0bcd32708d6439c84f417383421f0c5d240df887a0642050cbf926c501ce07d815c80af170c3f690da806b070c0b0402380220d8a00cc20f00320b0401a863f004601cc0eb80571c5216240ef8fcf00a6062c4d283b71409015e31f8035058200640118073034a015a039c5e1034a27dc5ab83e107c64cbc1b78b39179a0d945918ac916162d54227843d048a1fcc7664023806a178400c81a50582008c0398fcf134e269450282b916fe4e4420793fb07c60dbc5a38b19166606ec56b817f048a028402c8b6681432b5c59980e516f2153c0508ae316e1028637f822b24ce089471c4073804600d400c82c113122d5c1f187ef074d008e01a8019034a0b0431f802300af2ab400c89a503d1008e2f081a516aa2d444fb8b57089e0f841f1932f06de2ce41b28b2315922c2c3a2843d048a3b2c3be8ecc803300d416080230032083c02b80730612252c1594073931201cc4fb40578b12063c5e94019841e18fc01a82c10032008c0e981a523de00d4011863f058200640e9805700b227fc1f189f102fe25344a583e10142141c2ef87eb034a27a406f87430eaa05cc4fe8a4f021a005c82a41738b8643f446b88c90a96)) (q (ReplayFast.packedGroup 6 0x1ce40bd82490e861bec08d8231058e0b0c2a38923089e075c214845b08ee1df43c181771796217463a871d07c905de2a38011124610ac061801902ee30ac46a8b8117062d0c0bf878f0f66249c498888b1a3e21942ca90fc816b092431e81a70dea1bac161817b0e9e1a2c36280b5034a223c3589030894f1bec2a9855916d102d608d8abb0492004405a83e488df266c533439194de29b45328a6b0722299a04ecb45013a2d0a05ac63d036202d423b844e88a7046c1db8abb1246114c204c409153d114e55d892302362cb423791e888132a743f68aa086ff1fcc1734249924618341f089231c26069c829811b058e0b2c161817b0da21df43c087830e6205848e481c1012205742c9853d150617020d3c54705860b1c1bf8409034e09241cdc5e11576113c008817b0c821b4408d842b078a31d423c87eb0185092618381a782f610242f086410a8e0b1c1f086d10dea046c38e81a709220f141cd84790fd6114c1db82af0df60b2c10188490fb20922247c337188d102655d88d7089d0f1637a868b0bd21d020d3c17b034e1afc3f982e70c82088c24483cd0e65069e2a3848f034e0e6a1bfc4cf06fe380c1c08e0886ff0dfc43a439b9222243a0d3c1a7094d0db61e381ba83bb1e0c0064185830a0772141c1571a4a384a130ce611ec60e0479942098ca646320b7ce1b04c1050e1b3844e82371bec08d4139802210240b7836c82370824163817b0a8e2aec37a813902361c9438c87270f761cec39e814311de151c4918c2b07761e2c2ee926d18e23894741838b1f51046e161823102720f1408d866f00220a0c427839b10550f161e383c5064d11261ff844e850704e408d873f262e1cec337844904120b1c161854711a60ffc415411b82721bd455d8449041208c416382c3002205ec2a3868b05061aac410832b118a095435b930d07ca3a9c1b893290bc200940b680070bde18e408d8af1204a165c490cc1317de0e2c64e48d3825e12347d28e21071639f242ecc151c151f0e55d844e86b3234c19541398272050e22489231252112416582c31246006a09cc209058e0b0c2a38139126a396209cc2c704122aec22783e712420b3c11882cb027235447248ded01460d6447841398412151c1f382cf04620b2c0a187c306fe3bfc478885d1fe61e0409c47c387ce08241678231058610ac6ff88f110ba3fcc3c087c2926b3cac1bf8e0682730b0c2a3842b17da04e43e149338e4a05ec4918223116924b636886c50d161d043d1844e9253070c3064921841211242a382c708a60b2c491860d1c26070c3eb48eb91d63d5a48fc3cd07c9246e78c91a11e45245e2e985e103291aae35586af064d24464888e7f07063992488c38b06fe3dba487ce0f1bd20e04711490192460d7247fd3fb11f727941cf445388a63a2473383831bd9238647083811b263dcc1328eb891c336e47d782651db9114e4708f7506fe38aa224c453020a2aec4918449073d114e55d845291df3a2c7d9838b1c5923ae1c08f2a91c30e041c58e1088a7274c2274449a7f6113a190c6f517921a2a104c453124608242248e1d0ab20c82224c2090892114c37a86eb15760b0c40688e102f6248c535844f08fa0aba470c9230ab2152c4fe8fbb1c25082649184530df62db44fd835f0aa62da47dd8209152d114e491845311c21bec5b648e185960b0c49188e124aa039a470c45308920b0c008892308562aec40686cf0e621fcc470480d8fd6196a229c2c30462112455d844f08a60b2c406854b24aa18c4533480d8df6212223ec5eb08f9112638d87190df62aec36a8231002205ec491842b089e1c5437a87250d161c9c2f48449101a23860c88a6a901b0044215880d0a9629940618848901b00442158a67018618c61018a988893113c0bd8923179630ac34f83bb01ce23542ee85610f161d0c39d880d0c62152c22446318c3a248c2158b7517061e3c3d989270c62072c0e6842908f62a7246fc16113a9237616182cb02b523664918b6c91af00444918af30c19234e1e68328919740bc34c87008317062c01748c79dd638fc1c08ebe8a8f248c0088547165d08b61168603175923161a4817b04624bec34548c38df219022a3c0110a8e230c00c8a588a8f07ac2a3417182e200ba2a3c0110a8d230e0088a8e80ef1fb403b42e59e863aac1728ef490d74bb4535445788ae21aa457ca6b16a610dc5c048a390fa29b2450c69f0f1522763cf844c912b075c23d910e85c31784170489194d200645bd440d803210340c3488f8d3e0e32446ca5d14de283c52c890f14bd222606481588e6b013439a48858d7216ea43ec019170121c634d86870df521b65e5801909422e02435ca5f086a29b2434c63d2236086c01786c300aa1492431c02f07520e54483485980da323a424d2bd152d20fe54b8923257a2db2406c92317960e8e5c0801907450a6614c880c8a6f0a6429b4241853209021c7c299071d067614c819c86fb0a641be429185320a42115d10d04550d8614c8360847f0a6411f40cb8532032a250c299094120f614c8890868f0d1c115423d847a08aa10cc29904311d2614c8748861b0a6418648398532481a419c299141120c614c9266905f0a64843471f85321c7a416c29911410ade14c82b690572a8c11546d18da208aa36fc2990dbd20a614c8a7e904f0a6496948258532) (q (ReplayFast.packedGroup 6 0x4392062cbed018a4f1a038c8c704ca3662035c11b02c621fc05a8163038a06fc04a8197007600e416582c302f601ac038813503360f5412b94210e821a2a0cdc11b058605ec12d91c906de197c35184910336275c4db827119e5058e05a801104f6004448f8095032e00ec01c811b04620b0c2a391ab04ba1a8c4db8ce302c633f41c08cee82c7248c08d8271276502560cb80b5008a070c5cc80b5038601140cb803904620b2c2a3824904e2084c1c0824b02c61a9c1328d971ade1b4c119821509a2025469841639d7a3a540b18d5c849700e4124827100761aec05a86fb059605ec393824b1aba3ae42ca86d10882440475b424b807209241388231059609642678d6e842700e41248271016a00ec37a86fb04620b2c1098727049609642678d7c84b3099401c424b80720924138803b0d7602d437d82cb02f635a476e85950da211048808ed88427084c74f8d691dce058e051816317d9084e13886890496084c8c68db11afa3fbc268823284971a9c9074249807600e4344823105960b0c2a3824904b20e0477c8d8d1ebe092c75742598d123a8c7978d811dda092e133827f108646320cbc03b00721aec05a811b058e0b0c2a381970492092c139826704b21e1c13083a50506003475783811d450a0e633838118a509864848b91172e003212cc197049200e435d82c30e61092601d80390d7602d437a86fb15760b1c161817b0a8e248c39386bf04c230ac36884410f1644042ee8c710491092e01c86bb016a0b2c16189230e62092c49487d684971fac55d823103bb0044215844f07f2030c5204197807209c455d844f024a00ec344817b0da20f1435183450d7903160a2855513b500ee3be81dd007602d437d906b00721a2416582c304b2031442688ed0dd6046c16186bd0d461a940cb824b18c618e4391425983ba00ec05a86fb20d600e434482310596096414186a30d661af44818905200a21148c68fb71aea3df46d7428383ba004405a811b02f61a2c3a7825d04b60f8457741978022414c08d863b032d058e0b1805a84b300ec01c86890426213447688070076084c42688ed03ba02d401c868902f61af4351868b0d82134437d86eb1576046c491874f049618ec31c8723024e329a125c01120a6046c0cbc25d04b6065c20a42279c8645fc66640018d12240c482903d108a084c8c68fb7018a358c6ba80010d4e092a0eec03b00722aec16589230efa077431d88b5187209945e241dd807607743e18abb016a0f4c3be878320a61bd437d811b046205ec491856f1562089c81381bf038602c4169837f116902c62e086fb02360b2c1618403080a18244918593050602c429d80f90db1089e558892307c2089c45a84a3080a0b4a0eec03b016a1bec83580390d120b2c16180c5109a23b435e86c10d4e3aa42698eaa818b084c8c68d86807700441e980b50df641ac82980390d762aec08d8231058e0b2c161892304e2099c01d8ea912122a0c7498d5b0f06070c02280a307ca1df47df8eb101262564092850b018a30ac1138364807709c43c1800d014217e42fd83cd0852459462c4039816a046c11882c3007614f401c825920a60e340ee42598a8e0a8c1c08c7918ee3cb4006826f04b2340a151cc9f1eb63284137800d1a4e096602282a2807300ec29e854704b200e41c08faf007614f416582590a8e00e41c08dbd05863d6c1188f23016a1bec0bd81450b2a463c7d68fb522021c9c35983bb0d1500e612c803b0a7a02d437a86fb04620b2c161817b1ef636547968f010d1a00e40518fb71086401402d8f790e4e15f47f786d114b515f67b98d951ee2165479643d382f61b420cbc01f002615f42f0819684b300ec29e825901690e3631e863b0bf217ec8cf842922ca325212cd0530dea2aec08d801102f6248c355865304ba096433786b7079a0f4c988877d071a0dfc34746ab8b5616dc006465380de01c455d811b002205ec49186530d164c4412b857d0efa0e349f9868f916a328a329c06500d61bec835811b0cde096c1e686fb023608c416582c311ba194c6e6813511bd194e2788f531b163d345038cf88a7b05ec357868b1576046c12d878112fe113a01dc2090075128e22782e903ae11dc21442499e9e0e047944209957605ec3c0892c8077092405a86fb04620b2c1618547124608247968d8b1dee0e0401c80a31eb641ac7a6868f0a1600ec10988b71096134440e8b6d06be031a01dc2c30df641ac7a682cb1b1608c477b80a318c2317c55d82c7002205ec491890903860f943be86d10f063efc7ae89ad1856134411383650075082612480b50df608c416382cb058600440bd8547041230c46198ebb1ace3a741c08039028a028c771906b1dae1a3c2858595018e242440c81c311620f9425186d10f063efc26889ac8413092405a86f50df608c42a382630a7a05142ca865305a20cfc439886f1fe6401410446539e020e0448d4595828a00e4347891c8a7b098c11882cb1af2133e16884ce8493092416185470a7a165475c83810f023b722cac72b0e4a02d437d8abb04620b1c2a38263126635b47d88f2120d609fc7d5884321f114f62a3878111d509261618f5304623b6c1318249099f046c55841a78fe6069a124c2d11e39069e55d81a6816b2aec05a87f30492069e9e2844e82ef242445a40b5834e004455d80b52622) (ReplayFast.packedGroup 6 0xa746f043578086442425b4345807e384a19fcaf9005219c215bc301223a0ada177c7e70c1106060c0832284730d5c11c82a505dd0c8e6968d2b054234ca177c2a11aa50bb63728417051d0b9e36d869b0e010b9628a8d7e851f1b943f188a7051d08e62888d7883a708e411d801703a50b661538e4685af1b7c00a932485ab1e7c9d442d395b21b3c2ee851b0092233437b92c6842b0b4c10a86c50e2a471414842d38e9a1d5433f87bb17450b463818a768597248c163c54314b10b1605786de842b08543e342c3824a040a124cbad0c061fcc38b90cd08e2092215cd2e10fb5065e33e819685470aa42ca42918ed625d2141c5d3118509fe10f842c84f71fb422f4129809a04a2137c439087509861be8290837f1cfc0df425984421cec2dd42578f2a1fc441d90a30ed20932125c6670e95074631a81d082530ddc09442498a7e1c82119c5b707b508c624f88bf0a1904ae0a3812a842b1e5c33f412b972604ac1624213a5de13c4365864884131cbc9d342058bea2262100c685198d07e621f8439166107763978d4481bf0ddc06f41c5887a2b5203cc0790c2d06fe20e83b88377299421e8b6e834f298c21e8b64833701842b241978c0a14b20c8d231005d05de03d8a3a82c72b2c2ab8acc82871ff417990730e621b6c3488700828302bc10f856503660da209dc201088904e61ba83b28247178c10b411b815e1f743ef40eb80322902052c6d3014a4a62062c62d084d02c60eb845081431004591843314b100ce01980ac812b2d0c00c8a5c807f280401cc019137d00ce3148824801b458c17f8da8800300040588011007246040b68025003e00cc0bd86f5007e2aec1bf873b0d16165c00686eb023608c416382c3124606ec2c98a83111e1df435884c9024602545968453057202846e64095924602548e9403380662aec00080b1002215e4227403395761bac00080b10e7600440bd86f5007e0dfc019868b0b2e174c1ce90530df6046c9b392650b02240431e82d50362108430480f907a102c601f80110f8602c40628d2107c903163e1840f01630b0c00682c70022046c000836d0f8605ec37586f5007e02c42c9890912b20c1c37d892301d603145b88b8314de15541068b67012228ba075c923162a22ec52a820d0122286a062cabb0f8605ec37586f5007e02c42c98923018a2f2c51c8a6d02e629741f088d6818b0b0c00682c70022046c000836d15761f0c0bd86eb0dea00fc058859312122a0c4ac83070df6248c21580c503222a743f581ff0da230ec03840c5802205ec2a38203152e2a7c2aa854b00ae2a5454c8a9b0122023491e84c307ca06cc44740b18bd602c205ac3e100e102c694582e6814309ac71b407199361e2a035c4d101310036000811b001a01ac1ff8d7080d700440bd86c50d16000455d811b028606ec16182310e4a1cac16582c702362aec37d86f5000200340bd86c50d1601c403581430b19025616982ec80d7004404a806b0e76151c491814304b61b3c24b81c3117623ba04ac2d905da0f1c16940718e76159c392854712462cb4499880d0f120efc03883e1014202547f388d5024e1d145a28b85048a11ac767409592460f8409c8789185e30ac596873b089e0dac058858b038600d42478095037e07da058c923185e30ac596817b1fde45c4671807b188e0b8404a826f04d238f416b8e30812b0b94691855505de2d0a038c01100d7050c1f2403f95761124000403388161e9a006c72b0e4a1bd43758abb02f600fc22740018066000408d8231058e01ac006863d0c7617e42fd919f08524594606406b80d600cc00080b504620b1c165817b0ace00f41d28b8f17661a2c09e86b30d5e3064191918e801b00cc05a811b0022245c006406b8066000408d82c705862ffc600806b1cc21e1c006406b806601ac3598001058e0b0c6008bff016a046c008800d0d5646ac01681c501d62bba035c2c300020b1c1188e41006602d437a8abb023639746008bff002205ec491800d038a247c1bf8f311ca900ce0198001016a2aec11882c705960b0c22783e70412396c71d8d531c960b440a088f1200a21bc19f89090386235a01fc5eb265900ce019803987c2248c26c87c28067004405a86bb0072245c019403980220b0c16380b500761e0c01c403b9212070c1f24039a0a602d437a86fb1576046c008817b12461df401c863b05ce069c244840508062eb42b786f90c1217b436c4039816a1df482986fb1576248c2b78abb089e00440bd86d1000202d4163892307ca22d42c981bf0386348460f80b0806705ec36886bb016a0b2c161878b0c821fac0198035204d00ce35d80b51576046c11882c705960b0c00883e5038624240ee803313ad000605a811b058e0b2c161801102f600e435d803b032e02540358909049200041f2839b038a275c320803389220fcc09d4001832e248c1f0800103620812000c0b5058e00e435d82c3012a01ac48486890dea1bec11882cb00661a8c4db86bd120a000442291011fde15ec8c68563171207e2019c0b5058e00e435d82c3012a01ac491819704922424569803b0d121bec55d82cb02f6151c345889f02ee01c439388e1018a00cc35e86c1100e1a9c26d8cda8067248c16386bb0586242456986890dea1bec11882cb02f62414000884522023fbc01f80331f6e129c65a8cab0006))))) (q (q (q (ReplayFast.packedGroup 6 0xf8402c8039020601e419c81d280b3114437b83db124601640bf8b35059b4b0c54a417f907e2fdc228830b018215545218547085605fc24f82cd21dd0c2e2a38923153a2dec46c81cd02fe124c97140598a8e248c00c8ac300b22dec5ba8b6d01ce2d8c0bf856c80e30d2c008817b0bc211e41f0830f00e21d9c33f41d38a8e00446a381d310620c2a187c5470002004452082250dee0f6c3fa86cf1fce1014531830f14d10e5e2a38225072e0c9c52a430f861e20fc321849f1d0510161a584510ef605ec2f0847901623f941ff86ac87e71b8c00c8095170611845a942ef8b9209ea07bc0f71a2a3e7c26b8fa281ef03dc68984db1f4103de26a850481eb105c177400981ea002407b43e98eca09ea1eecef5054a36221e2ca79083a15aa1cec6070bf618042fb841b10210e0e1c58e04870316bc2b3888486b7025452a846f14dd0d3e281802e86971ef411d434984fa47c4509432f803229a2185cd811b1a0e0c69c4305962a31045a94301a3a228da17fc2fd06b50b967098d21073d0ade1f18bce853f143c5a9427d941e0064515418f81d6219400c827c8317063c0c5427f95a6290407591b482eb219413e820302e909f652e824514a909ce54b92bd1fc22db2011c01103ae11ec011827f084907e60fc826f14b1099e0808e12847711540004235801a0d3a09dc6d70f4d04b61ce8d88823b143c087c345007e04ec179863f137e08d450180df07c627c201fc923007d02fe14f83c4801b0d24006869b04760f7c3cf4097821e29da006c0970876003204bc3e1012d02ee3cd87e6812f10b41c0800d8e5e248c0064079906e26fc05f8a64801b10141a583490e5a1ca4096806d023a01e411a80bb04ce0034180830b06fa3b4c04b426785fa0c141e3837d012e352420f87cb07d22d5a05dc0bb017e104c5e5416387be0b2a006c4050692058c6db8d511aca36d4197800c823b04741a4416387e60d2c1a48079046a058c11282cb04730f741cf4163826e34aa096c72d080a0d2c1a482e506020bf40b1840b047204b46df8d5904ce35aa096c2ad1b8e04b41a242399d160ab46dd41638582369c73c8f951bba3b34096826713ad047624192bb0866115a03cc27d088a01e422085f7252101e611d869b00f1026e38d81170a8901e6222834b0e5e01e4327809a80f308ec34c872d088a41cc1a4834b04fa040c219840509e20adc8b1823902c63f84214845704e601e4731811d060a1b8c78b89f882c741cc1a58162856f09f41a482ff056d1116216844504fa10cc202834910da113c07583e3059608943978e78889f10cc1a4826f08930f8c165444586960e7c1a4827d034a07262f083e310121e940e44441834a07d41858fe4887708ec1a4834b0de6040a219c23b0cc6199c335867e886317743c592450c09100e491839e8477248c11d4381a0e610c21afc3ad0f1508ee11d83e3085908ee202834b06920b2c11d835f070208942198e71087209bc4df8a6b0dee040c2018a6488670b2c202834b069241cc0818433137e299405f8d50886710e441b8d4a87030d2c7508349069641cc081840513ae290405d84391b3d0d7e1af838087e70d2c56989d70aa6156c1f98acf245a2b2a1c0c3e5179e10cc4688405069601b401f80c314d6154c1c08a6688672f3c202834b0866248c0c38a6a886718fc7094381a8063eec1c0435f859605ec202834b069210e421982f314d626fc2ac85530dee2da4169835e886709bc1a44079906e01e4657416382c6275a218c34b02060d22216c34b073d10a623d9138884f0054343440b86963a82202c27d06921144058801115524fec1f24403817e15646a843f98aa2156c97f43f39f062b4a1edc17b0e1a115213ec34b060d00e601c8a04816b05ec34f80b481d703ac569427384fa09cc1338cd486f30de45f3838518050de61bd837917bd0e961d28b0105560ab45ff43d598f6056a157c431087a297a01cc3d500720aba1eac9cf23ee0abe49182350f920abc4e242358eea0d12064c79f057d00de01b903707c6158c01b83d5213900de1f983a907e60eac4f185af0b4e13bc1f980c9046a102c2bf8405006e2f0a11ac3f3019210a41ed80110c0217fc2b18403080a2dac21383f9042e3c9411a4429802230b2213c3f30192004420184050ac617c42ff87c70ff610864488a4c880b15fc01b8404882b0f8c1cf440b8ac629a2202cbb10ae22f021fcc56301822df421f8bbc87e70fcc1fc440397ea2f0c0f38c8a87f3169c2d784ee87e716bc2d3935f09d90f6e2fe85af0be2169c29284ef09da1f4c16443d58c0217fc2fe85b30be233ac1cf860d0ffe07d407f886887a7248c26c8450815318042d98e13073e07d4054922f014e20ba1dfc2a11765025e04b8e47055a0efa1d2c3a516010f4619182ad1b85025e04b82a5077d0a7e423829f05563c121e2c847053a35d21dfc0971ae60a846a643b98fde1f542f180af0fc90e965dc82a717650e7679c82ad1cb10e6e0368f9c871b0a9c6a740dd9e0e037479c4381870229c42ad89c2870315642aa89c086fb18642bb82a506f90b9628a82e51c9e0ab43b9437d854235521b7c201054e0dba1b6cc1d054e31a21b4c3b31bca0b2a0dcc36d06d20d940dc836f8b4a331a1b6c36d06de06e442f436f8d0a0a6c670436d9bce06e46644369854e0a8489543659bc6) (ReplayFast.packedGroup 6 0xcf6000833c833b00040ce400f8002003a159c001056508ae000822a872700041c941878002061a25cc001097101b6000806c82530004094451180021dba07ec00101f914360008a568a0b000442845038002312227ec00109f9136600087ce899f000444144c98002204a0eac00103a912de000889a81e3000407844a78002205a251c0010d5112860008e1489270004964448f8002484a23ac00108e912260008bb4890700048b3447d800245a2238c00122c511be000891888db00049d44461800238d222fc0011d8d11760008e7288ab00043e3445380023b02228c0011b39113e0008f8e889b0004782444580023cda220c0011e7910ee0008f96886700047cd442d800239e2215c0011ce910a60008e44884b0004737441f800239b220dc0011991105e0008c548827000462b440b80023242203c0011c3d10160008f9087ff000479d43f980023a921fac0011ca50fce0008f3887df00046cf43db800232ba1e9c0011ce10f460008d0a879f00046c143bf800233c21d6c0011bb10e860008dc4872f0004783438380023c221b6c0011e1d0dae0008eee86cf000467043558002373a1a6c0011b4d0d0e0008f948647000476642fb8002344217ac0011bb90b960008f40856b0ad470542a796c6006453142a580322dd20c0c00106460604152800107a104e63cb87b50271086600085a11102215c1c1403d800200f41e782a5077d084e58a801914a902b62ba899c80bb296400c8b2e8017248c000800b0f9e00b4409874903be040c53c805d142102a691885f2801700043e7881314f21b6c10f80ab18d600b405486910d5e02b400585bb06960d9c44340a98002204c10c873080171c042dd800b0cd100b600082130df61f3c4098c6b20e60b94054802d0695084e00086fb0f9e204c53c85230a3a284437986e900021f3c409821f18d641cc17284170156084c324883d03b217cc17a42138e2a1b1c8e282fa81530e741e2405d93ca13aa016c0010df61f3c4098a790a3a18dc291852114221bcc374802d0152000431b8813043e1f3c055805d03b20d341a980d880bb00041678813043e41cc28386550c92084c38a91c506860a9c7ca8e791a223e3c7cd805d1d990d0e7a88cff1cc23d64758805d1ec10a9e1538cd11d1e3a2c71f83f906850b96000836d10b102a683980d50152105c172402d80021bec3e7881314f2284483981df100a4714016831121060d3406a8e12869b000440987cf0156057c06c434b80020b2c3cf89190036385219cc33906961354676829d19fd0d2e7a8829d1e350ce67ac829d1e410a663308019012a2c5422e8b52852f00040368c21001d098e000915f1e76098c739426f8002294a133c00104ce394c1348cc884cf00041318c80842b0a5c2f5887a833300043f5901300d900ce23e8294804700040118e80803700043cc803300361df43e7401b80021e6401993a90db61a5c00d870120e601b413783ad059504b6000907300da09bc16584570fd60cf432e886d1c2618143a887150791006e37b801a8047000409682a70556354200dc7bf0f72006c1d68d1b07dd006e0008023008a1e6401993a9176a1efc1d2830d0f6a204414581990db218240eb801a833306644a08e128333000444a847b022e0e842cd402380021e6401993a90db60e945da87bf0f6a204419e830d06aa066410a84c9258a384c44a847b0046045c2cd4215800206643cc803327521b6c5da87bf074a0c3419e87b510220d5438a828b0db21eb430481690c5a075c8c38267065906663df87b90c9900ce0bd8032807300044d084a112b900ce00086970f3200e4056877d009606645fe80330dae1b9c374882701c215bc2c091a922c100ce1d6800105961a5c3cc877d102600cc380907304de01b2019c0010d2e00e42dd87390f322ff405686f7006506660258bb7033102b600085670eb6087c36d85ba807300043be87990ce60a643df80390eb60854874403980720a643da877d0f322e8c00086f70e2a43a45fe803280730a643da86f70f7e012c3cc8039000218dc3ad80ac853300043be81990f32204c1d68001047e41cc0fc806c83331a5c36d90e90e021474291877d0002087c14c907300960ce4376874f0c0a0b2c0cc81d904de19240368c908673087c337871507690c3e2d8838085b300048ad829d05b10c2e0008e8b1f2a0a8479042e182fe21e2166c43f10f90abe1ef8832851f00042e6841f03ae124212dc8f90a1108ee3388d2483f7055411a41d397ba200a0e4c94903f60c6434e403981561bdc070401191f61832000c03900220f941e9800082ff0abc1a68a6c81d716ac85b40c1804a1b94147877703b2182205ac72f124902c61f08814807308ec3e08039047501c61f9812e80b329bc52e846d147100e603880b100b200440bd85e104ae0d2c23c83e1089a1c3437b86e70de219fc05a839906d61c94396840707fe36ac1fa8103104a208c170825f0b0e00e41cb40b180222274038c45100010166000892307b61bdc038805902fe02c459a8e128163248c166405986960f840bd85e104ae0f6c37b81c9018211e449181a5016203ac01c8235001a2cd49cb825b00b107264918b6d003220fa02cc547044a248c02c817f034a063c0e48d4280b32c345b18b3b16ce091423580190922358201cc547044a1bdc0bd85e104ae)) (q (ReplayFast.packedGroup 6 0x1182040c5f703ae204200dc607074a1224236833d0036002c1dc851d0e1a14dc05d879b00062aa406191610271006e2fa846d0db61fe43f981bf016e006c3c38081148a215412091610276004414940818ff211b43f981bf016e1de43c3872b0c0e17d41d284891196014c04080c70faa0bb408d911c818f006c1d2848908da0cf406181930222161407e822702b6143426e40c38c0e180c2fa802501ea404205bc77d06d1020622b8419043e014c19f400f81021bdc839800b00da003c28e8bcb07c610fc90a40838a3a384a040c6f3043e1e745f187f3076901ee253847d09b60dbc0004077899a095435c4017801a005c14280030e4e11d43c3877d04121bec3fe87eb05960f949fd80772282070c0e083290a2e038c8ea930d0a8a19bc00383711242157404885ef01ce09ca03bc00d002e0a14001872708ea0f943c3877d02f61b4439582090ffa1fe43f582cb00f6020424b8547172204a4709815f068e0c742b481a30641005e00187fd0ff2003403b808300ee005c00187f905c21ff4006803b0efa0f840e1836909d612340978503016e0c5c078408385c21e1403dc50d09d501de37d80170076000c3fc82e10fd6030c3fe82cb02f61cdc5358a6f14ca043c5368a5f0ab24d8403b8a690bb6297200bc0030df61ff40bd8017073e0414899800d0e4e23f40af815d095247ac322401780061ff43064003801a005c001800fa0e61bec37b802d03f201b2001d3b100061b240bd86c5001a005c03d846d0db616ec36782cb018e003c0368083069a0d0c21682a3089e3f9c13b874f01a7101c1c5839a818f005c006807b08da031c00186cf059629945318a6b0aaa008c55d828502fd031e1658439087a10bc55d828516a901ee0018017001a0b2c03d809f1246020c21c843d15760e8a041c06d0105027e491827e810714cc14b840b06461e0444383c708dd01ee00186cf0d261aec00b800d00760b2c0bd8a4114ca298c03d892302060894005806d17961c345348825093e37ac0658389010501ee532809f0bc2000c3678a63007629bc5208017001a0b2c0bd8abb14da031c03a807b021e46a406980cd14d62f2c28481df11e61e043bd83e10d0611bc52e80e3213e4c343878058818f000c55d8a65013e17843678a63001a1c9415d81770452450406d91eb23da0ae40634177800a15548d48a6a818f0b845318a652352066453580b18aaa0d0a04fc0030d9e298c52086bb002e003401d8a0f00fa027c3678a631482283c03e800d0e4a02c40bb8005021e15542a48a6b0c46299a058c22900864cfa04fc03b059605ec491800b14d62f2c2aa870d057a11cc5344003802e0034165817b0006248c005806d072607e4520870d0dee089404f82bd032a0d946f78de3055609d469a87491979027e0bd80031246003400b800b00da07e437386f10bc21d4c028c7150e61000e4918abb007602c45e5800305c21bec16581bb14d629b4537860f00a20f8452e83c111fe28e2028c03b01622aec5e5800305c20a1437a86eb001a027c02840b195760b2c001843d074502060e28a4080071bec00b800d1246003c160806d085a09c4040836d000610cc38d8f470685028e14282e0813f005c165817b0e2a1eec1dd81950942096402dc1c70309000e344880712062414802884500b6000c80c40818d120aec1a68bed04ca213419188ed062a201c219401792461e7c55d803b0596005c0368bcb087a2e04018c0190406102200bc79f0102005c018405188ea0f92018cabb05020b8401d8ac1021d005e3cf808124c201440238017001a0b2c04f80a3028e00c2051ce0b04d60e240588f62813f330415a8389016234a2018c79f15761bec164821701020b841f3926100a2011c0189037059e0b2c983809f1b7636cc26a81a6813f027c7008f1b1e42079c497409f814623c4430881d268a031c713850b1c5902069308047006240dc10b82c9001a003c1a68525089e0bec051813d06f206dc040872508660d0c02d850b013d020617d82c10a4609d40404379a4c200341cf860d020a1cd21a5c4cf070e0e2428d82ab1a690ad66828cc106f60bea135c2b5001d093622782fb09aa0d0a114c2bb12c60ca20e3c387070a38ba0c2ce91085a0e246f9403b8fe628c42a98769049a143c3f9878100760b042ab800f00da05ec2a982570df206145e784e90c76165c1a1822906960c8c37d826b1e8d00ee0bd855304ae143c17094270c1a05ec2a982570aae1fcc37c82e10b2e509c16581850f0228c43858711179e13a43b4850f0c7608a470984eb0aca242401d8379038d15963a38cbf02c1155e3948a30830b143c1f081848aa7143c2f087f3173a18322a8c4950e221c2c30245478ace19bc2d189088a7f299400c8b6c8a7b01b428e93c508ad065e0cb826904ea3b6a0cbcf5304da3aaa0c2c1850c1905c63168170822b1a7c0cb4001800204521bec00106f90e6e000839a85830004160416580020592100c00104010dbe000836e874b00041d24539800214e206ec00101b906e600081b8817f000405f436980020da2169c00105a514ee00085b48237000408d420580020812062c00101890b5600082d483bb00040ee420980020822299c00110b114960008772874f00041d3452380021962206c00108191476000886c8a3700042d045178002145a28ac0010a65) (q (ReplayFast.packedGroup 6 0x27c0ed8165026a41cc452413580da0b0417d826d064503ce036853881974b1c00a86de8157055c05540bb85fe0c4c055c1350181029e0d281d8814b029405340a984c602ec22f40a787e605241df40a5829a051c1e8400993c61cac3978009014a053c286809e814b0024053872f0e56278c06080a5029a052420b841307fe0efc021845900c2258c2ef809f017608740e08b490abe1bfc84c80f2814b1cbc05283f280131c9c395872f00120296052809e8013278c1fa841708260fcc1aa83ff026e030447e815f013e02ec10e8065001243a453c82bb01561d244e9862d078a41cc231860c80130d5409b84410a520dac28281d30e12089448982cb103e00240f589231d650296395872713c60cc428680a504e210140a680a901810296198872b13c61434131872707a610ac230814d0182053c1d082e30e4e278c21583d3074214a4060872b08ba029421480cb057502961d08709121a244c80f881f014a00241f381eb03de107c1e687f30919032e4f183a121d229e418889e5083e07bc0658a988153278c0aa809f04c6053c092827108760eb422f821d0402089423e82cb21d229e4055874901522794839860c84030b8c1a082bb10de476c1c140c787e60ffc26984448003031c00041e78ae603f20edc4f1000203f20ecd1330ec104b626b80fc823b11b424483a5061903d626180fc818304741a240b78bae03f2039c03f00e6121c01d87f7015a020636787f3092a1da42ee93f30aa21d7433b843080e702043fb899d00e5020631f80ad00e700ec24a875d06fd01a695789be80a708041b7841b05360d9a01ec21d043600e6484809e800f41cc00385f70c0217ec30380390036148434c86e90dee1dfc23680b301020e7440881db03b2384c30685f30ca2014c1b4812d0efa136200dc00d0036001c83985210dd21bdc397877f0bf6180430385f703b614ec034806c807341cc10d821f00661bdc290872f007214ea00dc01b000e181c394920c803700cc3bf80070a421a64374801b08d900ce290833c8037181c2fd86010bee076c05987190065001e290877f000e00f4397801a807b12241d28446806b10fc1d1401ba0e61dfc00386f7013e00d431b801b043e003434c86e90e5a1ca4223869f055e0e0201ac2cb03f20894036842c80371bdc2909073007a14ec223806d0c6e07e2003c77f0a4241cc37b80070e5e006c29d806d006a1e84034c51d1d6607e201ac6f708ad006e003872f046a003439686f70d3217fc2fc85f5205e1dfc10f86df0faa0bb4060801d002a17a43d1841d20e61a7c0078479003600d49e182cb03f201b42504035801e11e48578763206a0c0c04883df150e06d200dc35f0b061d8a007c5dd2731001e29085f90bfe17d43bf907308da00d4003838f0035001e01a85210efe079c236833d0d32180c2fc85ff0bea01cc0ce80f50e3e195420e82330e2a003c03b80b700a61e1c0178167000e0cb4808806880e711b483980af0037384c7fe801a806b14843bf81e7006a01ca0f3c46d0e56003a039c77f0a4211b42fc85ff0bea0e3c0ae40358a4201cc3bf852108da0cf434c86030bf217fc2fa9073033a03d438f841d04661c540078077016e014c3c38035005e059c00388e30c1900de2b180372015065e36785dd02f61c3437b86e70de21d4c26287e8832b14fc0ca80fc81b722cc8c240b19d6628e4709860d01b602c43fc8e130c1a03c40f380fd032e027a0f3c3a30c1a03c4550878f153a036c30e87eb0996108c21e8448832f036c1f087eb032e25745358a6f1472297425e817713361cdc52a41978fd6065c54e83e30ff2075e45180df00b9065e06d809107c21fac00c8aa1152212f454c854b13361b3c5e38301000a038c0068196838f29bc00c8b8281b72db429f884881630b2c06d8439157602c20e2c6290eae11520c9c4f90a25036e05893b10a0e01b40c980190406071407e80db1c5209dc2c441c580da05ec1a1854b05a62a6206dc0db1535064e9d88192837f024407e40b1a7620b2c1d1843d0162064e01d818681634ec416583a30032080c058803b154102c61018019087a01b402b8a9b032602c407e83430a962a64367913c816310f4058419380da024405880fc80f701ec0c7c4f101f904ee0b68167016d04be552803e80fb33ac07e403f8a1e04bc00c819311461844317803b0222025404f813b07ce03f43b480f1284a1fcc13e8299031e067c03e8211007e22b40bb854f037e01b429e86fb14ca13e40e288b90462138453486bb0885071644583c3077a16641f841bf825e03f40c988a30c2200644ae80f104fa044404a809f033e084401f88ad02ee153c260807d284a063c09d83e7053217241b982db11e623d447b888b0a3222f41de84df06a20a0c4b6849f0ae214fc3d784570df504be04f8111032604ec1f380fd115e01b407894250fe609f40c7812e8377039c29f41a78d6a040a0ccc7172121065641a849f065d064e28793531da21fc43ca813b07ce05ec109809521462aec3e282790b3a1c1c04f417f80da113a0bbc2a514cd04eea13829f284e04e600c8a5e825f01f41918bf905f504a62de8abe8237091404f411187be00ea07ec92301f9043e1f1800281fb2d8c15383ca81e30f8c01d40db89a2141c24f926d089d031e395824c81870fcc1df84d5088902ee13183f904e2) (ReplayFast.packedGroup 6 0x22bc4ce801f0fd6000c00686fb1856008407e86f50dd61b1c32b40219702141c26887eb0062007c1428021024e00349368035133a000c03687ab0e623ea438a87510cf50086001800d0ba6008480683b0806b00c400f87eb0006003439886eb0df61bd438a871b0cae1f34615403180da2f2c01a8031115d00d600f87eb0006003414280210dd600f200fc7eb000601b405a821f0db6007c0208456803f1fac05a821f00061b6c03b860507c600d40098add003e00742f1807f0c1900d63f580b5043e000c03b88b507be0134006806d04be1cc418d8319006a115a03bc0b5043e1fac3378715010608fa026c0b50db6087c3f58003001a02641eb869b0cae1a7c38a8077009902d600680c5016a1dfc4f1880911260e9c46a40c58fd6003401040b58fd60eac00140838792020a04cc7eb00060f8c46d80b500d901460918427042d00f610d869500790136145828d0fd6000c028821b0c0a195c1d4839515ba08dc0b840418d2200f63628656806b1fac0018325065a0a3438a871b0cae1c94379892b12b2039c6154021800600841f184028043012c236802109921bd40018377007a010407e844b006a087445582e506da0c8c216824d08ce053c17a40358042012c26486f5007a0104062846d0896000c016860507c601ec34f809f10161cc41ef80350f164b14381871923aa176405488af009a1832020c0030d9e1b1c2ee8099043a22ac054809e807b000c01084c90dea012c02086cf0d8e195c1108493007a081423d80911fc21832020c0030042132425786f5005a012c23680fd0896031432b8221043a26844c88493040a116c23d8fe1133a132c2aa88f31eb23a2c7d58edf024225744b5898500820cec16e40c5899211b48e28715013e08a40ef404d80320e42010c04b0006008407e892b0d9e1b1c32d85dd0e32013404cc605114101369d8864a804311b426880210e4a027c026807b043a09bc45593b1219e192a03dc7250d8a1a44001863700961814111869f0b7614b42b383df110e0ca4193810509190136001804323d625ca010c46d09a2112c001804b0e621c5438c871b006a010c9d8806d00f60f8c04f809912b200840268c2b01ae1bcc35a811508ad01ee31b82f7267d00d638c8715009600e403d803d063e0f7c04f86d10d16181401a852d0a8e176403840b5915e014e1068bca809704a402580eb0daa19d433c866d08da1bac35a86e71046027c12f832903aa03cc1338053007212dc0dc82690e560d9473081e3179646a405a404b8cf219b42368119025a007c02586d702d603140b380f701d61b5409a848d257104d608281d8825b19b433c867508da04640b485690dae18ec2b5878d0d1504a636b931682331ba436a846d009619e407b8353065203ac33686eb1046097a07bc46d0cea19e433681a70dd503ae36a846d01d60d64079d14110361bba075c6d508ea19d4336867907be03ac000868a81d719d433c866d0142171417040c989e204b2061c2030161013626880e680531cbc014403581ee063a014c0350dee248c01480b1255e0034014804d1246032406184391d660b2a070c2031685030e026800d0052030c2488a5514ba11a401489230c1a4abc01a86f714ca257404f870d032e0f8c53480fd24da0b2c3cf849f044a39ea061c95d0b3a00d64918029018600d2065ca9f087e28e2064c09f000201b45fc8175064500d6491804d013e00a400692af092200d4000806d0a2a054c5fc82f503de0c8c8e98245152100d6026800d0052248c9578035013e29bc5368a3914aa29745e58172818703c430640b5941e10fc516404d92460f84306802992464abc05a81fb00020544014872911521cbc396804d001a030c00c821302ee02b4064830b0a7a12740e387051e3e0a8474340c98a9e152c07e8a65000e13c2061d1330002027c31e899d10d6319469285ad0b6616f40d7926309ea1b0c0dd83fa816b00a439488a90e5e013400692af08e214ec1be86431246267429e8b1516ea127438281c68053013400692af058a43a40ac892300510136957804d0d3620e2059c35b14c90136064839511120f7c5f98153255e1dfc39684f1007e03f434d81190e5e1ca410d800d238e248c148828f00e2122c07b402982a6055439488a90c7a0034397872d255e030c2d685b30b7a069405a80cb0a761b6c37286df0faa0054059802918f6106430484ed250201346698700819714f43ac8adc81871ffc36f837d08e206042948176816b003439792af059602d40a9890b0ffe349436f840101e502d600081590872046429d84710c8629aa052c17f00da0d342858342809b001c37d401b9e96135c7a940018036000439681da80370134000800d0e5e006c3968135045e029493692c701964274009853b00da175c81a825c814b1cb43978135001a02d403682c108160d0c17d84db01fa03ac2e8812909e90136000804d0e5a25a2026c44b0002131c26284e5001a1cbc12e8134800304f4000804f0a4203840814001814a04f4000907301860134070ca4901c1030e00081db0e4a051c07e81430186014c253814509aa0a6c21241478002076c395864e800301b4000930701f9029605280c0828b113426a8396827f056c3db8730827b05840608145027a0fcc09f83ce827b052c09e83ee828b0efc1e8814507b504de1d581e8826b)))) (q (q (ReplayFast.packedGroup 6 0x23e04780fc80ef174407e4073898a03f202ec5dd01f901360bd85ba807f1dc40a04025804a0f84491860d124600940269353004a00fc11c801900ba01da01fc03f00322dd4012810718ca02b45a9405d803201742178186809b014c01f801916ea007c0128199012100fe0398923017a116c02681c7007e030400f8019004a11dc5a9879309e614fc38293d7016224da05ec03f1246384c05e9121004902f6491804d059e00fc293811f038e1c1400c80250182007c2078b53060a1e4c9eb84f3126e14fc058cba7246e1bea056c3e707be1032039c92306ba009201fc03f009b0444012403f807e02b4309804d01fa248c00f917b11e61a0c464854f0052149c38285350a62179c03980da815b248c012835d12462e0c00f8025059e02b45b6807900a6037c37d878f059603a41b0892709622d4a056c9231706013407e801f004a07f403bc40f16a50136491804d01e501ce16f82eb05e23d5477a86e11d5501364918073038e0132039c92300ee10843d4801f004a01cc048c0df02c501ce3c787051246007c00c8203030625ac03982470c1901de4918025007e01dc2e385c3187501de3c78923003e009427b816280e714fc54b403f9246071ca0e40259246027c03b80191c2600fc08e8245007e01dc00c8613023a007c0128073059e03c424880dd15421d944cd9085152e03f40488bc7017e3f0406b80c480ef00fc00f8073153a046c065403f839a038400f80730406009423480ef034207c4420893f007e03c45c1403f8e0a3c42012c03f01fa01dc08c811500e600940f580ac804b01cc08e8025015b130c5e38306804b01cc04f82450986007c2ef82cf015a071c058876508d6030419b80d30a7e02f43678ad9276a04340248bf9004a15a42ae870f0ef235aa069c01f216a034c38182f8823300fc07e822d0231047604a8a90823301dc5ba82a5023101de01f889701f900fe4918077007e046e07880728233080c54c896b049100fe268941d007e071a03bc92300ee0452065c02707c6075a03bc7c900ee006400f802700a6037c16583e300e502c6014868080ef01dc03c8a9108d61f241678491016213ec37d8713019605bc08d845280ef01cc101801f0f92009c02980df00ed04565ba82a50c6101ce039810f9246007a081c78f01ef01e402940e78a9a4962039c92301ce0ba403981c681cf248c07380f3804e014a075c499093639a2073c2e912460254073827c81d3187c3d482cd0f61039e0bc809e81bb11ac2348aa081a703940748fcb02ed032621f8000818b129422940bf80f2032c00040b580aa1a8484e8cd3026e40da050c15b0181027606e83dd05560a746bb409986720002005c01f0015020e67384d309b63392040cf1d1e321354674401b89e203f40408083003633da041c4d309b633d2040c4f1010203f2020c08300820e346c3408388a21094154844481033d4c67c84d51e9901ee7fe827c80f30bcc013407787c60b1a038ca650ab229aa036c69b1001016e6d68cb3019236d2029ca6d12460e8a028c1f90001012e144804a80830aac1568e568073007c0c2805b01a5009e55d86f70072040c01c8abb046a00e43fc8abb003e002c27e8415004d00e63fc86f11576007c014800b13c613f41eb8801027d009e00182d6803f1fac036801f00ee00a401c8041004e1bdc3cd81c515761b9c3788051097211e4247878d0cae452c165800321e610e48748219013e0ccc52a405180da007c55d8759059610e43a187eb004e1e6c0e286f7008202e40cb8a6b14d2079c5324027803e01b455d80270eb20282013c01f157601b405080390fd611e400f80410de22aec1ef8839008229e400f86f70de21b9c55d803900ee00a403687eb004e095c3a9807100f6122c16c4041807201dc014801f00da1fac55d833d0dce1bc4020869f00a211e457586150cfe028412583e308da0674306880f07a9010600f807700520cf43868abb007201b43f586e70de21a7c028878b00821fd416a82cb00061b7c2f6834a80a3007c03b8029067a1c343f58abb0dee01b43df87590596000c21c811d032e29a4532909d05ae03f424f80be8073007c37b85dd0ba649b43788abb0bc216a403b802900a61d6403c805110461e34416883906d20f7c3c483570072097c337801106e901462f080810c1a01e400f87eb00a61d6425c86f10dce2aec2ee85e10b5a01dc01491ef03ee0a54028831118f61e2401c4081803e1bdc2ee85d324da2aec2f08077005201b43068195017d01e603c801f013e1bdc2ee85d324da2aec2f08077005218340dd8213032a0ccc7a540798fd6007c02987590a2217842d4807707ee1502029c01f0dee2aec2ee80fd0bc2174c03b806d0fd60b2c01d8003087205f45378a5514d22994913805314cd01de00f8abb003e10540bd870d0fd6000c16580c100da10e437b810314aa01e45348a65032e0cd407e926d093e08d46c3405383561832026cadf154100d60928e128043177c07e401f803e00ec1ef802100e61832018c03b284a020401f402181e2007e0188bcb07be007c5968021170602745c0806d0f5600c401a88d5116a3d9c66c87e1264d00d6010899d00da1fac2e9875f179622bc23c8b81087e1bd437586568063008403682cb170210f45e540218042102400c8bca8043080c5e5401f8fd6043c46d805300da) (ReplayFast.packedGroup 6 0x144374803c802f008c02084d30905005604680bf031d003e0068015013e03740078049009e2422007c015001e18dc00b400f81ba1a6400a804b00ca003c1178033061d003e06e80b5007e1a640078f15005500fe3bc8730805700ac04f80dd002a019405480b500f21a6400780670b8201cc43b806b02920f8c051402b802a037403280b50d32003c02585bd0b7e018c0e086b9028a024c037802b009a01dc02f846d007e0cb2015c1c100c60f940de81b5005605b430283b280df041469780aa80cb037405a8699001e0054025821d00ca1a7c05e806f0cde094c05d8b4901a611b4398813b005e0334040801681a7003c05d806516920054025821d0d3e0a1c3e8870f03460514001860c80df1a6400780b5002a012c10e869f017a01942dd825f0ace170403780db036502f62de85af0d6e019a05ac69901ba027c00a804b0a1a242410e80b50a3e25a435b80e30b760d8c1ef83c707320b8205dc0150ad2158c3e880ba80cf170409180bd00ce21dc08492f880ef005406e809f12122a0c34c85210a3e0aec43b832700ee02f402f406f8d32415443b8077002a012c10e85bb0ace03742dc85bd0b7e01bc7b580d307b2050c0d6846d0336094206ec6fb01ba1a6443b80b081bb037400f809f002a0124027849681bb1a6400a810b0006044412780dc822317643c286468217087c05d87851249013e0278049016903fe08582870655036e14381488177147c23640b5817611b2041c1110822241a02ac20701bd00de0ab854f02b1005681b83e3006e1a8402a88770436020c08080150502183405580b501e6007c029809f04360f7c04a8179006203ea00ac281002902de23f81348157030c08280cd22660474043802e80fb11ec03e4083806e4274310813680fb04648f78105202206bc11e403780aa1a8401b80b700f900de15f83e30c1a020c06b80550d42086c06d811f01f219c401b863701ae0154350800f0156086c09f886281573c5407f80aa81b71bbc34f408387c60a0203ec07d01b64944935885a81030f8c0494069831e020c0404015802a01a2059c015016501c600a807080b3005402c4163802a0e420b0c0151119057e00a83b682bb0054371415b802a138a0acc01514cd055e00a8a6a82a7005452e4139802a2992093c01514d1040600a8a0e81f7005453740f3802a295206fc015147103260588126816f02dc2e780da80731e143c486470071015e047805680071ff400140c38232041408f4057811200ba012c2850269005649180148033103c09a40158032009400a401980f2014c00a80c30032080c06f8aa100ae032206fc0f1002903261f18542802b00541a440c3802a0d24061802587c62cbc012801f00f20adc06f80528187006406185d51485030e00c8203153601e407981350032030c313820312d6083c0128053086e00a40648261020203ec067811e820304e40ce40c98966009400f80d7020202140a9818b19761df4064415381ae052e07d811e82032bf408080ab01f600ba079c0190186080c4b5820f0052009431386fb02960004042826101e604e6004800a81e711b41458007031618aa064c1e5080e07841a64025804a084c0794015841a082c0ff8a9d02a601e40298015019204e404a819f036e00444578156827307fc54e8153036e0a0409c401580f207fc54e8153036e05640ae8b430902103c55490110c0200540ad415d82b206dc0ae8015808e010c00a8153002200340ce415d80f2014c0ac814f0c3e07fc54e8153133a06dc00f80110bca04d45ad81c710ce2a120adc76d0362054c240863d133a0f7c36e82b30a5e1e1c78a415983fe2a740a9820b020a01e402991b913a60254457819f02af04d40e7809502a6041408c861f133a007c01881c70486249c987414b80f210fc0294003800600342ec80b10e621b5438a86050f16202c0a5869e812f1c6c04b41558b5a16f40654153962a009453541518232042408f414f887e29aa0a6c1070239052e34c80ca8293148423641478e5641cc00541459e2a01aa0a1c043035206cc04980cc826b248c5a983eb026904e608291b8826b04d44918b52826b288452f820f0269048e78a85c1024602f2096c0b1025904d609a8b53028604e45494143826a478a09ec0e9000104d6948862500a646a43f5860b0bee143c1f08b57167204d454983c10279050608381d88117021404581a5020a076209fc0f903b1040608c8101015504f61f18b22826b06947f281f5020a122a096c0f5019504a608480a0824f017407a80d2824b03d42a04123824a26ba06cc12501b1024e09280928243049411a40c182c2030208fc15d018104760af80c0811b02340604087810e030208dc1bf0181035e06b80c082334b8406040d581aa0302084c1090181041608280c081ff03fc060410182020302083c107018103e607c80c0819b033406040cf819e0302042c0850181022e04580c081f703ec06040298052030208ac21f042900c648a803081770bf405d4111843e0cfa06fc7a901bd0436173821681fb077410440f3804a4742028c07900a103be03c81f881d301e422b40e180f208fa06ec4d10969036e26884ba81a713d407e40cb89da03f2062c4ef01f902fe25580fc811b023407e40bd89ce03f2058c6cf01f902b625680fc81231b3407e4087810e03f2044c08901f9)) (q (ReplayFast.packedGroup 6 0xd2001c00b001205ec002800300690016000813909f2002c00b80fb0c66043c0048005126e24ec49e88cf10a6004c0ab860f215601842c785910f26239480e81cb01ca0052002c019002e03ec0878005252200f42fb8a851552054a002c019002e043c00388f3001e1c0c002400f8002149c006c07902c5001e0ab801701f605ec087910500c2049c54285db02a5001600b80fb021e00140a98a8500c1001647a8009001a001c007848101fe018400088c90272055c30784f90032002c010800d002e03ec319817b021e00243c9800501ca407425f85910b3e14ac06280cb223e45041f6872b014900162408afb15fe072c02b88e7000a2f5c0988c5c80170004004800d000e04e4087892302ae00d428488f311921a0c00e815909f214c4005801a803b005c07d810f0e3600fc08b8a85226212040a9401b8002043c09c892302ae14244798683001200d40068019002e03ec0bd8025003603940938041150a054c37e8afb0bee508a00dc12b2775001e00082c3000d006600489230501005e078850f05020022009c17b0005002e381800e8013000400c813902a6248c00f81570c5e183c00481b70026056400584f9002e037c00e80fb0eca266c0798105005e01ec00d804b0f26072c49b8967223d00760788008802f004c0ac892302ae002c004801901e200040f5813909f2055c307862f003e054c07d80590eca009c029878f174a09ec49d893d0b1e164446788e903da4072009c0010012248c0ab801902a605ec09c8017004e0924009805301f601642aa85c907d1005e004817b003206940838023002e022c822400992460024306401b800204e44cd8a8500390026000892302ae007c00480b902f604e400c801b005205640838023002e44cc021809701d500a628488f51182155430781928037000449181570202172c09c860f003e002405c801b02b2002c27c90ab11ea2304289401b801205ec0838023024a44cc0218087069d00264918001001200640a981390052055c060811f003603940138053007603ec3b2803102b20544083815f005a15541774031800203ec0ab801f02a604e4012899b0236023401680f300b6019200ec02f01e5002601480091246006e00081570272030408f800700161554083802c8013248c000801b0062055c00f815901a205ec09c80290182047c0728025005a00240f9801c806300a44918031023d006e014811f0036248c018c1071d6500b608d860c803700a400d86eb08da1bd400c89230002056408f80af01ca03040bd8139003e055c012811b011a18340cd86710186019c02f81150165009612d83fc803700a403c805308da00640a980c1023e01140cd8189031a059c08081270ac2006c0128923020e01540ab40258002009409380af01ca01d409c8159234e2e4c00e401b8002039409c861b0f22013c082810901be056427c81d08033248c1ae8001027205ec49181570032006c00f8029036200c407d801d0a1223cc4648683005a056427f81070046012408f913327ae010c168402d800204e40fe83fd243e03ca011c02902990076000817b006203ec491801f004e00a401180c9023a05640b181050039008e00080fb003e05ec043808d028202ac0ac8163003b1c14079401b8002248c0138053003e00a40318435075e046c04680b101c201b404f80a90c1a308c1e681328033248c00c835c801700040054017820e04ba009c11b0191004602e812c801704e42a58158800f000403c809d021a008a000c6fb0002048400980070072063c034907300160224000801102f600d4053881b10e203f433282c4802703dc839801f000e00e4000801301de005c063401381ee41cc00f800700720004009801d0036031c0a784350ab60c240bd8035008e0a0447981a5005a1a0c01b80f3009a025408980fb006602dc076401d81ee41cc00f8001002f12140ab8309006a23d428c806101ee41cc0ab8611003e490a009c0070002004c00e80d9007221c400b4047808e010c011403980720004088828080730f8c01c80510df500e60e183e30f0211249af803880d341cc140800080cf020c09a406580fa04d2031c3e70279018647f813480bf0f9c0e4405b87ce0582027c3e7045501361b0813480970f9c0ae404987ce056a020ca51026900fe8388134807b4f4409a403780fe04d2019c4a3026900be4e98134805b48c409a402ba05204d200ac2811ffa00d2008c08f0501000601480008013018407c9011005d000600a8009002241cc37d800700561cac00b806d01420b14000402b803e13f400582c50141005637d80290012004400a846d058a047a00ac0090dd21bcc839801f002220a427e872b002a21c2004c009005200ac06b80911072051a015c0290012035c0089073000e00ac00f872b21d20262015c7d3028d002606b80110052001c87480011036035c0038011019e41cc06a80088003000400d829d00d10026014809f0012006c19980f2801300a4005800901d203bc0bd823b0c1a02140c8401180521bec0159073000e0044016818f000204a4019402d805a004437d800720e600ac036848300460104269815502360ac2016c0110df6052c09e806d033900464f19073003e1bec0168037002203a4004403780120f8c0774033803600dc155805a801701b4005402b8df600a40a387d3027a) (q (ReplayFast.packedGroup 2 0x1194015815e800b000400180f30032005c07d8139021e248c0ab80050a1223cc3418006800b0004087892302ae04e400c8009006a069407a8501000a45144798683000603cc00b80fb000f009c1f080530226054a002c0f51246055c31c817b0b86049c00880ad111d000e004800b0006056449180f50136) (ReplayFast.packedGroup 1 0x30002002449180708007000400b80fb021e006400180f3000a0564382800d000203cc09c801701f6002407388cf1276043c081918508b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33195 : (runProg 6 (evenMask 217) (s33195,get4 s33195 0) p33195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h92 h96 h104 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z779 16),(R (R Z4863 u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1494,Z6304,Z1494,Z1494⟩,⟨(R u109 Z2324 109),Z7226,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z166,Z3560,Z166,Z166⟩,⟨Z1067,(R Z5203 u84 84),Z1067,Z1067⟩,⟨Z1615,Z6572,Z1615,Z1615⟩,⟨(R u113 Z2521 113),Z7467,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z3769,Z332,Z332⟩,⟨Z1177,(R (R Z5471 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u109 Z1930 109),(R Z6833 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 Z2785 118),Z7583,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z480,(R (R Z4430 u32 32) u96 96),Z480,Z480⟩,⟨Z1316,(R (R Z5781 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2200,Z6971,Z2200,Z2200⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7770 u104 104),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5002 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1514,Z6350,Z1514,Z1514⟩,⟨(R u109 Z2356 109),(R Z7266 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3602,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1100,(R (R Z5276 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1748,Z6684,Z1748,Z1748⟩,⟨(R u113 Z2558 113),Z7500,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z351,Z3861,Z351,Z351⟩,⟨Z1193,(R (R Z5588 u32 32) u96 96),Z1193,Z1193⟩,⟨(R u118 Z1988 118),(R Z6872 u104 104),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2833,(R Z7622 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4582 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1343,Z5998,Z1343,Z1343⟩,⟨(R u43 Z2223 43),Z7004,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3147 109),Z7798,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),Z934,Z934⟩,⟨(R Z1540 u32 32),Z6414,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u16 Z2454 16),Z7411,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z267,Z3672,Z267,Z267⟩,⟨Z1135,(R Z5346 u84 84),Z1135,Z1135⟩,⟨(R u43 Z1789 43),Z6763,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7531,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z367 16),Z3976,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1225 u32 32) u56 56),(R (R Z5666 u32 32) u96 96),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R Z2044 u104 104),Z6916,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2942,Z7659,Z2942,Z2942⟩⟩,⟨⟨(R u92 Z599 92),(R Z4759 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1383 u28 28),Z6074,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),Z7036,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R Z5142 u78 78),Z988,Z988⟩,⟨Z1585,Z6476,Z1585,Z1585⟩,⟨(R u49 Z2505 49),Z7433,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3715,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1157,(R Z5390 u84 84),Z1157,Z1157⟩,⟨Z1862,Z6809,Z1862,Z1862⟩,⟨(R u113 Z2720 113),Z7558,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (R Z4152 u32 32) u78 78) u96 96),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1281,(R (R Z5755 u32 32) u96 96),Z1281,Z1281⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6951,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2991,Z7686,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z682 16),(R Z4797 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6178,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7189,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z786 16),Z4871,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1498,Z6316,Z1498,Z1498⟩,⟨(R u109 Z2328 109),Z7236,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z176,Z3570,Z176,Z176⟩,⟨Z1072,Z5222,Z1072,Z1072⟩,⟨(R Z1619 u96 96),Z6590,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2526 49),(R Z7477 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z336,Z3800,Z336,Z336⟩,⟨Z1181,(R (R Z5522 u32 32) u96 96),Z1181,Z1181⟩,⟨Z1950,Z6849,Z1950,Z1950⟩,⟨(R Z2810 u56 56),Z7600,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z488,(R (R Z4514 u32 32) u96 96),Z488,Z488⟩,⟨Z1326,Z5956,Z1326,Z1326⟩,⟨Z2204,(R Z6976 u104 104),Z2204,Z2204⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7776 u104 104),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z904,(R (R Z5015 u32 32) u96 96),Z904,Z904⟩,⟨Z1518,Z6368,Z1518,Z1518⟩,⟨(R u109 Z2361 109),(R Z7278 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3609,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1107,Z1107⟩,⟨Z1768,Z6713,Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z7505,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3874,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1197,(R (R Z5609 u32 32) u96 96),Z1197,Z1197⟩,⟨Z2006,Z6883,Z2006,Z2006⟩,⟨(R u120 (R u118 Z2870 118) 120),Z7636,(R u120 (R u118 Z2870 118) 120),(R u120 (R u118 Z2870 118) 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4600,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1347 92),Z6010,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2228 107),(R Z7010 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,(R Z7821 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R Z5088 u78 78),Z958,Z958⟩,⟨Z1550,(R Z6426 u104 104),Z1550,Z1550⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7417 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z272,Z3680,Z272,Z272⟩,⟨(R u118 Z1140 118),(R (R (R Z5363 u32 32) u84 84) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u107 Z1827 107),Z6784,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7536,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u16 Z371 16),Z4008,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u120 Z1231 120),Z5701,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2050,Z6935,Z2050,Z2050⟩,⟨(R Z2970 u60 60),Z7666,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4769,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1389 92),Z6110,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2247 43),Z7086,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,(R (R (R Z5151 u32 32) u78 78) u96 96),Z995,Z995⟩,⟨Z1589,Z6490,Z1589,Z1589⟩,⟨(R u113 Z2509 113),Z7442,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3733,Z310,Z310⟩,⟨Z1161,Z5418,Z1161,Z1161⟩,⟨Z1877,Z6813,Z1877,Z1877⟩,⟨(R u120 (R u118 Z2763 118) 120),Z7565,(R u120 (R u118 Z2763 118) 120),(R u120 (R u118 Z2763 118) 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4184 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1296,(R (R Z5761 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6957,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7702,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z696,(R (R Z4816 u32 32) u96 96),Z696,Z696⟩,⟨Z1467,Z6197,Z1467,Z1467⟩,⟨(R u45 Z2310 45),Z7194,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z795 16),(R Z4921 u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1503,(R Z6326 u104 104),Z1503,Z1503⟩,⟨(R u45 Z2332 45),(R Z7242 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z185,Z3578,Z185,Z185⟩,⟨Z1090,(R (R Z5248 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z1623 u96 96),Z6600,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7488,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨Z1185,(R (R Z5544 u32 32) u96 96),Z1185,Z1185⟩,⟨(R Z1966 u54 54),Z6855,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u120 Z2818 120),Z7607,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4558 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1333 u28 28),Z5972,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2212 43),Z6983,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3115 45),(R Z7782 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z35,Z35⟩,⟨Z908,Z5023,Z908,Z908⟩,⟨Z1526,Z6382,Z1526,Z1526⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7398,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1124,(R (R (R Z5330 u32 32) u84 84) u96 96),Z1124,Z1124⟩,⟨Z1774,Z6723,Z1774,Z1774⟩,⟨(R u113 Z2613 113),Z7511,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3878,Z359,Z359⟩,⟨Z1201,(R (R Z5615 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2017,Z6890,Z2017,Z2017⟩,⟨(R u120 (R Z2891 u104 104) 120),Z7641,(R u120 (R Z2891 u104 104) 120),(R u120 (R Z2891 u104 104) 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4704,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1353,Z6034,Z1353,Z1353⟩,⟨(R u107 Z2233 107),Z7020,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3182 u54 54),(R Z7841 u104 104),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,(R Z5096 u78 78),Z979,Z979⟩,⟨(R (R Z1566 u78 78) u96 96),Z6446,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u49 Z2490 49),Z7423,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z283,Z3686,Z283,Z283⟩,⟨Z1149,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1149,Z1149⟩,⟨Z1837,Z6792,Z1837,Z1837⟩,⟨Z2681,(R Z7540 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z382,Z4076,Z382,Z382⟩,⟨Z1254,(R (R Z5711 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2056,(R Z6940 u104 104),Z2056,Z2056⟩,⟨(R u124 Z2976 124),Z7672,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4783,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1393 92),Z6134,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2270 107),Z7110,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,(R Z5157 u78 78),Z1002,Z1002⟩,⟨(R Z1593 u32 32),Z6499,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u113 Z2513 113),(R Z7455 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z321,Z3756,Z321,Z321⟩,⟨Z1165,Z5443,Z1165,Z1165⟩,⟨(R Z1886 u104 104),Z6820,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 (R u118 Z2771 118) 120),Z7570,(R u120 (R u118 Z2771 118) 120),(R u120 (R u118 Z2771 118) 120)⟩⟩,⟨⟨Z455,(R (R (R Z4274 u32 32) u84 84) u96 96),Z455,Z455⟩,⟨Z1304,(R (R Z5767 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2175,Z6962,Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z7713,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z750,(R (R Z4828 u32 32) u96 96),Z750,Z750⟩,⟨Z1472,Z6214,Z1472,Z1472⟩,⟨(R u109 Z2314 109),Z7200,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4956 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1507,Z6338,Z1507,Z1507⟩,⟨(R u45 Z2336 45),(R Z7259 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3593,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,(R (R Z5270 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6622,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7493,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z347,Z3847,Z347,Z347⟩,⟨Z1189,(R (R Z5550 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u118 Z1975 118),Z6860,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u120 Z2822 120),Z7613,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4566 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1337 92),Z5984,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2217 43),Z6991,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3139 109),Z7790,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z930 u84 84),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1536,Z6400,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7405 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨(R u118 Z1130 118),(R Z5339 u84 84),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1780,Z6739,Z1780,Z1780⟩,⟨Z2626,(R Z7516 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z363,Z3883,Z363,Z363⟩,⟨Z1213,(R (R Z5653 u32 32) u96 96),Z1213,Z1213⟩,⟨Z2022,Z6905,Z2022,Z2022⟩,⟨(R u113 Z2924 113),(R Z7654 u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4749,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1372,Z6054,Z1372,Z1372⟩,⟨(R u107 Z2237 107),(R Z7025 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u118 Z3195 118)⟩⟩,⟨⟨⟨Z88,Z3517,Z88,Z88⟩,⟨(R Z983 u84 84),(R (R (R Z5117 u32 32) u78 78) u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6464,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2495 49),(R Z7428 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3708,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1153,(R Z5382 u84 84),Z1153,Z1153⟩,⟨Z1854,Z6801,Z1854,Z1854⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7550,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4148 u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1276,Z5745,Z1276,Z1276⟩,⟨Z2064,Z6945,Z2064,Z2064⟩,⟨(R u124 Z2985 124),(R Z7677 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4790 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1403,Z6150,Z1403,Z1403⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7140,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3241⟩⟩,⟨⟨⟨Z159,Z3553,Z159,Z159⟩,⟨Z1044,(R Z5195 u84 84),Z1044,Z1044⟩,⟨Z1611,Z6516,Z1611,Z1611⟩,⟨(R u113 Z2517 113),Z7460,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3761,Z328,Z328⟩,⟨Z1173,(R (R Z5465 u32 32) u96 96),Z1173,Z1173⟩,⟨(R u45 Z1892 45),Z6824,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 (R u118 Z2775 118) 120),Z7576,(R u120 (R u118 Z2775 118) 120),(R u120 (R u118 Z2775 118) 120)⟩⟩,⟨⟨Z472,Z4376,Z472,Z472⟩,⟨Z1312,(R (R Z5773 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2180,Z6966,Z2180,Z2180⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7724,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4859 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1479,Z6296,Z1479,Z1479⟩,⟨(R u109 Z2320 109),Z7214,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R u120 Z3301 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z781 16),(R (R Z4866 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1495,Z6306,Z1495,Z1495⟩,⟨(R u109 Z2325 109),Z7227,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z167,Z3561,Z167,Z167⟩,⟨Z1068,(R Z5207 u84 84),Z1068,Z1068⟩,⟨Z1616,Z6574,Z1616,Z1616⟩,⟨Z2522,(R Z7468 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z333,Z3793,Z333,Z333⟩,⟨Z1178,(R (R Z5472 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u109 Z1931 109),Z6834,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,Z7597,Z2787,Z2787⟩⟩,⟨⟨Z483,(R (R Z4432 u32 32) u96 96),Z483,Z483⟩,⟨Z1317,(R (R Z5782 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2201,Z6973,Z2201,Z2201⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7771,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R Z5012 u32 32) u96 96),Z883,Z883⟩,⟨Z1515,Z6356,Z1515,Z1515⟩,⟨(R u109 Z2357 109),Z7270,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3603,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,Z5297,Z1101,Z1101⟩,⟨Z1754,Z6688,Z1754,Z1754⟩,⟨Z2575,Z7501,Z2575,Z2575⟩⟩,⟨⟨Z352,Z3866,Z352,Z352⟩,⟨Z1194,(R (R Z5598 u32 32) u96 96),Z1194,Z1194⟩,⟨(R u118 Z1989 118),(R Z6873 u104 104),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2839,Z7625,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4584 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1344 92),Z6002,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2224 43),Z7006,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),(R Z7803 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R (R Z5080 u78 78) u84 84),Z936,Z936⟩,⟨(R Z1541 u32 32),Z6416,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u16 Z2455 16),Z7412,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z268,Z3674,Z268,Z268⟩,⟨(R u118 Z1136 118),(R (R (R Z5353 u32 32) u84 84) u96 96),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u107 Z1815 107),Z6779,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2654 u56 56) u60 60),Z7532,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z368 16),(R Z3980 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1226 u32 32) u56 56),(R (R Z5667 u32 32) u96 96),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R Z2046 u104 104),Z6932,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2946,(R Z7661 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u92 Z605 92),(R Z4760 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1385 u28 28),Z6094,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2243 43),Z7069,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R (R Z5148 u32 32) u78 78) u96 96),Z990,Z990⟩,⟨Z1586,Z6484,Z1586,Z1586⟩,⟨(R u113 Z2506 113),Z7435,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3716,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1158,(R Z5391 u84 84),Z1158,Z1158⟩,⟨Z1863,Z6810,Z1863,Z1863⟩,⟨(R u113 Z2725 113),Z7559,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z406,(R Z4166 u78 78),Z406,Z406⟩,⟨Z1286,(R (R Z5756 u32 32) u96 96),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6952,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2997,Z7687,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z683 16),(R Z4798 u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6182,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2299 45),Z7190,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z788 16),Z4875,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1499,Z6318,Z1499,Z1499⟩,⟨Z2329,Z7237,Z2329,Z2329⟩⟩,⟨⟨Z178,Z3572,Z178,Z178⟩,⟨Z1082,(R (R Z5225 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z1620 u96 96),Z6594,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2530 49),(R Z7478 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3818,Z340,Z340⟩,⟨Z1182,(R (R Z5532 u32 32) u96 96),Z1182,Z1182⟩,⟨Z1956,(R Z6850 u104 104),Z1956,Z1956⟩,⟨(R u120 Z2815 120),Z7602,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z489,(R (R Z4516 u32 32) u96 96),Z489,Z489⟩,⟨Z1327,Z5958,Z1327,Z1327⟩,⟨Z2205,Z6977,Z2205,Z2205⟩,⟨(R u124 Z3099 124),Z7777,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R (R Z5016 u32 32) u96 96),Z905,Z905⟩,⟨Z1519,Z6370,Z1519,Z1519⟩,⟨(R u109 Z2363 109),(R Z7281 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1109,(R Z5326 u84 84),Z1109,Z1109⟩,⟨Z1770,Z6718,Z1770,Z1770⟩,⟨(R u113 Z2602 113),(R Z7506 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z356,Z3875,Z356,Z356⟩,⟨Z1198,(R (R Z5610 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2008,Z6886,Z2008,Z2008⟩,⟨(R u120 (R u118 Z2877 118) 120),(R Z7637 u104 104),(R u120 (R u118 Z2877 118) 120),(R u120 (R u118 Z2877 118) 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4616,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1348 92),Z6012,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2229 107),Z7015,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3171,(R Z7822 u104 104),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,(R Z5089 u78 78),Z959,Z959⟩,⟨Z1552,Z6430,Z1552,Z1552⟩,⟨(R Z2484 u80 80),Z7418,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z273,Z3682,Z273,Z273⟩,⟨(R u118 Z1141 118),(R (R (R Z5373 u32 32) u84 84) u96 96),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u107 Z1828 107),(R Z6787 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2666 120),Z7537,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z372,(R (R Z4010 u32 32) u96 96),Z372,Z372⟩,⟨(R u120 Z1237 120),(R (R Z5708 u32 32) u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2051,Z6937,Z2051,Z2051⟩,⟨Z2971,(R Z7667 u104 104),Z2971,Z2971⟩⟩,⟨⟨Z618,Z4770,Z618,Z618⟩,⟨(R u92 Z1390 92),Z6114,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2249 43),Z7098,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,(R (R (R Z5152 u32 32) u78 78) u96 96),Z996,Z996⟩,⟨Z1590,Z6492,Z1590,Z1590⟩,⟨(R u113 Z2510 113),Z7443,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z316,Z3735,Z316,Z316⟩,⟨Z1162,(R (R Z5421 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1879,Z6815,Z1879,Z1879⟩,⟨(R u120 (R u118 Z2764 118) 120),Z7566,(R u120 (R u118 Z2764 118) 120),(R u120 (R u118 Z2764 118) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4214 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1299,(R (R Z5762 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2155,Z6958,Z2155,Z2155⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7703,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z724,Z4821,Z724,Z724⟩,⟨Z1468,Z6198,Z1468,Z1468⟩,⟨(R u45 Z2311 45),Z7195,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4927 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1504,(R Z6328 u104 104),Z1504,Z1504⟩,⟨(R u45 Z2333 45),Z7246,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3579,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1091,(R (R Z5258 u32 32) u96 96),Z1091,Z1091⟩,⟨Z1624,Z6610,Z1624,Z1624⟩,⟨(R u113 Z2551 113),Z7489,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3824,Z344,Z344⟩,⟨Z1186,(R (R Z5545 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z1967 u54 54),Z6856,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u120 Z2819 120),Z7610,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4560 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1334 92),Z5974,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2213 43),(R Z6986 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R Z7784 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z5024,Z926,Z926⟩,⟨Z1527,Z6384,Z1527,Z1527⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7399,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1125 118),(R Z5333 u84 84),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1775,(R Z6725 u104 104),Z1775,Z1775⟩,⟨(R u113 Z2614 113),Z7513,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1202,(R (R Z5616 u32 32) u96 96),Z1202,Z1202⟩,⟨Z2018,Z6892,Z2018,Z2018⟩,⟨Z2893,Z7642,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z558 107),(R Z4735 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1358,Z6042,Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z7021,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3183 u54 54),(R Z7842 u104 104),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R Z5101 u78 78),Z980,Z980⟩,⟨(R Z1567 u96 96),Z6452,(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u49 Z2491 49),Z7425,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z285,Z3688,Z285,Z285⟩,⟨Z1150,(R (R (R Z5377 u32 32) u84 84) u96 96),Z1150,Z1150⟩,⟨Z1849,Z6794,Z1849,Z1849⟩,⟨(R u49 Z2694 49),Z7545,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z385,(R (R Z4082 u32 32) u96 96),Z385,Z385⟩,⟨Z1255,(R (R Z5712 u32 32) u96 96),Z1255,Z1255⟩,⟨Z2058,Z6941,Z2058,Z2058⟩,⟨Z2979,(R Z7673 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u109 Z657 109),(R Z4784 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1394 92),Z6138,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7119,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3236⟩⟩,⟨⟨⟨Z139,Z3547,Z139,Z139⟩,⟨Z1005,(R Z5166 u78 78),Z1005,Z1005⟩,⟨(R Z1596 u32 32),Z6502,(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u113 Z2514 113),Z7456,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z323,Z3758,Z323,Z323⟩,⟨Z1166,(R (R Z5444 u32 32) u96 96),Z1166,Z1166⟩,⟨Z1887,Z6821,Z1887,Z1887⟩,⟨(R u120 (R u118 Z2772 118) 120),Z7571,(R u120 (R u118 Z2772 118) 120),(R u120 (R u118 Z2772 118) 120)⟩⟩,⟨⟨Z459,(R (R (R Z4276 u32 32) u84 84) u96 96),Z459,Z459⟩,⟨Z1305,(R (R Z5768 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2176,Z6963,Z2176,Z2176⟩,⟨(R u107 Z3042 107),(R Z7718 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z767,(R (R Z4839 u32 32) u96 96),Z767,Z767⟩,⟨Z1473,Z6222,Z1473,Z1473⟩,⟨(R u109 Z2315 109),Z7201,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4969 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1509,Z6342,Z1509,Z1509⟩,⟨(R u45 Z2337 45),Z7260,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3595,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1096,(R (R Z5271 u32 32) u96 96),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6634,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7495 u104 104),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z348,Z3848,Z348,Z348⟩,⟨Z1190,Z5552,Z1190,Z1190⟩,⟨Z1976,(R Z6863 u104 104),Z1976,Z1976⟩,⟨(R u120 Z2823 120),Z7617,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4568 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1339,Z5986,Z1339,Z1339⟩,⟨(R u43 Z2218 43),Z7001,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3141 109),Z7795,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z931 u84 84),(R (R Z5074 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1537,Z6402,Z1537,Z1537⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7406,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z261,Z3653,Z261,Z261⟩,⟨(R u118 Z1131 118),(R Z5341 u84 84),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1781,(R Z6742 u104 104),Z1781,Z1781⟩,⟨Z2628,Z7517,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z364 16),Z3884,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1222 u32 32),(R (R Z5663 u32 32) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2035,Z6908,Z2035,Z2035⟩,⟨(R u113 Z2928 113),Z7655,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z589 u28 28),Z4750,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1373,Z6056,Z1373,Z1373⟩,⟨(R u107 Z2238 107),(R Z7026 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u84 84),(R Z5127 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1572,Z6466,Z1572,Z1572⟩,⟨(R u49 Z2496 49),Z7429,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3710,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1154,(R Z5383 u84 84),Z1154,Z1154⟩,⟨Z1856,Z6803,Z1856,Z1856⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7552 u104 104),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z402 u104 104),(R (R (R Z4149 u32 32) u78 78) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1278,Z5746,Z1278,Z1278⟩,⟨Z2067,Z6947,Z2067,Z2067⟩,⟨(R u124 Z2986 124),Z7680,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4791 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1412,Z6158,Z1412,Z1412⟩,⟨(R u107 Z2275 107),Z7142,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3252⟩⟩,⟨⟨⟨Z160,Z3555,Z160,Z160⟩,⟨Z1063,(R Z5196 u84 84),Z1063,Z1063⟩,⟨Z1612,Z6522,Z1612,Z1612⟩,⟨(R u113 Z2518 113),Z7461,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z3762,Z329,Z329⟩,⟨Z1174,(R (R Z5466 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u109 Z1918 109),Z6826,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 (R u118 Z2776 118) 120),Z7577,(R u120 (R u118 Z2776 118) 120),(R u120 (R u118 Z2776 118) 120)⟩⟩,⟨⟨Z474,(R (R Z4382 u32 32) u96 96),Z474,Z474⟩,⟨Z1313,(R (R Z5774 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2196,Z6968,Z2196,Z2196⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7725,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4860 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1489,Z6298,Z1489,Z1489⟩,⟨(R u109 Z2321 109),Z7215,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z782 16),(R (R Z4867 u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1496,Z6313,Z1496,Z1496⟩,⟨(R u109 Z2326 109),Z7229,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3566,Z172,Z172⟩,⟨Z1070,Z5209,Z1070,Z1070⟩,⟨Z1617,(R Z6578 u104 104),Z1617,Z1617⟩,⟨(R u49 Z2524 49),(R Z7474 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3794,Z334,Z334⟩,⟨Z1179,(R (R Z5511 u32 32) u96 96),Z1179,Z1179⟩,⟨Z1939,Z6838,Z1939,Z1939⟩,⟨Z2807,Z7598,Z2807,Z2807⟩⟩,⟨⟨Z484,(R (R Z4474 u32 32) u96 96),Z484,Z484⟩,⟨Z1324,(R (R Z5788 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2202,Z6974,Z2202,Z2202⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7774,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R (R Z5013 u32 32) u96 96),Z894,Z894⟩,⟨Z1516,Z6358,Z1516,Z1516⟩,⟨(R u109 Z2358 109),(R Z7272 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3606,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1103,Z5302,Z1103,Z1103⟩,⟨Z1755,Z6702,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z7503,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,⟨Z1195,Z5603,Z1195,Z1195⟩,⟨(R Z1991 u104 104),Z6875,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 (R u118 Z2867 118) 120),Z7630,(R u120 (R u118 Z2867 118) 120),(R u120 (R u118 Z2867 118) 120)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4586 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1345 92),(R Z6006 u104 104),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2225 43),Z7007,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3151 109),(R Z7806 u104 104),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R (R Z5082 u78 78) u84 84),Z941,Z941⟩,⟨Z1544,Z6418,Z1544,Z1544⟩,⟨Z2456,Z7414,Z2456,Z2456⟩⟩,⟨⟨Z269,Z3675,Z269,Z269⟩,⟨(R u118 Z1137 118),(R Z5356 u84 84),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u107 Z1818 107),Z6780,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7533 u104 104),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z369,Z3984,Z369,Z369⟩,⟨(R (R Z1227 u32 32) u56 56),(R (R Z5670 u32 32) u96 96),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R Z2047 u104 104),Z6933,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2965,Z7664,Z2965,Z2965⟩⟩,⟨⟨(R u92 Z607 92),(R Z4763 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1387 92),Z6100,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2244 43),Z7073,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u118 Z3204 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R (R Z5149 u32 32) u78 78) u96 96),Z992,Z992⟩,⟨Z1587,Z6486,Z1587,Z1587⟩,⟨(R u113 Z2507 113),Z7436,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨Z1159,(R Z5392 u84 84),Z1159,Z1159⟩,⟨Z1866,Z6811,Z1866,Z1866⟩,⟨(R u113 Z2726 113),Z7560,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4168 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,(R (R Z5759 u32 32) u96 96),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6953 u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3018 43),Z7697,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4803 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6186,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 Z2307 45),Z7191,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z790 16),Z4888,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1500,Z6320,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z7239,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z180,Z3574,Z180,Z180⟩,⟨Z1083,Z5230,Z1083,Z1083⟩,⟨(R Z1621 u96 96),Z6597,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2531 49),Z7480,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z341,Z3820,Z341,Z341⟩,⟨Z1183,(R (R Z5542 u32 32) u96 96),Z1183,Z1183⟩,⟨(R Z1964 u54 54),Z6851,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u120 Z2816 120),Z7603,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z495,(R (R Z4554 u32 32) u96 96),Z495,Z495⟩,⟨(R Z1329 u28 28),Z5962,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2206,Z6980,Z2206,Z2206⟩,⟨Z3105,Z7779,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,(R (R Z5019 u32 32) u96 96),Z906,Z906⟩,⟨Z1524,Z6374,Z1524,Z1524⟩,⟨(R Z2381 u78 78),(R Z7282 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,(R Z5327 u84 84),Z1112,Z1112⟩,⟨Z1771,Z6719,Z1771,Z1771⟩,⟨(R u113 Z2603 113),Z7507,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,Z3876,Z357,Z357⟩,⟨Z1199,(R (R Z5611 u32 32) u96 96),Z1199,Z1199⟩,⟨Z2012,Z6888,Z2012,Z2012⟩,⟨(R u120 (R u118 Z2879 118) 120),Z7638,(R u120 (R u118 Z2879 118) 120),(R u120 (R u118 Z2879 118) 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4654,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1349 92),Z6018,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2230 107),(R Z7016 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3179 u54 54),Z7825,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,(R Z5090 u78 78),Z960,Z960⟩,⟨Z1554,Z6438,Z1554,Z1554⟩,⟨(R (R Z2485 u80 80) u104 104),Z7420,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z276,Z3683,Z276,Z276⟩,⟨Z1142,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1142,Z1142⟩,⟨(R u107 Z1830 107),Z6788,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2668 124),Z7538,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4012 u32 32) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u120 Z1243 120),(R (R Z5709 u32 32) u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2053,Z6938,Z2053,Z2053⟩,⟨(R u124 Z2973 124),Z7668,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 Z622 45),Z4772,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1391 92),Z6118,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2251 43),Z7102,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R (R Z5155 u32 32) u78 78) u96 96),Z999,Z999⟩,⟨Z1591,Z6497,Z1591,Z1591⟩,⟨(R u113 Z2511 113),Z7453,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z319,Z3737,Z319,Z319⟩,⟨Z1163,Z5430,Z1163,Z1163⟩,⟨(R Z1884 u104 104),Z6817,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u118 Z2769 118),Z7567,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4216 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1301,(R (R Z5763 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2171,Z6959,Z2171,Z2171⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7704,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u16 Z726 16),Z4824,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1469,Z6202,Z1469,Z1469⟩,⟨(R u45 Z2312 45),(R Z7196 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1505,Z6330,Z1505,Z1505⟩,⟨(R u45 Z2334 45),Z7247,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z189,Z3589,Z189,Z189⟩,⟨Z1093,(R (R Z5268 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6612,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z7490,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z345,Z3825,Z345,Z345⟩,⟨Z1187,(R (R Z5546 u32 32) u96 96),Z1187,Z1187⟩,⟨(R Z1968 u54 54),(R Z6857 u104 104),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u120 Z2820 120),Z7611,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4562 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1335 92),Z5978,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2214 43),Z6987,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3134 109),(R Z7786 u104 104),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R Z5058 u78 78),Z927,Z927⟩,⟨Z1528,Z6394,Z1528,Z1528⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7402,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1128 118),(R Z5335 u84 84),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1778,Z6728,Z1778,Z1778⟩,⟨(R u113 Z2616 113),Z7514,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3881,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1204,Z5626,Z1204,Z1204⟩,⟨Z2020,Z6902,Z2020,Z2020⟩,⟨(R u49 Z2902 49),Z7652,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,(R (R Z4741 u32 32) u96 96),Z559,Z559⟩,⟨Z1360,Z6044,Z1360,Z1360⟩,⟨(R u107 Z2235 107),(R Z7022 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u118 Z3189 118),Z7846,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,(R (R (R Z5105 u32 32) u78 78) u96 96),Z981,Z981⟩,⟨(R (R Z1568 u78 78) u96 96),Z6458,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u49 Z2492 49),Z7426,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z286,Z3694,Z286,Z286⟩,⟨Z1151,(R (R (R Z5380 u32 32) u84 84) u96 96),Z1151,Z1151⟩,⟨Z1850,Z6797,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7546 u104 104),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z391,(R (R Z4084 u32 32) u96 96),Z391,Z391⟩,⟨Z1260,(R (R Z5715 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2060,Z6943,Z2060,Z2060⟩,⟨(R u124 Z2983 124),(R Z7675 u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4785 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1395 92),Z6142,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2272 107),Z7138,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3237⟩⟩,⟨⟨⟨Z141,Z3550,Z141,Z141⟩,⟨Z1008,(R Z5178 u78 78),Z1008,Z1008⟩,⟨Z1609,(R Z6510 u104 104),Z1609,Z1609⟩,⟨(R u113 Z2515 113),Z7458,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z324,Z3759,Z324,Z324⟩,⟨Z1167,(R (R Z5454 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z1888 u104 104),Z6822,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 (R u118 Z2773 118) 120),(R Z7572 u104 104),(R u120 (R u118 Z2773 118) 120),(R u120 (R u118 Z2773 118) 120)⟩⟩,⟨⟨Z463,(R (R Z4330 u32 32) u96 96),Z463,Z463⟩,⟨Z1306,(R (R Z5769 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2177,Z6964,Z2177,Z2177⟩,⟨(R u107 Z3044 107),(R Z7721 u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z772 u80 80),Z4848,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1477,Z6226,Z1477,Z1477⟩,⟨(R u109 Z2316 109),Z7206,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4981 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1510,Z6346,Z1510,Z1510⟩,⟨(R u45 Z2338 45),Z7263,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3598,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1097,(R (R Z5272 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1731,(R Z6668 u104 104),Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z7496,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z349,Z3849,Z349,Z349⟩,⟨Z1191,Z5554,Z1191,Z1191⟩,⟨(R u118 Z1979 118),(R Z6869 u104 104),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2828,(R Z7618 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z512,(R (R Z4570 u32 32) u96 96),Z512,Z512⟩,⟨Z1340,Z5994,Z1340,Z1340⟩,⟨(R u43 Z2219 43),Z7002,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u109 Z3143 109),Z7796,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z932 u84 84),(R (R Z5075 u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1538,Z6404,Z1538,Z1538⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7408,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z262,Z3654,Z262,Z262⟩,⟨Z1132,(R (R (R Z5342 u32 32) u84 84) u96 96),Z1132,Z1132⟩,⟨Z1782,Z6749,Z1782,Z1782⟩,⟨(R (R Z2650 u56 56) u60 60),Z7519,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z365,Z3885,Z365,Z365⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R Z5664 u32 32) u96 96),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2041,Z6909,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z7657,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,(R (R Z4752 u78 78) u84 84),Z593,Z593⟩,⟨(R Z1381 u28 28),Z6066,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2239 107),Z7029,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u118 Z3199 118)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u84 84),(R (R (R Z5128 u32 32) u78 78) u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1583,(R Z6469 u104 104),Z1583,Z1583⟩,⟨(R u49 Z2499 49),Z7431,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z296,Z3712,Z296,Z296⟩,⟨Z1155,(R Z5384 u84 84),Z1155,Z1155⟩,⟨Z1858,Z6805,Z1858,Z1858⟩,⟨(R u113 Z2718 113),(R Z7555 u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (R Z4150 u32 32) u78 78) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1279,(R (R Z5753 u32 32) u96 96),Z1279,Z1279⟩,⟨(R Z2072 u56 56),Z6948,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u124 Z2987 124),Z7681,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4792 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1442 92),Z6162,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7144,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3255⟩⟩,⟨⟨⟨Z161,Z3557,Z161,Z161⟩,⟨Z1064,(R (R (R Z5198 u32 32) u84 84) u96 96),Z1064,Z1064⟩,⟨Z1613,Z6526,Z1613,Z1613⟩,⟨(R u113 Z2519 113),(R Z7462 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z330,Z3763,Z330,Z330⟩,⟨Z1175,(R (R Z5467 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u109 Z1924 109),Z6827,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u118 Z2778 118),Z7579,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z475,(R (R Z4384 u32 32) u96 96),Z475,Z475⟩,⟨Z1314,(R (R Z5777 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2197,Z6969,Z2197,Z2197⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7732,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z776,(R (R Z4861 u32 32) u96 96),Z776,Z776⟩,⟨Z1490,Z6300,Z1490,Z1490⟩,⟨(R u109 Z2322 109),Z7218,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z784 16),Z4868,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1497,Z6314,Z1497,Z1497⟩,⟨(R u109 Z2327 109),(R Z7232 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z174,Z3569,Z174,Z174⟩,⟨Z1071,(R (R Z5212 u32 32) u96 96),Z1071,Z1071⟩,⟨Z1618,Z6582,Z1618,Z1618⟩,⟨(R u49 Z2525 49),(R Z7476 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z335,Z3799,Z335,Z335⟩,⟨Z1180,Z5515,Z1180,Z1180⟩,⟨Z1943,Z6848,Z1943,Z1943⟩,⟨(R Z2809 u56 56),(R Z7599 u104 104),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z485,(R (R Z4476 u32 32) u96 96),Z485,Z485⟩,⟨Z1325,Z5895,Z1325,Z1325⟩,⟨Z2203,Z6975,Z2203,Z2203⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7775,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z898,(R (R Z5014 u32 32) u96 96),Z898,Z898⟩,⟨Z1517,Z6366,Z1517,Z1517⟩,⟨(R u109 Z2360 109),Z7277,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3608,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1106,Z5306,Z1106,Z1106⟩,⟨Z1756,Z6708,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7504,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3873,Z354,Z354⟩,⟨Z1196,(R (R Z5608 u32 32) u96 96),Z1196,Z1196⟩,⟨Z1996,Z6876,Z1996,Z1996⟩,⟨(R u120 (R u118 Z2868 118) 120),Z7634,(R u120 (R u118 Z2868 118) 120),(R u120 (R u118 Z2868 118) 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4588 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1346 92),(R Z6008 u104 104),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2226 107),Z7008,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3153,Z7815,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z957,(R (R Z5087 u78 78) u84 84),Z957,Z957⟩,⟨(R Z1545 u32 32),Z6422,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R Z2482 u104 104),Z7415,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z270,Z3677,Z270,Z270⟩,⟨(R u118 Z1139 118),(R Z5362 u84 84),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u107 Z1819 107),Z6781,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2660 120),Z7534,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z370 16),(R Z3986 u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1230,(R (R Z5671 u32 32) u96 96),Z1230,Z1230⟩,⟨Z2048,Z6934,Z2048,Z2048⟩,⟨(R Z2968 u60 60),Z7665,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4768 u84 84),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1388 92),Z6102,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2246 43),Z7081,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R (R (R Z5150 u32 32) u78 78) u96 96),Z993,Z993⟩,⟨Z1588,Z6488,Z1588,Z1588⟩,⟨(R u113 Z2508 113),(R Z7438 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z307,Z3719,Z307,Z307⟩,⟨Z1160,(R Z5402 u84 84),Z1160,Z1160⟩,⟨Z1867,(R Z6812 u104 104),Z1867,Z1867⟩,⟨(R u120 (R u118 Z2762 118) 120),Z7564,(R u120 (R u118 Z2762 118) 120),(R u120 (R u118 Z2762 118) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4172 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,(R (R Z5760 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6954,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7700,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z688,Z4814,Z688,Z688⟩,⟨Z1466,Z6190,Z1466,Z1466⟩,⟨(R u45 Z2309 45),Z7193,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 Z792 16),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1501,Z6322,Z1501,Z1501⟩,⟨(R u45 Z2331 45),Z7240,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z182,Z3575,Z182,Z182⟩,⟨Z1089,(R (R Z5237 u32 32) u96 96),Z1089,Z1089⟩,⟨(R Z1622 u96 96),Z6598,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2532 49),Z7487,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z342,Z3821,Z342,Z342⟩,⟨Z1184,(R (R Z5543 u32 32) u96 96),Z1184,Z1184⟩,⟨Z1965,Z6853,Z1965,Z1965⟩,⟨(R u120 Z2817 120),Z7604,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z500,(R (R Z4556 u32 32) u96 96),Z500,Z500⟩,⟨(R Z1330 u28 28),Z5970,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2210 43),Z6981,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3108 45),Z7781,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R (R Z5020 u32 32) u96 96),Z907,Z907⟩,⟨Z1525,(R Z6378 u104 104),Z1525,Z1525⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7292,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1121 u54 54),(R Z5328 u84 84),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1772,Z6722,Z1772,Z1772⟩,⟨(R u113 Z2605 113),Z7510,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3877,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1200,(R (R Z5612 u32 32) u96 96),Z1200,Z1200⟩,⟨Z2015,Z6889,Z2015,Z2015⟩,⟨(R u120 (R u118 Z2881 118) 120),Z7640,(R u120 (R u118 Z2881 118) 120),(R u120 (R u118 Z2881 118) 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4676,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1352,Z6022,Z1352,Z1352⟩,⟨(R u107 Z2232 107),Z7019,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3181,(R Z7835 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,(R (R (R Z5092 u32 32) u78 78) u96 96),Z962,Z962⟩,⟨Z1563,Z6442,Z1563,Z1563⟩,⟨(R (R Z2486 u80 80) u104 104),Z7422,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z277,Z3684,Z277,Z277⟩,⟨Z1148,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1148,Z1148⟩,⟨Z1833,Z6790,Z1833,Z1833⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7539,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z380,Z4068,Z380,Z380⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z5710 u32 32) u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2054,Z6939,Z2054,Z2054⟩,⟨(R u124 Z2975 124),Z7671,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4774 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1392 92),Z6126,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2269 107),Z7109,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1001,Z1001⟩,⟨Z1592,Z6498,Z1592,Z1592⟩,⟨(R u113 Z2512 113),Z7454,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3739,Z320,Z320⟩,⟨Z1164,(R (R Z5433 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z1885 u104 104),Z6818,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u118 Z2770 118),Z7569,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4259 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1302,(R (R Z5766 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2174,Z6960,Z2174,Z2174⟩,⟨(R u107 Z3037 107),Z7710,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z732 16),Z4825,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,(R Z6212 u104 104),Z1471,Z1471⟩,⟨(R u109 Z2313 109),Z7197,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4947 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1506,Z6332,Z1506,Z1506⟩,⟨(R u45 Z2335 45),Z7257,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3591,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1094,(R (R Z5269 u32 32) u96 96),Z1094,Z1094⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6618,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7492,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z346,Z3830,Z346,Z346⟩,⟨Z1188,(R (R Z5549 u32 32) u96 96),Z1188,Z1188⟩,⟨(R Z1969 u54 54),Z6858,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u120 Z2821 120),(R Z7612 u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z509,(R (R Z4564 u32 32) u96 96),Z509,Z509⟩,⟨(R u92 Z1336 92),Z5982,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2216 43),Z6989,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3137 109),Z7788,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,(R Z5059 u78 78),Z929,Z929⟩,⟨Z1529,Z6398,Z1529,Z1529⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7403,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨Z1129,(R Z5338 u84 84),Z1129,Z1129⟩,⟨Z1779,Z6736,Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z7515,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3882,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1207,Z5645,Z1207,Z1207⟩,⟨Z2021,Z6904,Z2021,Z2021⟩,⟨(R u113 Z2921 113),Z7653,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4746,Z565,Z565⟩,⟨Z1371,Z6050,Z1371,Z1371⟩,⟨(R u107 Z2236 107),(R Z7024 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u118 Z3193 118)⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨Z982,(R Z5116 u78 78),Z982,Z982⟩,⟨(R (R Z1569 u78 78) u96 96),Z6460,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2493 49),Z7427,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z289,Z3707,Z289,Z289⟩,⟨Z1152,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1152,Z1152⟩,⟨Z1853,(R Z6800 u104 104),Z1853,Z1853⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7547,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z400 u80 80),Z4088,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1275,(R (R Z5716 u32 32) u96 96),Z1275,Z1275⟩,⟨Z2062,Z6944,Z2062,Z2062⟩,⟨(R u124 Z2984 124),(R Z7676 u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1397,(R Z6145 u104 104),Z1397,Z1397⟩,⟨(R u107 Z2273 107),(R Z7139 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3239⟩⟩,⟨⟨⟨Z158,Z3551,Z158,Z158⟩,⟨Z1042,(R Z5194 u84 84),Z1042,Z1042⟩,⟨Z1610,Z6514,Z1610,Z1610⟩,⟨(R u113 Z2516 113),Z7459,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z325,Z3760,Z325,Z325⟩,⟨Z1168,(R (R Z5464 u32 32) u96 96),Z1168,Z1168⟩,⟨(R Z1889 u104 104),(R Z6823 u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 (R u118 Z2774 118) 120),Z7573,(R u120 (R u118 Z2774 118) 120),(R u120 (R u118 Z2774 118) 120)⟩⟩,⟨⟨Z471,(R (R Z4332 u32 32) u96 96),Z471,Z471⟩,⟨Z1307,(R (R Z5772 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2178,(R Z6965 u104 104),Z2178,Z2178⟩,⟨(R u107 Z3045 107),(R Z7722 u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4849 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1478,Z6294,Z1478,Z1478⟩,⟨(R u109 Z2317 109),Z7212,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4992 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1513,Z6348,Z1513,Z1513⟩,⟨(R u45 Z2339 45),Z7264,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z194,Z3601,Z194,Z194⟩,⟨Z1098,(R (R Z5275 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1742,Z6682,Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z7499,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z350,Z3854,Z350,Z350⟩,⟨Z1192,Z5580,Z1192,Z1192⟩,⟨(R u118 Z1986 118),(R Z6871 u104 104),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2831,(R Z7620 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4572 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1342,Z5996,Z1342,Z1342⟩,⟨(R u43 Z2222 43),(R Z7003 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3145 109),(R Z7797 u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z933 u84 84),(R (R Z5077 u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1539,Z6406,Z1539,Z1539⟩,⟨Z2435,Z7410,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3671,Z263,Z263⟩,⟨(R u118 Z1134 118),(R Z5343 u84 84),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1784,(R Z6758 u104 104),Z1784,Z1784⟩,⟨(R Z2651 u56 56),Z7521,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z366,Z3886,Z366,Z366⟩,⟨(R Z1224 u56 56),(R (R Z5665 u32 32) u96 96),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z2043 u104 104),(R Z6911 u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u113 Z2937 113),Z7658,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1382 u28 28),Z6068,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2240 107),Z7030,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u118 Z3201 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5138 u32 32) u78 78) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1584,Z6474,Z1584,Z1584⟩,⟨(R u49 Z2500 49),Z7432,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3713,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1156,(R Z5385 u84 84),Z1156,Z1156⟩,⟨Z1859,Z6806,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z7556 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R Z4151 u32 32) u78 78) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1280,(R (R Z5754 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2102,Z6950,Z2102,Z2102⟩,⟨(R u124 Z2988 124),Z7685,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z676,(R Z4794 u84 84),Z676,Z676⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6174,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2277 107),Z7147,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3258⟩⟩,⟨⟨⟨Z164,Z3559,Z164,Z164⟩,⟨Z1065,(R Z5201 u84 84),Z1065,Z1065⟩,⟨Z1614,Z6570,Z1614,Z1614⟩,⟨(R u113 Z2520 113),Z7466,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z331,Z3767,Z331,Z331⟩,⟨Z1176,(R (R Z5468 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u109 Z1925 109),Z6828,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 Z2780 118),(R Z7582 u104 104),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z478,Z4388,Z478,Z478⟩,⟨Z1315,(R (R Z5778 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2199,Z6970,Z2199,Z2199⟩,⟨(R u124 Z3092 124),Z7769,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4862 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1493,Z6302,Z1493,Z1493⟩,⟨(R u109 Z2323 109),(R Z7221 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33195 ok33195)
