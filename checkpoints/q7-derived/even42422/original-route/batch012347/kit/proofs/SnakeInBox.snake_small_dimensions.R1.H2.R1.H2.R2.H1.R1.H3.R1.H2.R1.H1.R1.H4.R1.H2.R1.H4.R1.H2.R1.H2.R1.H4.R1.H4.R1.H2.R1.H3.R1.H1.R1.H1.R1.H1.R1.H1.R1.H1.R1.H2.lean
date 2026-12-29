import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s15143 : Store4 := (N (N (N (N (N (L 17732043541508 8458842287417398 17732043541508 17732043541508) (lf 31747625) (lf 32407669449) (lf 30102568976)) (N (L 27417449604 8742243827507272 27417449604 27417449604) (lf 8177644761352328) (lf 16593398636720) (lf 26883428376)) (N (L 48053911 31183130666 48053911 48053911) (lf 32401365649) (lf 13449173917031486) (lf 34132786206)) (L 87595 49757 214359 34141699136)) (N (N (L 51714693 28507678796 51714693 51714693) (lf 8740695583) (lf 62772939) (lf 8949356815739920)) (N (L 10884489741 7327988395808776 10884489741 10884489741) (lf 5984022775292528652) (lf 66439893) (lf 7191376222523416)) (N (L 38124660748 6203878945082404 38124660748 38124660748) (lf 60951) (lf 206101) (lf 8739901728136222)) (L 20630351136780 47270115416 201065 33876932686)) (N (N (L 4758337233296296964 32271032416 4758337233296296964 4758337233296296964) (lf 50691761) (lf 17349582640356) (lf 8458012553416720)) (N (L 40708755 31712139276 40708755 40708755) (lf 32132404879) (lf 65400551) (lf 6766965536346142)) (N (L 13078081645710 8315767530480688 13078081645710 13078081645710) (lf 25473561) (lf 202035) (lf 7191378370007080)) (L 32528492723 28627557 217469 7260511774731316)) (N (N (L 37558923 8458293873776704 37558923 37558923) (lf 60661447) (lf 16524813913294) (lf 8878027072098328)) (N (L 14588969297028 6203739358644244 14588969297028 14588969297028) (lf 13040392721) (lf 66975475) (lf 7049265148880926)) (L 12866087 47643 211277 33333768246) (L 16543255 62770887 8876926486720528 27696602166))) (N (N (N (L 71303 33336389696 71303 71303) (lf 31746585) (lf 33483510473) (lf 34129116176)) (N (L 10611334667 8954174695340104 10611334667 10611334667) (lf 54368971) (lf 65922739) (lf 30104666136)) (N (L 9857674860046344 31721576496 9857674860046344 9857674860046344) (lf 32405562001) (lf 34290130110) (lf 7472302250819614)) (L 61429386 32815693 212315 33338486856)) (N (N (L 10228231 33876408396 10228231 10228231) (lf 21869721845302) (lf 8812479994762410) (lf 27686640656)) (N (L 9575653213214728 7331836686534664 9575653213214728 9575653213214728) (lf 5984586550283110412) (lf 17350657689812) (lf 8739488605966360)) (N (L 19528686249996 8315216164049956 19528686249996 19528686249996) (lf 111255) (lf 212253) (lf 8882975679766558)) (L 29655601 30256771280 203659 34146942036)) (N (N (L 22720877189 33348972656 22720877189 22720877189) (lf 13578310213) (lf 17349582637260) (lf 8880499899537424)) (N (L 6564371 8314800625960972 6564371 6564371) (lf 16383071587470) (lf 66973367) (lf 8878027877404702)) (N (L 30645766788 27968708676 30645766788 30645766788) (lf 59093717) (lf 209815) (lf 8883526777761832)) (L 13919765 61196997 211867 27427641396)) (N (N (L 53288587 8880643780942912 53288587 53288587) (lf 14112033289) (lf 123505) (lf 26883428376)) (N (L 77335 6274932737073172 77335 77335) (lf 15187874321) (lf 51035567212) (lf 8878852511131678)) (L 12866057 23793337668634 210255 104524) (L 25683644055 119401 21244165136 33333768246))) (N (N (N (L 68101 27701320776 68101 68101) (lf 10985777690333208) (lf 8460291869348008) (lf 7190000759236624)) (N (L 27824824975 8951014136257612 27824824975 27824824975) (lf 105037) (lf 66447061) (lf 34131213336)) (N (L 14863981684872 97342 14863981684872 14863981684872) (lf 11969020535539732) (lf 207763) (lf 8458014432464926)) (L 28598827 59095757 213345 28507678796)) (N (N (L 43851399 32266313806 43851399 43851399) (lf 34275683999) (lf 32825965) (lf 33323806736)) (N (L 28089588361 6202638773266444 28089588361 28089588361) (lf 8318658068976780) (lf 17349848705204) (lf 8458288505067544)) (N (L 19662099985430 23665336356 19662099985430 19662099985430) (lf 33074285718) (lf 220445) (lf 34135407656)) (L 25950507665 24342023425124 215971 34150087776)) (N (N (L 27022144137 34156379256 27022144137 27022144137) (lf 15696548434117) (lf 17074802255) (lf 8954167179147280)) (N (L 22292997 8315625259687948 22292997 22292997) (lf 10892384785) (lf 33484820696) (lf 26885001246)) (N (L 31052354215 31736256616 31052354215 31052354215) (lf 59093705) (lf 219457) (lf 27427641396)) (L 92851 117445 221567 7191379980619828)) (N (N (L 8717 8882980243169344 8717 8717) (lf 5912387943877871624) (lf 12955629020815408) (lf 33862776856)) (N (L 8138247 31718430756 8138247 8138247) (lf 30253883081) (lf 51035560028) (lf 8878989950086174)) (L 31317118601 128715 211285 122992) (L 17067573 16267907625 7892863572529168 7190830493237302))) (N (N (N (L 43324037 33338486856 43324037 43324037) (lf 129216) (lf 62773995) (lf 6767925729979408)) (N (L 14177456166022 8882982122217550 14177456166022 14177456166022) (lf 10891856397) (lf 66450101) (lf 7472301445513240)) (N (L 15899 31736256616 15899 15899) (lf 61017) (lf 211217) (lf 7262020650440734)) (L 12864013 66435789 220075 34144844876)) (N (N (L 6977933276680327 30120394836 6977933276680327 6977933276680327) (lf 17480567057566) (lf 34020383461) (lf 7190825392963600)) (N (L 14317311564940 22853735436 14317311564940 14317311564940) (lf 11757088458443790) (lf 31780407) (lf 8951007156935704)) (N (L 21381065870 6274935689863210 21381065870 21381065870) (lf 31765077) (lf 218399) (lf 30108860456)) (L 32258740368 120551 211325 34156379256)) (N (N (L 7048439726935172 7472856570040384 7048439726935172 7048439726935172) (lf 15696548432516) (lf 32409243343) (lf 7258858749180952)) (N (L 28628560531 22855832596 28628560531 28628560531) (lf 15192072783) (lf 33355371) (lf 33327476766)) (L 15829951401606 56988313 209221 93238) (L 92837 62771943 7047339124469776 8880504731375668)) (N (N (L 39437 8880507415730248 39437 39437) (lf 31329723081) (lf 32408720049) (lf 6767926803721240)) (N (L 40185479 31718955046 40185479 40185479) (lf 30253882057) (lf 26267917806702) (lf 30106239006)) (L 12117354301576 113245 218453 27430787136) (L 17067561 32407670441 73744 7895067696074806)))) (N (N (N (N (L 69253 26893914176 69253 69253) (lf 31747609) (lf 32407669417) (lf 32250060816)) (N (L 27418237572 8882981316911176 27418237572 27418237572) (lf 8177645701663880) (lf 16593130201264) (lf 27420301336)) (N (L 48049799 31720003626 48049799 48049799) (lf 32405562057) (lf 34291182830) (lf 7050089782607902)) (L 87690 24422989 217431 27432884296)) (N (N (L 43330181 30118297676 43330181 43330181) (lf 17062723127) (lf 62772907) (lf 25807585296)) (N (L 9575649051678728 22852686856 9575649051678728 9575649051678728) (lf 5984585725245949964) (lf 66439861) (lf 7261744967225368)) (N (L 19528686249996 8174203796737060 19528686249996 19528686249996) (lf 23517921840150) (lf 213273) (lf 8880639217540126)) (L 90673 47270115408 209257 34145369166)) (N (N (L 20573393543 33344778336 20573393543 20573393543) (lf 50691248) (lf 16524545476812) (lf 8880225021628432)) (N (L 47000211 71692 47000211 47000211) (lf 32132402831) (lf 65400503) (lf 7048440515153950)) (N (L 84517 8319478382252080 84517 84517) (lf 31765065) (lf 207155) (lf 8880228242853928)) (L 32527967890 27576901 219517 8878992902876212)) (N (N (L 44898955 8880506341988416 44898955 44898955) (lf 15833181032070) (lf 17487022118094) (lf 24467500056)) (N (L 14592728181394 8314801699702804 14592728181394 14592728181394) (lf 15187876369) (lf 66975467) (lf 7190002638284830)) (L 27546151 63051 212301 33870641206) (L 31227447 62770855 21244165136 28501911606))) (N (N (N (L 75399 33873262656 75399 75399) (lf 17060377) (lf 33483510441) (lf 6415944567515152)) (N (L 21378702987 8458432923343948 21378702987 21378702987) (lf 61709003) (lf 66450163) (lf 32252157976)) (N (L 20574709896 90160 20574709896 20574709896) (lf 8458639374389392) (lf 17557085609150) (lf 8457464676646942)) (L 61429386 47693 215387 33875359816)) (N (N (L 37556871 34144844876 37556871 37556871) (lf 25954184863) (lf 121453) (lf 28491950096)) (N (L 19499129481 19095624716 19499129481 19499129481) (lf 31864494733) (lf 17350657689780) (lf 8880226095370264)) (N (L 38141962252 6274934884556836 38141962252 38141962252) (lf 126663) (lf 215325) (lf 8883525435584542)) (L 29647377 59095256 211321 32271032416)) (N (N (L 22722974341 33885845616 22722974341 22722974341) (lf 11427678725) (lf 122479) (lf 8950868644239376)) (N (L 13906453 22048425996 13906453 13906453) (lf 107089) (lf 127609) (lf 24200636446)) (N (L 30648912516 8319481066606660 30648912516 30648912516) (lf 56994505) (lf 211265) (lf 24474840116)) (L 13912597 61196965 213375 27696077876)) (N (N (L 44906123 8458843629594688 44906123 44906123) (lf 5912387943877872708) (lf 15195757161) (lf 27420301336)) (N (L 8139287 8315626333429780 8139287 8139287) (lf 15192072721) (lf 51035567196) (lf 24469072926)) (L 27550249 113355 213327 105550) (L 16930540709014 16270021193 6766276462525456 33870641206))) (N (N (N (L 3412485 28506630216 3412485 3412485) (lf 66421429) (lf 8741766846058664) (lf 7893688206256144)) (N (L 14175577117830 8742244364378188 14175577117830 14175577117830) (lf 14649955909) (lf 66447029) (lf 7050088977301528)) (N (L 29031214216 31726819396 29031214216 29031214216) (lf 23376993233428) (lf 198921) (lf 8739489411272734)) (L 11291149 66437853 215393 32265789516)) (N (N (L 52240007 33340059726 52240007 52240007) (lf 25819966622) (lf 29678157) (lf 33860679696)) (N (L 28097979021 8313701114325004 28097979021 28097979021) (lf 8318657665534092) (lf 17350654011572) (lf 8880500973279256)) (N (L 19662099985422 8315765919867940 19662099985422 19662099985422) (lf 111193) (lf 210207) (lf 24203257896)) (L 32397157033 118501 219513 33348972656)) (N (N (L 5921439234722948 34157427836 5921439234722948 5921439234722948) (lf 14595962014340) (lf 34288819947) (lf 21246262296)) (N (L 22309397 23659044876 22309397 22309397) (lf 13040393801) (lf 128635) (lf 27421874206)) (L 24471752326 65389273 220481 30112006196) (L 47539877 117413 20438855696 7895067427639348)) (N (N (L 20193805 8883529998987328 20193805 20193805) (lf 31327621831) (lf 12955628752379952) (lf 34131213336)) (N (L 14433815 84004 14433815 14433815) (lf 32405562063) (lf 129773) (lf 25811255326)) (L 23800924809 104091 212309 127096) (L 14445097 6489413298765219880 8948394743058448 7261199237939254))) (N (N (N (L 51712645 33875359816 51712645 51712645) (lf 129204) (lf 65919723) (lf 7190138198191120)) (N (L 74257 8954175500646478 74257 74257) (lf 14651005453) (lf 65391317) (lf 8457463871340568)) (N (L 41760403 118888 41760403 41760403) (lf 45591) (lf 213265) (lf 8458289310373918)) (L 28598821 115297 221537 30118821966)) (N (N (L 70153 32267886676 70153 70153) (lf 34141465758) (lf 32408718029) (lf 7261194137665552)) (N (L 14317311564936 23659044876 14317311564936 14317311564936) (lf 11759150178276366) (lf 33353271) (lf 8882974874460184)) (N (L 25543128214 8315629286219818 25543128214 25543128214) (lf 23374361) (lf 220447) (lf 33866971176)) (L 16518490706064 124647 212349 34157427836)) (N (N (L 7048439728771718 8458018995867712 7048439728771718 7048439728771718) (lf 101959) (lf 34288819919) (lf 8877339877325848)) (N (L 24333593221 31714236436 24333593221 24333593221) (lf 15187877393) (lf 66976507) (lf 33864349726)) (L 30917873286 65385113 211273 25817546806) (L 92821 64869095 7188076613873680 8881879120920628)) (N (N (L 27552717445 8950876160432200 27552717445 27552717445) (lf 31327621769) (lf 32407659185) (lf 7049401782529048)) (N (L 48050839 85030 48050839 48050839) (lf 32401365705) (lf 26267917806654) (lf 32253730846)) (L 15966585310372 25475669 221525 28504533056) (L 17067545 33481412297 26881331216 8880230121902134)))) (N (N (N (N (L 71301 28504533056 71301 71301) (lf 17066537) (lf 33481411273) (lf 33323806736)) (N (L 73231 8883531072729160 73231 73231) (lf 104011) (lf 124595) (lf 27688737816)) (N (L 78361 87082 78361 78361) (lf 30253879953) (lf 34291182782) (lf 7190827272011806)) (L 119979 32815701 218455 27701320776)) (N (N (L 51718789 32265789516 51718789 51718789) (lf 17062723103) (lf 65918635) (lf 26881331216)) (N (L 9575653213215756 31711090696 9575653213215756 9575653213215756) (lf 5984586550283113484) (lf 66431669) (lf 7895063669542936)) (N (L 38141965332 6204153822991396 38141965332 38141965332) (lf 111303) (lf 214297) (lf 8881051534403614)) (L 29647401 47270113360 216433 32267886676)) (N (N (L 22720877191 33881651296 22720877191 22720877191) (lf 100933) (lf 17349582640332) (lf 8458287431325712)) (N (L 47003283 5992632050796556 47003283 47003283) (lf 16383207118022) (lf 66973427) (lf 8455815409192990)) (N (L 24203315844 31721576496 24203315844 24203315844) (lf 23368217) (lf 201017) (lf 8458290652551208)) (L 92725 28625477 221565 25817022516)) (N (N (L 40705675 7473268886903872 40705675 40705675) (lf 102985) (lf 17487022116046) (lf 77848)) (N (L 14592727393412 6204151675507732 14592727393412 14592727393412) (lf 15192072777) (lf 129661) (lf 7260371382986782)) (L 12866085 38427 216397 98368) (L 8470160935 64868007 6344063994313744 30112530486))) (N (N (N (L 75403 34141699136 75403 75403) (lf 31752745) (lf 8742248285587656) (lf 24196966416)) (N (L 27821153931 8739907902151756 27821153931 27821153931) (lf 61710027) (lf 65398485) (lf 33325903896)) (N (L 14863981684872 31722100786 14863981684872 14863981684872) (lf 109141) (lf 197891) (lf 8879677144858654)) (L 12867109 64093 207763 34143796296)) (N (N (L 43848327 28508203086 43848327 43848327) (lf 34276212407) (lf 16806894181) (lf 30102568976)) (N (L 28089589389 19900934156 28089589389 28089589389) (lf 8318658068976836) (lf 17350657681588) (lf 8950594840072216)) (N (L 81439 8174890991509540 81439 81439) (lf 102039) (lf 217373) (lf 86056)) (L 8737018385 59095248 213369 33344778336)) (N (N (L 22722978441 34154282096 22722978441 22722978441) (lf 11406618723912196) (lf 17075330639) (lf 8881049655355408)) (N (L 22295061 6204150601765900 22295061 22295061) (lf 10892384841) (lf 31780457) (lf 80926)) (N (L 10351222039006726 31726819396 10351222039006726 10351222039006726) (lf 65385173) (lf 213313) (lf 92212)) (L 47539877 121573 215423 30112006196)) (N (N (L 53302923 8881056097806400 53302923 53302923) (lf 5911824443228325896) (lf 12955629021876272) (lf 27688737816)) (N (L 14430743 22860026916 14430743 14430743) (lf 30253883085) (lf 26130210412636) (lf 6767927609027614)) (L 23800925861 128733 215375 108628) (L 16929599868054 16270021161 7047751441333264 34139077686))) (N (N (N (L 37032581 30117249096 37032581 37032581) (lf 98484) (lf 8742248285573288) (lf 8878850632083472)) (N (L 14177456430730 8882981853782092 14177456430730 14177456430730) (lf 10354461197) (lf 66450149) (lf 7190826466705432)) (N (L 29031213192 100420 29031213192 29031213192) (lf 55937685) (lf 200969) (lf 8880226900676638)) (L 28595749 58043085 217441 33339535436)) (N (N (L 43855495 33876932686 43855495 43855495) (lf 34141732534) (lf 32823885) (lf 34129116176)) (N (L 12114126772360 22048425996 12114126772360 12114126772360) (lf 8318658068973708) (lf 126583) (lf 8458425944022040)) (N (L 19662099983374 31718430756 19662099983374 19662099983374) (lf 25473621) (lf 213279) (lf 7893691427481640)) (L 32392958609 120549 199555 33885845616)) (N (N (L 7047339141565572 7191381591232576 7047339141565572 7047339141565572) (lf 15695473642116) (lf 32409245391) (lf 6766277536267288)) (N (L 4974933052512019460 27954028556 4974933052512019460 4974933052512019460) (lf 15187877449) (lf 33356411) (lf 30106239006)) (L 30917873831 59093657 222127 32259498036) (L 47539861 29151847 20438855696 7262023603230772)) (N (N (L 20193805 8954173621598272 20193805 20193805) (lf 28104297097) (lf 32409246417) (lf 8878851705825304)) (N (L 40185491 22860551206 40185491 40185491) (lf 30253883025) (lf 129757) (lf 26885001246)) (L 31319216805 128667 214357 129148) (L 14445081 6489131342348980264 24196966416 7472305472045110))) (N (N (N (L 39131781 34143796296 39131781 39131781) (lf 66158772) (lf 62248619) (lf 7471613176998928)) (N (L 6581132813 8954180064049264 6581132813 6581132813) (lf 14649952781) (lf 65391285) (lf 8879676339552280)) (N (L 41760395 120940 41760395 41760395) (lf 60999) (lf 216337) (lf 8880501778585630)) (L 28598797 24202299093072 200035 32266313806)) (N (N (L 9804456457 33341632596 9804456457 9804456457) (lf 98881) (lf 34020383437) (lf 8879675265810448)) (N (L 14317311563912 26343409676 14317311563912 14317311563912) (lf 11759150178274318) (lf 65400563) (lf 8953343619162136)) (N (L 25543128206 8315766725174314 25543128206 25543128206) (lf 25473609) (lf 197927) (lf 34135407656)) (L 21035421296146 124651 213919 24474840116)) (N (N (L 7048439728771716 8880231464079424 7048439728771716 7048439728771716) (lf 20746823) (lf 34288293583) (lf 22588444696)) (N (L 28635902613 75796 28635902613 28635902613) (lf 15187876425) (lf 66451187) (lf 34132786206)) (L 86569 47691 213321 30112530486) (L 47532693 61198023 7258445358575632 26891292726)) (N (N (L 19364385924 8739907365280840 19364385924 19364385924) (lf 8177645701663940) (lf 16593399697584) (lf 7190139271932952)) (N (L 41758355 23666909226 41758355 41758355) (lf 32405562061) (lf 26267917802558) (lf 33327476766)) (L 15966585310344 25475661 210263 33336389696) (L 31752759 33481412265 27418204176 8950598866604086)))) (N (N (N (N (L 75397 30115151936 75397 75397) (lf 31746601) (lf 33481411241) (lf 33860679696)) (N (L 10611335695 8953899817431112 10611335695 10611335695) (lf 20748875) (lf 64874163) (lf 28494047256)) (N (L 6564361 23936918576 6564361 6564361) (lf 32401363601) (lf 34291178686) (lf 7261196016713758)) (L 61429386 47701 210267 32264740936)) (N (N (L 51726981 33339535436 51726981 51726981) (lf 17062194719) (lf 61707947) (lf 27418204176)) (N (L 9575653213215752 69640 9575653213215752 9575653213215752) (lf 5984586549879670796) (lf 60140213) (lf 8458013627158552)) (N (L 38141965324 6274522567693348 38141965324 38141965324) (lf 126681) (lf 211229) (lf 8742238190362654)) (L 17064465 30256771280 218023 33341632596)) (N (N (L 20573393541 34150087776 20573393541 20573393541) (lf 11428729413) (lf 17349179197644) (lf 8739762410133520)) (N (L 76309 6203738284902412 76309 76309) (lf 14321487285390) (lf 66973415) (lf 8737290388000798)) (N (L 30648914085 31188373566 30648914085 30648914085) (lf 31765017) (lf 203071) (lf 8882977021943848)) (L 13919781 119525 210303 26890768436)) (N (N (L 44899979 8458431312731200 44899979 44899979) (lf 14112034373) (lf 17486886587598) (lf 25809682456)) (N (L 14592728181380 8315214016566292 14592728181380 14592728181380) (lf 13040390673) (lf 26130210412636) (lf 7471477617092638)) (L 27546149 63003 218445 102472) (L 25683650215 60657319 6414432739015696 32260022326))) (N (N (N (L 19632032900 27432884296 19632032900 19632032900) (lf 31752729) (lf 8742248285587624) (lf 7049263269832720)) (N (L 21378702983 8880645391555660 21378702983 21378702983) (lf 16108059989642) (lf 65398453) (lf 33862776856)) (N (L 29031214228 91186 29031214228 29031214228) (lf 23376993233476) (lf 206083) (lf 8950045889560606)) (L 12867085 59095765 211297 27702369356)) (N (N (L 52236935 30118821966 52236935 52236935) (lf 34276212383) (lf 16806894157) (lf 32250060816)) (N (L 28089589385 5991532539160588 28089589385 28089589385) (lf 8317833031813260) (lf 17074970798260) (lf 7262019845134360)) (N (L 19657937923086 8315628480913444 19657937923086 19657937923086) (lf 126615) (lf 218397) (lf 26887622696)) (L 15183667729 59093200 214393 33881651296)) (N (N (L 27017945737 33887942776 27017945737 27017945737) (lf 28642218693) (lf 17074804303) (lf 8882973800718352)) (N (L 11422413333 8315212942824460 11422413333 11422413333) (lf 15187877453) (lf 25854794584152) (lf 25811255326)) (N (L 24606232199 31729965136 24606232199 24606232199) (lf 56994457) (lf 217409) (lf 25817022516)) (L 47539861 62245541 219519 33870116916)) (N (N (L 72205 8951424842508352 72205 72205) (lf 5912387943877872648) (lf 12955629021863984) (lf 33325903896)) (N (L 8138259 23665336356 8138259 8138259) (lf 32401366733) (lf 26130210412636) (lf 7190140077239326)) (L 23800925833 113307 216399 114784) (L 16930540702870 15194165801 8877338803584016 7050093003833398))) (N (N (N (L 39129733 32264740936 39129733 39129733) (lf 66158772) (lf 8742248285049000) (lf 24465402896)) (N (L 14177456430726 8953350598484044 14177456430726 14177456430726) (lf 14651005509) (lf 66450133) (lf 7261195211407384)) (N (L 79387 106576 79387 79387) (lf 15147331848340) (lf 208137) (lf 8950595645378590)) (L 28595725 66435797 218465 33876408396)) (N (N (L 52252295 34145369166 52252295 52252295) (lf 34141732510) (lf 34020383467) (lf 7050087903559696)) (N (L 7330463521249416 22316862476 7330463521249416 7330463521249416) (lf 11759150178276422) (lf 33354359) (lf 8880638412233752)) (N (L 10066995192540174 8174891259944998 10066995192540174 10066995192540174) (lf 23374409) (lf 215327) (lf 24471694376)) (L 32397157009 124645 201607 34154282096)) (N (N (L 7048438653193348 7261750335934528 7048438653193348 7048438653193348) (lf 15696547383940) (lf 34288819943) (lf 7047752515075096)) (N (L 24333593235 31712139276 24333593235 24333593235) (lf 10892382737) (lf 33355379) (lf 32253730846)) (L 30914203270 65385161 200005 34138553396) (L 47532693 27577895 6765864145661968 7895342305548340)) (N (N (L 6661 8458294947518536 6661 6661) (lf 31325522569) (lf 32409244369) (lf 24467500056)) (N (L 41759383 31182082086 41759383 41759383) (lf 32401366673) (lf 130687) (lf 27421874206)) (L 31317117577 33612207258 217429 130174) (L 31747637 33483510503 24465402896 8879680366084150))) (N (N (N (L 43326085 27702369356 43326085 43326085) (lf 97855) (lf 65920747) (lf 8878988071037968)) (N (L 10876100105 18826139656 10876100105 10876100105) (lf 5984586550283113540) (lf 65383093) (lf 8950045084254232)) (N (L 21247108234 121966 21247108234 21247108234) (lf 36375) (lf 220433) (lf 8950870523287582)) (L 28592653 24202299093072 207203 33340059726)) (N (N (L 9808650761 34146942036 9808650761 9808650761) (lf 42966744112) (lf 8882986311862476) (lf 7261743893483536)) (N (L 13380115 31175266316 13380115 13380115) (lf 32132931215) (lf 66974455) (lf 22590017566)) (N (L 25543126158 31720003626 25543126158 25543126158) (lf 31769177) (lf 216365) (lf 7472303592996904)) (L 24474904210 32542149860 215421 7190143030029364)) (N (N (L 11278859 7262025213843520 11278859 11278859) (lf 54366919) (lf 34288291535) (lf 6766964731039768)) (N (L 12389946041476 5992633124538388 12389946041476 12389946041476) (lf 10891858449) (lf 66451179) (lf 6415946446563358)) (L 10767909 63069 214345 32260022326) (L 93751 61197991 8454714018508816 27428165686)) (N (N (L 27418237578 8951013599386696 27418237578 27418237578) (lf 7614145052117128) (lf 16593399685296) (lf 25809682456)) (N (L 41758343 26351274026 41758343 41758343) (lf 30253882001) (lf 26267916753982) (lf 33864349726)) (L 15966585309320 32817757 213335 33873262656) (L 14438937 33483510501 28491950096 7473130105772086)))))
set_option maxRecDepth 524288 in
private def p15143 : Prog := (q (q (q (packedGroup 6 0x143856d2d8c89a15b4b5f00b803618b405f01786612d3c59e217853e15b8ad22b0491b246934506cc69e06c4b471ad94bd2cfc70e4fa4b3b1c694092ccc71a4cb4b0b2cc8b09297cb322974b132db8b112abcb6e2ab4acb2d38ac929fcb4e29f4a3b2d38a392c0cb622c04b172d88b5d2c1cb7a2c14ac72de8ac52c3cb922c34a932a48b452acca922ac4a1b2da8a191d8cb3e1d84b132ce87611b4cb161b44b0f2c386d12c1cb121b446472c186452c0cb021914b0b2c286452bfcafe19154a707b82750e9c6b6529437f0e9837d538c1f64b1547b26d9479516c45a51645f31a885f1537c25e536c6ca15c535b263935906cc21e08981b2021431312288560c454d71ab94d3181875d533c2324fb54cb2e18acf2cc8acd531caf22e14abb12e92e21368aba2b154c307d822152fc97e268891e1ff54bb4e384d5045c116047801d52dc68e1c6946d2c6c71a2c654b32d6899d515c1ba5154abf17288e126ec9be26e877d2aacb622af4a632aa8a6152bc72650654ab1c994314dcc3b60874b8f249894622b4b532e48b8e27d4a832d48a8118cd37218d86324b054a726189a1528c4624c7549f039824d4d9c9a21ee86612c6c1a64d94a1f0698249000c0022c68a1d4fdc70208c93f5526c18e092549711392a9524c0460a4548f1ac809e05e81760308102010803a13f865a0864af32cc8af128fcaaa28f4ad32e48ad100ac02a03e548b1c994871aa8755520c6ce1af824951fc672069870e1894b4b2d38b4951ec97e282547707b8272089821e04581ae0215473066824951bc19a189546b1f584dd248c9221df53c71bf89aa4f14ae71c28ae5519c1a6518c70e4d9545f2978b322e14ae726a896e19c8ae5505d41626752c34b08261516c99250a545707d94531a7821d513c71a1a393e904ec13a11f544b02792f92b9c6262b98af22de8b322d68b962e1899e27c88d627340870238086007544725b9379510c67e50fc6fe4d5543b123861d2becb922be864550dc98a263877d4ecc6ce4ec543318186a21d34aa72aa8aa52b7cb4e2b7542f21e8602158542b26d8a094fbc44e4fb54270399181508c67e507c7021d053c727d93c61d0541b18487591cec67a1728739505c63a137541326a93b1503c72217e874d502c196092540701e8211500c7960a353ef26a93ee4aa53ff19e85ce1cf53fb1c093ad4fdd3ae0758b360988a772aa8a754fcc72217f8751292cb6229253ef08a93b12ddcb7a2dd89d94f7c45e09d86ea2824a674f78a654f3c9c6270877d4d4c03a06f801a0404a7329c93ce11f4b2f2cc8b2d291ca5229140bb08c81d64ca826102dc0b600180b91ffc7fe4d453e725f891624a89b64f953eb06693654f9ca0622bc8a622b877d4f8c6b608753df2e48b1d4f6c45608082754dcc7422c78b922998b8e4dc53d71ad934d4ddc71a4dd53d308e811609c53cf2cc8aa14f2c6ae20489a14f1cb1e4f0cb922e353bf25d844627d53bb06993814edcb1e4ab53b325d844e27d537711293754ebc6821d053ab1a693a71c787554e8c97611193794e7cb7a2dd539b2ba86254e5cb224ab53932bc8b322e189d54e3cae62aecb7a2ae538b4b992ad4e1c6b64d74aeb2d88ae94e0c70e19a937f18992f64ab537b26a932e27d8b762de8b954ddc9aa4cb8b762de8a6a2e593734b782614dbcae62de8a694dac6a64cd536718993632ba8b6229582494d7c1ee087535b1ec8a054d5c9d61d092e74b98b754d4c97e1fb877e27188a6281534f07d821d4d2c10e053534724d93434c0877d4cfc6ce275533b245892a1df4a532de8a514cdc7261d54b672cb8b322d9533307d89920f5532f26a89d54cac24a4c9ca662e48a4d4c8c72a127862d1f3c0c623247cb1f387ca198531f2648a094c6c05a0ab488f00e8101041c9e61e6888d035c0d61bb40ff03f800a041483b20e8309255c7a2255531706183aa36353130318305393c78e2084e2301882b5286ca1a0004a7b01183ae0a54a4301b8661288c7b2208484f00f82891f0c0620ab458700581c915acb6a29e406701985861f084c5157c17e0de41ab06a8a22290431315a86d615740db21380da0c44d8f24283850dfc37e0e0800e1db8295224c71e1a48751222c88a1da8891361cb92299412f1918a6e2d88b0104ac12a004812d0c5c83a0c5482f20b8d8638987da3884d8b1a8860a1d4482f20b8d8e1f58d8920bc7de1f88e4d20ac82e1d988294c3c6a61d5530b21188c14c1c23a0075303210883e1bb52ff1ac82214bec6b208952f72c892f32de8ae5091c2464bbcaea2d88a554baca524b9cb7a2c852e314385414b6c6a217892da1b5874d4b7c64227d52db12f85e216345f317c92d71c8874d4b4c51215652cf2448385232c8460c548c7232877223152cb264846d4b1c6b608952c327d822b29c8b322e7421708a865208552bf03583114aec1fa08d8281206c78e20652b708c92b311092a94abc66a1bd87414aac1e609846fb1be85c21a087394a9c76a0118295) (q (packedGroup 6 0x57a53231c09321527c716527446f111846d4bdc6f64bd537708c937512bc7a212b53bf26a93bd0f4c06a0f440cf0338305546c202549480f19d95191eec69220343bb0ee87b953ec72653e565707d88b1571c1a6571565326a844a18c564f29c8265262c73a1728b2a2d288e5147c98e26293ce22b8a0d034c6ee034851d2d3c50e1c48b4d592c1ee08993d2021564702688214e4c66a4e449131678911590c97e4fc55a753189d152ec6420984837264883521fc6f633195b120dc1f619844ef13b887e20d8a0514fc4ba1c5868a123819a18894ba2b88ad214f480f1c7862d12bc62a12b47fb1fe880d2cfc6762cf483f1ec883e1df53eb1a9897e56949e30d593e9274c9d21af89e14fac86223742ef19f93e90acc00600281310a4c7960bb80320a4405b0b887be01682b10aac7c60aa563f0438f393adc44a1138eb50a9c05a0a955cf08a8a01379c44a1118dd511bc44e37943d711b83d50b7c2de01687c60ab429b014829956cc66a56c53f31ad89a1495c6aa4fc48b31aa821d0f4c65e2818a0a1f183d20ad47930e5839249544ef20c887d130c8b2130858900dc4ee1e4803612b54eb19b94e9032c182032801d1d2c67a1d24b171a187d62c541c3001801607043cb0f28eb14bdc66a4bd542b28f8b354afc7a60a3527303c92670388c4d498d5ce29a51972948241331d2ea093469749891960ce9269103c69649c9266109945a3de840e39b469749c84265168e9649c92661a5942a193865e51684864af82e6089841233152bf0e391e5211c0da21192be1bb527349c92831098e9949ec8460c252730fb926751e8ee5493d24e49c92820c6926549cc3220ca9255493d27a49c8336493469751684261a5921d388c79e0a346c31c580f209442571f18e21090c2421b0825558ec67e1d0563702481794ecc45e04553a703f918515fc90615f88f94b0c1e625c867e11392c24c8d3b21d053071a493a52b3c6c615b4913143889a1528ace27c490f0d591751a5c382244890e28241fb1a59321045c1fa04541ff2b78645045c11607e827e09e81fe4c1563350d8a1158bc0c20494a6729992a958ac77a257562725d93c507ec23607e82754dfc6f64df562318381792d8c1a646e48d71b88a0d16ec5ba14384ba2d8453f16e850e235853d582c722582561f12380e6563561b17a8759548d5221d5864e19493dd548c6de1b6845e54896171178a09584c19646e55d71c895d5583c6a2182875d582c5fe1d654d31a894d148ac48e48a560712e812d4d1c4ba4d154eb1c1848e53a53931c2939218956030d5921557fc86a27655fb19487551ddc77625747bb01184f31e98295139c4f213986611edc7ba1ed866157dc6f61894d4b19a867619b8d492d4cb521cf55f31e7829557bc12209c55eb1238621579d4c64cb430f002830d578cb7e27755df123958d576c5e61d652c31b086be4b055d717e8759574c5d61d155771c09575570c70257094214bec1f64be52d321e92d1573ca52093539726193c92d4cb522c741cf2949395071c1ce00381c5572c7be0ad55c71c392ae570cb22294957505bc60205b55bf19b853d56ec19a1c3844e02e55b74e789d54ecd3b22c744b300d84b156cc6f61cf55af22d8589299ca664ab55ab1ec93cd569ca0a28489a227189c21ec878e1df55a31e7959f00f8295566c79a20c877d565c10e09748bf11693ce28248bb22f88ba1df549708c9495564c23209844c713186612c4c10e2c454eb18794ea154558f1c192e253a861d2b3cace2e7557f2aa8b0213781d255f558b079941225d8b022e655872938d862b4953354c825d128c7a2128541701d9415560cb2e1d040fb03080f955fc076089557b07d822506cd3d206c540b2c88a524e794092dec6c61524b172c58aaa2de557708c824955cc87a1808905010c042129556f1ad956255ac65e087556712e8b69558c6b6557c81626852d317792d1556c97e26855574d68821554c09a085554f26d954b25f8a05551c09a089554325d94e5203c80e1df54172aa8b16505553f1ad822154ec65e089553707b822554cc63e15c552f10f8a09221c832221552b1958591549c46209d4b0b07689762c28b9e27c55231978275547c4ba0438b422aa84dd546c70a0678625545c54a2b28a59544c656268550f1b189f14eccd864f093b2525451b1df851a22a8589542c6ca153495325b89f102ac02e02a41bf00681bd206c78e206877625444e313894df4e3861d232c0ce2324b4329b8ada537458325b89f5147d302160851d2c4c4ba15c47e71f98b122d0550700d84a5505c7d65055503030810153fc6a61d754fb1a9874d53dc71a066824652d54f3075823209754ef26a89cd14fc48e188853e53acaca2bb54bb1c1848e52e862151ac4ba51a54e726a89f5502d48227549672df89d5256c7a212a476f259876e25653eb1bd92f71cf92f618953472be8ae12e4c7c60ad476310f8281000c0021d848d7235856d2dec99e18e84d52dbc9b62814b6b) (packedGroup 6 0x280a50a0c20215e86ea0a0548f0db948d2ddc15e08d82712b5c85e1c689aa16e8b762b5465b17a8659006c0160068125060c18208f552f1b389d950aca522c887452d9c09e085499f50a81491cec67e1f5873a2d9899d54ac1ee25f93dd549c6b6032c226087805600b80c9544d5520268a7a0bc49432428381248c942248550f51f81a6536caf6298824152ec00a04954772988b8a4cb542f2e289d515dcad24f08575131c7ca131484b212830902ec19602e50032b48d86400457b2648a1515dc57a15d863a543465b04895ea1b586de163865a09c478307b827d009c0261e0853a1348499505c61253f53ef51d823659252cf4b38a094f3c0fe509459306680b9099c44a0994567074865a164403700d8565202c80a1fd93cd099d3c23618265315c6fe1d14b7b3158b794d3c66a57d507719a90754d2c66e54952df1a1957d2aec6fe59444e319b84e122fc99222f49fb1668ab914fc59e14f496354a8a11214c51621448a32428961182c64a544426b1828b35099c26609a86ce4b7474b1738749067c19e4bd487721d89051f7cd864f089fa27f86ce52e463f1f78989044cad2361810e09a826618f94d9000c11222880014bfc86a15252fb0288ecd0f5c1f60f552574b989d941dc6f6187506321889d9416c07608850432b48d861b386c654c48e721883562395027264845a28450030439531177c51217795ad3ffc73250b426f1f5898908ac22a09b4fcf19395392e3c9b62e38a05326c0de32648832208ec9147c51e28248835b288825228de6554818e5708edd12bc04a12b4fc70d4847d3d0c2fa0bc88060a54abf1f58abd379c41a3964aa35608aa1326c16a05e810a1658571110c4423ac4c571128de530ec2320994b5f4fb8fe1136c4ba16684d92d5c09e4be4b171c6886a12a8b1351789d9220c13a3b245cb1dc888116cc5b217285a641845b340885b240b48db11696811eecb862cb87391d4cb4a23645ff1808179157cc9a321848e324409702581b608544df17f889112ac71603c824d096cf420438c0d04eceea04e84aa3b7413b04e84dd06ac55e05f81a904ed6ba5b281f611e825a570818e55a813a0e883d504ed5c2063956a1bf867e5b08b222948b362a9939e2c78d8610689d62698e5a554952e04e8bf1137c3fa3ac43130c489d112ad6ca1aa82320fe84de12a8672518818e4d384ea534875e16585e65758c2e3ef8fba5878fc112ac4de5b286aa5ae87521d785fa0fe96ca5ae84aa3f147531aa94564d3818e5a68a4e2b484ea534875e17995d6410905a4098b1231544eb1aa92fd137c3fa08c96ca1aa96ba13a85f21c892561d4859617687ba19c9462063934e3f3867208c946206383fa30b8fba3f087d612e810e13781d208594162d047bb1aa87221d485da16592560fe8b5e3f38fc606e86aa1c88752176859649585f21c683fa30b8fc63ee8fc21ee86861f584ba043848a2d58b161908b412d7d45655e934e01d818e5a68a5a28e8f4a315905a0d7934913ac3fa08c96ca1aa84ea19c9462063934e3ff8b5e30e4fff0fe95521068e6d30ec3fa3f34b5f3ef96ce30b460b2a9847d13ac3fa08c96ca5ae907613a860a12a8891182cffe40096ce30e44ab1aa871e06e87ba1e884aa08544eb0fe84ea2248fc513ac60a3f186aa1c781ba13a8b5e08550775b286aa5ae94564d3818e5a68a622e289d241d885e4104a8721a80f246041ab06a8a855b5c34e11f413b08c871a093813a0994b5b038824d2d5c99e2d58b5a2b4939e15c86c627556d321889d129cca7209855db57688b617986d61b6858a1958a055b3c85e1c680e6171824e1afca5a2988aca2e286bd5b2c41e332556716695655b1c67e5b0569b08c96c54e3c18e3a0c70a5a644df1c284ba1a1821e089818e01d969a4e384dd1f8ce8243b87e23a24e831f687d63a0564f0d7810e59356c71c682495b0c6fe1d056bf1c894852efcbbe16d85d23514bbf2ec85aa2ee49573538d6a16b8bbd18bc95618b56bb11e842d5add45e09355872d28b81545c10e143958609352ff184875d3d5c0e6545949d3cdcf5622d8f35028c1f602892fd57fc71257f56b31a1870650e56af21991815aad4ca1534b1316f850e2c444ff1d988c112fc6a212f85e213f56a714394dd5a8c3523d5569f4c68225588c09e58841ff16e84ba07f46d314384ba2c086d1256c1860e144eb25687b912ac4ea2d784a9022c08a0a782f1154c86648e454715186ba154569b19c86255a5c88a48e567f194864e59f83d95a4cc6a1138c2d4c7c45a4c7568f46d820e45252870d292855a2c1d656556872648a115a0c36e121567f0a7801d59ecb724f0941159dc86a53b567321a80ea1524593097810a164562b1da9629379c4423f64b7b3798e011afc9da1af8b7959bc85e274566b219886a42556671da8772209556b1939569598c3860f654df1c18b05135d4de135565f06e9551596c1f655155fb09e827e1b795f957ac5ea1d4864a194858e1b98271549c706))) (q (packedGroup 6 0x191c1d61eb45a703a871256c887e2c886ca2b19671160c4ba1238b4d050d3fa0659409048c1423b8812212096022fc450f1438b0e21d45475278f25089c4563ac845e3bb89760508ee20488bf210f93063b682264cd875e1d58eea16586f21c889aa5398ed22e5885e0398ac624485463b5848e1788ecd089c6aa1a985a63324143048845605094d22fc8eb23b38226332807a16086a6169c4063b945835758ed24c18eda1c194d23b3848e19b875e17980e627e8ed5089d5d63b493063b687065348ece123866e07b95321aa85e608980e63b5807627e4543072800652e44db015857a04942ef2b28541050c1423b78ee61178eee048843e2fc870258e8b1e2c893c229485821b38b5906cc1ba51441433b781221208bf20508eea24b84263b68e9a06980e20908a562ba934d050c1222fc84563ac845e3bb897610f93c655092163328b962e793862948b2e06382420508c55048c1b23b78122115845e19682ee169864607684da3db8f663ce89764ea8f4a583960a19d819a3c38f264d19349136c36e505861253495d63dc8f3e4c1875e3c48f2a25d8f4e19984d9191cebe5058ec1169c12211584df1018eb10bbc4563ac865a0bb8122117843e10184de5838ecd137c1da1a284de06685a63d1853e5828f31169c9765508b962e692f22c0934a12e960a3c744df1698eda4ea84de3cf8ad63ca45a73dc93aa3d442ef04881b211782ee3d88f76196933652b8f461a886923db960a3c68f5214f8f31136c59a12e87061238afe2be86462b18ab62b784d90bbc1b21178ede3ba865a52b8ed62318ee2226923d048c12233241b30488cca0bb81b20fa8e990bbc1b2048845e10f84263ba8cca0bb8eed0fbc43e58942ef1a0962506cc4563ac41231158eb20fb812206c843e16986f619a82ee25d8b5226a84263ba42ef11781221b985a606c8f721008e62554818e0bb45a71698edd1b9d3ee0fbc4560fb8a263ac8e9a0f98e590fbc4563ac8ee60fb8e9906cceda07b81b1169c1ee1aa82260219531048ca2a07b944a0488ece1698ed5048c59607b812209c86e608d858e192964928acede16595310bfc2f257282fd289c1ee4b14953226863916ac4ba16a889a2b38951286c986221497b0028295240d2ea09047df1f793b5221c6a655748772b08549200c19a2b9471f07191b9181c0fe45e44db136807629c44b31a9943218188124f2871e19584b11fbc68a501404b012950608547eb17a953113fc83213f88851ebc68a01e951d1e8c70e51c44fb1c580e608c92624ac44b313e85061e884b1146c65625e8519131ca4213144d719b848e16684ba135478b04d93cd1abc2322cf426308c95764c9826117ec2320a6d4960a68a69164c7324b4458707d93160f6456b07d969d13cc9821fb89a1134c98225e89065668901084ca4608444a720088750efc45a0f743bb25f86ae20289a10dfc97e54e95aa28242db25f957e4fc403b00e85850a6ca52527427b12389f9012c04a12940bb1c680b905fc60e52340bf09f827a19786ea585408301f8706138405317e8891013c70e16440271c585a1008c02647988560ec8021009c32a48240234af83ba1e984f256782ba008804e00c878a47e914657082da009920646d917248c968e47c80be1eb80520208a2615a8a1a0a6817e0ef837e48640270cb91b247f920247a84d2009820e0148ab228b80811e2c2ba4569176460917a44f95c20b6878a45f916e13487ae014820e0208a2a28b8aae2a4849a21987e9451d14a0cb9145476c0f20388bb545cd232134922545ad1da45c831a45a51db0cc831e47652e303f9186485831e48251fb4b8833a0cb91f94b8d2060c7921145dd176460832245c52c702692c51f7c44a1f74e4f5599349326ce4e0e94a9726483dd29cc4ba1438c9a4b8499f0d8809a05a464308c8a7211f86422a58a9a4f08a5252089f50d3c702038834e26746230668621559cae22b49565532d4ca27655df2988b8a274546f12a86ce57f49671c3946d258caea1b38965235c8d62584abb08c8ab9517d45e2cc551736195914fbc6b64fb505b08c844a0938a4e36193c2564864253944f7085956a13d93f12ddd6b64cb46871a195dd021c1ee4f48b76021499f2678745053d05a05345a308c80e61689515524c09a08845071ab85051e0c1ee1e0472b1e99491127c72a1278559228c3a61e388a1373cdc21238dcd110c442366405f07c805d587d61e477524b0cb9249172c766172561f47e832645d55f707d81ee11955eb1aa9659570c2ea50052cf11689924b39331138c5be12384e12dac78e4fc4a1f1c38a1d019c6b625f81ee52186da1b78662552806609c463b2b493c22da863a27c53c71a093c5418c71a418402f4f594e200b81c9549d52609f55af1ad81f6261965654c93f25389316139878e1ed83da0b8882155ec1ca0884aa32a8847d1e0c6aa55e8781560c06e0ab557f1ff89c2552557b032827554ec97e28455331aa875d15ec01200280ad029c012) (q (packedGroup 6 0xa785ee0a8959e58d82950a8c7961e7857d0a7c2b20a595f21e5828e23e890605782fa0a782a204c832a233428f38894020a388fa15f87661da88cd0a2d5022d34257213828a02cc03205a400b4c48306033817205a8012002860e02c41eb1ad84f24ce406b0db8b56033883a49e93120c288fa267877215a966500ed45a26d8426554809a07a8fce0f48b6e01a82562e4869e00e899d091c1a61c3824651f432f0a2872a08a4327008832e0c992110cbc02248143270c691e108ec23a17f91dd0c8c53a0c9431f0c8831e0cb91d50c8d1620c891650cac76a25e43270c9832a0cf92490cad18e0ca91990e5c3360c891c50a1c31a0a1438f19983960e391d1199c79247045ff4a2833e46940c7031888d0c0c3020c685fd18bc79629e40d703680d60c142870a183960e383364c5924d17fc39647285c70ca91d516cc18a1bb433747391ca0cd91bd0ccc0e2543423b0d186960cd833246b41272ad9335029c05604a812608e94a6029458f3a387d63a145432e18a5e09043af25f8052282422b023821507cc1ee54994a507ac09a0d895120bc87960be41cb162858e225810a08a8a01006c01a150404757a86aa02695460d8955207c81ea0bf80464c183ae07245a3171885e0e045074f2881214145670db85fd0d3c7022d696d60d3822e04287610c9c53a49792760c991a1158c71a17180e62178382527454b13183d914dc482103441347e91750fac5e653f43e74bb93490f2c02224442eb1e582ea20743bb1c0942a09043831b286ce5328549087c4123d641bf27089c622b963103ec0fa001962d067ca4e18d9515050c66a2c640bb00281bd014cbbe3b2805202e8ee1014c6da014930e0508edd014c1421ed8e9a014820a1048b39014c71a1b6819e3448f4a506943257682322ea8d0234285a21998d060148d0d067c6da5218edd050c7b60508ec23b9414305089c225f869a1ff89a1050ce9a1ed81423b681961c686e226986da20383ea06786ae2bd8aea1658a622df824227780de21585361588dee3988fbd050c9a6510871a1b886da05081a619a86264bd8b1a2bd8aea16582322988b7e09089de037885614d856237b904e54a8d05050c9c241e8a9634340bb3a68bbe3b2814208c87b618b86da08794863c3838202e8cee4aa8b6a29a438318b821e10f93e9087c62e050897e23489c22718ede08796421ad8b123318f1220287fa208843e48793660e481d2098421f05087b6571862e08c897e234871a27089c61b8821e1a689362da877e29a8b220ee891a4d9856616c8745087c1c65848d0d050c1423b7862e1b6930d050c9b610b862e27086ea050845e54e951a02f92220e0825648783ca47d414318b821e1ed871a0508ca5087c9c227196421ad821e1fe8dd60f98d7d1eec7ba37a462f1ed871a2ef89a618b90123e289d62e18af251f900a2e694424034b9b1a486da1d5462f3a687b61c689c226d86ea26986da3c7862e28b94864218df208c89d62e18a5e2bc947e41c949a2e6462f3c7871a2698b3a2758b862978af251f862e1048f4b3449522329462f2ce871a27089b61b6841208c8d12343949a18b4b3b34690865488dfa08c8b3a2958aea203930641e4f1f1c68f1e3b081423464f1f27089b61ba89a61b68a2e3c7871a3d1c9a62754f1f2e18a5e5108dfa571957641e818e2e64a971ff9641256ca96409421f270845a07d9332256821d3c4c97e27089b60e088a224682d93c3c45a4fa4ec32699441398c6ea5464cc7270953a5908b1220f491b1ba86da1a689a21ec89192a5ca964b3933212181860b7c2de0854c9b1958a11315c00e02b406b1f280692efc9b65ae4b9f25f86a61e389a118bc69218b4b9b1a7862d2dac71a26995b51edc9b63ba42db27089c607d86b60e983ba0b687fa1ed8c9923dc8f6268453b14e83320ce831e494453b14e91920c6919d14ec3220cd918914cc66e50e447311c89a114bc52e4a7853246b452f14b853a46a4b534b2846511cc98625f84712d3d16a587414b0d581492acc66a2ac44d71c184d502fc45e02f4a9707d8a95188c6761884b1325f8b69259c676259489f2728139000c89e0004aff5168429276c71259d49571c492fd1efcbbe25542b71c195bd01ac2b601a8a410b4c9821ef93f1016d2160b489da016914d276d2160b091f50b2c7160b286ca1b18b1252742cb1c580e61528f562b286ce2e089d90b1c2322d6418b0e8818a36342bf0b282be0b082c649642cb2bf82ca0b3926d2bfd2420b592452b9c73210d430f0a3828a1da830d2b7c23a0c1450719585052b3c6b654d4ac31c987592adc64e2db414b038814916acada2e685a92acc19a4df4a9356194ed29cc70a4e847e7113897657394951e1c7861f949f3226897627c4a472c8819a4654a2f11794a528ac1ee512491349a91ae0c9927d0a0c4620a048c7275939e52c487f0388cc521dc8ce23e4587117968115ac6b626193d615a8585160c89a16047af1a9940d1b9c18e4f5466719b8b19) (packedGroup 6 0x1cc11e01b847a01c842d031ca1e067946501cc06624780c601c897e1ad89a22e7823211e811a0df88ba10f964e3b5407301980c6247897e1ad89a22e7893211e811a01c8db5046c97e284954a0b6846501cc7d21ad897e01c843e20f8a09031c06611e809e2fc40730d7889611f8a9e01c8b4a238859616d92d622e8e31027c97e1ad89a22e794864fa86da4d6809e5388465019c6b625f81ee019953219884e6182406f3b88ede19a828e04786b611e870e1d08b2a2d2806e04681a20d785d6031947a553889623887d211c40c71c3861a05093d600b81864cc843e031411b19a870e1d08b222948b1e361811a031843e11093320ea93d5046c11a04c8bc5046cbee4ad8bc501bcede0a3811e01b81a2175835e07b866a1c387422cd8a3e2c986b625f828204682a34ee8e95068d3ba2fa406f0478ede0a3866a1c387422c8939e2fc82ae17589322ca8b4a1ad897e11e80c610f81a20dd82a207b806d0a8c35e25f8fd639b82de22582aa23887d20ec82bd068c11e0a38ede1c38bf2031843e0ab835e24c838a08282ba0a884222a28aae175866a1c387422c8939e294897e3f5856206882df3d18a15068c66a1c387422ca8b4a2c8939e4bc8b1e2b4889623788e2216893a247938241d89d622e81a212684ce1b1856e3f042af07b866a1c387422c986b625f828303183c60f08b0212d866101bc3de01b82821f287c101bc7c60ab806e20d42a311883a24cc428f3b8811e3b7828e0a842b30a595c63a642a319a870e1d08b362a98b2229482a21b9829d0a8c4423f1429f55d8d990a3d3ee01496ba24a828d050c66a1c387422c78d860a582324ac8e960508ec50a5d3ba365428f28986b625f89a228a95550a2c6de09c411f0478cc90a1c6a6556411f186819a04741af11e8431047d1ba0ed81c5025ccca2ac8edd01cca9a4e7966d007d65a192955202681f64f4809606b811659f801e0f3811e01c426b17485aa2aa822b1a3807a51a41b706d8229095c18e554415b07d899211683be4cc9686256815a121423f178875d089c97e1e684ed086d39e294946d081c22657e41bf1c694760b1418b5338ebd060c0e2461417f06f851d05ed06256189e105dd39e418401707d801505cd51a1ba94a1005c9321cc86b626181ea13c956226f851616c80070f6800600582ad05ac70257440c703195d1053c14e2bf415b0e782dd027c09e59141570e988161ad84f215a414f249894626d887a1cc8b8e14788ae50d8b5214588522b786ed04cc6e655d411b11893321ad81ee36393164ae810a05340071ad84f255882ae4c6800655e41072c8941d040cb5a1b3906103dc0e209040db0d28989035c27619788f612140cf2189239031c35e09a409317d8505022c58e3a4406b21a88621f8912500fc89a26a803b1c4885e18e8b7227340332199285004c6aa07b8219002c06a0db803e55c887a002860202488fe1cc801212b855a164851607a803a00c406b00f836e036806a0c980c608e406b0db800a036803e109862e29e832e4a9890623e876617b803b00e88cd00fc03e21e80d900fc00a554836e109806a23e803e1f3830e08e403f0db803e0028426554832e033406b00f800a554836e1099402022806a033c216030c1620c8408b0db800a00f88ee121821655a8086035403f0029552004836e2418092030803210994024f589420a1928100cc78e2094013002836e5888012109860e129959e033887a0c9401305f800b4a0801210980ba002836e27989420c8924e00c8392022403327a84260db81c64d4862a180855a0248516046401300480ba0db803e00c856610480db21b810500fc42600480ba0db95f21044013109800a0db803e213959e568879623e890655c816204080122e48f41035cb6e11d40d33418d0e14c8d01033c36e180887a03688fe1f38ffd030c8fe23287ce05c40b31c18531024c8fe1ec8905003cf923e584d63e3400b516836e109800e002825602c80c202482920a5890623e87661da85ee23340c302c817605a85ee56787661da879621d40b356880b257c400b279800a02ec84a27a80d5002c00a5a0836e10984560c880c207180ba4d481821cb860255c88fe1fc930204640c30db83224a0808a0e489ea49383ce062890a0bc82f605888061fc934223f408b0cd8302018c396470400b0db800a2798325003d682115800e0a380ce516836e0308132005808a01882062798322056890623f87b203d88ce261877a59840c303080d103dd682115800e0ac828e033945a0db81560c8815a03d415721e828903dc9060c887b254088ce145876a1de9666127895d003d6820a380ce0db800e21c8325003c5ee5a0828e033836e4a0800e03d95022b9887a14488fe13088aa04689ba16c8285046c92207140f70db96820a380ce034400f0db96820a380ce0038156034c9e60c8400f0db968217b811a115800e08f817a03d89e615f88fe1ec89ba27a80d10a1c38e49382860e483950a3c456516836e109828e)))) (q (q (packedGroup 6 0x3c8b1657f86ca5aa402f55d82622948636041401b11a8781005c0e616896cd004c93e3b64003000801224b8ed9004c01224f96b9004c0023b6400f1c3812d001c89a39340033b981ea0048066005801a000802e11280c600b94161eb800652a94fa17980360e987d2003403752a805208c870e25d92b60798a6a294824e00d80e630640373e882823ea400700b94161eb870e1868036001805d00dd4161eb870e00d408f142808317981c9017cc163e18f7e039905900dc2324ad8a6a29d8a522e8824e4ef8fb20398c2900bd4161eb802e00d94aa0698bd237b809637a403700b861a00194161eb803606994161eb8a7238e8bde039830212c8e2900dc1a63788dde0be8bcd00bd4161eb861a2f28dc6039802e52a94fa370828e16585e619b958e372402f1c3861a37493a236f800728688a20014003006801600481ea1c3802e08c844a00d805e1f792ae18c8a662c78b2226b8d8609992f256481e207795c63de89864f28f8e41d8532125848a1248f9200085923e5405f00b844a0318f9900dc0362ae95c63e7403711280c64dd8fb500bc29637c40071ad84f207d8986001401b005806600481ea00687ae50584b224c802e00d8a1a0e987d24dd8e763199036020905100dc1ea0048066005801a24c802e08c87ae12c94161c380364dd805e0fc80d100dc1ea0048066005801a24c802e00d89321eb84b202340d330f8ff652792ee14c408f1c38fd640d90524ad936e14c403700581ea0048066006893200b844a1c380365338e6d00bc7ae12c941600b8a1a0e987d20238d9238e8bde0208e29023c70e2cc8b862bc8dea14c8ded00bc70e00b8dfd00dc88625a937900bd3a2375401b019801200d847a00b808e00480362de89320068fd624c82322999089006c0162ae8019023c012023893237f408f27281ad017c7ae3cb401b5338eb9005c06600d81ea00480161eb941612c8e020068a1a0e987d239e903a415808231a401b1eb8fda41584fa31a401700d801201980160068f624ab8b22294813100bc1f626183d60ea93e1006cb7a42382322998fd9005c036380801300d81ea0198012006813652281ee1ad861a13c893200b801626183a64f2956224587d2023938206382224c683da0178c560e1408f1c3808e069902a41180970398301023ce6a3e98fae01f84e100bc03607a80660048eee24c801a522870e00b8ede19a93ba023402f00d81ea019801211e846a24c8eee52288d20ae8816558896a00b80964ab928e2c78b224f092f227d89fe41d89b226b87aa1e140975228edd023c08e399835a2a8408f1118f7900bc4460a88eb9006c01a24c948a1c3861a0aa801626193ca558802e4ab93822c881a64bc8c2214c8c1d00bcc261028be1006c61a11e802e023401301981ea186811602581ee52186de09c953217994d2505801a004956e13640970ed9385019c2be07a809650587ae00d82d233984b2505806628687ae1a9898626887d20348bc23598d560208cc1034c70e1868b322e18af203440671eb84b20b6806633b42db0b782f50b4c1ea00d82d228682da2598aea2df8b321058e750b6ca1a1eb90560b680e606694da25942d300d81ea0b483f62598aea2df8b323f542d31eb94d606682d241542f71eb84b20bd42fb039945e09042f71eb82f60be8bc23558cea03981a60c0c3e609042f73598a7233e42df1eb86a61c3881624e89a213c82f60be8bc235580e619b848e16f958e0b78d6d0bec70e4e88b3233d8b862bc85310bdcd664e88cf90b7c5e614642db1058be50b4c2d203982422958aea0fd934a3fe42d30fd8c410afc47a24c842907ac1ae4da81e90acc2be08dc47a10a41eb3b882360af80360b482b23a98daa5a881e90b4ceae3d895c636e42370af809607b861a3b792ae2c88b362948aa608d802e0b442373a683e23ac402f07b86b6592802e08d95ed0b4cbf2175834d068c1a20f642bf24c81ad0abc5b6052889a15d8a310aacc1a0f88c2d0a3cdce371428319b960507ac44a0698641068c6621f29581061c70e061419f038854241841872cf8962259411700d8eea1c38ede4ab8b224e7932e3bb408f1ad9536023846a045402f07b86b626193ee4f5802e28a818615241434ab8b224e78b3104bd3624d2411f5798625046c97652581e604b41130b49319027c64e197949101bc23237e403700d8ee5014cf7e3e08026305403700d806e2d1847a014954a22981ea10e406f00d806e01c805255286a655688ee53f40731a994bd01bc06e00d93e65ae406f00d89323ba893a247897e4f28d4a1c388ae55289a64d58edd019c3f60fc8cb900dc11e01b807200d81420eb843e0318ea900dc06611e8b9e247811a22e897e1ad89a211e8066027814204687b22e788c220c88420df843e57d80360448a4e361963e30e411308c854500dc2321ad87224b5859600d8a4e0448f3900dc70e186824a093818e037803654f41430198dad027c06611e809e301407301b936a01c40c708c80c5) (q (packedGroup 6 0x2c80aa021822a07e42730008ef108ac9aa000861a0e4819a00783865838319021c0020219306436408700080b202a861a08a9532583831a021838d08ac0020cb8d3902cc13631a813602c93062ff40b302a8136313871603f821e26a8392275818e06680a22e18af202c822a222886a49c91ad09ac88a03f833e47691ad08acbaa1aa96564d794d20f0421f04d8c0d001c006438420753485e638b802643f413704d81c302a82f9065c0023bc80ab5af960a02a414b0138d9d02ac7224c380a9043c93e1ab8ed9031c73605b40ab02a8722176875902ac0aa34680c602a8ba5031d30604e8eda031814a1db40c704e80c654880aa1098d1e5758ca60998d15031c73605b813a3b680aa10980c6347810e32c81be35c410f17c870e34795d61ef8ca604383ce02540c73b6872217c95d61d587be1948d1e04880c63518d720f18d69031c27609f822e04280c606587d62069235065cd7a038821d031cd5a0ab8d4d02ac0c63029306031813a02a95223b6819a17c806e1e88a56292820643e8e4207587ed031d30604e80aa5488eda0318196103843e0138bd1065c13a02a80c63b6952206186ae2f740c73b680c6052c3324a040c70318eda0619069031ceda066952217c95d603882422958a5a2aa8aea28e94b642585b608a814a0438e2902ac13a1c880c602a84261d693064a081c60658c62038915a15593120d4419f08c81d60f840ab4c180c631880c617c95d63b6819a46e81c202a914e01e910a44082aa067420701b87a22938d865a28db1031c13a1cd80c605ec42605b40c703193063b6906a066870e09c906d031cbf204e83f205e81fa16b84ba0f78a562b687a21b2857204282060318df609a8e0105ec3f217c83f640b8892165903640e889a26a81790fdc3f217c8eda40e9036200902d0fcd40e1a48eda03dc19a0f78a5603d43df2ba8965031c4ba16b868e075810e0318b422668b0109ece0a3878e063838e121608e1903acbde3928e2a38e8e4619c80ea09e43870e18b862bc83de3a0421319d819a08482410f9c86201743e319d87a206682110f7c18e0bd43d70008e110f4c00231b403321980324a5848e3a1439717a828e2dc8ad20e5403b43789aa00e42b71c4934a0ad8aea1b195e100fcd3e34e8d2a00f8d2d001d0ea43690ba4348006431403b4378f22432889a00e43c71f583c5092c2322e18a5e092819a24f90090f3ca4e298904250b43c7218870a2a488e50ebceb60eb43c35a48bd90efd5a652d43af11b8dd90eac71a0058c450e9c7d61d4437f217837d0e7c4ba19b95890e5d06641385ba40c432f3bf819a0e4431b220831a3818e120cb8e0909ec70609e439319c870a047425306682510e3c6aa54d43871c289d50bfc9024fe42f32128a0d02bc2f20bf83d22904057015815e02b423f1a8823d07ac1ee07a438338a848e392437f1c494ed0ddc86221a912d0d7c96e26a88c50cdc0021c5871a431431b4398882386406301883360c685c50d6cb5e43142531c38e822bd8aea2988b7e4cf82510d4c02246d42f71aa935d087c71a2dd416f08784364a0816d087c2f608281961c784364c1892e08782f73b782f610d928252293063b681c62d8434f03c96ad0cfc33e35d886a358433f2188866359432f27694c65ac42f70bd936a10e42f70bd801d0cad0b612390c10c9c00203880f231c430f21a91ad0c2c86a53a42fb03893a50bdd48a0b7d3061db42db08c810e0528a3228d900229486ba2d6411703c886a04583821b042d34ca94f10b1cad63f942bf328865a505960e44d913a14f91110aed3c227c42ab26a90a1088c68a08842a30008ef50a7c002311403f167803d0a5c68a26a80022268ad612e8b0a3f8422322684ba2c241df25b87d616a84ba4b741af000901505bc0023a7414f0008ef904ec0023b240a31c69445027c0023c0409b0008d9d007ccce000c1de08881ae2ca8b4a2c88a52000801e332847a0a582320a8813a0ae829e063809e026843e110844a0288eee3b382aa26d8a1605388963b883522af409b088809a06b8b362a98fc63b8409b088829606b8b2229482322c78d8630e810a1c0824e0378cca0a882ba0268b362a9847e0d1816d0aec29608c822206b8b2229487020accb5a2fc416f05b82ab12a8ed104ec29604e80010a8cde600042970078d9908dc10e3cd401f3328222000823610683fa0a58bf2396801e3ac429700083fa10681ae2cd8aa62c88a5207b8e5a3ac80e20d38242173818e4be42230888edd0a3c9aa41842631c387163c84223088948a098428b4a4804246a4283066800d09cc67204742233ba82222278001099c8625778095088c26236693060ac8221098c1de33242231aa81ee4dc876d07ed3063b641eb0a29485078c45a4cc41df1078001072c70e18841af508800104cc5c2169412f1488789045c7121af41072608519034c59a1a140c716b8645025c71a0b1408b1f68089019c3b607e405f4e789d1014c67a40c40030008ee500dc86a) (packedGroup 6 0x3b680aa00384a201080160018dea1238056505888a020808721a9299020ce5221980f253a405700180420038dea03c8055010c73605b8042021808204d801600d80aa24f8eda19b94fe0438cd656b905202685ea26a8fbe562941212e8b9605d9115026c9aa3228c3659e9061023c0aa369408700380aa407408302a813600d941631340574c18eda123800e015407f4c1805702a84a2181404302a800637b40174da8035003c03602a873658380b200394fe4da816e09a83b613d400f583803600394fe08f8596005805626a80420df8b722548c51010c016010405700580364da960e319401700d936a00380b258380aa03f888a005404302c960e317403b44c8026394401f08c82d1003c0361cd800e24f816d003ceda58380aa03d8c4d001c036001800e007803a339400f00d93063b680060108056003960e06694fe165886a0ad8f19003c036001804201586a64cd80aa00380fe222886a5098c11015d30e1bc93063b686a64cd82be066867603982424e68a55010c00600fc0aa3cc403b53f8ace05781e9001c0c6007865a00d9416001930e1b7960e4f693063b686f253f85961a9933602a84a2222803a00f8cd6334848e0cf929900fd60e53f81b62b381ea289805500ec03a066811606680f23c5848e4d282822bb86ca0bb403b3cb8f0626a8fbe412822240f401f1cd816e00d801e07080aa00e80862e9403b4c393063b686f21a993360668c662fe8bf6123934a2bb8af62b28a6207e401f07094d200d86a64cd80aa03f888a0078a86313401f00d86a64cd821d006c33e46b401759a9425003c03600186a64c386de53f8122035400700d936a027873605b80aa0cd800200d801e001893e006800e00595321fa960e165803e010807e436803a435407f08c800201f89aa0208976079810642d808e43340830008fde0b18ebd01fd0ba4388fee434866e25d81e607f404309e8e1500fd0aa4318fe23828f220e790bd005c0360078006006800e02a833604480b6005804208c824e2938a623618b8a525807d005c0023868bd60058e15003c93e02a9416535803e003809a0208041023c66e1b4408326a8232000808e25d81e6113829a52583d229a8a6e19b96a65378b0231d850a12d8081023c00230c8fde039802612385be3f985e60a2404308c800231e829a3fb400f0cd800242a90c63f88e0a19b89aa25d94960798232113811a29a960612d8b0602390bd001c01e000803602a8006003804234e8caa33c8d2a34d810759e837d010c0360078006000804224f8105044c00238282320d641070f590da5338fe9010c01e00180020eb8149003c0021a980aa1d593061b5804218494d60038d3a32a8cf234a8d2634c89aa08c949619b87e629a811a22596a612d858a34b400f000800e3fa814e0ff8e7d003c002066810600395ba0ff814e360400f0008dda0038fdd041c0023f895ba38240434c1800202a803e0448caa33c8bae17e8d2900fc0020f58bfe3c885fa3fa4007007800200d80aa0108106196960e53f9306165800600f8d35001c002047800643290b24368ad643540070478002066800626a8162217837e0ad8b723f782ba42b416319d80023af832a42d90ce25d81da4d181c9047c00243090aa431829642f41070008cfe02a817a00d40b700080e6311407f0df8ebd010c0aa0cd800200d86a6505893e02c811e3498d322eb8d2a123866e03985be010881624e89a25638d2e1798105010cd2634a8bae16f8d3219b848e02d8cbe01f89fa34b85e64508042454411f24f94160a8811302a89662bd8a620668326090401f00d86a626189a20e883b600781f653083da0b88111007c002333801e02a8336058800219d86ae066811e386416300d893e0f5800243680aa0cd824a4cb401f00d89861a983a208083da007865a58384c5007c0360e880aa058801e05ec17a24f800206890da0ea90d5068c18606b417b24f800243181863c8416326182021a98a1a068414f18488160da84d222140b35358035021c3b60bd40371cd808605e803501ac0f20c24037077816205380aa02c930601a909e0aa822a3b68262123803508ad60e4438d52440839654c41df05380aa02c93060988eda583806a07741fb03c886a54286c1077c0f2066903212382824d286ca2bb909e2b2886a153416302c84ea053960e01a8cde4c18eda40c819a4d28aea2df82821b395fe427414f02a806a3ca40b301a8136318408701a814d003c232003406b1cd816e01a842604d80aa021827202c894a3b640b31c98d8a521800233380f206680020c09005021c4260a7406b02a80b201a93063b690a6415808613a886a5a540a305891ad021cd2221a83bd01ac0b202a808658393063b6826219c81de26a835e27580a22e18b8210f8af229f84860d1836e0d887e201a80f25ac83420b38e5d077c0aa02c93063b6960e07e86aa13a95321fa804a16581de48a9035077d0f244a81de44741fb4c18eda5838f2e33880f2066830240d4087))) (q (q (packedGroup 6 0x18d1100cc0323198862009803200dc006300402700993f900cc35603880321c08682175873e2cd8a3e0ee820e054403300c80e22188036175923a461855648b403721880e20018f5a001818648e91863b685ca155806648b84061748ff225388bd00cc0063d740270178b21003d0921c6800e006d6c62c88a522d686ce510400f0019081002d05222280fe0338182322400700386a64cd843602a800e002800608980262478b9e0064027003813a1a980060ec8b9e0a1897e002960e4c394fe4fa86da120845a5528a2249e80c202b401b4c394fe00686da18588ba552401b003800604e930e1b6954a4fa848202a80fe0ec8286002823e1fd930a0c8400f04e800a00180aa00393063b6801a1c984265228536049961a13f81c64a0927a069806258a87a61dd88c1006c2de3b9801a04e800e4c18eda02a960e001800a009953216580323da806a40b4033002813a003960e02a80060068026011882a4c1804a54c888a3b680360d3808a059803100dd53221783b603c80a2085402722293063b695221548d161ab8df5006c0aa3ca813a00393063b6960e001952200280aa19c801a1fa815a0098e3644a90ee4458ebe12e89720798afa2b884023a082563a2402702a8f2e218801a00280aa222800e58393060ed881a55487e24a8401b04e93063b68006548800a02a801a38d86ae358401b04e800e4c18eda5838006548800a02a8f2e015888a35087d6218881a4a8400f001813a02a800e1c989b614d812621192e1003c43600386aa1d785964c18eda00280aa22280fe00985e2012801a0d38036327806a320403703c812e45e886a1239105006c00a02a8f2602a8bfa001813a00394861b680aa03f800a222801a12083722828a0e3f3927a0b983c9009c13a00280aa03f888a001952200980f246b886a219803a327402700280aa41280aa313813a00380aa52186da001801a1208a0a007c3b655a401b03880fe243400f4c18eda02a800e009801a0078035006c0aa00280fe006401f098809a066801e04292da0618f15009c02600dc00e02a813a03f800a2228006548834e37d4027003800a02a888a3b6802600d807e346403702a800a185823203f8eda1e88a562ba852e072402700380aa03f800a2228026006c88a03c8019009c6a208c80aa04e80fe3b6800a001804e06787a210f80762938a562ba81ca12280262828a0e195898e14084860ba927a0f2402708c80aa09889a62c3852614a91ad003c13a3b680aa001952237b8232341819e1e880762958aea072848a00384be00f400f04e8eda02a800a00195220038dee341819e098819a0078036009813e323840630d403f08c819a1e88a562928aea072803e157944e323403f07587ee3c1403704e80064c786da02a800a5488eda0038dee00d86161d640371a8874e16580262ed82da357402708c87a22958aea0098c8e52d8c91009c2320b680e244794f6446400f358818644a400b003800a1a9933610d400b003803603c8436001800e00980aa5228ac2002928214d930604988ea03f8eda071927a069831e457403702a80363ca800e00980aa010800a4c1803d010c00e10d403f3b6823249982463a840370018082009c42a003c042003806e00d803e00195da34684ea3cf8026318400f010803600380065488df901bd3063b686ae010803600393063b68006548803e01b94d20a08e2500dc00e4c18eda109803e03c800657680aa534803601c80861aa84ea1d780fe165808e21a94ea3c28026312408f00195da548812a109825a455408703c95da33480d2336407f03c8d1e01f8bba35185be01a407f03480262ec40733b6803654880f257680721aa84ea1d7804a03f859601f886a53a8da101fc38245e407332c80d232b403700d8232026944e3c540375488716576819a00d941a18486da1d7864e281889601c886a52d8af62ba8a622df952e1b040733918e4e38a4037186820a26580f20948035003c006003843100fc03e00180aa01c904d00fc1964c18eda02a807e00f8bfa13a8cd500fc03e06593063b6807e021823219c800657680aa0259462293818e3618d0640f88b20749595021c1960018083548808d01fc00654880aa015c6ae37b404301c800500fc19602a84263cb403732d8bde38a8e5601e80e9005d27a0bc400f1c987561938b8d001c00613280364c18eda02a94fe165800e00584a2010941617a888a00f848e021848e19b913603c958d010c03600193063b694fe165800e005803e010806a32840434c18eda001803e12384ca039807d001c00e001960e40e40070038c6a01080aa003803653f80160018206222812e0dd886644e404300d94fe165800e00180aa38f8c9643d80b208f912e0b6912100fc03e003c73605b804204d800e005803602a893e1288eda015922a020409b08c8281020c23253f85961c580f2020809a17a903626a886a1439021026c88a03f830e321408350583ea3218c7e26a886a143405700d94fe165893e) (packedGroup 5 0x512873a40e402f00b80634fe92e60a3402f3f68406428400b00080063b78eca00b800a2d18eca00b893e3ba805a3b8405f37d8bd200f8dfd016c862274938a3b640571bd886249592ad002c00e10c800a24f8eda2ac8cc9013c1ee06c404b19c8312187402f3ba802e3b9404306381ba55d81ce3b6403f1c6803d00cc18e06e93923b6402f002802e00c80421618d99010c0060108bd20068df1010c45e28b81ee09f93de12186ea3f3836628388b60294033002803206d93b2001802e00c800a06d80421c68df6218815a37589720128eda06e965e2d98d7e20b80da37a404b274873a2e18dea2bc938e2d940434ec8df100cc02e1c6800a01080321178a2e07b827e08b81720118c2e31780ca25c86b21ce8c49011c71a21f96c5010c00637c8c5a420845e28b81ee09f88620d586ea032864e1ac89d2285902a2e088960e9402f0028042011836e236968210f800e00b921606395520858e5a0a9805a0b582c247b404723482321c68006011804a5088b2229482b1012c2323168fca02581e62938d864aa825e565843e0428236235905d011c3a207840431c6800a01080465088b2229495760638b66554815a396804a1008ebd012c862100834a09b8fb9011c00a001908221880463f2804a3b6965e1008e71012c00627484022e18e722bc938e55440470568009010c2321c680425088b22294939e2d696d231740430018c5a099908100ec3e62c8400b0028cc9008c86249596c5002c00a3ba40170089239002c00a00380163b9836e27b803a5a0845a117840637540170058ee500ec47a00e40175b18b224e78042120801600889d1010c47a27b803a00c8172137403b5b18b224e78a521c6838a08c93f655d824e06484061148a8e2a0837a274803703788560ce823a0e6920d00cd6c62c8939e5b48df5002c00a00c8d19002c00a00c909e30280f20018f5a17086fa2c88a522b1949e1b2895500cc00a00c8c660018c5a5b1821a2c840333ba886a00385c20b2400b00d8baa00d800a3418d1a00e8d1e03896c64618b222948096329845e02f803203e4037002804200d8c0a011843e116845e4fd84062f34047319817e061894e3b640430038ed23b98702038804201185ce1d2807a2c88b362948a3e09381461b3823204280be5108dfd011c01a3c5404303880663b6819a0bf403322d8c9a177400f0018edd002c00a317800e3da401b1c68019002c00a00c8baa347871a00e803f05a8b22294939e040403b)) (q (packedGroup 4 0x26a803a3324013003800a004801a428401303886fe00c8fda07680120388132084905601d807a024903900cd39624f903a41f8a464ff4027009800a3bb4027009804e00c89aa00ec68250f403300a89aa5108d1900ac93e009c1423b6401f009801e20588120a4857a00a803223c83060f240332d3831608e402f003836e121800a11d401f00793f1009c3b608540232d3883a08e400f0038eea3b8802200f802d008c02600b802226a80565158ed9008c9aa1bf80220188d1900bc02e002909900bc026002802e515805900bcd2200e93f9009c00a00b802600c803e0628df500fc9aa24f80563b640331bf909a380886200f8c6a00c8d2201095522d98e7a40e834a18f40270098ee2017828e00f8b8630b8b2e4fb93fa33b405f017893e3b6866a0fb81f1017c28e2e18b2e4fe8cc9009d09a218803e31a93ee0098d2100cc2324eb8b2229487a2004402f1bf800a019806a26a806e00b80223af402f002806a01b867e00b932237d402f002806a01b802e4b089aa1bf8ca6017828e00c8b661ee406f3f494ce37e406b3f690a24268e0200b803e348840231a80425548e79019c00a3b886fe00b806626a80223b940671bf8fda4288d2225c803e07b8c6a) (packedGroup 3 0x800600540032798001001c0ba000c43600080061098ec9001ceea0018ede000800a0068f0200280260068e02004820a1bf800e0e2823200790a25b180460108b2231a8a524bc939e086836e5549576093905639e80de03b8602100804a27481aa00d401f004800e007800e0048156009802d004c01a009800a3488e0200a90a2227801a0028026380802a42896c62c88a521bf800e406801231a836e08c824e03783b2008402b006800a009810e380401b006802600c802a26a804200e81be5108c6100ecb66510805250f403326a944237e893e3b6866a50f401b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15143 : (runProg 6 (evenMask 217) (s15143,get4 s15143 0) p15143).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s28635 : Store4 := (N (N (N (N (N (L 3589 210267 3589 3589) (L 86569 6415121812836382 86569 86569) (L 14919441935 28504533056 14919441935 14919441935) (L 65918635 12942922768404 65918635 65918635)) (N (L 7048439728771716 8947295231422480 7048439728771716 7048439728771716) (L 10703754299199504 8950870523287582 10703754299199504 10703754299199504) (L 8459670569717904 8880507415730248 8459670569717904 8459670569717904) (L 32408707761 23666909226 32408707761 32408707761)) (N (L 54862479 33860679696 54862479 54862479) (L 7664325145 33870116916 7664325145 7664325145) (L 63003 31730792556 63003 63003) (lf 32831091)) (N (L 40185493 32252157976 40185493 40185493) (L 54365831 27427641396 54365831 54365831) (L 28625477 11426238319628 28625477 28625477) (lf 211229))) (N (N (L 39129733 209257 39129733 39129733) (L 14103628297 33327476766 14103628297 14103628297) (L 8389164252630158 33339535436 8389164252630158 8389164252630158) (L 34020383437 25540197396 34020383437 34020383437)) (N (L 8717 6766963657297936 8717 8717) (L 32528492178 26887622696 32528492178 32528492178) (L 48663 8883531609600076 48663 48663) (L 65398485 25279098928 65398485 65398485)) (N (L 40709779 8950593766330384 40709779 40709779) (L 8740695583 114784 8740695583 8740695583) (L 25475669 12938356202504 25475669 25475669) (lf 51035560028)) (N (L 81439 7049401782529048 81439 81439) (L 31327621831 7895067427639348 31327621831 31327621831) (L 62771943 23659044876 62771943 62771943) (lf 197927))) (N (N (L 43848327 219513 43848327 43848327) (L 15966585310372 7190140077239326 15966585310372 15966585310372) (L 15192072781 33348972656 15192072781 15192072781) (L 32409243343 12116654317604 32409243343 32409243343)) (N (L 10611335695 27686640656 10611335695 10611335695) (L 47532693 32256352296 47532693 47532693) (L 8670640303869078 28369293320 8670640303869078 8670640303869078) (L 17350657681588 46690354 17350657681588 17350657681588)) (N (L 28635900563 21246262296 28635900563 28635900563) (L 21998972989488 27702369356 21998972989488 21998972989488) (L 17347430951116 6697281033626632 17347430951116 17347430951116) (lf 17557085600958)) (N (L 59063953 7050088977301528 59063953 59063953) (L 53843595 26891292726 53843595 53843595) (L 6489413298765219880 26343409676 6489413298765219880 6489413298765219880) (lf 213313))) (N (N (L 4758337233298133510 219519 4758337233298133510 4758337233298133510) (L 28595749 7050089782607902 28595749 28595749) (L 32405562063 7473268886903872 32405562063 32405562063) (L 15195230801 16243072489508 15195230801 15195230801)) (N (L 10876100105 8878850632083472 10876100105 10876100105) (L 16930540709030 7473265665678376 16930540709030 16930540709030) (L 59093705 14523743888422 59093705 59093705) (L 66973415 16243347216446 66973415 66973415)) (N (L 41759383 6766964731039768 41759383 41759383) (L 28642218693 33881651296 28642218693 28642218693) (L 59093713 5850795049756684 59093713 59093713) (lf 200975)) (N (L 30783394469 7262019845134360 30783394469 30783394469) (L 31864494795 7191380249055286 31864494795 31864494795) (L 33481396905 25538624526 33481396905 33481396905) (lf 213327)))) (N (N (N (L 75397 213345 75397 75397) (L 14103629349 8455815409192990 14103629349 14103629349) (L 6020685853485730830 33873262656 6020685853485730830 6020685853485730830) (L 16805844557 6697282644239380 16805844557 16805844557)) (N (L 37558923 6414432739015696 37558923 37558923) (L 32397157009 8951007962242078 32397157009 32397157009) (L 124627 8951013599386696 124627 124627) (L 8495820645179568 25277526058 8495820645179568 8495820645179568)) (N (L 28089588361 7261194137665552 28089588361 28089588361) (L 16257413673 27428165686 16257413673 16257413673) (L 113355 61974124 113355 113355) (lf 66976507)) (N (L 15899 24199063576 15899 15899) (L 14112034313 32259498036 14112034313 14112034313) (L 119525 6204150601765900 119525 119525) (lf 218397))) (N (N (L 43326085 211313 43326085 43326085) (L 14107824649 24200636446 14107824649 14107824649) (L 13040393805 32266313806 13040393805 13040393805) (L 16524545476812 31982672916 16524545476812 16524545476812)) (N (L 39437 7470651104317456 39437 39437) (L 7126927893 32256352296 7126927893 7126927893) (L 6165082517612825622 8883531878035534 6165082517612825622 6165082517612825622) (L 66450149 46166064 66450149 66450149)) (N (L 6564371 8739762410133520 6564371 6564371) (L 25954184863 130174 25954184863 25954184863) (L 24422989 6203737748031496 24422989 24422989) (lf 66443965)) (N (L 10069198377856014 8738251655375896 10069198377856014 10069198377856014) (L 31325522569 7262023603230772 31325522569 31325522569) (L 64872167 25269661708 64872167 64872167) (lf 208167))) (N (N (L 43855495 211325 43855495 43855495) (L 15966585309320 8878989950086174 15966585309320 15966585309320) (L 13040390673 34156379256 13040390673 13040390673) (L 17487022118118 23665336356 17487022118118 17487022118118)) (N (L 9505144613903878 33323806736 9505144613903878 9505144613903878) (L 7664854567 7050091124785192 7664854567 7664854567) (L 31765077 28356669452 31765077 31765077) (L 126583 8316592432643122 126583 126583)) (N (L 12389946041476 6766277536267288 12389946041476 12389946041476) (L 21998972989488 34144844876 21998972989488 21998972989488) (L 48671 14318919786504 48671 48671) (lf 199939)) (N (L 59081369 8457463871340568 59081369 59081369) (L 105037 30112530486 105037 105037) (L 33483510503 27954028556 33483510503 33483510503) (lf 220481))) (N (N (L 27017941639 20438855696 27017941639 27017941639) (L 28598797 8457464676646942 28598797 28598797) (L 32401365705 8881056097806400 32401365705 32401365705) (L 12955629021876304 12942927487014 12955629021876304 12955629021876304)) (N (L 10884489741 7049400708787216 10884489741 10884489741) (L 8668436843023510 8459665042096168 8668436843023510 8668436843023510) (L 56988313 28369314866 56988313 56988313) (L 127609 16245763135568 127609 127609)) (N (L 48049811 8455814603886616 48049811 48049811) (L 30789700229 34154282096 30789700229 30789700229) (L 24342023425124 12939162560524 24342023425124 24342023425124) (lf 213265)) (N (L 15692244011652 8458425944022040 15692244011652 15692244011652) (L 28105345677 8880504999811126 28105345677 28105345677) (L 8741766846058664 6203739358644244 8741766846058664 8741766846058664) (lf 221519)))) (N (N (N (L 19632032900 220075 19632032900 19632032900) (L 7661178377 80926 7661178377 7661178377) (L 28105870991 28506630216 28105870991 28105870991) (L 29678157 13076581085204 29678157 29678157)) (N (L 40705675 7188488930737168 40705675 40705675) (L 16518490706064 8952244912832542 16518490706064 16518490706064) (L 6128138514200037396 8883531072729160 6128138514200037396 6128138514200037396) (L 124531 13494294972458 124531 124531)) (N (L 46473865 8950044010512400 46473865 46473865) (L 5624718383880622104 32260022326 5624718383880622104 5624718383880622104) (L 108235 6202088480577544 108235 108235) (lf 66975467)) (N (L 41760395 7260370577680408 41760395 41760395) (L 14114132489 7050092735397940 14114132489 14114132489) (L 62245573 8315212942824460 62245573 62245573) (lf 215327))) (N (N (L 51726981 218023 51726981 51726981) (L 23800925833 7471477617092638 23800925833 23800925833) (L 15187877449 30120394836 15187877449 15187877449) (L 122479 8174203796737060 122479 122479)) (N (L 14038137640068 8878025998356496 14038137640068 14038137640068) (L 25414690469 7893691427481640 25414690469 25414690469) (L 126681 8954177916565600 126681 126681) (L 65391285 8316592164207664 65391285 65391285)) (N (L 13906453 8739899849088016 13906453 13906453) (L 25819966622 32262643776 25819966622 25819966622) (L 47693 6203875186985992 47693 47693) (lf 13449173917031518)) (N (L 41758351 27420301336 41758351 41758351) (L 8177095005538440 8458429702118452 8177095005538440 8177095005538440) (L 60657319 13081970244620 60657319 60657319) (lf 207153))) (N (N (L 9804452359 217469 9804452359 9804452359) (L 119979 27421874206 119979 119979) (L 6056785156821258256 7472856570040384 6056785156821258256 6056785156821258256) (L 17486886587598 25275953188 17486886587598 17486886587598)) (N (L 14175577117830 24196966416 14175577117830 14175577117830) (L 8470160935 7191378370007080 8470160935 8470160935) (L 25473561 28358766612 25473561 25473561) (L 33353271 96312 33353271 33353271)) (N (L 14592728181380 7469964983286808 14592728181380 14592728181380) (L 50690737 33340059726 50690737 50690737) (L 114335 7331836686534664 114335 114335) (lf 220075)) (N (L 30115183768 7191376222523416 30115183768 30115183768) (L 10891856397 34139077686 10891856397 10891856397) (L 33483510501 31980575756 33483510501 33483510501) (lf 213321))) (N (N (L 27017945737 6765864145661968 27017945737 27017945737) (L 12866065 7261745772531742 12866065 12866065) (L 32401365649 8952249476235328 32401365649 32401365649) (L 32409246441 16243073013798 32409246441 32409246441)) (N (L 9575653213215752 8949356815739920 9575653213215752 9575653213215752) (L 8739122729 92212 8739122729 8739122729) (L 47691 58554424 47691 47691) (L 25854794575928 62486638 25854794575928 25854794575928)) (N (L 6414433838244998 24467500056 6414433838244998 6414433838244998) (L 15696547383940 6767930561817652 15696547383940 15696547383940) (L 120551 5992632050796556 120551 120551) (lf 220433)) (N (L 10351222039006726 8881875362824216 10351222039006726 10351222039006726) (L 31867640461 8951011183467574 31867640461 31867640461) (L 29152811 6696458010512404 29152811 29152811) (lf 212309)))) (N (N (N (L 18092549 199017 18092549 18092549) (L 6587435529 27690310686 6587435529 6587435529) (L 32132402831 33875359816 32132402831 32132402831) (L 32408721101 13494289205268 32408721101 32408721101)) (N (L 53302923 8947707548285968 53302923 53302923) (L 32662973107 8953894180286494 32662973107 32662973107) (L 7755433910044820 8880645391555660 7755433910044820 7755433910044820) (L 65924851 31720003626 65924851 65924851)) (N (L 13380115 7895062595801104 13380115 13380115) (L 66158781 102472 66158781 66158781) (L 104091 6694669693491208 104091 104091) (lf 51035567212)) (N (L 38141965332 8878851705825304 38141965332 38141965332) (L 5912387942937561096 8457467629436980 5912387942937561096 5912387942937561096) (L 60132005 12942920671244 60132005 60132005) (lf 198949))) (N (N (L 10228231 213369 10228231 10228231) (L 31319216805 8949221255833630 31319216805 31319216805) (L 15187877393 32271032416 15187877393 15187877393) (L 12885191691914318 12942121653284 12885191691914318 12885191691914318)) (N (L 27418237572 73744 27418237572 27418237572) (L 47539861 26887622696 47539861 47539861) (L 108183 14519709476872 108183 108183) (L 66431669 31721576496 66431669 66431669)) (N (L 22292997 8952243033784336 22292997 22292997) (L 17480567057566 27432884296 17480567057566 17480567057566) (L 66437853 12942114313224 66437853 66437853) (lf 6885977045520137278)) (N (L 41759377 32252157976 41759377 41759377) (L 104011 8952247865622580 104011 104011) (L 16270021193 16243066198028 16270021193 16270021193) (lf 210231))) (N (N (L 9808654857 211867 9808654857 9808654857) (L 12867109 32253730846 12867109 12867109) (L 28105874065 8950600208781376 28105874065 28105874065) (L 15195757105 43020324 15195757105 15195757105)) (N (L 74257 7260369503938576 74257 74257) (L 5588619561984085014 8950596987555880 5588619561984085014 5588619561984085014) (L 59093717 15347303339044 59093717 59093717) (L 65400551 60870712 65400551 65400551)) (N (L 8138259 8947708622027800 8138259 8138259) (L 13578310213 33878505556 13578310213 13578310213) (L 24202299619416 6202226456402956 24202299619416 24202299619416) (lf 201993)) (N (L 13914661 8458013627158552 13914661 13914661) (L 5984022775292528652 7472305472045110 5984022775292528652 5984022775292528652) (L 33481411241 37253134 33481411241 33481411241) (lf 212301))) (N (N (L 7047339141565572 7469551592681488 7047339141565572 7047339141565572) (L 29647377 8950595645378590 29647377 29647377) (L 32405562001 7262026287585352 32405562001 32405562001) (L 32409244337 6274935689863210 32409244337 32409244337)) (N (L 23794622093 27686640656 23794622093 23794622093) (L 16255315481 27696077876 16255315481 16255315481) (L 63059 114232 63059 63059) (L 65393369 31736256616 65393369 65393369)) (N (L 9857674860046344 27420301336 9857674860046344 9857674860046344) (L 54366919 8878992902876212 54366919 54366919) (L 117349 12941310052364 117349 117349) (lf 214297)) (N (L 30917873831 8883524630278168 30917873831 30917873831) (L 8318658068976780 8954172279420982 8318658068976780 8318658068976780) (L 62248619 6696732888421396 62248619 62248619) (lf 221525))))) (N (N (N (N (L 17732043541508 212315 17732043541508 17732043541508) (L 6587436581 22590017566 6587436581 6587436581) (L 6020685853485732934 30115151936 6020685853485732934 6020685853485732934) (L 61707947 6697145205284884 61707947 61707947)) (N (L 3938827 5921851526102032 3938827 3938827) (L 25950507665 8458426749328414 25950507665 25950507665) (L 8459670569193616 7473269960645704 8459670569193616 8459670569193616) (L 32407659185 12254898578474 32407659185 32407659185)) (N (L 28097979023 34129116176 28097979023 28097979023) (L 16255314473 34138553396 16255314473 16255314473) (L 6237280849675981850 108220 6237280849675981850 6237280849675981850) (lf 32831083)) (N (L 40184457 33862776856 40184457 40184457) (L 15833181032070 27696077876 15833181032070 15833181032070) (L 28625445 12941578488844 28625445 28625445) (lf 212253))) (N (N (L 43324037 197999 43324037 43324037) (L 7663276553 33864349726 7663276553 7663276553) (L 8389164117101710 33876408396 8389164117101710 8389164117101710) (L 34019330765 8317825356701716 34019330765 34019330765)) (N (L 20193805 7048438636105744 20193805 20193805) (L 92725 27424495656 92725 92725) (L 60999 8742244632813646 60999 60999) (L 65398453 13080339181616 65398453 65398453)) (N (L 47001235 7262018771392528 47001235 47001235) (L 17062723127 122992 17062723127 17062723127) (L 25475661 5780425768183816 25475661 25475661) (lf 66451181)) (N (L 10069194215795726 7190139271932952 10069194215795726 10069194215795726) (L 28104298121 8739492364062772 28104298121 28104298121) (L 64869095 6697281570497548 64869095 64869095) (lf 200999))) (N (N (L 52236935 221561 52236935 52236935) (L 8174891678910600 7260508821941278 8174891678910600 8174891678910600) (L 13040392721 33885845616 13040392721 13040392721) (L 34288819919 12942926962724 34288819919 34288819919)) (N (L 10611334667 28491950096 10611334667 10611334667) (L 12943601780884 33330098216 12943601780884 12943601780884) (L 111193 14519710525452 111193 111193) (L 17074970798260 13081980206130 17074970798260 17074970798260)) (N (L 28628560517 6344065068055576 28628560517 28628560517) (L 21998972989488 28507678796 21998972989488 21998972989488) (L 49759 25268613128 49759 49759) (lf 17557083503806)) (N (L 59081375 7190826466705432 59081375 59081375) (L 61710027 27428165686 61710027 61710027) (L 6489131342348980264 8177086793555980 6489131342348980264 6489131342348980264) (lf 215361))) (N (N (L 4758337233298133508 221567 4758337233298133508 4758337233298133508) (L 28595725 7190827272011806 28595725 28595725) (L 30253883025 8458431312731200 30253883025 30253883025) (L 15195230769 49367076 15195230769 15195230769)) (N (L 10884489743 8949219376785424 10884489743 10884489743) (L 16930540709014 8458428091505704 16930540709014 16930540709014) (L 65389273 28369308710 65389273 65389273) (L 66973367 49903678 66973367 66973367)) (N (L 40185479 7189177199251480 40185479 40185479) (L 27567426181 34150087776 27567426181 27567426181) (L 15491736383696 5991532539160588 15491736383696 15491736383696) (lf 206095)) (N (L 24203315844 8458288505067544 24203315844 24203315844) (L 28105348749 7895067696074806 28105348749 28105348749) (L 8742248285587656 27954552846 8742248285587656 8742248285587656) (lf 215375)))) (N (N (N (L 71303 215393 71303 71303) (L 7663276583 8878027877404702 7663276583 7663276583) (L 6020685853350202382 34141699136 6020685853350202382 6020685853350202382) (L 16806894181 7330601346556948 16806894181 16806894181)) (N (L 40704651 21244165136 40704651 40704651) (L 32262677160 8881051534403614 32262677160 32262677160) (L 108179 8881057171548232 108179 108179) (L 16593399685296 16240641863722 16593399685296 16593399685296)) (N (L 46473869 8457462797598736 46473869 46473869) (L 16257413657 27696602166 16257413657 16257413657) (L 128733 5005819820644360 128733 128733) (lf 66451187)) (N (L 13843 6767789364766744 13843 13843) (L 14114132549 33333243956 14114132549 14114132549) (L 61196997 6274519346467852 61196997 61196997) (lf 220445))) (N (N (L 51714693 213361 51714693 51714693) (L 23800925861 7049265148880926 23800925861 23800925861) (L 15187877453 33340059726 15187877453 15187877453) (L 17349582640332 6203878945082404 17349582640332 17349582640332)) (N (L 27552717451 7892863572529168 27552717451 27552717451) (L 7664323093 33866971176 7664323093 7664323093) (L 111315 8953900622737486 111315 111315) (L 66450133 14318930272304 66450133 66450133)) (N (L 13904403 8880499899537424 13904403 13904403) (L 34276212407 27430787136 34276212407 34276212407) (L 32815701 12941309003784 32815701 32815701) (lf 34019326653)) (N (L 5155429569463331854 8949357889481752 5155429569463331854 5155429569463331854) (L 31329723081 7895342305548340 31329723081 31329723081) (L 62770887 15961736376332 62770887 62770887) (lf 197931))) (N (N (L 52252295 212349 52252295 52252295) (L 87595 8949358694788126 87595 87595) (L 15187874321 34157427836 15187874321 15187874321) (L 16524813913294 7330603494040612 16524813913294 16524813913294)) (N (L 27821153931 33860679696 27821153931 27821153931) (L 8470687271 7472303592996904 8470687271 8470687271) (L 23374361 28369295372 23374361 23374361) (L 33354359 31722100786 33354359 33354359)) (N (L 14588969297028 7047752515075096 14588969297028 14588969297028) (L 42966741040 28508203086 42966741040 42966741040) (L 115423 16243065149448 115423 115423) (lf 203659)) (N (L 59081361 8738938850148376 59081361 59081361) (L 14649955909 32260022326 14649955909 14649955909) (L 32407670441 8319473550413836 32407670441 32407670441) (lf 222127))) (N (N (L 27022135943 6343651677450256 27022135943 27022135943) (L 28592653 8879677144858654 28592653 28592653) (L 28105347729 8459668263321664 28105347729 28105347729) (L 12955629021863984 8174891259944998 12955629021863984 12955629021863984)) (N (L 10884489737 7190138198191120 10884489737 10884489737) (L 8739122741 8881877510307880 8739122741 8739122741) (L 65385113 14526162962482 65385113 65385113) (L 16271594041 54622288 16271594041 16271594041)) (N (L 41758343 8737289582694424 41758343 41758343) (L 15696548434117 33887942776 15696548434117 15696548434117) (L 118501 6695219986180108 118501 118501) (lf 215313)) (N (L 30648912516 8880638412233752 30648912516 30648912516) (L 29717011085 8950873744513078 29717011085 29717011085) (L 8742248285573288 12941312149524 8742248285573288 8742248285573288) (lf 201041)))) (N (N (N (L 3412485 221537 3412485 3412485) (L 14107824679 25811255326 14107824679 14107824679) (L 32132931215 30117249096 32132931215 32132931215) (L 16805841485 14313536385044 16805841485 16805841485)) (N (L 44899979 7258857675439120 44899979 44899979) (L 91699 8882975679766558 91699 91699) (L 11969020535546900 8954174695340104 11969020535546900 11969020535546900) (L 126707 14318928699434 126707 126707)) (N (L 54862473 7191375148781584 54862473 54862473) (L 34007775925 33870641206 34007775925 34007775925) (L 128723 6272457225279496 128723 128723) (lf 17488635880682)) (N (L 21247108234 7893689279997976 21247108234 21247108234) (L 5912387943877872708 7261198969503796 5912387943877872708 5912387943877872708) (L 62245541 22853735436 62245541 62245541) (lf 217375))) (N (N (L 6907426824589445 219505 6907426824589445 6907426824589445) (L 31319216807 7893690085304350 31319216807 31319216807) (L 10892382737 32267886676 10892382737 10892382737) (L 17075330639 6204153822991396 17075330639 17075330639)) (N (L 14038137640068 8948394743058448 14038137640068 14038137640068) (L 49638067 24471694376 49638067 49638067) (L 111255 8883536441438320 111255 111255) (L 65383093 7331842055243824 65383093 65383093)) (N (L 22295061 8881049655355408 22295061 22295061) (L 34141732534 33336389696 34141732534 34141732534) (L 64093 12941577440264 64093 64093) (lf 13449173917023294)) (N (L 50151063 27688737816 50151063 50151063) (L 8177644761352328 8880642170330164 8177644761352328 8177644761352328) (L 8671741968485542 13494287108108 8671741968485542 8671741968485542) (lf 199987))) (N (N (L 5509489161 219517 5509489161 5509489161) (L 61429386 27690310686 61429386 61429386) (L 28105874121 7895069038252096 28105874121 28105874121) (L 123505 14315683868708 123505 123505)) (N (L 14177456430730 6767788291024912 14177456430730 14177456430730) (L 8470160919 7472853348814888 8470160919 8470160919) (L 31765065 28369299476 31765065 31765065) (L 31247927 13494536666168 31247927 31247927)) (N (L 77335 7892177451498520 77335 77335) (L 25953925296 33876932686 25953925296 25953925296) (L 115297 27952979976 115297 115297) (lf 222127)) (N (L 30115183760 7261744967225368 30115183760 30115183760) (L 14651005453 7050093003833398 14651005453 14651005453) (L 32407669449 5991532807596046 32407669449 32407669449) (lf 214345))) (N (N (L 27022140041 7047339124469776 27022140041 27022140041) (L 29647401 8458014432464926 29647401 29647401) (L 32405562057 8882980243169344 32405562057 32405562057) (L 32409246417 49368102 32409246417 32409246417)) (N (L 9575653213214728 25807585296 9575653213214728 9575653213214728) (L 8739122713 25817022516 8739122713 8739122713) (L 63069 28371355704 63069 63069) (L 13237654827085880 31188373566 13237654827085880 13237654827085880)) (N (L 78361 77848 78361 78361) (L 15696548432516 7190143030029364 15696548432516 15696548432516) (L 124647 6203738284902412 124647 124647) (lf 206101)) (N (L 24606232199 8952244107526168 24606232199 24606232199) (L 8318658068976836 8951423500331062 8318658068976836 8318658068976836) (L 62773995 6204151675507732 62773995 62773995) (lf 214357)))) (N (N (N (L 9710085 201065 9710085 9710085) (L 14105727525 28495620126 14105727525 14105727525) (L 8389164252632262 34143796296 8389164252632262 8389164252632262) (L 34019333837 16243068295188 34019333837 34019333837)) (N (L 7118946179815563 22586347536 7118946179815563 7118946179815563) (L 24474904210 8954169058195486 24474904210 24474904210) (L 45639 8881882342146124 45639 45639) (L 64874163 12255703884848 64874163 64874163)) (N (L 39660179 8458012553416720 39660179 39660179) (L 66157236 104524 66157236 66157236) (L 128667 7327988395808776 128667 128667) (lf 51035567196)) (N (L 38141965324 8949220450527256 38141965324 38141965324) (L 5912387943877872648 8738942608244788 5912387943877872648 5912387943877872648) (L 29151847 7330462833860620 29151847 29151847) (lf 199973))) (N (N (L 10231303 214393 10231303 10231303) (L 31317117577 24469072926 31317117577 31317117577) (L 13040392777 33344778336 13040392777 13040392777) (L 34288819947 8315216164049956 34288819947 34288819947)) (N (L 73231 25807585296 73231 73231) (L 25414683285 27424495656 25414683285 25414683285) (L 126663 14523467587592 126663 126663) (L 60140213 31990012976 60140213 60140213)) (N (L 22309397 8883523556536336 22309397 22309397) (L 34141465758 32264740936 34141465758 34141465758) (L 58043085 12942919622664 58043085 58043085) (lf 34291445439)) (N (L 50675353 33325903896 50675353 50675353) (L 20748875 8882978632556596 20748875 20748875) (L 16270021161 16380505152524 16270021161 16270021161) (lf 201017))) (N (N (L 4757210232804084740 213375 4757210232804084740 4757210232804084740) (L 12867085 33327476766 12867085 12867085) (L 30253883081 7262025213843520 30253883081 30253883081) (L 15195755089 13081976536100 15195755089 15195755089)) (N (L 2285640201 7893688206256144 2285640201 2285640201) (L 25683644055 8458290652551208 25683644055 25683644055) (L 56994505 28369307684 56994505 56994505) (L 65400503 61921336 65400503 65400503)) (N (L 8138247 22588444696 8138247 8138247) (L 11427678725 34146942036 11427678725 11427678725) (L 24202299619408 12938357251084 24202299619408 24202299619408) (lf 206089)) (N (L 26503717 8739488605966360 26503717 26503717) (L 5984585725245949964 7894517940256822 5984585725245949964 5984585725245949964) (L 33483510473 14318921359374 33483510473 33483510473) (lf 216397))) (N (N (L 7048438653193348 8454714018508816 7048438653193348 7048438653193348) (L 8737018385 7262020650440734 8737018385 8737018385) (L 8459670569720008 7895344989902920 8459670569720008 8459670569720008) (L 32409232049 12117459623978 32409232049 32409232049)) (N (L 28089589389 30102568976 28089589389 28089589389) (L 8739121705 28501387316 8739121705 8739121705) (L 42523 28371417156 42523 42523) (L 33484820696 32004693096 33484820696 33484820696)) (N (L 9857679021583380 27688737816 9857679021583380 9857679021583380) (L 60658375 8949361647578164 60658375 60658375) (L 28627557 7329638200133644 28627557 28627557) (lf 217369)) (N (L 30914203270 8954168252889112 30914203270 30914203270) (L 8318657665534092 26893914176 8318657665534092 8318657665534092) (L 65920747 8315214016566292 65920747 65920747) (lf 210263))))) (N (N (N (N (L 69253 207763 69253 69253) (L 7661178405 6766965536346142 7661178405 7661178405) (L 6020121941324106766 32262643776 6020121941324106766 6020121941324106766) (L 8812479994762410 8315626333429780 8812479994762410 8812479994762410)) (N (L 11278859 21244165136 11278859 11278859) (L 32397157033 8739901728136222 32397157033 32397157033) (L 43603 8458432386473032 43603 43603) (L 16593399697616 6697285597029418 16593399697616 16593399697616)) (N (L 38083209 7050087903559696 38083209 38083209) (L 16255314457 93238 16255314457 16255314457) (L 114397 114364 114397 114397) (lf 33355379)) (N (L 14863981684872 34131213336 14863981684872 14863981684872) (L 102985 28501387316 102985 102985) (L 26511909 8174200575511564 26511909 26511909) (lf 215325))) (N (N (L 51712645 203119 51712645 51712645) (L 14107828777 34132786206 14107828777 14107828777) (L 107089 34144844876 107089 107089) (L 8882986311862476 31177363476 8882986311862476 8882986311862476)) (N (L 20193805 7189176125509648 20193805 20193805) (L 7664330277 27692932136 7664330277 7664330277) (L 36375 8882982122217550 36375 36375) (L 66447061 15966568214576 66447061 66447061)) (N (L 47003283 7895337473710096 47003283 47003283) (L 17062723103 127096 17062723103 17062723103) (L 32817757 5991532002289672 32817757 32817757) (lf 66451133)) (N (L 10069198377858070 7260508016634904 10069198377858070 10069198377858070) (L 31327621829 8880229853466676 31327621829 31327621829) (L 61198023 8315762698642444 61198023 61198023) (lf 202023))) (N (N (L 43851399 199555 43851399 43851399) (L 15965644998792 7471615056047134 15965644998792 15965644998792) (L 15187876369 34154282096 15187876369 15187876369) (L 34288293583 8174890991509540 34288293583 34288293583)) (N (L 9501844199707654 30102568976 9501844199707654 9501844199707654) (L 93751 33866971176 93751 93751) (L 25473621 14523468636172 25473621 25473621) (L 17349848705204 14318930796594 17349848705204 17349848705204)) (N (L 28635902613 6414433812757528 28635902613 28635902613) (L 42966744120 32265789516 42966744120 42966744120) (L 48719 35680264 48719 48719) (lf 17556546632894)) (N (L 50672273 7261195211407384 50672273 50672273) (L 54367883 27696602166 54367883 54367883) (L 6489413298765205544 8317824282959884 6489413298765205544 6489413298765205544) (lf 217409))) (N (N (L 20573393543 5569595485728784 20573393543 20573393543) (L 12864013 7261196016713758 12864013 12864013) (L 32401366673 8880643780942912 32401366673 32401366673) (L 15195218481 31718430756 15195218481 15195218481)) (N (L 6581131785 24465402896 6581131785 6581131785) (L 16929599868054 8881052876580904 16929599868054 16929599868054) (L 59093657 55399466 59093657 59093657) (L 64868023 16244152522820 64868023 64868023)) (N (L 48050839 7259545943953432 48050839 48050839) (L 28641168005 33348972656 28641168005 28641168005) (L 52837 6202638773266444 52837 52837) (lf 208143)) (N (L 30648914085 8880500973279256 30648914085 30648914085) (L 31863445133 8880230121902134 31863445133 31863445133) (L 8742248285587624 31712663566 8742248285587624 8742248285587624) (lf 216399)))) (N (N (N (L 75399 217441 75399 75399) (L 6587436553 24200636446 6587436553 6587436553) (L 32132931275 27432884296 32132931275 32132931275) (L 16806894157 23929578516 16806894157 16806894157)) (N (L 44898955 6766276462525456 44898955 44898955) (L 32258740368 8951420279105566 32258740368 32258740368) (L 109141 8951425916250184 109141 109141) (L 16593398636720 44593194 16593398636720 16593398636720)) (N (L 54862477 8738937776406544 54862477 54862477) (L 16255308313 28501911606 16255308313 16255308313) (L 113307 5779876012365832 113307 113307) (lf 66451179)) (N (L 13835 7049264343574552 13835 13835) (L 10890807817 33870116916 10890807817 10890807817) (L 61196965 11701116228620 61196965 61196965) (lf 210207))) (N (N (L 43330181 215409 43330181 43330181) (L 22726658697 7190002638284830 22726658697 22726658697) (L 10892384785 33876932686 10892384785 10892384785) (L 17349179197644 11429459545124 17349179197644 17349179197644)) (N (L 27552717445 8455813530144784 27552717445 27552717445) (L 21173128946708 34135407656 21173128946708 21173128946708) (L 114393 8954175500646478 114393 114393) (L 66450101 16243075635248 66450101 66450101)) (N (L 22293011 8950868644239376 22293011 22293011) (L 34276212383 27699223616 34276212383 34276212383) (L 47701 8174062599686152 47701 47701) (lf 17419644025020)) (N (L 41760399 25809682456 41760399 41760399) (L 8177645701663940 8880504731375668 8177645701663940 8177645701663940) (L 62770855 16236615331852 62770855 62770855) (lf 198961))) (N (N (L 6977933276680327 213919 6977933276680327 6977933276680327) (L 40024692234 25811255326 40024692234 40024692234) (L 15192072721 7191381591232576 15192072721 15192072721) (L 17487022118094 8315765919867940 17487022118094 17487022118094)) (N (L 27824824975 34129116176 27824824975 27824824975) (L 8470687255 7894516061208616 8470687255 8470687255) (L 25473609 14526153000972 25473609 25473609) (L 31780407 25550683192 31780407 31780407)) (N (L 14592728181394 7188490004479000 14592728181394 14592728181394) (L 50691773 30118821966 50691773 50691773) (L 114383 49352712 114383 114383) (lf 206083)) (N (L 25811300496 8879676339552280 25811300496 25811300496) (L 10354461197 33333768246 10354461197 10354461197) (L 33481412297 31175266316 33481412297 33481412297) (lf 200005))) (N (N (L 20573393541 6414020422152208 20573393541 20573393541) (L 90673 8950045889560606 90673 90673) (L 32405562061 8741143242129472 32405562061 32405562061) (L 12955629020815408 25276477478 12955629020815408 12955629020815408)) (N (L 9575649051678728 7260506942893072 9575649051678728 9575649051678728) (L 7664855577 8882977021943848 7664855577 7664855577) (L 8741146621743256 15971285258290 8741146621743256 8741146621743256) (L 25854794584152 60913768 25854794584152 25854794584152)) (N (L 48053911 8878027072098328 48053911 48053911) (L 14595962014340 34157427836 14595962014340 14595962014340) (L 120549 8313701114325004 120549 120549) (lf 216337)) (N (L 85543 8951007156935704 85543 85543) (L 31864494733 7473267544726582 31864494733 31864494733) (L 8742248285049000 7329639273875476 8742248285049000 8742248285049000) (lf 209233)))) (N (N (N (L 5509637 200035 5509637 5509637) (L 14103629321 26885001246 14103629321 14103629321) (L 27836386959 32264740936 27836386959 27836386959) (L 32823885 38826004 32823885 32823885)) (N (L 53288587 8736601314180112 53288587 53288587) (L 21035421296146 8953344424468510 21035421296146 21035421296146) (L 58043029 8458432923343948 58043029 58043029) (L 128755 16243074062378 128755 128755)) (N (L 54878865 7261743893483536 54878865 54878865) (L 50428596 34139077686 50428596 50428596) (L 108187 9638995040264 108187 108187) (lf 129661)) (N (L 38124660748 8456639237613592 38124660748 38124660748) (L 5911824443228325896 7472305203609652 5911824443228325896 5911824443228325896) (L 117445 6274931663331340 117445 117445) (lf 218399))) (N (N (L 69127 203659 69127 69127) (L 31317118601 8456640042919966 31317118601 31317118601) (L 15192072783 33341632596 15192072783 15192072783) (L 17074804303 6274522567693348 17074804303 17074804303)) (N (L 27418237578 24196966416 27418237578 27418237578) (L 24340417173 8949360036965416 24340417173 24340417173) (L 108231 8954181137791096 108231 108231) (L 66439893 27963465776 66439893 66439893)) (N (L 11422413333 8741136799678480 11422413333 11422413333) (L 17480567057566 33873262656 17480567057566 17480567057566) (L 59095765 6696456399899656 59095765 59095765) (lf 13449173914926142)) (N (L 50151055 28494047256 50151055 50151055) (L 8177645701663880 8459666652708916 8177645701663880 8177645701663880) (L 119401 14318920835084 119401 119401) (lf 207155))) (N (N (L 9804456457 221565 9804456457 9804456457) (L 61429386 28495620126 61429386 61429386) (L 30253883085 8458018995867712 30253883085 30253883085) (L 15195757161 15964957601828 15195757161 15195757161)) (N (L 14177456430726 7049263269832720 14177456430726 14177456430726) (L 7395364375 8739490753450024 7395364375 7395364375) (L 23368217 14526155098132 23368217 23368217) (L 65400563 49839160 65400563 65400563)) (N (L 8139287 8455127409114136 8139287 8139287) (L 100933 34145369166 100933 100933) (L 12391577405141072 31711090696 12391577405141072 12391577405141072) (lf 198921)) (N (L 30115180688 7472851201331224 30115180688 30115180688) (L 14649952781 7190830493237302 14649952781 14649952781) (L 32407669417 12942921195534 32407669417 32407669417) (lf 216393))) (N (N (L 27022144137 7188076613873680 27022144137 27022144137) (L 17064465 8739489411272734 17064465 17064465) (L 30253879953 8953898743689280 30253879953 30253879953) (L 32409246385 31182082086 32409246385 32409246385)) (N (L 19499129481 26881331216 19499129481 19499129481) (L 16257413687 26890768436 16257413687 16257413687) (L 47643 31193878584 47643 47643) (L 13237654827085880 27968708676 13237654827085880 13237654827085880)) (N (L 7656974857 25809682456 7656974857 7656974857) (L 101959 7260511774731316 101959 101959) (L 124651 6274107029604364 124651 124651) (lf 211225)) (N (L 31052354215 8882974874460184 31052354215 31052354215) (L 7754883078391948 8881879389356086 7754883078391948 7754883078391948) (L 65919723 11702189970452 65919723 65919723) (lf 217429)))) (N (N (N (L 18106885 202089 18106885 18106885) (L 7661177353 30106239006 7661177353 7661177353) (L 7825252091006094 30118297676 7825252091006094 7825252091006094) (L 34020383461 49358868 34020383461 34020383461)) (N (L 72205 6344751189086224 72205 72205) (L 32528492723 86056 32528492723 32528492723) (L 61017 8742244364378188 61017 61017) (L 65922739 8315767530480688 65922739 65922739)) (N (L 40708755 8739487532224528 40708755 40708755) (L 33873296052 105550 33873296052 33873296052) (L 8811378329097370 18826139656 8811378329097370 8811378329097370) (lf 26130210412636)) (N (L 19528686249996 24467500056 19528686249996 19528686249996) (L 5912387943877871624 7191379980619828 5912387943877871624 5912387943877871624) (L 27577895 8174887770284044 27577895 27577895) (lf 207141))) (N (N (L 37556871 215971 37556871 37556871) (L 31319216777 6767927609027614 31319216777 31319216777) (L 15187876425 33881651296 15187876425 15187876425) (L 32409245391 22860026916 32409245391 32409245391)) (N (L 4165213707 26881331216 4165213707 4165213707) (L 49638053 28498241576 49638053 49638053) (L 102039 14523736024072 102039 102039) (L 17350657689812 14317562916914 17350657689812 17350657689812)) (N (L 4974933052512019460 8953892301238288 4974933052512019460 4974933052512019460) (L 98881 33875359816 98881 98881) (L 66435797 8174887233413128 66435797 66435797) (lf 34291441343)) (N (L 59063961 33862776856 59063961 59063961) (L 54368971 8953347377258548 54368971 54368971) (L 15194165801 49354764 15194165801 15194165801) (lf 209815))) (N (N (L 4758337232222555140 215423 4758337232222555140 4758337232222555140) (L 28598827 33864349726 28598827 28598827) (L 32401366729 8458293873776704 32401366729 32401366729) (L 15195755057 13494293399588 15195755057 15195755057)) (N (L 10876100109 8456638163871760 10876100109 10876100109) (L 33201942183 8739765631359016 33201942183 33201942183) (L 65385173 55396388 65385173 65385173) (L 66973427 13494568126526 66973427 66973427)) (N (L 14433815 6415121007530008 14433815 14433815) (L 11406618723912196 32271032416 11406618723912196 11406618723912196) (L 24202299617360 7328126371634188 24202299617360 24202299617360) (lf 208137)) (N (L 10280715587439108 8880226095370264 10280715587439108 10280715587439108) (L 5984586550283113484 8738942876680246 5984586550283113484 5984586550283113484) (L 33483510441 15968188813326 33483510441 33483510441) (lf 218445))) (N (N (L 7048439726935172 8736188997316624 7048439726935172 7048439726935172) (L 15183667753 8458289310373918 15183667753 15183667753) (L 8458639374389392 8458294947518536 8458639374389392 8458639374389392) (L 32408720081 12942928535594 32408720081 32408720081)) (N (L 38084233 32250060816 38084233 38084233) (L 8739121689 30112006196 8739121689 8739121689) (L 63051 27966613072 63051 63051) (L 128635 32005741676 128635 128635)) (N (L 9857679021583368 28494047256 9857679021583368 9857679021583368) (L 52792967 25817022516 52792967 52792967) (L 27576901 8314800625960972 27576901 27576901) (lf 218393)) (N (L 15829951401606 22590017566 15829951401606 15829951401606) (L 8318658068973708 27430787136 8318658068973708 8318658068973708) (L 62772939 6274932737073172 62772939 62772939) (lf 214359))))) (N (N (N (N (L 71301 211297 71301 71301) (L 5513169417 7470652983365662 5513169417 5513169417) (L 6020685853485732878 33336389696 6020685853485732878 6020685853485732878) (L 121453 23661142036 121453 121453)) (N (L 11279883 6344063994313744 11279883 11279883) (L 32392958609 8880639217540126 32392958609 32392958609) (L 109267 8739907365280840 109267 109267) (L 16593399697584 8315766725174314 16593399697584 16593399697584)) (N (L 23794621065 7190825392963600 23794621065 23794621065) (L 8739115545 25817546806 8739115545 8739115545) (L 113363 58555454 113363 113363) (lf 33355371)) (N (L 79387 6415945641256984 79387 79387) (L 14112034373 30112006196 14112034373 14112034373) (L 62247653 22316862476 62247653 62247653) (lf 217373))) (N (N (L 39131781 209263 39131781 39131781) (L 14105727497 6415946446563358 14105727497 14105727497) (L 10892384841 30118821966 10892384841 10892384841) (L 17349582640356 31714236436 17349582640356 17349582640356)) (N (L 20191749 7259544870211600 20191749 20191749) (L 7664330261 30108860456 7664330261 7664330261) (L 60951 8953350866919502 60951 60951) (L 66447029 16241447170096 66447029 66447029)) (N (L 76309 8458287431325712 76309 76309) (L 17062194719 129148 17062194719 17062194719) (L 49757 5851894024521736 49757 49757) (lf 34023004861)) (N (L 10069198377858062 7893826718952472 10069198377858062 10069198377858062) (L 28104297097 8950598598168628 28104297097 28104297097) (L 61197991 23927481356 61197991 61197991) (lf 207143))) (N (N (L 52240007 201607 52240007 52240007) (L 15966585310344 7893827524258846 15966585310344 15966585310344) (L 15192072777 33887942776 15192072777 15192072777) (L 34288291535 8315628480913444 34288291535 34288291535)) (N (L 9505142734590982 32250060816 9505142734590982 9505142734590982) (L 8470687283 34135407656 8470687283 8470687283) (L 23374409 14523737072652 23374409 23374409) (L 17350654011572 49374258 17350654011572 17350654011572)) (N (L 28635900549 21246262296 28635900549 28635900549) (L 42966744112 33876408396 42966744112 42966744112) (L 65119 13081969196040 65119 65119) (lf 8989227831901374)) (N (L 59060881 7472301445513240 59060881 59060881) (L 16108059989642 28501911606 16108059989642 16108059989642) (L 6489413298764681256 8388193027661836 6489413298764681256 6489413298764681256) (lf 219457))) (N (N (L 27015844487 5921439209238544 27015844487 27015844487) (L 28598821 7472302250819614 28598821 28598821) (L 30253882057 8458843629594688 30253882057 30253882057) (L 15194169905 12116922753062 15194169905 15194169905)) (N (L 10876099081 6767925729979408 10876099081 10876099081) (L 16930540702870 8951421621282856 16930540702870 16930540702870) (L 65385161 28369313840 65385161 65385161) (L 8953906156129462 51476548 8953906156129462 8953906156129462)) (N (L 41758355 7470652178059288 41758355 41758355) (L 28642216581 33885845616 28642216581 28642216581) (L 54885 6273007517968396 54885 54885) (lf 211217)) (N (L 30645766788 8950869717981208 30645766788 30645766788) (L 31864494789 8950598866604086 31864494789 31864494789) (L 8460291869348008 31981100046 8460291869348008 8460291869348008) (lf 218447)))) (N (N (N (L 75403 218465 75403 75403) (L 14105727527 24469072926 14105727527 14105727527) (L 32132931271 27701320776 32132931271 32132931271) (L 32825965 25271758868 32825965 32825965)) (N (L 53287563 7047751441333264 53287563 53287563) (L 32262677136 8881876168130590 32262677136 32262677136) (L 11969020535546948 8953350061613128 11969020535546948 11969020535546948) (L 16593130201264 13081978108970 16593130201264 16593130201264)) (N (L 28097979021 8879675265810448 28097979021 28097979021) (L 5622748059043647512 30112530486 5622748059043647512 5622748059043647512) (L 128735 5850244757067784 128735 128735) (lf 66975475)) (N (L 41760403 7190001832978456 41760403 41760403) (L 14112033289 34138553396 14112033289 14112033289) (L 121573 12942115361804 121573 121573) (lf 213279))) (N (N (L 51718789 216433 51718789 51718789) (L 31317118629 7260371382986782 31317118629 31317118629) (L 13040393801 34145369166 13040393801 13040393801) (L 17349582637260 12941584780324 17349582637260 17349582637260)) (N (L 19364385924 8737288508952592 19364385924 19364385924) (L 21173128939540 24203257896 21173128939540 21173128939540) (L 111303 8883534293954656 111303 111303) (L 65391317 49373232 65391317 65391317)) (N (L 6564357 8458424870280208 6564357 6564357) (L 34275683999 28504533056 34275683999 34275683999) (L 32815693 22047377416 32815693 32815693) (lf 130687)) (N (L 50151067 26883428376 50151067 50151067) (L 7614145052117128 7473267276291124 7614145052117128 7614145052117128) (L 64868007 36728844 64868007 64868007) (lf 203057))) (N (N (L 70153 215421 70153 70153) (L 87690 26885001246 87690 87690) (L 6056784125626454032 7261750335934528 6056784125626454032 6056784125626454032) (L 17487022116046 23933772836 17487022116046 17487022116046)) (N (L 10877042234502 6415944567515152 10877042234502 10877042234502) (L 15988453943 8950047231737896 15988453943 15988453943) (L 31769177 14522128550932 31769177 31769177) (L 31254071 31724722232 31254071 31254071)) (N (L 14592727393412 7258858749180952 14592727393412 14592727393412) (L 50691761 32266313806 50691761 50691761) (L 130783 25537051656 130783 130783) (lf 207763)) (N (L 30106267792 8950045084254232 30106267792 30106267792) (L 14651005509 33870641206 14651005509 14651005509) (L 33481412265 31712139276 33481412265 33481412265) (lf 209221))) (N (N (L 22722978441 20438855696 22722978441 22722978441) (L 17064489 7191377027829790 17064489 17064489) (L 30253882001 8881880731533376 30253882001 30253882001) (L 12955628752379952 15965226037286 12955628752379952 12955628752379952)) (N (L 9575653213215756 8878988071037968 9575653213215756 9575653213215756) (L 16255315509 24474840116 16255315509 16255315509) (L 47699 55408696 47699 47699) (L 25854794584120 61962348 25854794584120 25854794584120)) (N (L 48049799 24199063576 48049799 48049799) (L 15695473642116 24474840116 15695473642116 15695473642116) (L 124645 19900934156 124645 124645) (lf 218385)) (N (L 20217226874374 8881050729097240 20217226874374 20217226874374) (L 31863442061 8880642438765622 31863442061 31863442061) (L 29153899 22050523156 29153899 29153899) (lf 211285)))) (N (N (N (L 9703941 207203 9703941 9703941) (L 7663276581 27421874206 7663276581 7663276581) (L 32132404879 33338486856 32132404879 32132404879) (L 34020383467 13081972341780 34020383467 34020383467)) (N (L 44906123 8877338803584016 44906123 44906123) (L 21043474359826 8883525435584542 21043474359826 21043474359826) (L 55937685 8739907902151756 55937685 55937685) (L 124595 49370154 124595 124595)) (N (L 7330463521249416 7472850127589392 7330463521249416 7330463521249416) (L 33873296052 98368 33873296052 33873296052) (L 128715 12938087766024 128715 128715) (lf 26130210412636)) (N (L 19528686249996 8738114216421400 19528686249996 19528686249996) (L 5912387393181747208 7894517671821364 5912387393181747208 5912387393181747208) (L 117413 12113433092108 117413 117413) (lf 220447))) (N (N (L 3936775 211321 3936775 3936775) (L 23800924809 8878852511131678 23800924809 23800924809) (L 13040393745 34146942036 13040393745 13040393745) (L 17074802255 11704337454116 17074802255 17074802255)) (N (L 27417449604 24465402896 27417449604 27417449604) (L 47539877 25813876776 47539877 47539877) (L 126675 14518635730952 126675 126675) (L 66439861 31184703536 66439861 66439861)) (N (L 13904389 8881874289082384 13904389 13904389) (L 34141732510 34141699136 34141732510 34141732510) (L 59095757 8174200038640648 59095757 59095757) (lf 13449173378055230)) (N (L 7824008685366414 30104666136 7824008685366414 7824008685366414) (L 8177645701662856 8881879120920628 8177645701662856 8177645701662856) (L 15194181193 15968188289036 15194181193 15194181193) (lf 220469))) (N (N (L 9808650761 210303 9808650761 9808650761) (L 61429386 30106239006 61429386 61429386) (L 32401366733 8880231464079424 32401366733 32401366733) (L 15195757137 16239836557348 15195757137 15195757137)) (N (L 14177456166022 7190000759236624 14177456166022 14177456166022) (L 5588619561984091158 8880228242853928 5588619561984091158 5588619561984091158) (L 31765017 15971277393940 31765017 31765017) (L 66974455 14319978842168 66974455 66974455)) (N (L 14430743 8877339877325848 14430743 14430743) (L 11428729413 30120394836 11428729413 11428729413) (L 12391577405141072 31979527176 12391577405141072 12391577405141072) (lf 200969)) (N (L 84517 7895063669542936 84517 84517) (L 5984586550283113540 7261199237939254 5984586550283113540 5984586550283113540) (L 33481411273 7330463102296078 33481411273 33481411273) (lf 221513))) (N (N (L 5921439234722948 7258445358575632 5921439234722948 5921439234722948) (L 29655601 8880226900676638 29655601 29655601) (L 32401363601 8954173621598272 32401363601 32401363601) (L 32409244369 31718955046 32409244369 32409244369)) (N (L 38084237 27418204176 38084237 38084237) (L 7664849433 27427641396 7664849433 7664849433) (L 42571 108088 42571 42571) (L 25854790905912 31729965136 25854790905912 25854790905912)) (N (L 9855475836790792 26883428376 9855475836790792 9855475836790792) (L 20746823 8738255413472308 20746823 20746823) (L 32542149860 11288799365132 32542149860 32542149860) (lf 213273)) (N (L 24471752326 8953343619162136 24471752326 24471752326) (L 8317833031813260 8952248134058038 8317833031813260 8317833031813260) (L 62248651 12942117458964 62248651 62248651) (lf 218453)))) (N (N (N (L 37032581 207209 37032581 37032581) (L 14107824677 32253730846 14107824677 14107824677) (L 8389164252632206 32265789516 8389164252632206 8389164252632206) (L 32408718029 8316588406111252 32408718029 32408718029)) (N (L 4463109 22586347536 4463109 4463109) (L 32527967890 25813876776 32527967890 32527967890) (L 45591 8882981853782092 45591 45591) (L 66450163 23936918576 66450163 66450163)) (N (L 47000211 8880225021628432 47000211 47000211) (L 97855 108628 97855 97855) (L 113245 6202225919532040 113245 113245) (lf 26130210412636)) (N (L 38141962252 6767926803721240 38141962252 38141962252) (L 27030030985 7472854959427636 27030030985 27030030985) (L 29150759 8315625259687948 29150759 29150759) (lf 208165))) (N (N (L 39654023 217465 39654023 39654023) (L 12117354301576 7049402587835422 12117354301576 12117354301576) (L 10891858449 34150087776 10891858449 10891858449) (L 34288819943 6274934884556836 34288819943 34288819943)) (N (L 4165213703 27418204176 4165213703 4165213703) (L 49638037 30108860456 49638037 49638037) (L 126615 28355620872 126615 126615) (L 17350657689780 16241715605554 17350657689780 17350657689780)) (N (L 28628560531 8954167179147280 28628560531 28628560531) (L 8740696625 34143796296 8740696625 8740696625) (L 66435789 23657996296 66435789 66435789) (lf 17557085609182)) (N (L 50675345 34131213336 50675345 50675345) (L 61709003 8954172010985524 61709003 61709003) (L 16267907625 25538100236 16267907625 16267907625) (lf 211265))) (N (N (L 4758337233296296964 217471 4758337233296296964 4758337233296296964) (L 11291149 34132786206 11291149 11291149) (L 28105872017 8880506341988416 28105872017 28105872017) (L 15195742769 14318927126564 15195742769 15195742769)) (N (L 6581132809 8738113142679568 6581132809 6581132809) (L 13081309170838 8880503120762920 13081309170838 13081309170838) (L 56994457 58542116 56994457 56994457) (L 64874167 15968469307454 64874167 64874167)) (N (L 40185491 22588444696 40185491 40185491) (L 11406619798702596 33344778336 11406619798702596 11406619798702596) (L 59095761 5780426305054732 59095761 59095761) (lf 197903)) (N (L 24337795717 8950594840072216 24337795717 24337795717) (L 5984586550283110412 8879680366084150 5984586550283110412 5984586550283110412) (L 32407655081 49355790 32407655081 32407655081) (lf 210255))) (N (N (L 7048439728771718 8876926486720528 7048439728771718 7048439728771718) (L 15183667729 8880501778585630 15183667729 15183667729) (L 8459670569719952 8739769926326344 8459670569719952 8459670569719952) (L 32408720049 8315629286219818 32408720049 32408720049)) (N (L 46473871 33323806736 46473871 46473871) (L 16257413685 32259498036 16257413685 16257413685) (L 38427 31193921640 38427 38427) (lf 33356411)) (N (L 9857679021582344 30104666136 9857679021582344 9857679021582344) (L 60661447 26890768436 60661447 60661447) (L 27576869 22048425996 27576869 27576869) (lf 220441)) (N (L 30917873286 6344753068134430 30917873286 30917873286) (L 106063 27699223616 106063 106063) (L 62772907 12114506833940 62772907 62772907) (lf 218455))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (q (packedGroup 6 0x21060eb2518735839cdfe80d60e329b88da2b160df0988331836c0aa0bc60d72c683c982fcdfe82f9e15824c99a2248aad80cca4e80c4f1b3df8f8e42c90223c6901e8248349834e0320aa90260d28f2f3e58f2d833ca4e268a0320bda0cb405a0c741e8ef1830cdb236a8aed82fde3e80d5fb77ed834982ed09a4258e3982dcdfe80a60b33df8f8e42c90223c6901e0d289ea2ac602b191a02a8105faf7eb90ad82bcf7e1a1607381c8f1982ace223878aed817c04e0a4801e05b4f2b3caa05e1a360a72c38c4d828c13a0cd609f408901d826c332825cf063bb5e4b0c482aa7e78349040de4a0bd40ff03f800a0405fd32e89fd17c6cb422c39f19824c93e2ac608f7639cc61529da1822cb6a37d60873518d622bb607b36b8a9e34f8d52384a079820c2667f8c90a7f8607f2c48d8981ece7e81dcc7631f8aed7faca8e7fa607342c900d7facab240390b23c690ae7fa60232a3a0217fbca667fb606f4088f120cc5ff7265890a7fd606b5bba0671a2a063407a05f4088f8d816c9ce2ed8df5815d00e814d0b242b604f2ed8d1d812c1b60cb604729f8c4239660432a38da21918e6580fc2767ff603b40396ed80dca8e368864e3995fef1929fed80cc9a22ac602f399a02b42b90b2809cf7e1a260232929fa67fe909624e909a4048ab1807cda21919ff9806c6f21da601779b8e35804d09a425600f40496ed802cfe2801d09a3e8600379b96ed3f9d07a3f95fff296890a26289267a096ed7feca8e37f9fa6399909642690b57fdc9260bd9ff33f8909a3bb5fef2a38dfe7e990964268f1e42d9feb0d2894e3995fe73f8909a3c75fe32499fdf3f9907a3c283317f6cb4239f5fd738d8ab279bde6e4255fd336b8a9e2e48aee3888c7639f5fcf2438d5e7a28aed7f2ca0238d5fc734f8d522bb4f074268f057f0cde27efd01e40890817eec6427889fb71a29fb33c69faf42c8f7d7eac2ca37185c57e9cdfe38d5fa30c49e227e7c3327e6cf1a42c8f017e5ca761b089317e4c11a3274f4302e8f424228ea97e3cb622d789817e2cbfe3245f873718e817c5cb627c55f832ba824a14f5f7f02083f57ded0827ddd0223be5f732c38bc97dbc1f20575f6b2fc84ab04684a97d9ce527d8cb1e31641732d68c9104bc12e28e416b05a800e05c5f5f27389817b4cb5a2ff9ed20ff5f5b2fc84a17d5c97e0c25f532ca8d7d7d3cb4e1199ef17a8c95e2589ea17d2cb423245f4708f85727b25f4304984a53ccdeee3cc5f3f05b9f3b1f287e228e5f3739486397ccc04e0a45f2f046849d7cac6fa0085f2726d89817c8cb122f35f1f017892e0a75f1b3388bcd7c5c0960fe503b41a90397c4cbe63135f0f02283fd3a4ce920015f0b2c98c4d7b9dee61405f071f786e57c0c05a15d83d57bfc2fa3a9cea63bf5efb28b87f17bdc0962605ef302283f57bbd08a3d04f4b0188b320f44e973a58f4920cc08e20c8b561c15eeb2fa8bee28e5ee73d0908a3d65ee30b785cd7b7c4567b783ce7b5cad62b69ed57b7c00a00383f62b884a514ac23214a4ee70188b321b74e9f0188b321b8427b09e8e9e3b94f574228f557b6cbf23144f674238f657b5c3f67b4c01612947fb25985cd1fbc7fa28487ed301c0622cc83cd04ccc0604c84a97b3c23e7b2cd2e14f5ec72cb8d2e14f9ec300483d5317c53614e80122b783d5315cc562b68c5d64ac0760f7590b42c8f1906ac9523c8907a3fe41a7069801606a574734b856e361525f64297467b0887a213925d642d90a7b092362159229642d92a63e885a642592b222887263c5747225887e219992946fd1be4cb80aa5d15ec3491924e21892257afc0727aecb3a0f75eb7123847e2c68bc57acc1267abcbf212b4ca32d68be63285eab1a49ea741d907a3e15ea32a58ac239f8a2e20d5e9f4188fa92f6cb2a1b84bd72f68ad62f55e9b2a5890e26c8981696c41e1019a597a5ca9622a877a20e5e632a69e617a4c11a0575e8f2ff8c95373cc021294d332608a3a34c8aee3888dcd1dbc2ce0db832200847631db895e1d85e8b2fe8bf628e5e8727483097a0d0122e3d09a3f84b8b2e38aca2e25e7f0cb9e7b3f9907a3c25e77293832e2ab9e733c19e6f42690113f3c7761ec4e772a7898239d8a393a8cea23f35e6b2708a9622d9e5e2848ac5250c94e2508e65799ca9a1bc877a2298839798c6f22105e5f1bc8a9622d8839796ca962338a6e2b15e571de87e5794cd3a14f4c9f2ff84ad326cc9e2b88c99793c2fa792cf1a42c8ee9791cdc619b5e433999e3f3ca90224305e3b3728aed3f5c12e12a48a31c686ba2288f9a4238fd50c7cb362f88c710b3c2ce0c7836d78dcc8a0685e332c48bc578bc5fe1a25e2b30d9e273118aed788ca920c497b9787c97625880ea1d95e1b26b85f237857bb1909e155bbca862628a422ac53534d496ee5ee85da5cd53534e59352175932d5bbc5fa17996ed785c2ba0d25e132a1889a2688ab9783ca462a18886782c9a22aa5e07045811e28e5e032b69dff01683d5) (packedGroup 6 0x37f8e2d89dca4e2ac8312403990a0d162737e6834589bcb8e4048ab11ebc6ae24887ae89acfb63fa60334048aad419ca521aba0322484ea32018cd23a89065853c6ee853626737f8e65898e18638d625f4278e35896cb2a1b74d8f1de8835360cd8e2b78d81845c996295a12a7fd8b8e253a115895c9fe20262532ab9e8284a624f2d683fd82cc63e0db4ad3298826683f86ae82c40070018ad1892cdc63a047131c48ff5891cb161b7624332a880588fdff20bc5ee30f99ee188ee14a1d7622f88b8dd988dcc1a33461c340aa1c188cc0622cc83d588bc9461c961c32dc8ded83ece1239f60df1dd8805833cf0641360cb1de883982cdff224860933198805820c6f21d65fcf010804a24c5ebf021898179dca6a2b15e4b0b48021696cd427f350b32a2a0c9426c5fa870508f275a121422ca86833507b2a1a0b141dca92792506b296a0813c6ca863c6476f2a8876d418ca8679d504f299a0dd411ca8682450432999fa540bca8683e50231069a593e5c42a7af434f2a4834d2aeca862ae480b2a28809247c90a2474ab72a18ab5399ca8e39943572a483550d1ca920d143532a4835139aca8e39a4e632a38e6139cca8e39c48172a28815204ca8a20448072a28805203ca8a2034f6f3e58f6d3ffd0223ff4edf4088edd3c4d0223c44eb341a8eb1400d08e4004e934238e913e6d08e3e64f374238f353edd0623ed4edb4188ed9254d07a254502b41e90753fed09a3fe4fb34268fb1281d0b22814f7b3de904d402cf7a4104fdb3de8fd93e7cf7a3e74ec74028ec53add00a3ad500742290453afd08a3af4ad340b8ad1400d02a2b44a074008a053fed00628149533fe89513ffcffe2544aab2a18aa988ac2ba0d2ca920d24aaf2a18aad39bca8e39b5e1b3669e195eeca925ee5fdb2a79fd9873c9d687357472cb97457b1c56e7b1622715b8c5d2b1ca962b14933243893120eca9a20e483f2a6883d20dca9a20d48432a68841211ca9a2114e8f2a78e8d39fca9e39f4e872a78e853a0ca9e3a04e8b2a78e8985bce1285b6223195a12d796c9c279642cf2a882cd887ce2231fa0850dbcaa20db621b1bd8981832c34627f8809782c9a22a182fa8329e09885c77a1fc5fdb3709fd9884ce127e147332df8731883ca9a1bc8981882c2da171620717b82ae7fd608b36da089880c31282f61ff4298fbb4088fb987ecfee42960e32a5a0e1801c6ee3f3872a8018fb187dc2ca0c2612336b8df63519fd180ce00a1c94efb2a1a0311ccc0b226b861a1cc894e0be8efa408908237b4de726ba1f28488de587cc9ae299a1517f8c1220c95f7b2999fe12acca862ac4fab82682ed1ccc90e26b861a2df9f7a37a894a41f908241890223ea8efa1cc82ee1aa824e24c5f7b26b861a02c8b7e0be9f7a37a50973658dfe299909638d61ef41c8dd987ac8de0e661e72a482aa0d25faf2238cd9793c9aa02c9e4d1a1dfae1a161e33df868d3e9ce1a3858aed30ed07a3e94c2f30e8c2d3bccef241e8f861a24f173e58f1530bcc2e2bb61df29ca10d876cd4e35ba07542bd0b22a390ae39961d77ef8de9874cf0a83182ed7fadfea24f893a79061cf36d8df5872cd9a37a5f872a8865e7e148cb2a88c860668e7e25d88c9248c90a24861c70518335870c262860869586fca962b1a1bb23c839986dc2667fd61b302b81e57ecca927ec61af3c18f8186acbe684461a71bb8735868cdf62d289817f8c2767f84e9b09d8331001c0064028e99867ca4e0c4a0d32a4a0d1866c2aa0bd61970938331785ca921939e15864c05a0f3618f3c18ed185cca6285c4fef4088fed3b8cf963b84fbf42c8fbd862c03e0574ed78628cd90bfced607842ef0bf893e0bb4eff3bf8a8a2038f963f4618b8149051861ca022798331860c2f685fe0c63e1617b24f893a16c4927242899209d8a5a2495f972439f9585dcf921a560632a1a0fa8189e2d417d0624176173051833d85bca9e36b8e8183fc99683f501f407902285acf8e1a5616722e9e61858c2660cc5fb72a49fb5425cde2170c5c2425615f2998262837a0960bd5e432a39e41850c9ae850615b8488de180bca8e80b615737f9fd5854c90a09989250a0c28e0a08021853cb721cd614b25e897617161471de8a39815ca862928dfe8154fe32958fe1850c2f67de8de184fc27684eca5a7f845c3426907116fc5be25f85c184dcf1240890a53f8cdfe365890a2648fe184cca5a09982aa7fd5e43790834984bcdc6841ca9e841612b2428925849ca6626ba0817ecc34a7ec869142dc8260694fe32498fe23fb909a408907242d90a63768e6232a8e2d848cb8e41c611f3659ff97f5ca862678a4a7f5611b24286ae2474f7342c8f71845d0723784ff742c8ff6254611336e8dc22bb6037280a035843ca9623989c22b14f933e58f91842d0be3f2d0623f261073848e81840c0aa0be60ff09982f582fca92193a0bd83ec99e2938ab1815ce668158ab183dc9a683ccb7237a4aab266888e2aa60ef2d38bcd232c8ca)) (q (packedGroup 6 0x960cbfe128657f35aa11195ec42a71561d72678b768758ab171ae16e5925aeb71a9aea13084be6d25aeb72684c66ba5c6b7439c6a1359b1595dde0694b815d95be56e95cc5f217792dd95bd2e218295dd95acb260f2656729881520ce5f0f2d69f0d0cfc14247d432b0ca89ea0cf65632678ab1957c80e2788aad956c056955c1120586553016806224c654f2b68c95952c3fe3708b5a3a35e430ae8d9a267864e790a4539148ab1951c8d23108d1d7e5d02a7864d3b26d9f960938d39950d05e335480b3c98fca3c88a9206086ee25489ee202653f26b82f5850c9fa2014d3b366a14134dc53a34e8d363a06433193a43278563b33e9a3b194ec14621f81d994dc9b67e5653326d876994bc04e015893194acfa639665272c38485948e1123a25e0b2249e09947c9a22ac60331ab8a423f38fb280c651b28b87e590de43688a65177869fbe3be40e7039875d944caea361626f290a26d3cfcf3e1ae45c337885c23905e272f99e25943c98a2968886894650b3ad903d941c2ae4226503264a13d903ca2e3a162438418e1236ea40e396609321e87761bba0911ebc87a1dda2421eb64ff1968e81379cd9a37964fb2318c9586dca5a0aba1b593dc31287964f326b80aa8a464ef1bb81a9917c26a91763d329486ae8f464eb06b88c606764e73888e8d938c49e93464df30a8e395fccd9a36597f1934e4d2938a4de73e64e312c84ca6c764df12f9b31934dc869349c71936c4b21339d29935c4c275664d312d9af10b8c2360b864cf016a4cb2cb83d51b9d60a1939421040c2aa040a1e5017c05e1b95e0b02a9e092d2c9e62ac47571d587422604b472d28b4626064c7290a1294ebc98a265898e4eb64c32cb8d8589aca521eea26a84a64bf2c983d519dcaa22a7867592ec2ae0bd64b71ab892192ce1fa7e964af00384a5917ca5691764ab1aba3cd904c11a9045e4327a89e679061430aba141929c89a2ad638f293a38d928c5da857649f0989089926c64e8676457098a4558b5e1de29c88da310a2d68115e573109e55925cf060cd649336da059923d0ae4035e837a089250a8cf06803429b0a880120a6455b84a8ff23db8559917c2ae917621f36b8e828878e89922ca5a5bb90123c1a38d921c8e208b648300380f1812c2aa0c489960998a5a88fa12a3f78ff26428f16812834591fc276177a15991ec266296864e41d642f29c89c690b64778048e3591cc262182908991bc262176908991ac052057646714186a5918cbf27c262ef8bb8811917c5da7fd645b2848ac5915c5da0bd645380d900d913c8ae20f644b01286e5911cb2e35e644314286a590fca422ab643b321883590de0725bb643378f8e6d90bce1236ba16e39f869a37d8e5a3548d3e2d0a40590acb4282a64273a08e8a37d8e22387a4232d08b122bb641f2c9a41b01483d5905cd9637864132b684a5903cb1e361640b2c7a4072f98aed900cdc6323a3ed8ffcdfe3658e2e3768caa39863fb3888c958d0c1828d0880d8fdcbc237d63f306083458fbc65682a8e818fac4327544f3f3e78f3d8f9cc8e3228aed8f8cb221b74fd339f8e82318863e3f48811785c31278563df0c483498f6c70626063d709d9c398f4c91e89a87bd8f3ca523f3a26a2474fd33f48f2e0d363cb3c0990a3efa34f8d383458f1cb1278ca3c32b98d7d8efcb2a1b563bb79c8ab18ede09e2ac63b334a8d7d8ebcee242a63ab044815d8e9c5de37863a32d29e318e7c6f220d639b404a2633c1a012898622f29d89321aaa22d8e5c9fa1ee639340a8c3a88b638f0c483318e2cc8639f46db01586d98e1c0562f663831bba0dd8dfc9d68decbba37d626f89ba1298ddc6e22c887f1795c8ae795637336b8df58dbe0722ab636b384a36736b8e7d8d8c30e0db635f257897a0c24bb32ec8aed8d6c9d60c263572cc86e58d4cfca406634f25288098d2c85283763473198812203894a8d0c9fe0d1633f1bc88fd8cecbe6314633702084818ccc97621160ff0ab85f283f4eff0aa81823bf82f58cbcb42325615b856a1298cac0561b74fff2a382ae3688ffe4308e618c9c8068428e618c8e0c642c631f3a990a98c6c6ee060a31a42c623f88fa1298c6cc3a1cd6317295826a84a63130b68dc619785c58c3c6aa09389318c2c3ea3728b658c1cdc61978e8d8c0c1760db62ff1eea2fb3ed8f0d8b7cdfe365a2dd8bdc0f28bcc01a0a462ef3f28f258bac60a0bda2e72538de18b8e2da1d962df3198e618b6c97637d62d728b87f28b4c7e601586e18b3c9fe1ec62cb013815d7fcdff20bb62c727e8e618b0ca023996037642a05280d9e1579dc9b279d62bf2bb878631e88358aec9ae18290958adcdfe8accd9639862af00782918aacb1278ca2a72b98d798a8c73a802e00a247629f0498c9d42ccf223f190b18a6cd9639961cb17ca1c98a5c7821fa62930ab85f20be628f1bb88092e0cb8240090358a2cb1e31362871df8a39792c2de79262832718ac579fca660999e7e87c627f0aa83120d1627b) (packedGroup 6 0x36ea0aa81d8e857c9c90e7c9663b21786ee20166371618d2e35e66330378bcd69ecdae75e5a6f87e8e31693c46e0f350236939a7a4089c6210c9a6d98bc94e0d2662b1428bba1236627263a13d985cdc698566236cb9b5a12e9b1969eda4e69e9c8a1039cd5987ca42964a351980c472980661b26e8931985c2ca26066130548329983c2da173660b09d8a5a7e8653f13084d674484aa6d4478b185a53d065c1961e288392fae0323128bea39f50673c1a0128618e3d1ebc6ee29889aa1ab826624890663f78fbe1eb608322ea0810b8ca6a24c42370b8823600282912eccb9e2ec506b2659069981cb422fd8aed909c9c636ba425390c4f29814e3338c89e639066073078cd5059c00a00581657c1c0562c89f0506bca9a2a8800a00381ad971c49e128800e9815a0f19e8a9e2a8866e9719a0d965c05296566072b683cd980cb1a97fc0520f365fb07f81a597dcb4e0fc65f32c6847697bc0460f34f3b3ce8eb602d65eb2b88c51979cebe06365e32d683f9977c77637f90bd976cb4e0fe65d731996a5974cb5a0fc65cf060969d972d426596818245d560f192864e58365c72a78aa2594864a508431f200831d970cb4e2bb65bf02083ed96ec08296dcb4e0fd554b319954996cde3e39c4f333cca48d96bc64a191947596ac64e52665a719b85c5962c07291f657f11880822d683f50f8c0720f8657b32ea5572cd8b85923c07691fcb3e0f7643f2a68a9e3388c997aec0767ae63d30c48a4e0cb6353262a43d890cdfe9238ab585bd00a3d45d7f2d69ef175ec9d637d5ca702e9c973e78eb9709c26218090896f6dbda7099ca61549d7971fc03e07aa555705c5561539c7d6f6dbda70585567255bdb152854e6f65c9b75f85561539c9975fdcae1549d7d80ccbe63124c8332086fe20d47531d48b1601286e178dc98e8f45e272668ab9787c08a95250c32698b728e450bf21a8c6642f8e6224e89462aba35220150bf42f90c23f2a09e20189362ab5dc36cc9c861359d59751cbf273acb26314416f014816d6bac20a08987e9694c99e6948ab9698d05e4065a539509019693da5210d841e1139a4d694da52110841269845a71699d5d694e57a69445a773184ca6de405f169805e1a9586746381465a2584320e8c95017d8662c7805d34de47e731405f2b6805e1698e123a1a2223968a1235b8b2e610a58234d9ae9610e10637089763848e8675185126108c95619c05e169a10636e8e123a1a16e844a0762f98bfe3968a7a6199cea1469d8b0859d1f7479d8a6c784c26bc5d8b131a241747db7273084be74a5ceb5d19d8d619e10636ea16e1698e123a1a1122f98e5a29e8d8629f8a72286a0768f9805e25d897e258a22214188fe73aa22611b84726195ceb05a8bfe2f99cea6ba816a23f8bfe2f98572150801e78d836e0e7830a03a925e6da9d261319dd173ac01a1509ae9619c76a4979d89610c1f20878839560c00e0078295017c5a63848e860178be656086a633aa1063708dba7898d6e314405f1698e123968a7e888a16e8418e865608d727478a7235b98425e585a63848e5a29fa22285ba1063a1958235c9d1e29c852635b984205a8a1a36e897e6c19f0e770836e96286a60e7845611985860179e1e8f989024979b69610cdc236e8976258a4667709ce281d8bca6198c2255d98422dd9ce9619d83e619988261c8992054a3e6614885280ca3ce60a86aa1d982261d65dc337083f1747e22295f85a316896090d6cce27dc41230d681220675b637709d1e1319b61968c30603b65972c983cd894c98a894658b169a44195fc5a677165733b8902586ac1460795583560a1a995be47e728649722a8ac591fdb7a12f9d2d71acb2e0f25797054814247b55835609d4629f85a68889da27719b7a163a495560ca7229e8a3e71a85a68418dc2364a16e88886a61418512578a56e776a47e5e5958261985de0ec855d91fcb7655f956655e899e91f656f2c48bc9930d1a2138955d925c15205091d5890c4d671c61ab169a1063848e8685ba2423968d6a86a5d47169a10625b8962384a16e2a7816a29fa5768905c6f9258f1d6fac14247f45a771aa5961a88626841896e25f89623848e862a785a60e2a4c26fa9d52751a5826c684b212e9aee71b9b59751c4b613284d27519c6e72c64c305a8a7e781815e00f804e0c25beb17795e1169c626888a56e169a2221898d368418e123a1a16e6fa95e1751e5827455beb6fa84b212e84b67518e5272b5d4771b9b5a741c0529325c6f2f98b268445beb36ea5827419bea962a57e71b8be61339d156fac29a6fa85529309c6d169e5961a8a222189a10695c8d363848e8674d9d46169a5a29609cf5968d5e24b989ae09882f66ff8eee0a68f06962832a12f9c81967de068b25d3f74f9d52153854a703a4ce724659b3c18329965e222582659379c83353dbc266703455f24982763fc8f6e1575ccb7249afe1349cc9963c1322ff8fd73f58a39962ca7a258a5520f58ada95f658718995e1))) (q (q (packedGroup 6 0x7998bc5a28cf9a40d689f060a341a26c61a87563438d0894a2044cdf30784f233748a71de88a68e76897182a199a23c86e2918aae403990a3efa88da24cdc61958e89a23c776a22c1828d3655f3c9990a3f2900e957643b1de88ae90e63bb293a3ba8f45e8318aa88178fde825bb435778f8355a21cb6a3346883384a045876ce128768e7d27cce1235aa63d21ec87a8248c661dd86ee3f1a32627c895198fe63e3a0687f80ba857a158689a1edfda78c68770d2894e376687313b868da1ad90a223a869a1bcf1a1a34abb2238ab9a1ad00e7894f7b3de8f517ebcb727eb68678968931a18e3b63e3685f9949781a16c9d20a18065a15cf823c1a185a14de22582684f19096099a0c64a9a0684b1929835040c3120988101a11c41a96268430c4834d0f9c5fe4b7409b0f98099a0fd0123c1a38da0ee0be5ea68371bb884e1ca6833093a38da0bc04e0a5682b84d8e39a09cae23136823420a09e9f55cf7303a62213184d273d681f23586c21fa60d3292a0d1a06c68e86b8335a05c31284e5267499923e1ab92558dde3761fa67479d19195a04c9e20cd680f1909fb30ae9fb1a02c4fa555680729881520cd68035a98182465676323887ed14ae7621a2427b14a823209e67ff18f85667ea67fb99497853dacf921a3427b09e8f699fdc4ea1a367f385f86959fbc1420cd67eb13b86959f9cc1e38c4feb1ab8fea8e046cb94b8161019c6ca7f3a52e95480653cacf2a0d267e37a88c862308a12285883625d8e7d9f7cc1a299814622283369f6cf0e3c58fb642aa3958e0c84e8e062fb1dda2fa1ec67d7267a7c59bcca569bc40cf1b089b67ca80ce1d75eab7aa8ddd63ee7d663e8b7e56d67d72dd8b7256867d313f818299167cf18592dd9f2c1be45a67339cc9ea61a267c72928ab19f0ca3a7a2878d9efe7be21c88964e967bf439886243b667b4ec93d221990f527ac5fe1a28f8640aa2e699e89ea7ed62e724fa2e59d8e7627ed675b37b84fe9d667bb185a1997d4df5224c67b784d83359ecd05e42863cb06087768f283359ebc4fe45b67ab8f0a7a79b88c959d8cf8624fa76137bcb722698ded9e8c4fa1a5679f4178f0d9e3c9929e362ff051a2fe871679b09992dd9e5c64a581678f0c4a13d4c3c5ea17f86164c34feb3faa78d9e4d1a617791cd9e3c992294891d5a6d6ba32196999e2cc0e345621b372a2197c9ca9e0b28dc67c9873e7a16787384a7831988e81170cd9a170677f0b280ea7a164df297a4dd9decd6e3538aed9ddc1824bd67732309e759dbc9c222d8ac59dadeaa378676713f86959d8d02a8b9675f2dca1c99d6cf861a5675727086f222d875d9d4cc0e38c56e318285f25b8674f26ca52e9c0674b2c88b0e1d6674713f96cd9d0c64a5945ea332188c27a88ac59cfe07639f673b3718e7d9cdc4b2731673336685ea378672f2c38bc59cac7760314f433e580723d0672713b96b93d9cb1e98d452f3d18f6614b4feb3f28fe99c8c64a61f671f02c82f98f0cad68f0671b2d18bc5856c99285652cf11ba6d143cd2ce02b90f19c5e05239b6357018a3559c4c60a17c96f19c3cb1e7b6670b016a4bd72bc112067423f08f853d6d6dd4e72b84ca6d667070fb83f20249f8d9c0e25a0b866ff0fd809217146df1d39fce1b766fb30887bf13c814a6cf47b71ed89e21ef66f7124847e2d39e31891c74a89166f3264a12937bd02a37b66ef17c9db59bac96225985c59b9cd2a38966e32b68aea35f66df19391c99b6cb724d7624b195a2499b5cada2ba8d799b4cb2e97f66cf16f85ce0b4853d9a2c4829a284919b2c2aa8fc66c737f98899b0cdc63a2495b2568a399afcd2e9a366bb2cb83d19adcb1e35e66b33848e59839d092814a0e58cde33612466af19586a51fec9621fe63378cd80f19aac44a11481e19a9c18261766a330a814a1ee669f21498c59a6c99e2ac901640aa0c68ba633f1d9a33e1d866970608fd1065c6f206563a7366a3a59a4c08203d668f2cb8d7d939c83e21186f22414c4b2c7a0329398c499a2c0820ff65132b6a5119a1cb722dd91459a0c6425e8667f96b94bd99ec68a7ed8f8299dca0291d6673002800e067666727088b68066027192a026642a052999666f13a86958e5ce3a279a395809c616809666b3068e31999c64a8a68a028794deb26b861637a4b972e58baa82a600b1298ada0f547276b69abe1339ac91bec96e244853e172409b1be8099031c90a2948ff9030e00a1c9400303080020314ddf377893a37b66631618d2e150665f19091c992dca5292d61c7298a1c5915c2ae91560f3266a0f196ac64696a65a3010a5a1894ca4289464d712ca4d5872c9ae872629326ba2917fbc3127fb665b37fa0410d6cb420d6649729ba49505bc11a05b6657049849d8c5c9968c54fe32a38fe10b8c9b20b864cf160a4cd20cca728a048237a69e7620888322d588e6325665317a9fb9993cc668508e69922c276922664b37f864a7fa66473ca834d990caaa223901a4178cdd98fcdc2) (packedGroup 6 0x8f2c276931501f40b86124074edf95c8ab5078e8ae078485b0c48146216a3c928cc0de0c2478f07286951b1cbfa1e342833b78f8d055c84a89440cf0568a3228688d694da81e760823a20581560338281056ca3228688d61b1815a1fa476b2738769a79c82632669e32cba191a32cafaa3269df8738b12a3d5ff3183826602c9ff13f5c1322fc8fd5a76e0663be69d706d82f1a03c312a0369d317aa029a73d4561ab9461a72c91214f412b04a81a1985e84e5085ebf2a7a6150b1c2c67af5c671319c65a09cad6a0947479b5a289021c7460218705a71c2ca0b08661936c7da31564d718c9da188fc266296a23d277c2ae91582623ba8eee3fd8f0627d89de0cc5f5f300a58239f5c872f38bca36d9f5d71cdc72936a4d673e5c737219cc212e9c71a70c14271b69bf17b9da1a6edda2731840a73969b733ca2c1a6cc16a29f9e05717c43a1089c5da6bc7da05a69ab11ca0d58a8c87e1aba2a131ecc7a8e769a72c49d7997ec5d67ee4e9b2968e99837c36a97e4e633efa052837894639869a336d85c5815c9a2815699f0b285c5a2dca66a2d699b30a9b710a7c29e0c269971758689a64e8621a363b724ea3b5a62cdfea6268c322aa8c1a1fcda2191a87da63c0960fd62c37f48e1e8d94b4b3df8b4a3c6a05224ea2c10bdc2ae17c82f5a62c5e680a6987777a983731a8db1309d2d8b5c8da3108a72396a2d628ba8d9878c64a39aa1e17ecc5d67ec697f25c89560c2686730f8aed4eadfcea19522f29a9fce9c0515336b8e8943ccb4e7bc4b172c5915202c80a648b4b1743c93a91b8cb161b8697b1e7871a1ae69771f79ed97c5c21e05a43fb7c583fa02489813cccf320ee6973005800e03d40ef005800e03b4aff2bf83b9a16c40a0ee5c7f9569c7e1d764bb0b6880e8a5ca360db50771929075840c5e692e5f2b23a89c22b140d326aa101008c9d27ca8022034875d824c65a0174fc33068a6637fa09282e8fc17fcdff292d5d8303889d229d86c294d88d6a16875e09f9f2a055a295706dc1a15585527605c1b70a854a7066967a59a33f8cf8905a5bdcc670e8552763696b6a6871e773696727389c624148471e18845a58c01a00781a1a57df0e2d681a63268c967e18ada82a5dfb32e8cc677e695b08e832564dca62299993589cc31289ca3d1a55ca0238e6953221814a842a57395c81dda53cafa1c7800272586b97efc99e2dc8aaa7ef8dd90f4cb1a0f4694b34b8539a51c06e00981b602e69432bd8b3a1c88cc22e1654b2be8f96787c6ba3e68f45770c92609d9af33fc8f160ca494b7709af11cdc93e25287350b5e54a78782d60db406726d8065a4fcf1642a9fa5a4ed0aa38d507b37f864a0c48f2a1a3894e41e69373efa0520d4693326b8616378692f20d883e1c0819d03ecd8a9868d7d020c08211680f972adc8272a841e7165dc3a4b9dc21329b71a4bc4d61339b316bcdcc26bc9dc1a4adf8e8f6692719e930e4d445b336885b1300cc02128688b09890758b1cfbe642a889842ca462218ab5205c23a0a448132438912362480f3718e8d0d4c81220389468b1434f0d4834e252894e27f8a02205a10a39c6923004800e1298aea14f68cb1c786b9629c1b2a3298a622598d5a47c6420aea91b0c48f29a45cdae8df691313f901e929690f0aaa471a27ca4e2ac66ff16f8ae636fa6fd2ebc26641d494319289411d4c7521fd4b9b2eb8b9a82a4943814990a250655f3ef990aa2749373c9a55e3f28936204690b2928ab58d0c1826428fbe895863e3a28c628d066839a0a67d931c98a93168bb262a8b992dc98e92d622f269a22d95dc90e95d62eb26ba2e9419ca66419664b292a64974fc54674f4d3b17c8d39202c86620264a30aba4a18e4c9a68e462a3263a2a12b4c9962b463ef371a3ed88fc99688f6007213a005228c03222847af21587ada41e8f20d163338cc8e89a40cd1a1f38d0da3fc77e30268fb15ba8f734b8d898b6c95e8b668f306096a13dacf6a4094bdb1198521012c04a2f649430d383522808941789c89278946f72e686f61d668ef09aa25198bcc3e34750af91d8f8141ed0ae3df4e6b642a05239a8e6e280a62d2d2c64a3df8f8e41ea0528278b4a25068eb37f85d680a5af31349af1a39c1ba2ad55a72ec8491454d15202a95a5a38c92ea385baf2c78d896aedaba0729bad56ad15e02a95a92dbcb6e001664f39b894699346ff1bf8839a37c0a6a3768e38a287f5a37c5ee0be68db2ca87e5895cfbe64281820d4834e252a2555b8c66227c4c6f5b89316177933d061c18631b8005065c8be0656897267a895a35cc2a1ee68d313f9645911e77e58c4b333018b329df86e1161e44616167179c5900da32e8ca482889a62a68cf1df8b5632565a70b2a5a5a32c8922239215a31ca4a7e968c31de883da2fde6e38e68bb290891da2dcc1e38e68b33079ddda2bc09e0c2644f1dea44d851ca9a85168ab21b81828d3cfbe6428a0227ea34d1b3c6ce24c6347060a345870c99e2aea1c240568a7)) (q (packedGroup 6 0x7f2a1c5715c3129fb46cf827a4a5112c03e8ea421300f811a084815d10dc0567c187de94ca3e1092c5660929ec9105df827a2441329d86cd101c4121019caa10584267224413104843610b843e73544137169c561129c61101c4061049d49acdca7e18d5f672fc9f65a8ccadaa8c5af7a8b9b366bd84ce6e26b330c8849dacbc0de8d6432f25d876904fca5a04f82720cb501f137901dacaca4e89068e329da8e142ee1d62728399077c1420774fc73f190ba8506b2736682ae3fd6b23160893189bc26689b61532658a5a3c78b8e8546b1f295a01d96cc64e368a5b278567f3179a7f284065df0389e852e0cafa2e04a47291a5dd81ce072a426b1b18fa3dd869cb7a869659b4048266966661b29da619aa8c26684060cf833901124dca4e0c4886e0608936957aaa1858ca4e8586b172dd9dd9422c61a4226b13318a891ac3e1ae9d96b0b7969691ac1c6167685db32dc9db1ac0dd2e75784ba7776aff93382e1abecaa60e864bb197a4b987bce36804a1edabdc65e7e182da8a56593050a5918dbe36e8f7678336ba781abcca72271a1bdabbc9c683867a3183a7a1abac312ab9e09a8666ae32639f79ab7ca262878981282ca0a2838b45ab6e5722ab63030cd81da0c3a301a85e52e8ea68fb26b860aa9d43d395483d19a8ca6e2b1631b0aaa319993c21a05a650f0548142496639b0528a5e8d4a61e40489fe3eca6a1875ca722b1508b293a1d62539089890cefa098a399815cb2ea3e5e3b34ba94a78ea6cd802c5628024157194865a18f837e05583860dd9642815960a4b9964e945a64e881cd5a592605729291725829652591889a368a241550e1c65a241570e181554ade0564ad80aa550605702980ae4bb4157590869e1a683760df865219681552e4e09ea42415718f917258296524b98da2815964e945964a355963e0998b92943953a58d8bba31081563474b93355963e293a50e58da0463869fc68818db22e49d7a4b9664f3be9016831aa9a578646f0de96418e0c2ae91b4fcb3f2a38182bc4fe191a64e82b687b1479b418acce12a1e50870989085850c6ee2188c66850a2b141fc0aa2dc889683d907e4209e9e7ddaa15752c40a7526ad736daad18decdb68de603b00383d51c4c2ae366a1ca1c4a29179cde728424e6b39aa039a03c5eaa036ad3271a3790d3c8720d3664f8148fbe319887299343530c49fb50d3c64a3198352060834d845c6168454fe30998fe18bbc6ee31981828bba3f1ab3c80a25489f68fc6acb17e826a866644b271a10e2398bb68168a6a25da449836c9aa8366323197a6c1034c18221986ee0aaa3220346ac72588e7dab0e5529326abf205800ea56631b26a80aa8c65c6f296a1615eeca62051831271b97b9aaec36a069644b1d6876a2caa4498afc97636aa2bda4adef6a4a40c326386ae21386ee0306ab7179a1b5aacc31241a434b0c4a38e7e6834979cde728716aaf0c4aa9f785aa9e3c75e5729f9e559e2ce3e318a789aaacdb22e48df5902cdb236a8d1e9028d19aa9e0960bc62f7010a2f5a32c032a32662f03783a58fbc6569b08c7e8fb5cdf2e9a62d733c9ba37d4b9b36b89ce2e68df510ddcde10d9ccd699dc5e6996aa30d1900e24f8aad90acdae454a42a3a062c336ba2c275e6a9f3c1a1c51a0c6ae801428386a82821a06a9b268a455aa5c9a2a37c2aea376a93299a889aa3c3f29748dc283e639f22ea39daa2cb1235e8ae62f46a8702b8a528a86a830298fa9857c3128576a7f2369e752ebca5a2eb6a7b298885988fc0aa88f6a770c482aa857674b9d28d1d86ee1ba79d6a732698809a9bc8e679d6a6b350a0757a8dea2321aa67285a365a98c6ee2776a5f2c38ce23136a5b2f98cea8a26a572f98cea314692fa4b81a5891c7d289140bf018aa1d00ac2ea00a80bda94c21e1f4816985bcb3a85b6a4f7bb8f9585bcb8685b9929a3ce8f25106a4b15e9c69a91cb2e6936a4303caa3f005815da8ec46683b5f6f0449f6d693c0466936a371e881ce4896a332ba8d89a8bc15205090e9a8ace529b88c59a89c1420549251a88caea3166a1f15ea4c9a04c1820c4814213a81de3b38ed28b18f06a046a1b0509b5da85c7360346117099a115a84c5fa927686f0c48a4ea1b4e6b1928e690d4cf2e4318f263f281823198351a83c9c222da45a8e762e3273a2e18fdc9ce36da3f5a82c08a06869f3a7ca4b5a81df228736a0336b8e128da8d3e37d8e5a2f98bb1a7fc3123ca868e2538f7e3e0a0523c1a18639969fb293814213a8edd248c26624869f7192a19d9c5e7163be69f33f78fbe8e061ff87f8e399a6cf1642a8e31937e806280a4dd903ca66098a699897ca5a854617f3f98a0289750871a5a17e0bb478f41c90824218f067dd8f9209885fa0ca878e0bb61d387483298cce40e8cc40670a38065a7bca5a099832da7acbc21da68af219a28d992c312992681f84d90419edd90a8f762670c4864a0cd8f02642a0528f7894e89964c79ed9fa592ac9a692a61b3138a1b1) (packedGroup 6 0xd181760e591fe060a0da6159e5e60b6963299a962882a2424dd69633878e1237e8a160dda962abe6b3b52da48a61a6afb299aa5f37e8e35a58d0a63c49fd652da48a8e3986a093ab49a08dfd269e63a7267a8228e966c30f4a9b993ecdae3878e122a7853aa7795a6a7263c3195a4258c2ccc6754620b37e9fd57d0e8923219e531958dc628d837e0b6a20a0dba9627945ec32599c2d78ecb1e2c48d0d6b4ce1e4549a7a7e0a605569ca3628589ba37d8b42696530f25d8e89344c01203d430327f83310b4d30e76841fb07e95e1091d16a13f95fd07ece1219e862e07e8d120c08dae3878e222898a9e0b4853a7948246771865e0e8aafa6b489c62d18aed0b4c67a3448dae78e82d26b4865e88242d378e8e1219e862e07e8d120c08dae3878e222898a162a795a60a689ba2bb8df67338b46a7882d20b682920e8839a003804e2b184ae08aa4d178ece1219e862e07e8d120c09d8708d95a572dcdae2719c2f2c48df56b4cdae2c4aaf9569dd8e7688f4b1539c3908dcdae3878e222898a9e0a689ba3578aee37d8b4690a836608d430336b8a262a789d65698f4a0c09d7a2d18b1282a4f4b3878e7aa72853a36b8e223848a1675e8b1203e8f4aa5b55a75699c2e3878e222898a9e2759d9a155854e72d9d862cb853a78e82ca7e38aed569ce1e08f9d86766854a9339cb5344d64a384867a18bab39174ce36429909e7dd902a8ba41fbad4ab46371863e19e8e1e3888a366b49f420b6836e17485c690983aa07f81fa7b195a5174c63ead18dc67d082da387ab4e174863ead19f420b68a360db9ad2ad4867a3878e122859ec27d4895e26c83aa08081fe2e5a3c28c28d122c7a0a98f0ce1e81d8b1e3475ec33848d81174eb467d082da18f8a360db9ad2ad48dc619e8e229b0a3c20ea81fe07e819a3258ad60fa8b4217484867b09e518f0eb52ad1863e3848e1e285a3c2360a3fb26c9f518f0e6c20b68a360db8dc638888220a65f4318fab466b4867aad483a20e69f42384a3c226c8d818f0c67aad4839a0e88a1618fab466b49f423848ac686f88c68f0863e8fea6c17d0ce223848a16ab589c69b08ac6733a4f96b4dad20d09f4194fc5fa7075ad3ad59ad27d0c67aad483a218f8e123878e22909867a18ba53e17d85fe17e92d5700c62e70e5ad3ad1863e28d82da0db9ad20e08dc6285aa5e794a962ad689c6ab7a6c22078ac56b4c63e28dab460b6836ead48e1219e862e3878e220ea9f4207f81eea97823e6fb9c0212d9ad1a97cdc6a976b57ad48262ad59281ad6cdc63878e129b3a3c27bc6b5718f8a36ad182da0db8dc6387aa369b36b53ad18dc618f8e123878a16ad4ab56ad28d81ad5ce1e18fab4637182ca3848e222898a9e275a6ce7ea9f8e2bb8d5ea776b530b2ab4f08f85c5ad2c9be7d4653f35fa68e2c79ca294f9d9d3d2cbb23d26b4758285d6384867a18b9da142bd0ae9d964772998dfa91d6b437ca8399acfcf4a2cb80f95f7ea7a5f76b3b17f9da1abecdf675e89c60e86a5f174aa3775fa6c1949cb269495d4317d84f67506a0b384964da72ce1e3888a262a782ca275a1ce2e6a2c22ec8b46a8169a7245a9c98b4c8aa1dea2d288563b71a2a02e8ed8f8d8f5c29a8f5697b394a289a16e85a13299b9a53c4d268069230f3800e7ab685b15e9a059efc41e7ae66232d683f60058c9d908c91290864071eaa36d2e1e8a22e1611b2d0a1198f8c71e8f8611b2448b0e9015f0333a8be63255d5b01b81be02e5d4f394a119745c912245856614f59a766982ea660495b25589593cec40e00b85560ba8f3aa164f7b2cfa48e3de8c7173ec4ba6c79f026b15cf77569b321319cf971ddcf698884b67455b2373d9d4d6bedafa13284d212d9c756bedae26be84b26c85ae312e84ce6b861fb806a1fa410611b2c78811806c98e84649d327480ea80658f763d888a220923163dd22622698f519cc67237d5def1c6aa3520aca9a25a882a28e47a39ef9dee1e89b9d9efc79e1ea9b91067c12606760df1a7a0de07f836a9ef83a69f8866da35c6629ce866da0ac01a007819d9efc69e9d3c1fe1475e47791866199eca6e29ca03119ccdb636b8671952c02607380b994cc26641d41df13c81dd5dad76a0ec95d1900c11207d8826a824b4b1928b498f8c032952636f00ca94d89bc98a89b42f726b82f58d1ca6689e62ff0d0aaf9030ca520304923265892148bc9b248b625f3719f5d802cb02a5e5f8336ba9a51bec9161be46bf2c286bd31acc6a80259372f9aa5d31ec99689747871e18c79020c0460204c6b158a9210b7ca4e64d409b0b78099061cc6a061487b2a388797c9c8728d15e838889e817c1e402a244b330188b317bdca5ea355e8b9efa6792aec28a7c946fb25c86f9035c99a2ae409b0358099752ca6a9d346bf00e86bd19dc6760ff80927bd5cd736c8b4e75e5ccf2b58ae636c8b9e7338d8972aca4e8db5c8b2989c8a27f89faa0aa1c5722ca6205187ba8bf8fb628090a238e5c632979c5b3c1a012)))) (q (q (q (packedGroup 6 0x3dbd4be481988a0c481422269061393c6a218982e60988f6d181c6a239344e71a88626139955e18192be0988e5618295863558f6f0a68e4f7039bde39484ce71346070e483760e2957e501913e293831205083363c190129589586355a48a55e44e718984e618183920dd838a5c394524688a4e0c481420cd8f06404a5625c58d565bb9709181c4e618186264c486a2395861a5c58d560a68f6e5c2460718984e6930838a0e5837e4c4970e514831268a970a355a7b65c544e71a886261398e4e0ec9c8218086064dd8d560a6a7f64da4e4f13986266bb8e4e0ec8e5618086061119376355829a4da8276691820a6af4e4f132813a1a88fd694e99ba66f8e4d6bbc4e613890de1808e55139c3920dd838a6bb84e6138911647d831229383363c28f063f9901295891fe355a3ca46144e76bb838a5e5813a13884e647e8c4294e5aef1a883b27245a2b26882aa099a1623c2a0c60bc84468665a1b6869aee10c9a29686c42e1119a196f4df8e2d18405154dbd26fe9bfe1549d356fec5561529bf96f4dc827059bd1a08c01e004815d9fdc2766f467b71868e559b0dd0212f9b41746dd721359b4171ee57626c89be0e759ef0509b413f5dafe72484b671e4e571a899ee72c9d5267c84b29b09d1a393ce563938fd5010c3060108291092e9a609247271c9a78373285569b09b2d9c1c16a6d766c376d84ce72c412f04b849d6fce4ce6fc65eb74f9d1a12c84ba12d9cb276da41e6d765c3117a0d5092c24a28e46e301586e1803dc0e74f85567b19c91249ddc22498b8e80391f5770c142770657313681d606f9ab994ec4da73284ce1329b9d8a9cad68a9424300682428f665231a89d7193ec09e86a6477ab1a705784c89a95c9e11917df8e7df63c32c487658c5cdc68c5639f36ba31707e8e818bccd9a37a62cf07e9fd939cc1fa9e0435720d883a31881760d58e718abc88a30687b90cbe05a2ed832d898c37e45c61b3050a1b188dc88288d62530ae9ca982cca4e9fba7f6a7e830e82c620b94d824e79760b305da0b187fc8868d482764048f0685c61d30e091717e0c9c69255cff79d963d1e2ca668268789723dafa7239cfe12f9b3d3eec1463c48fba8b3a1c57deca66222814630687ba8715f771a6805d7d0c50a9028df5797ca668985e5309d8e9a761de7a92d5ad32b5a5e93d0c0263d058072c684722f34bcb2c684722f255a7569968a2239671569c87622191791eec9fe280a1fe1ee5153180aa753eace1e388a0769484e3f3c0893e9ed4bb317c9da12e6c4a271c49f7002a2f1216c262180aa811e9dcb21539c9d1b3e9e2acf453b0fa85cd0f4c276098938d0bbc00e8ab423702aa1d107ec1fa58b82ee08d96450bbea0a29982ee0f483860e483969f8aaee14e86ce4379366216936114ec2ee0f48386578aa0a508853aaa443d30f496410bbc3d2a8295e229987a60b98262797860aa3e82ee52b837e1e982e6797a8fa299826218282ee52b865a28b91f627d8c868e7a3328c88e8a60981765e4897602a82f690e8ef660e8eda94e49f71e98a6609882e6797860aa3e82ee52b9e525e482f63bb8f060cf83290bbc9ae28583860e5a10e9f8911652794a602a8a8a21986ee3ea82ee27d89fe3baab263ef9476ac488051e9ca6628587a64dbab4e0e5a10e9f88312437935e4d9885aab89362a9f93691e9c39259043d3a8283d288296490f4c3d23878dae26e9fd237d46cf387a8224a343d3578aa0a0f4963e0988a6628b8dfa285a316917a8eeaac8ff23f9884a3c5909e0ca8e3e04e8c0e1e987f25289f425e143d337e9fd62998a2e28583d209d898a84aa2527de8ff23f9884a0c48f16427832a38f813a30387a61fc94a20dd93610f4ce1e61aa8224da423757881fa58b82360c4aa0a60183d20e4a3c21b3aa924cea22a91d8f1d1b3d8060f4853b18fa4250f4d64208daa0a92298060c483d214e915236b8a662a78b9a56998224daa0ce2aa453b38786561a6853a76143d33878e223848a1669e89d67e09ad293e8d8a2ec83d21a6a08d08dc6ce5909f761b398060e183928f0ab4e51d82621768236865c69a909423760182367075f7707e962d1b3ea0a29981fa37e86ce5269f760dc91e6226a0162ad5f77a828a6607ea2424d646cf7ddaa0a37e83760df8a6638da24242986ce4375f776018e1e3888e122859f7669e89d67e09ad23628bb2970869a9b094057ddea0a603ca66890928d601ea0a29981fa3878e1237e8a16a58980e5be8e36429909e3c49f763fb902a2499802865949aabe9fd66016afb5be980e3878e12285a3fa093837a8ba9359865d6fa6038a66a3e83128659359a58d5e2a828a663878e1237e8a16a58aafa0dd839261d94ae0c48e364298f123fb8926618a197865ab49abee9622998dfa7978e36429909e3c49f763fb902a249aafaad382628ba6b4f4dbab470e1928dabede5e2998e1e3848a16a3e83124db936a865a3f9797ca2e4dd9876098838652d83120aa904e3c08f0a642a0c6) (packedGroup 6 0x13c81426cf4fff2ee9f413dac4fe3da468781085e61a1487b8ad861685d90c50cbc8d20cb482b398882916ec9a621e45b716d85baa4a4e633b9ab2127be32627b8ffd38bcc6637f8a5e3068e624248e2d6bec9aa02ca1a56bbe5d65b6482b954a6b904aca6e851408f023896a28e882a04a5ae70b887d279d44436a69cc61109dd96b2db7a77784c674b4f4b3d29d8d6afc6f210d5a9f7b99eb92d9c95e2588b6569fdaca68882ea6cb5a5f7578c5f3179d2d10bc42e72c9c921119a5d10bda9e6a2842e69f5a9f10ea3e96a0cc2e94a5a6b2b38c71692dd2e9cd9d5d691c11a7da8dcf3738e594dad3624daa01a4d759b320da29e04c883961ae4ae0f358239608d0d5c2c2aa31e8fde1a9990aac6532f4cb8bb64c65063294a0193fddf5a3dbcc023964eeb2529f2e71c4e4f5c0970603096fd392ca8a9ca4c5f12d9b791c9ca2e3208fa5181dd06177dcf6177860612d9b71181dd2a177c4d212e9b1d139c9d6aaa9fc5125c9be6af41f707da9ad0cfe79a57d42f76be86050a8c6267dd84960cf82f60dd838a0a8971e5c294524688a5a7858312a7042a341882f60e283760e4833e1258626139a2327dd85de0a8986e481987e52f8276050a1fe2628f6e0aea2726129e569a942a37dd849618982f60dd85de0e283920cf864e52a94ae09d82a239345df5c7864e51442f70cf849618985de2a38da21c98e4a0ab8c5e193970a514890a09989960df8386468970e050832a3c08f0a3c18ff683190121ba82f60bca0daa37a3525c5809e5bf955e212a9e9317ce4a1c986260cf829a1a68c5e70882665c24c5f39286260cf829a125858a1398c5e1a68eea60882ea60b9a6a1649a8160bc046932582370485926f84eeb39286261a6833e0a68eea0ba9c413bac6261399a4a1a69a9d392c72618993111c9c6261a686a213984961628c5e0cf829a1c9936a09d8e4a7019d0660884d26b54e4b125833e18986a2139829a17787264da8276193928e0df90de05099b269184f261a93711c9c5da0989c29177c6260cf84967dd971e4df986e176a1b50cfc49618984e688c9f76355aafe6af89be26d833e5c7937e61f983617682620ab8a4e1c99e0a0df92050cfc6261399abe26d89be261a232abf8d561258e4a177936e098a4563ba8eee6428f06785832a52b837e0cf45df29385de4dd982e17682aeaa69e0a3ba91fe642837e78594b5177ca4e36885de7f0a561392dabe26d89be88caafe35593125bf970e5c5a49a0ab8a4e3929452782837e4685abf29eaac1692c04611683c5395c4d273c449796184e6189960a39584967b1a4ce7419a2a0509b1a6b1854e6c5449739581426928e521399ec618984e61a89d0612599ba1539b4a12e9b29692ce5613981429339a4713986a218999b212e8e527419ad9618d86212d84c670258636b284ba6b6506313986a21a6862668a9ec66919062933986276a854e7419b45691ddaa742854e6fc5a2b128849e2b6a039395e262189869a1398e565929a2a0e283965089642a4392e568ac6261a684e6395a23244291fe0c4a5024618a7aabf98560e759bf182919166edc766c859b37419ac961ac4e61a886266b781b2906805291a816a8ea8b1a005811a9519ba603c81be69258637019ad612ea41e70f585726faac1608c4e61a68e5276aa4ce70f854e764506312d84c63949d61395ce569709ec616f4e5736d8df67b18966a684e4b17c93120e483765c39e425144a9b12c84ca6c949279b09c91139c4e696147a72f98ce27d2460772386061359c65181dae61309b11154dc1a1e99bdd139c4e624986061548a9a0e28e4e3c19012293a5623924e4f8e3832a0509115392cd565924a9b1398d5659289261818552293a56239590121828f068e3928d1c9d37e62494be8e3a096a2545531818a4e24984e61a8824e0988d56154838a4a393760c4a562395a00e4048e5294e8f068284553139824e1818aa62498a7a1a886260e789be3928e521548e5694ea00d154c24ea08a57694b9eca0578552726811a12e84ce66c46071398a7a1a88626181824e0988e4e4db838a26f91f60cf89323928e521c9a82205aa5767b2a5361f48a9a6099bda219984d393c26224984e629e86a22a583920e590de3928e520509c7a9e0460718196420e492e5181c9261398a7a355860661d94b60e583120aa9bea47f832a3c08f0a642a0c68fca0da615a76e60b492713983760e18d562499876181936d249c6261398376355837e2498e4e39585561539afe727a8227b24e4f293832a3c190123bea5624dd49271398376355837e0509bea43786071828e55139c4e67dd8e4e181827661b936a0e483760e2986252a9186293831205083363c08f066429012785a562789978e61aa3f6608460718986060a683920dd838a418892661a986252a9186267957b050a3b9249c926ace9875418c6a21398626181829a0c184920e283760e48bc255e986252a918660883120508892266906155edffe60994ae263a815)) (q (packedGroup 6 0xa9e919d032c0ca0f28365139c7c61f58a390f2d08e36b867a07ea36631da91675e8cf23388ba213983c90afc01a0afa3d90f2c63a0f29c727e489490d9c0ca2f683663bc8fde8e7863eabb9ea2271a3722da870e4cb9322030931d0d9c67a3bc8fde0d9433f246833d0d9c1fa8d98c7e31d8c628e7aaee7a889c636b8a9e9129cb68dc8f6a33c8cee20c881233583820d9862e2608706002801605884ae1774cd74a192964a78cd64a64fdf3bc891a0a6826619e81fa8d9aaee7a889c6912a3722da8cee20c8e4e18ba53d3daccfa338aa668a04ef3271a121351c3420e84bdb2f6a39e351865e3a9c67a0e84d472f680ca351a39e18fa07a19e862e3a98ef280f93113bcd326175934d3a9c91a0a69c1e09da06a4c94d470998dae81693ae07ea3663218c62296a12a84e8fde3fc89fe3ef8ea6840978a5e4a63a5e04407101928e31e8b8e52b94ba404a7c52fec65e6c64bdb0328d5a5938d623518dae81693ae296a0768d98dfa5908753805a7c5166c5e617892bd101c98a26592a5032cef203284061668e3e8e7863e1c395fd166c37a19e9cb6351859a8f98dae2758df619e837a2f68e3e1668b4272d8c962f98bfa90a863ea7187523da8f02642a5cea104f6b0c495411d4c3122758a6e9a8884a1d48f02895969d1d4ca5a24683320cd824e04e87528d64e3f0de943d335c276a7c4bdb0e3918d101cef2032837a36b867a10181fa8e78e7e3358bda29c8662873a2ce7f18be618aa6b12f6c4fe06c8dae19e84068e7891a0de862e198a9c6873a9de1728bda7574cd73bc80ca101a39e18f8a2a0e3870e45a47571d5a9291c3c3121c34a2b0de89170e391091c3ce9a38fa13d091c246175a7ad188cae674d44070de8d46118840636b89d637d9cb60c4867a166a42a8f9863e9f49639101c37a1188d4636b89d637d9cb63568405167d4ee79694fd101c67a1668406511459b36b8e8a8d9a9ca19844072da89d636b840618fa6063a044630e39171101c4fe318868e3e29cf64178cda21288729a8a3e653d40cb03296450b5e0aa8d940cb032867a0e996420328ef2101846222684fe0b0898a2968ab24098ee240589d636b890a0b581e2148e03e577446380f9169101cef259080ca2628a5a2ac90128049172166889a356901a41789d636b867aa448f6a18f846214884060b08a9e6f4440713f8dae5e795661c38c629748cda2da8426101857a73444633bc80ca5908a5a45c8f6a18fa91216684fe35685460b9840211886223dd8f9a226898a2968ab2404a0123c18dae5e79f7a167870fa978e8d167c98a2968ab2406905e404a0122e3900e3ef8c623358cda3058d623519ffea2e8e368f982721ae870e27e88065e2459b0b0898a2968ab240589d636b890a0b5c58a2a18a9ea448f6a163859e166859618f89521baaade26089162448a2a15082d66705bd31739bd28c1a4ba2899f8e7bc5bd319782c22d69d7e0fd836e0258a2a7af446336b82c219785ce0fa84628c18e228214463275865e7ea853236b82c21738a9e35885667d1a3e68d6a77ea4a846267340cb5918ef2590837203284fb73ca48a57840cb356898a2968ab24098f924048f062758dae2a7891a78282ca764824e0c28a32032822254e84fa1a3863e7ea85ce159a0560fd99ce6f45e4313e9539782e616a1c5d938e3942173ce03e5064ef373c9d2a4b9867a0e68ef2197a4253bcc266265a42618f8ef25825d630c482aa7e7a3f173cdcf20e09d2974dcaea32543030c0880574ad2e689b96410cfc2760cf5d0b237a6a173ddcde3e04ef31798ef28404e3b8c78e3973cd422aac92e5737e01299a5cb399a9305727ca5a4ce97821ab8921040c5fa0405c9ba019f9a788508717e9085174ca6609885d1724c61626b9095723e76686b9f79720c8963f18c3a6be5c7b0d083996bec9ae02aa14d3ebdafa02c9efe3eb5c775adaaae586569750daa7a5a55c6735695e12facdae2c78be93f4c16a6de48ff93988fd36ae0123c1a4dd2cacdaa36248af06086ee2198fd11c9c8ae7958b2a1c95c43299a1ed70fca66a4f9c551fcc6521a946e334787e61b887f13eacfaa98f5c23a2da7b23905c1b300a365705ca66a2da1369fb5c137689eca3d2424b0b28d5a29f89d636d84e6aaaa37e386877e811824a0a7c5ca0a7801a0fd5c0f293a4a5702c14213aa8193dacf6a9294b332cc8b2a98d4d6f35b9e81701c8b21fb5bff038a6316fecd96a265bf38279e2535bcd4e35b8e122a78c4229fa1da98fa07625ba112791877ea3fab3228e42cf2a983420e941e31979faa27582c27b29f460b381760785beb13c8edd6f8cdfea744c3330ca8656f7c5fe1a5429f275aaaa8df829d6f6cf72827a17a2ac429f0fd9f7e002829d6e9df6a6924b932e490a56d1c8d27375b3f404a89d6cbc61a76840ef03ba1896c8e7ee280a8b51a1c64617989a21a1452f382841a14ba589279c1420ca46934098ee286c46871a18692279a8616c7c4f20509b2d6c6e21e8e75b13) (packedGroup 6 0x9c82cfab5a1ce2da958e60d984aaa1920509ceaee5e8984a5ee9205012c0ca036824a10186fa28c96c662589d624682ca5bb90123c1a38e093867a0b3a5de0c2804a089822202781b20c48a5a0cd813a09682724058c3a804900e642898a383867e8f7a8420ad810660d984a3a486aea0d8ec2063467fa12984a21d86ae76b867e7594e0f9d4a761148c2ca36da5a615c852128ce68261f831290d97a11bec0ca09294bd199c31255a97d647897ce4cca1c5148c9d628c83a5101c0da092867a101aaf20e844071019b1a1489fee4de4523296a531101c0ca036824a52f8666101aaee9128521199c0da0928666ab58405199c24a0328a5a52e94be199a01e4a2466709280ca80a94bd148ca5a14892ae4a6a1fa4a5452331e8fe6427904253b94167fc94fd13ec26676142c71929439092c0ca03684fa4eb915606c837a0b089d62a8891aaaa8d5a148824a36da1ce816a37e34f8b6a1999ffe093830a7df86fa17282c6344853d199ca5a1998276609983a2e0c146761466755897425d580ae8a8452303280da13e93ae5948d5a455837a2968522590898a80f9431148c0ca03684fa4eb867a1998d5a594837a32984022eea37e364852291b96ee779900e404a0522e38e6639ba8ba3838e0a2cd8b8150cd43255784f6a64543319196dd148c646148961d492c4f655651570dc8d5a0de82c22758aa2296891a550824a36da05a8dfa3be45596ee7ff901209d8b8e46ba01a46a515729691b64929232455827626386ae17d855a67985267f053af13e837a734536b13d9c1d4ccc4f68639c1d166cb8a942800113ec0da74a838216684fa87793324378146356931209d9d864d75333abb936113ec0da74a859a8778382abb891a0999332356aad60a68c7a3fc8f1613ea17247a9ff244f44fb099867a5c084fa55d5333036826687793324da8146aad9af2727536b47293ae47a5333877aaee47b97860aba23e60652bb3c28329166c0da74a8382abb80ca50c930a9128382166aad6abb89c636d8df62da92ba43f93ca4eeaa864b652bb296891a41090a63fb9369166eaee912aaee4cc9f8e4de8dfe6f492ba16693394ccde524cc5c1f21f80ae86a5433036aaee0329432ab59c1e9128c7a3f9909e410984660c9ff25625c1fab5aaee3da984a707814681ac2666bc8c7950cc0ca036943280aeab631e8fe642790425e75433abb8f6a09994326125333abba44a4cc5f4b051a81e0ca5333abba02a7d290fe4ee93320518276761dd860ca602b4f2ab1e4d152bb296a0b64d092ba1ab887e13d8fba85a5bd34369bd24335f8f4f293464b19e8337f9bd1794eaee2718a5a2ee8d6237daaaa7a09f4a43f93ba051898e1ab887e8f39e524f55f4b296a01e41093424298fee8065e834f2a01e4d15e53230a2bd707d2427fc916550cd432051832a3c2a0c63f994f692d97cd50cd1e24eb92413daeaee91244fb18a9c6a0ec9bd50cfdc1e61f40db59180da13e80ca7e38f6a356833e0e395e245c84fe7a094213dac8320cf838e3568a5a512919a581831209d83323c0990a84f893e263a3f259f88b65aa433f20c8a72271867aad0839a74288c63268d5a794891a0a6833e7148c6650c95f23da92f5794df4a0c49e523da96057e3c4fa7e3837a246829a19e833e18a9c3913ed64680a9f8e032a06a13e95fa50ea7267a0606b58196c6922944980add2a0b096425bb90124098f063e4837280a603b914960980ad172226a0b1803cdb6a675fdf368a4317f0dd361725f8f35680d9211c84623e5f7b0c4864a7025f7721c81de319a9363b35e534cd93ce79493bd7d2d2b254094f21eb95117d0c6ae7735543468920655091c97c8e9ce5165eff192a9fd036c0da5915ebb2638809036d64e7349b1a03684fe41e942241a837a4b940db03691717a8c2664c2473722584fe1a3a91a3e18c3a1cd5e831928276a7f5e4729ba2d1782c8aa3635d372609f8ea635cf7a47962941aca5a41aa17e31e5cd3032964e29696425bb90128049fa65945c1f80f960541dc5d676840db41d838e0365c0750585e25245bd3178a029036d64e03690760dc9fee52b9a0f5bb8a0b404a01241040db032989603290762758a5a246987e62296ee403901268383726428f0680494be78883128e397a20cd824e0b2a1ce04ea5de8d68a32089aa06036a66a2828b466128a228dd50bf0e0928d41dd0be6c692e6296826641d838250850bf6c6964e59192e637f8a5a09996425bb90123c18b8e804a1620ca89228d189fe04e86aa3038c1a42f963670196396c6c0ca59459c37c88df53dac3122658f69650dfde92d56eb92ca12906acda22a39e160ae81a9550c2764cb54f7265aaa14ebc2ae1798ad14d3cf1642aa6694a1d44ea6292854cbc5d6a1f53277359f7d1b4c6d21f9531f96085620bd52bf3088c1e6504fdf258897e28c4f6bab2a0963a64cd70c494b52f6c8aa88540cb03296492e8cdc6197a60d1f5ce8a3a1897e8a543cb17d85d650043675b996ea))) (q (q (packedGroup 6 0x19a962297e95fd19ac66a19fd62697e960119ac15a178a5fa58245e357b95de7609e22a1a95e916ce1ce0b28db626e890e7358b462d085ce287a8d516bd4725139e824ff415b293815916ad502520a8ea516459b19e8e710a1c286104452f3348ea241589fa82e434b0d29306a7d82aaa84977d0d2e64a4c282aa867aa129e5433f0078ea50c6cd6606143178e3834a3c1893e6cf414f1799fb9007c04a092801e0de81864b9867a359862e57885fa76840a30509b79001c9aa79d884a098a4a284089de0c683163bb8ef63698d9e3c19e9e0ca814e4198c2630487aa00180a21ca41e30988a66928a1022808e39007c04a09281e2007804a58f96420b7917216682c2593833e18fa0210cfc33e582852e58da9a27d1904294d90a66fc9631166d64e29392e689095e10cfc5361918a4e5c685d64cba9960cf824e3e3984694da09e411983114dca66807452f282a109078c04a092818607896510d9e10a79ca67640441e3007964214b81e22fe9609078c36645c8d66293a8d25829646226a4a64098ee2078452f359867a18b9076578440733d9dd50d9c67a0ea433f819a1090bec1468aba7dd007c38200783724b9401f012836600742533be9016831900e8148f722688da219185e60ab86860cf85b2810a71616b82fa094852d0d9d63e35596423be90128049042593435fa15a02e1a2894e24ea1810adc2624cb401f0e0801e594415b2208ab67379011007c04a092815a2a8804a19e82b62fe82de07ea39e8d988ca0dc835e31f801e3508d5e81d401f18b9a062a0961a28e86c6005801e0ff85367399d8e16a85925ab92fa92795f50b7cd6658f42b705682de36b818626e8d6607e82b60dc865e2038c6259096361018aa224382da26086ea3be900e3efa34a0d998863be90123c182da5c49852413819a8d843671788ef90adc15a0618d660b782b659096360d983724dc43670dc83650adc59a5908efa0ad85e34049cde593459b60e97863be9016831aa9a5c044074c083672208ab6404a01272c42b73be90168319622aa695fd056c382012815a0ad96510a7c29e4c2433f179a5050add63e0accd5e35981faa9aa365056c372012815a092cd5658f415b056930a012815a58f96c63be9012359824a0a7c2625c7424b7979895056c15a4b940cf29d8d5e26e890e1b0829e2bb80ce8a1415b0618d6605681fa7e18efa405a0c640489a20928262578424b8409e5e5e7415b0618d6607e82b27e1867a18b815a0cf9c39056c24e205961e05682490acc18635981fa7e1818635982b20ad833f098970d0adc67a70042b32a8818629d890e35981fa28e877e35789ba093961e350892e2bb824a0a7c8d61bd424b9c9a7f226a9825061c04a58f40db7ba8c4d032ca5a650404b59280da092840601280ca06182b2192870e0ac838eabb829e877883223082b68738b6a39342b787783660c48a5a3689e220ae8f1e3c183360ad814646842b75ce91ae7ae97510a7c2b20e3aaee296891a0ad829e0cf42b70e3aaee29682b5148c7720d5c8c20d5433f46796f25b9814689942b70c49e223c78f2e3c190c60cda65a5d6814647042b30e3aaee0ac82b6877827644594a22e0949d0adc2b2246829e0e3aaee0ad82760e3aaeeac794fe44b8146761a44a53b42b709d94925209f4a44442b30e3aaee246910e51681460aca1de20c94567c8884a230898e8f3945d0acca5a246946e807944e0a7ead6a77829d061c0ca012824a0368a5a0cf831219285221668e6a5bb9fea90d900e4048e0a64289422e3a3de0ad82b292296de36da05a5bfa8ba80686b61aa86b25c081867959705166c33e192870e5c34523148a64a9229719148c64a1c39fee5db433f73c94ad08fcdb6275a5a634b823e0b3e62e87d429f275aaaa0b28db60a7427303888ee1da40cb012840609280da09caaee0e3a44a356833e032aad68738b6a7fb958a4809832aa19845032c0ca036824a101804a09c867a356833e0c4aaee912838e296891a19a85227fb82ce8ef867e1928312178aa9e4999da5148c0da09284060128272356833e1488d5aabba44a166467f47797ca8719e7a806459b296979e60c98467889fe6806452301280da092840609c8d5a0cf864a29684de88095650cfeaee912838e0cfaad68738b6a148941653f912eaa194ed148ca5a41090a63fb949e80694a10cfca5a0cf94b9137ead23649ff90cfe01e51d4273101804a09280ca19e82721488d5a0cf864a166867e2628a5a137a99119fdfee3569879166d58a012a64a55f433f092942109cc33e09280ca9a08d5a09c979e356831290d987909cc04a99282710cfc24a0cf8d5a52e433f19e824a0e9804a38a824a032a68219e866a10180da246833e54e9e8251d433f06c82e632984022ee850e037849218c9dbe6a3859a1c2871e3a79db90b3eaee5a34273880961d012c40609280da032804a09c833eabb838e91282cd09cd4be5e8a60a5c7404b356840603280da092804aabb838e91294be) (packedGroup 6 0x23095c24da9905053d5ca4da9915038eaee03380f691289c68de838e461968603883128718f0e3b6814e9f89695053d5ce4da9919038e1ce271a37a0e3918619e951a038940e81ea9b6518862e75040f7abb9686033838e46180f63979c7650d40f7033838e461aaee5a194365eeaa7a5f9a7e25f640cfabb89c619ea1baabc814e033a37a912943619280f5033c14e19ea1baabc80ce7fb96b1053c67a86e96b6271867a86ea1be285818636d814e0d2a3663a0824a18f83da4be424b31f8c76821418719ea1ba5ad814e19e89c686f8a1686e834aabb96869f8824a8d98c6231d8c7e821a44a0f292f9053c67a86e943503ddfee4f795ca64582aa93d860e79340cf52292a2a629515001c0d6007818600194220338d560539fee5b39fee3558db60b29e9a271829ea029efe878824e975838e1c080f50a7dfee192831229a838e9d19efe878a6460938c6297581760b8a1f69dfa8c27f3a259053c14e594424713f919903dca6a0b8830a7f3873e03d412b0488129033c01e03581865088a6a19e80ce3598d563508d5e0a796d28e781fa0919e76a35839a1b3862e08688de80c822a252429f0c4864a7fb93ea0d79775033c01e035818650883120338d66355829e19293060d796010a7cd56359867a5b6824679d839aa02822a18b9d5d091cd563598a6a2a5a39e07e824679dab42733a8d60e688de9c0aabe6964247004800e3558d6629a8a968e781fa733a8d60c99a59056ca62ab940cf00780d606180065088a963598d423579fee056829e7fb8a660c483323c590aa38da66a37e930a0c4969258185faa9d82c626a919a033967d056ce2a5088db619ea39e07e9e760e6863e39f862e237a0327778c1a4bcaa9257b414f3578d4236d82ca7a68a963598a6a24389c607e8e7e79da1ce868a3e63258742a4a841617240070358186007800605382460568d56621415b09196227888f2e4318d66996815a97e9779091c2460ad8d56589431b41e9cf50c0dfee47842b709182b67fb96290adc3123598dae8e781fa39f9e760e3863e45b84fe9f4a91a0a99e9a2079615091c2ba1908d66a469fba0e38245053d43e053941d078cf7e3e08fbe3c18301053c14e3559445053c15a3598e2a14d9472175814e0e3823d053ca6629a82fa9d990ae16a8f7e3e08f8628089fa3ef8f068049e5e30e833638c824e04e8c0e0b8a5361aa94f20538bda544414f22586ee8a3880606d8caa1cb4007035818600780060c68d56053962216681e297e9775078de223cb90c6190a65a4fbaa925de414f166867e0c4814e0789fee5bd85e25f5934e41341e30539fee5bd85e217e82aa85789aa79697cd053e20205385e1001c18635580d60618a6a271801e19e831a078952658892aa51a9e76ad0839a5399d0a23194fa5418a8a1bb8005078c31a06180d6007867a79d839a0ad85b207842b70ad85ae52441e34ac81e254d45b319e839a2719d0a8e7863e50794464a085e61a28f828049e5e99a826251645af23188ea23785ad0adc5b24ab82b651b45b3a3a9285078d47252588ea23794f216a89aa30681e116bd47e5218fc252043dba2295f50f2c312879a88a3c9973e3f2975d0d2ca3e2988ac687a9685092c6425e340d7035804a09240d700780d60cfc67a0e942c717eab0e41342732ed86c2820423f444913244ba8ea44340e34239519035c01e19e8186035833e0c682720b180e20d283ca08f8a4e2d2a64a192868a58085f655543cb7fb96c10d2c2720cf867a0d2823e29382ca0c489ba24383ca3c6868a58185f655643cb36d863e9e585ce5569d3617d99f10d2c33e5b140e30b1831a0389fee19f40e30078186035833e0c682c609c834a0f2962a2939e221759fa2642824e40380e22ac899a5d343cb7ee96290d2d7ee97e97710b1c01e06180d60c682c609c8db60b2833e26e867a18b866e08f834a766890e19e863e17393fa5069d3617d863a678434b50185f651442c7007831a06180d609c833e0b1801e0d2944a99f944629385ae37f83ca8ed434b29380de1438bba12383da512a5ae0d2a02252485d651b434b8ed868a37f8f7e3e39bda52442c7519948e547a8ea54842730cf82720d283120b19fee19293e25db835f0aa85fa7ed42c79c885b109cc33e0b1835e511a8c6429a09e09c435f29392b251ca24254d42c751992a6548826217e82c60d745e34cda5fa4d545b35dc93e6aa4996109ccefa4a040e30388bb68d782710cfc15a3a9a1ce3509fd1056c67a3598e71035c186007831a0cf9642508866a03596ce99296d1035c5e20358a4e5b6864a2d2868ea02a3f61a19679035cd5e87382ca26e867a992815a16c96926ff9d820c2967e09380d67979011178c6b219fa64a05685e297e96291acd62297e977a99297751a1c99a22380d672a90120a98f06a0cab2d19ac01e061831a0cf96425088a9e36b866a591964e0b289ba243815a1a1824eacb9d36173863e790a86d1a1e38e3c196364049d82035963119ad422)) (q (packedGroup 6 0xf699310d2c01e5df85fe0f2431b023837a008828e0e391960a79e76212831213f801e0c6864a7bf868e3ca824e3e1893e0b8902a1aaa41643085fe5d2431b007977e64985fe0d7429f0b29e76212801e26c95360a7828a0b8830a1aa874e48b94ee92590c23f1950d0a7c01e29a89b251b85fe090835e167428f0089e76023837a0e3828e0a784fe0c68a6600782fa0d288ce5a49be2520434b299801e0d285ea525947e3658dfe2dc89a687b429f007829e44c9be2444430317a85fe513429f99483010a3c01e0089e76212808e0de838e26c82ca0a3828a0b8830a1aa809e1d3922e925829e13f84127fb985e60d82ff06090c20bf44130a282e21aa8a66007942a430909e7e994490d2ca66104429f007834a44c911e44990c23f1428f299801e0089e76212808e0de838e26c829e0be84de7fb96929259e5a0a385fe581428f7fb835e0a39911137ca66023838e0de80220a782fa14d9e5a1374537299801e5a4945a37f85fe42b44df023838e0de8022007829e299941a17f84130d790ae37f94f10d7e75a007429f29a829e0d2dfee466429f299801e443913217f90967e989a6424911e814a76e8b7912509fe80e58940235938a66007808e0de838e008828a0b886aa09f82920be829e94da7fa528429f13f801e0b18b72225a3923e1a6161a3427f02380220a282e2007837a0e389b22438dd27af8aba8d7a3a2027917250896322dc87369ff9dd9008ca66023838e45c80220be9635008c08e07e8a6a26c8a9624382860a7834a94d86c2233827e008878278187e90d2c67a18b801e023837a37482c62dca3c677642c7007a85e527429f023838e0de917213f8a6600789b22438dc67af95e26f78f82797824e94d86ea13f8a6a37482e2ad286aa34ba99e18f868e3e08f868048c3a38d8a020a785fe8d796fe0278b72225872d0a7c68e3e1902a7aaa2e62dc8f2a5274293007916e994910904ac5ea17f919d023c08e59141232c4a719023c08e0489306299801e79d884a26c937e7fb90be43784fe0be9362796a4964d7834a4d94123023964e0078616048812a13f9c8e0d7969104ae1d2048801e14d829279d884a29a89b2374867a0e6ab42231822608a812a398a6f65639fee501412b0a79fee5c74123007861626c9d0a796a49604884fe9d9835e3e18dee60d4123007861648191ea0af91f1023c08e4c0808e5b3808e1048122007861660fa8d21a59c623e041230078616023867a10481b20e682c604a96227e58f86a348695023c1224c181221048a660be84de4bc801e19e81b20e6808e4ce8d9a17aa7663e08f8640aa0f6882935d023c9b20a08d7606c808d137ca660be84fe4d8801e4c485fe6f78f823e19e5e40a824e377a5369b6412b26c828235d808f29a8a962438dc619782da7a6808e74d8ba1048c12a593408f0b68dc62e89ee20fa876e82a8122023412b00786161049c8e58d801e185841213f86963e184162dc89b27e585360a4867a06c839a2a5890e374859a35d828213795725e08dc619782da2e89ee20faa92a1dba0aa04a459b26c8a9624381fa5b796fe8c18dc60b6a21a883a7a5104d6464b98412874964e007861616685aa0c482aaa139fb516aca6626b94a251d8c1a170459b007861637194220c482aa7ed963618f8c1a3129db514dc6162dda7a21058f85104d64659384124b944f79858689104c4de1049631137c01e185a5360939e5e3e0a7e9105d02a3774413007861637b8f869fa43db17f82410f2ca6a26c82425a4435f0078d9629986161a5887a3e08f86804902a89e8caa37a434b2dc8c663b5a2dd0b1c29257f42bf37b8fc50ade232abf429f51c945a38b945d0a4c01e18585d20988a02797878a41ca2e50a3c182299a7663dfa34e42b42830a38411092e52e6b9a8220a44243051888a298a7663e08f8e08fcf063eea30e0ca41878048e31053c2da371865e7e1a32228d8e22208836d03ddd0a0e640e326c890e29c8a963848dc67afa73a28e8b5609087060058325035c78294d86c2234827e00840cf384a73a35a8d4a8f9404b1f39ddd007d64a001c04a00780d62a589c600180ce038890e29a9e76359a10e23080f636d82ca8738756172aaaa0af9ec903dcd5679d88c2359838eabb814e03d864a7fb8186465864a0c4823eaa797dd08fd7d256f975a13d9fb1061cd5679d88c20e389c619e8bba19c81a6a009bc103dc14e3978d5e3508d5679d884a29aa10e359838eabb80f6061823e092864614d9c0653b941602b84f60a0424b298947e524940202b9fa613da3ae86a423fabb8d66355814e3978186298a5ae1379445061c5aa53f414f09289c608f818679d8a6a8438d660e3aaee0c4814e492866658186427ec424b79d8d660e389c6053919908fc18679d88c20e3aaeea45919a5a497baa9e97e1061de7635989c6512814f07ea36633ba37103dc23e36b81fa9cf40e3033838eabb89c646180f68dea44a03894aa7fb8312abb9686871aa7a3c38eda0538832) (packedGroup 6 0x60740e303d838e48180e2007808617f89b229a8242ac240e303d838e481801e08d808703d8a6a040838e0088086877815a9db9e5a46389b229a80222b1884a384831203d890e10596227af8dc61baa6965a7408703d8a6a040838e0d0802226c890e0568e122b180e2190808603d838e038824647e464326ca0e247e40e326c8a6a0088ac638480f60e3834224380e219080870219ebe9ce881e23e4643038824658884175ee983d091c0220d0867a5b840e30088e120d080f626c890e838a49609180e258842470078d9a78882ba614aa7260a415b03d838e466815a5a4988a040aa7a9dc96a9056c9b283896d1040c1e200785fe26c8a6a05682420408246796942d091c15a00785fe0d78245056c02203d815a0a2e1de38f415b0a2a772056428b06c80f6008867a0a2837a190841651280873848085105c0f60de8415190c8fa42e441700880f619e8e3e19889f251240e37af80e2a33a7390a2c9b2838815909fcc6633690523efa0528504247040942908dc5fe0d7967d078c0f60408915056d43e040c37a03dc0f635c802103dc67a29a8102ad080f605681e208d801e1858a6a0e089b257b824245a423709f815a57f41e34b7815b0408a6a19eab42007867229a838217f89b2056824245c415b0568262007867229a81020e085fe03d89b29db9c2a0bb89f61b29b5e0689bb247b84fe06d9085056c6720e080f60078a6a26c85fe4bc82424344103578866a0078246040a0265084103007815a091866a18580f609f802226c8a6a00182360a2a2b22b1867e21288c66068a621058e12098801e26b86169cea12e318863e04086461a294e225181e1105c67a198a61676a428b007815a091866a09886160a289ae831841686683e72dc94f10a2c0f65a48a620988f0a0a2833108dc67a0e6415b091866a098801e03d827e08d83e6056423708d824619a801e26b827e00889b229a8ac62318666588a12e18f810252c415b00789ae185952a5a4831205642470e0801e19a861619c80f61908246365917241f9631190c01e19c866a185827e00880068aca21219f864247a4247007861626c8a6a5a482424908b721058f860919bdd19cc27e591423719a8262007861603d827e59d918e619823519ad2de19c866a023928119ac27e008800619a930a8ac935e19fc01e17f9db119cd2de0e080f619a90d200785fe26c8a6a0d782424e8466b09f93010f9e02650f40f70f9867a26c80f50f9e1d2796827e00783e6185866a5c4835e5bf466b0f9878e00789ae185a2e613a90990f9c01e0f9827e4dc835e4d746670078d9a26b98521999829190c01e26b878e786a2e658884fe426427f0088d72007827e19046672a2aa61191c68a7a9a931190c67a26c8a6a2b1a1ba0e0a0e219091ee99381526d7464326c8a6a2b1a0e2993aa1918be2f648b460f26c8a6a94b81620bb9d4904ac12a9e445fb1349ae117dc1ee8ea45e736d9c2d0c7ccb60c745e310aa941112c6567ea41eb07a8449175c97e7b045d315ba6bd173e11600745c3296892116cc03280245af994801d16ae78e007459f818801d0a1c9be0a1459b015a24514dc8ba1e144df40b801d001cdd2001441326b87110f6c8868e643cb21ca2ed0d4ca5e9f6434f36ca2bd0d2c5f2379431b2c7aa290bfc84e92a42c7219a3190a4ca66715402359380220a4837a0b1402300896510a4c29259342d315fa5350a4c0220a492e50b1dfee50842935949c92007428b0c4944909fc5fe9f3414f2008f79008c0225934087a9ba7e226ca0e229a8a962439ebe9ce8c7e1c1800a005a702a56a7c1008c0229f8aa6e26ca0e229a801e021814e0de828a4ea828e87d863e09f82c60a489a617aa7310a4c29e51d427f29a89b2838aa6e0a293aa87d8291053c08600889b2838867a86e814e09f960a0b4824e00792e658d9f9605192b90b4c01e26ca0e279d867a86e814e09f960a17a8a6621282e20a386aa18f868a3e18f8e7e58fba4d8428f35d8fa909fde7623c9171021c01e0089e769f889b2838890e09f837a0a380860a4801e994829f584aa7a585429379d88f20a4408707e88f29f8867a3719ebe9ce862e3a081a631f8cf618f9bbe0219d5e27aa7ca6a6428f0089e7623c801e09f837a9f881a65068022a9b9e7623c801e09f837a19e890e26c828e0a483028388dd20a7824e0c19e5e6a29bb23e081be6f7429f29a82e2ad28ee634b85510a3c1fa23ca7e27afa73a18b81a631f8cf66ef80867579a9a06f910909fc1fa19ea1ba7e1862e0b4408f192801e17f9e2e0d48f8624f902a9054023591808e0de838e29a801e008828e0a782fe13f827e13f97f254d949217a864682ba76a54389a69db94ed0bfc01e49f912e477a03617aa80e7f7906e32e8ddd0a7c28e007802279d884a023837a0e389b20b2919613f829e0c6828a0b8830a1aa809e1d3922e92582fe0d398590bfd9260bf99590c6c08e0de8022007828e0e391960a79e7629a89b20c688ce9db834a0d39766))))) (q (packedGroup 4 0x7fb964d08dc9925ba408f023964d038c01e26482669ee408f023823611880e108dd64e04081b2023867a71e89ca5948236a34a7e2838963aa9e963508dc2420c4867a06c9c7a27282ca08d9636838823e591424316b960908fcc1e9a6829108dc01e264a13a0938a5a716a1c63b48f0a3c58fe642a891e38c830a1e7a4f9078c7828dd4103040964d033c26618580cd040c08e038837a50840f730c87e5038c5ce4b940cf7fd894e856408f008963d021c02202185aa58f408700785fe008808658f89922968276157855a0eb852628a85460a68551021c01e0089dc258f4023008808635c95e1021c08602381e200785fe03d802226c8a6a033828a0909e5a58d40cf00785fe033835e58c40cf007808617f80f626c8a6a0338ac60de884a528949e2988146269a41641c823e42040cf26ca0e2591408700785fe00880f604083120e380e208d80e20339e5a29aa76e26c8ac6212801e021810217fa7660908f7e0918dc68d09681091e5fa0a740cf00880e200780f6040838e0c485fe033823714a815b18fa12e99740cf0408a6a00880e226c8ac6007808697e8ca603d838e0c485fe9d982420d78f7e3e1990a40a815a23e80ce5f0415b17fa4968b9a3f2) (packedGroup 0 0x40c26603240cf29680ce007408f040808e)))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,127553),(7,61505),(8,59091521),(10,4758338403678032390),(16,24198325385),(18,14389937010796),(23,34291942078),(25,15146926041733),(32,13766353039497),(33,59015733),(35,66175553),(38,13837221043335),(40,49354769),(47,51739301),(48,7158254836297),(49,7516303142908367898),(50,5851509437460),(51,22315545),(52,2784589441151505),(53,4348978426831778436),(54,2328621563323759043738),(56,19252879048217),(57,3898442266683986577),(59,11565311007369),(61,2236405610511477347524),(62,4548158740055025812),(63,13766483845257),(64,5851509437465),(72,2291727934025726791830),(74,3465180458405622288),(75,8811378329097387),(76,104107),(79,19527746724357),(83,2021525393510518287),(85,50691743),(86,4602583170401713680),(89,27418237575),(90,53551245),(91,27425327757),(92,17487022118055),(97,109378156),(101,27835835019),(103,11772274744966),(105,27690344591),(106,4474473593466399),(107,58531461),(119,18706885255694),(120,2032968233055828383364),(122,37558921),(125,31864462989),(126,66975412),(132,28096404105),(141,4477021454379540),(143,16806854161),(146,1064565499112239218630797),(148,4475089783121945),(156,4494079534584142537),(158,1515113011153480196),(159,1173551973891833631280),(160,14872049183365),(161,28642194053),(163,17555868974261),(164,38150618641),(166,28501422229),(168,66421437),(172,34290918101),(173,30254917797),(175,4476745499316792),(177,3664613341934097),(179,2069933214331347481236),(180,14664815966901),(181,17556949290212),(183,65366612),(184,30254925972),(187,24199113355),(189,16241463478412),(190,8605125351953),(191,4263160801694220),(192,3284964589636448798),(197,13035388436),(198,17074293406388),(199,12885122160547343),(202,74459148),(203,17143550022280),(207,30106263617),(209,19657937923086),(210,4406375548743193),(211,8777914767220943),(212,10036150496434700),(213,153030935287376723230870273274902),(214,17074570515112),(217,8602977868305),(219,13078081645710),(242,1173406660298212387857),(244,7472301440264725),(246,8602976033297),(248,10351222039006729),(249,2346344944868723577374),(254,2273100658525699920039),(257,16593521304144),(260,1953810393606383202496025),(267,23665381417),(269,4277589541349825160),(272,15968194596905),(274,17549418652825),(293,17414663260825),(298,61429389),(311,92324417),(313,4511425017169654925),(317,22014701634104),(318,5851509436940),(328,153030935267832307669090030072854),(331,591340036789777664613958),(333,32408182473),(334,8671255282406038),(353,2328765853329610073236),(358,31327619725),(359,13036190773),(360,24444167719),(361,25279154316),(363,17067551),(364,22279761463817),(365,2051487105161052909223),(366,1173552150432034624022),(367,25549431974),(368,45656344601),(372,33887970981),(373,65391255),(375,16243075667084),(376,12673878489058825),(377,33480356023),(381,37558916),(382,11704359508529),(385,8316455280006309),(387,2079102966554844799117),(392,32677945038),(395,2079102966554844799113),(413,4439649310555860135),(416,850138490570293909512),(420,24268731863569),(431,22276404709925),(433,16451657373322),(435,8883121454928037),(436,4259470415702103173),(438,14595962014349),(439,2106899606564699736713),(440,1140271008813362411311280),(441,24469110335),(447,15902170780814),(457,17419779546829),(460,3970782149965271577),(465,17350657170132),(468,8606334629976),(472,15970888681608),(475,6695977263631492),(488,16245750536773),(489,34154076905),(491,3981685824983577),(493,11688643994617868),(494,2255606058820318732),(495,4257600133647079953),(501,17555460275854),(507,16245767637132),(508,13288140005535),(510,29175148198),(514,2649236575264828042257),(515,17557083487415),(516,33882744500),(517,12390349482628),(522,3970782161138700453),(524,34022474448),(525,16383207118022),(526,14321487285390),(527,16383207117966),(528,16383207115918),(529,1135567359184715451539598),(534,3240609874194961),(552,1034822491254899875849),(553,31998188233),(555,2356472129819516875793),(575,2217904611379554885774),(585,12117487982640),(588,15147331848340),(589,7572182285841),(594,16243075664012),(596,7588219999861902358),(598,17209454072986),(628,8177095811617433),(633,74459153),(635,307644377235611824921538073),(636,17557486938814),(637,24199113351),(641,7444245549811274778),(657,4477020381945421),(678,22853739045),(682,24204447889481),(683,24202299093072),(684,47270115416),(689,30256771280),(692,2995972839846422),(703,10281059184822788),(709,3826100923738925065),(714,8883606127749300),(716,1192327575945039760929428),(729,16386434642598),(731,276169693857170927993228292),(736,5851509434385),(737,5858627394517110824),(738,12674635349135400),(740,51169772112),(741,17557218513577),(742,16249252831396),(744,34273578143),(747,11424775705),(748,25264680473),(754,8742248285561509),(757,17074703667368),(762,8989365674040012),(768,128683),(769,51728549),(779,17418571602662),(780,16662522088653),(782,215881),(789,33885903564),(791,25277569073),(794,13012050987658),(795,3465180459479367737),(798,89172505),(800,16592452820682),(806,34154340046),(807,62740106),(808,17486887361703),(821,33327476763),(823,12956454057189393),(836,7048439057683078),(844,157473952957908227077595094135958),(845,25277581452),(846,7508385757163033),(849,30115180575),(859,8989433310576823),(864,33887987892),(867,16383207119558),(874,109378125),(883,8917893512255114),(907,4477020377488973),(908,99678828),(912,12956454058762257),(914,14680278366460442),(917,3212767081129333773),(925,1206236493492571726492822),(927,34291182830),(928,34291182782),(929,34291178686),(930,34290130110),(931,17557085609150),(932,27009172900868),(933,203559),(934,38140144154),(935,28506688165),(940,203529),(941,207625),(943,199439),(945,207631),(950,217873),(951,1750639121656978444),(952,221969),(953,27432946341),(954,31724757156),(956,17556950074037),(958,92324377),(959,266379987861218873837889553),(961,213789),(964,219933),(965,221981),(972,1025597568283200200196),(973,201509),(974,923365399136472928774),(975,10315903189158404),(976,1894047872303766025),(978,12943191208501),(981,199467),(985,2328765677407749621908),(986,33483506377),(987,17417760766123),(996,222017),(997,39487557129),(998,201541),(999,208709),(1001,34023001316),(1002,34288814270),(1003,534440513239983331750422),(1004,213837),(1005,217933),(1007,211791),(1011,5984022775561750540),(1012,27429773324),(1013,12117487982628),(1014,208721),(1015,16996433733777),(1016,4477021459884569),(1017,215893),(1018,4264879594445385),(1021,34014853291),(1022,7516303143849202714),(1023,8777499089666729),(1024,27022083017828),(1025,199535),(1026,208745),(1031,16265806377),(1032,8174891275718697),(1034,215929),(1035,92336737),(1038,203625),(1040,99679869),(1041,24202299085329),(1043,19533122515993),(1047,217969),(1048,45656349257),(1050,32811545),(1058,4265087353500180),(1059,17556950051481),(1068,7568867561991580686),(1069,16452047937679),(1070,8917135988440208),(1084,31316856463),(1108,4404100949360153),(1135,2291005488493576087561),(1175,8458432946446417),(1177,2328115997146575047184),(1197,13766483780105),(1199,8883531608547949),(1203,23799863945),(1219,34288012990),(1223,4313757767900684428),(1225,17133742142089),(1236,4474338760936452153),(1258,3970782161138690185),(1341,19252879060505),(1362,7259542597721640),(1374,6677608540177),(1376,28494080651),(1385,8458294955917905),(1386,2291005065728112996873),(1411,13218600484383),(1446,8988468931772494),(1466,4477017561016852),(1467,92324437),(1474,6803526719389209),(1489,33341662885),(1498,4331349333707374629),(1509,53551117),(1537,8460291861996197),(1539,5569592953170462),(1544,16593130184875),(1547,47270537),(1552,2217922979065431166094),(1557,15146920528537),(1560,8315626341815828),(1562,16111004111013),(1577,4331350711309991953),(1597,4042416641282449992),(1598,4330647020657496652),(1602,211743),(1610,20217226874383),(1613,33885641449),(1641,7436841672274457),(1644,14321487285419),(1646,16241463466040),(1647,8735627546997264),(1648,4494257107996086440),(1659,23659044881),(1667,17078469205),(1670,5779876015788556),(1674,47273637),(1681,17415604885133),(1682,25279157412),(1683,30648126089),(1684,2183725627356782640),(1687,25279157388),(1688,189281),(1689,3392558813812118054),(1690,12885191690865230),(1691,89455212),(1694,34290913433),(1695,3175751063730926092),(1696,4566174033268291772),(1703,1034911435143677485071),(1710,1921636923615767436297),(1711,2190125845790137326216),(1714,31724754060),(1716,32274501324),(1721,15490524457101),(1722,7754676515709577),(1723,8954175500116591),(1725,571597123830752214455984152),(1726,3027449751650240311825),(1732,8315625261029393),(1735,12113448038417),(1736,13389594532034577),(1739,25264673305),(1745,16592183595696),(1750,8315628489332792),(1752,8316593791113278),(1769,16311795140749),(1771,17349851064500),(1786,2039046248597822476),(1790,2292093698071089689),(1794,6330932278289),(1795,47274312209),(1796,12943459689525),(1797,8606338790417),(1798,34290916523),(1799,9575450418369041),(1800,4406445482745873),(1801,6672913543702),(1807,17078435345),(1808,4406446558597208),(1815,6626091412509193),(1817,66449972),(1818,47272101),(1819,38140130329),(1820,16243075667108),(1823,1996002546301737705101),(1824,2292093695650181649),(1825,581386830296207356271087766),(1826,8604451117585),(1829,166665),(1830,5300138294810),(1833,5857215541300956164),(1835,10877042236038),(1837,34290911969),(1842,16241461893156),(1850,16524545464485),(1854,2105997087206264809484),(1855,59088980),(1857,47270541),(1858,30255717009),(1861,55409331),(1862,16241455554597),(1863,16243074091148),(1869,4439367835573112470),(1871,23936920112),(1873,16524537583269),(1875,31865010868),(1878,4758337853920645636),(1880,3242395238148113),(1886,33484820633),(1887,32122162831),(1888,14664815948433),(1889,5851509434380),(1890,8316454875777169),(1892,38159303188),(1904,16262654481),(1915,3681984076846471689),(1918,16386940523057),(1919,30648912533),(1920,31588436629),(1921,8811378329066123),(1922,16385488820934),(1923,24202295128593),(1924,2039043217558871052),(1925,38419590687),(1927,10386271933336068),(1928,38403337759),(1929,47270105617),(1930,17418570550477),(1932,17074703682760),(1933,3805764098757132),(1934,32408980144),(1935,16265816629),(1937,4259435575464794824),(1938,24601498756),(1942,59087561),(1943,109378068),(1944,16383207117454),(1945,27836912270),(1946,30253355662),(1947,195425),(1948,13039318033),(1949,59091664),(1951,4406372983124492),(1953,13833189533832),(1954,4330717387260207640),(1955,16524812852395),(1956,22989052548),(1957,15489719176334),(1960,17475181259285),(1963,62215818),(1964,62215823),(1965,2291727826955402562696),(1967,8986886527348377),(1969,91813),(1970,47277714),(1971,47277717),(1972,32125834919),(1973,30780772519),(1974,16524543891627),(1975,23801450149),(1977,10387094950400016),(1978,8354875116201114),(1979,199463),(1980,30914203279),(1981,11689812225725452),(1982,8847524773337740),(1984,16455824940209),(1985,17554122572471),(1986,17349582640293),(1987,32125832847),(1988,17349583166180),(1989,28105073293),(1990,16455825723560),(1991,26488154770),(1993,6026880575145262609),(1994,30256763537),(1995,87693),(1996,12389946041485),(1997,31860030132),(1998,4511953607518925965),(1999,2310120247042841580676),(2000,13494272694857),(2001,91797),(2003,31319215759),(2004,2328765853883132373140),(2005,17002741966984),(2006,121515),(2007,66972843),(2008,33885115596),(2009,31863175851),(2010,62215821),(2011,23794096772),(2012,8742248823245992),(2013,8742560866830),(2014,8739738631697),(2015,30914203273),(2016,33479302861),(2017,34291150495),(2018,17487022116011),(2020,62740109),(2022,147229),(2023,38544618516),(2025,51036093020),(2026,17549015999641),(2027,6633563740602405424),(2031,4265433113081929),(2032,2272956331815449743510),(2033,34022479078),(2034,51035551771),(2035,15147331818117),(2037,16809259617),(2038,34291176167),(2040,21247108239),(2042,2292127782252592666),(2048,99926613),(2049,850138279326084241416),(2051,17136699139225),(2052,213885),(2053,47411688540),(2060,8882986581084364),(2061,55465242143),(2062,6412296136994847),(2063,25471541),(2065,17419645328060),(2066,11416646161),(2067,8777501774025392),(2068,211839),(2069,33878533797),(2070,33484825289),(2071,14042972367501),(2074,22295052),(2075,57603535892),(2076,38553305680),(2077,17556010557156),(2079,17349850015924),(2081,33481673909),(2082,33476931177),(2083,25279678517),(2084,34291942047),(2086,37739312148),(2087,220001),(2089,17349582640361),(2090,34291436772),(2092,2956600745606344901137),(2095,8744165195290),(2096,33485083876),(2097,215833),(2098,14321488071822),(2099,24274766410777),(2100,4404720629986329),(2101,31320002725),(2102,9856644067895313),(2103,50160271),(2104,32405565645),(2105,26199199084063),(2106,5912916810046411272),(2107,8460291593556135),(2108,6777679272678298168),(2110,34291969262),(2111,19257716141593),(2113,34291969214),(2115,32405567689),(2118,32140284627),(2119,8744182528062),(2120,17556950069429),(2121,8606197232665),(2123,34291940535),(2124,11423202841),(2129,8811239547181722),(2130,26759229106),(2132,75278873),(2133,17078481505),(2137,16593392079502),(2139,2021313873753165327),(2145,74511892),(2146,19364385929),(2148,30645766805),(2149,17556945863357),(2151,13035388441),(2152,4494256488447059094),(2158,8494924194462872),(2159,4349401671831469208),(2160,8330248753720),(2161,38138033169),(2162,25854790888985),(2165,34016178384),(2166,17557488263861),(2167,34020377289),(2168,8742154559519),(2171,2256100638001772632),(2172,23381431069209),(2173,14868009003144),(2176,17078447647),(2177,66415224),(2179,8670227180917398),(2180,34291936927),(2184,34291942071),(2185,47802021),(2186,19662106279450),(2187,910663148649232209188790345),(2188,51734693),(2189,6633704478092608077),(2190,1996002440403960554632),(2194,34291155639),(2195,32125832838),(2196,3418942160268831),(2199,66940587),(2200,50675216),(2202,997712443228690065420),(2203,25471513),(2205,6677608541198),(2206,26130479634524),(2207,38394409486),(2208,33479309520),(2210,33885903594),(2212,19257708261896),(2214,26267917808190),(2215,62740111),(2217,33887997652),(2218,8883536470059208),(2220,8989434259296968),(2221,26267918594670),(2222,8744182508057),(2224,17556950080665),(2225,7442766772962079761),(2226,20036262538),(2229,8918237787036348),(2230,65392839),(2232,17142341011592),(2234,13248581613138452),(2236,13237652937797145),(2237,7049264363806857),(2238,5137346045616097292),(2239,25809699359),(2240,687956104534710268893337608),(2242,12109823136312),(2244,34273584287),(2245,34275421876),(2248,34288004767),(2250,15695473642125),(2251,16524813914830),(2252,17555464748174),(2253,2143431396337335214212),(2254,16524814698700),(2255,1135511821040745456935048),(2259,14539608926469646),(2261,28507736741),(2265,34291184366),(2266,34291970798),(2267,1894190602793263113),(2268,34290913496),(2269,2032968233056112547972),(2270,17143552896681),(2272,13033564697),(2273,28506688141),(2274,17557085610703),(2275,38143278612),(2277,3510866559790546459148),(2279,34290891956),(2281,8606200393269),(2282,19364911748),(2284,17281935067316),(2286,6677608540172),(2287,28507738309),(2288,8072091645085832),(2291,1588263248643524620),(2292,19529358649356),(2293,7472030343539253),(2295,38402539030),(2296,7225763712521),(2297,17556010027215),(2299,17555872907959),(2300,10068163423644689),(2301,33472999081),(2302,2328765854227266627732),(2303,1807455655721070311553112),(2304,16452050296461),(2305,1007241494334344796681),(2306,8777914768269488),(2307,8606200392217),(2308,60118669),(2310,30648912525),(2311,31856872077),(2312,32139498195),(2313,34290909886),(2314,17556947978430),(2315,17557489042113),(2317,3418733584072218),(2318,17555867409094),(2319,32140284639),(2320,16587347818665),(2321,12598387222600),(2323,16593392081550),(2326,30255718603),(2327,4006810747158736009),(2328,17349582608037),(2329,13288409748113),(2330,22183746186),(2332,8328089711126),(2333,2356471858189852823719),(2334,8738796486169),(2335,20218434833926),(2336,7047339142091398),(2337,4348694951190141064),(2339,20218434833935),(2340,33483494071),(2341,30255718093),(2351,31856872068),(2353,8744174892044),(2354,47270532),(2355,84629),(2356,12942928595084),(2357,66158648),(2358,17349582627469),(2360,12942927009930),(2362,7930867334583430),(2363,2649236786990756434454),(2364,9859949053882897),(2365,38402539033),(2367,17557085586079),(2368,16262654490),(2370,185097),(2371,17482165320717),(2372,33347709108),(2373,16265801241),(2374,8847524773337796),(2375,47270115353),(2376,16243750131760),(2377,8354456611933320),(2381,28642218644),(2382,31718447153),(2384,14961138230927408),(2386,4758656093816885766),(2387,16524812864206),(2389,6489131755068493864),(2390,14045251968653),(2391,14538715573272081),(2393,38138033172),(2394,31856873637),(2395,12942121703480),(2396,7328126363509257),(2397,4511425705306038413),(2398,6489096157701104168),(2399,32124522121),(2400,122539),(2401,34007775796),(2402,20218434833929),(2403,8812546831262891),(2404,47402988561),(2405,31853726349),(2406,47401153036),(2407,4511425704483954829),(2408,11564908352134),(2410,13215379258935),(2412,8743776972319),(2413,31316856454),(2414,31316856457),(2415,24471752329),(2417,44912805),(2418,7261196034015247),(2420,32125833383),(2422,16036109831814),(2424,16448426692230),(2425,13692083013161990),(2426,6345442709762101),(2427,30645766793),(2428,61164169),(2429,31320527015),(2431,30645766797),(2432,31319214733),(2433,17281132122852),(2436,74488340),(2437,24469078591),(2438,17139791923348),(2439,6677218735116),(2440,32122949799),(2441,11427670554),(2442,8777495992421512),(2446,11759152459977801),(2448,2039434103625912880),(2449,2291251243922446),(2451,54892685),(2453,87695),(2456,6627193233942674),(2457,15973171958408),(2459,42966741009),(2460,21244223109),(2462,8460705125745373),(2465,3608800588281991696),(2466,8178604278108836),(2467,17350657665189),(2468,7048441742037636),(2470,74775148),(2471,2217327018047162325568),(2472,30255718605),(2474,4903616258867733006),(2475,17549419966128),(2476,17557485631676),(2477,17350657694420),(2481,17486992176752),(2482,10068163423646225),(2483,8672011196655782),(2484,44124813),(2485,33887999700),(2487,6413468386999824),(2488,33887999668),(2489,34157491946),(2490,29175148210),(2491,16234065194521),(2492,23381431069204),(2493,4476028847214905480),(2494,8315625261013521),(2495,16724382278824),(2497,27418193932),(2498,31856872085),(2499,32274487467),(2500,4546044366290186777),(2502,1173364702432691474763926),(2503,5047132831447527958),(2507,8742248823246024),(2510,34291178679),(2512,34108374559),(2514,2227020073428786187440),(2515,32262677135),(2517,15489718126728),(2519,13237654147853849),(2523,30256766665),(2525,7258430177813007),(2526,34018544821),(2527,13837221048980),(2529,8989433978252446),(2530,3509230174506431602268),(2535,189213),(2538,8883536471628980),(2543,20217631886863),(2549,47277470305),(2552,34288812751),(2553,99678833),(2554,42979328568),(2555,38141965329),(2560,8880637338467855),(2561,74488346),(2564,5508178394641),(2566,3241437332255756),(2567,74776189),(2568,38609037),(2569,33885903591),(2570,21245010063),(2571,14588969297037),(2572,38156943903),(2574,965136933034027873484314),(2575,47404301844),(2576,38402539022),(2577,20218437193225),(2580,38434013727),(2582,28367413773),(2588,42979328574),(2589,3473144268298783309338),(2590,8457462804930572),(2592,17557486934716),(2593,12963875762264144),(2595,1750498319345136657),(2596,34288009911),(2598,2183901753897931289),(2600,185157),(2601,2291727934577092434574),(2602,14539611208171025),(2603,11757019067589134),(2604,31724730993),(2605,51035567217),(2607,24274784540764),(2608,16385488820878),(2609,51036093025),(2610,22279223282185),(2613,17211863432862),(2614,25277553189),(2616,2328621456737564174988),(2617,12391577117007373),(2620,8739901728104975),(2621,17347965446323),(2622,8606188846617),(2624,8495820101225136),(2625,2642359229601972497425),(2626,47277458000),(2629,17556950045337),(2631,8738594847),(2632,16317162541221),(2633,8738255421866553),(2635,4294759097229713034),(2638,58014889052),(2641,9293627406424585),(2642,47802547),(2643,16246165758477),(2644,6676136600078),(2645,26130206734363),(2646,21247109770),(2647,8460700948963471),(2649,1178087050759530154631304),(2650,13494286078537),(2651,12943195449397),(2652,13766481745545),(2653,8460566470678157),(2654,32274502845),(2655,28360124552),(2656,25277581421),(2657,31724754084),(2662,8316449897880076),(2666,31320007333),(2667,31864463501),(2668,4566454199868529291),(2670,25276532777),(2671,25247371801),(2672,38544618513),(2677,2584130318511991168525),(2678,6674529677337),(2681,17487022105231),(2682,8775229331034760),(2683,19527746728460),(2688,4602590406790707369),(2691,32002907849),(2693,7755433892716173),(2695,49629828),(2696,17349985290444),(2697,17069848457229),(2699,14039212109837),(2700,33884580020),(2701,8985096189202063),(2702,8460291593560743),(2703,19364384388),(2704,7047339142615684),(2705,46484105),(2706,49631397),(2707,52238241289),(2708,28103238285),(2709,16455824414897),(2710,33885641393),(2718,10623401489),(2719,32405564109),(2722,8883535525023912),(2723,17557471449255),(2725,9858297366852113),(2727,4473714045105169),(2729,10033596720490504),(2730,33483509464),(2731,8737722744337),(2732,22298137),(2734,27698995343),(2736,15147331840165),(2739,1018473647945519507741355025),(2740,17144230560425),(2741,17143555255977),(2742,896327513966534466572),(2746,3243017070457364),(2747,33483506381),(2749,34273574542),(2751,30254925989),(2752,31724757162),(2753,25264685593),(2757,15968183312937),(2760,7755433906367141),(2762,16802671129),(2765,29715954356),(2768,7931629033045144),(2769,15487826148376),(2770,2328765853882721055380)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s28635,get4 s28635 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s28635 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (packedGroup 6 0x18e86fa0e383420c4863a1be85fe31580061c382b673093164e693861a1a5661559d9d17fc0060e3a1ba4c5939a17f938d1bec0061c18711184c006184838e4ba4613182800647984eaabb83120018dfe7059809182c01e0e3863a1be8d8200789ca9a8863a0ad82861829cc60509b7a1f6815e777811aa36460b0c48006486921e82f8612182471305a86f63159b721c3c70e3078c2262f470f6398c2a62e4707abb86fb05a86f66de46b71ad801d1bdc006050815248346cb252a70e93446b70de80211accc2a6e7469730a9e351a3c31206081de3b38ed28b18f06278a7ed1a2c2a217a468730aa69919cc6725b1467f9339cc519cc0e20e4937d0d4c3521eea56519bdf9e89f466b20c8a720c483420019316355ab420e6938e0f4938223780ca4e146670e391a5192c0060e391e5191d6fa0c48006191963d14ac52a48246479409665190e2025b744f717f84f5185cb7288b461329a8a66094863e41084fe429824e81b460b4cf838e47345ffa078e9917acd560c8435f0b9835d173c60a76845af16b914202c920916bc0aa02995910afc8ce22a920a0af921116ac5da768435f0d7963d167c2662e0453b21889aa3688539157c006597455b00191e5154c85638b453b31986ee27b453370ea2f66a6452b2438a961c28b720489dd9149e5024e344ff0b2ab4a36f8d2e17144f794093f113bc9a62dc9c4113ac00660444df00195e5118c0065994413001962d0ebc00660243238f5963d094ca6684740e3001966d008c006509401f4ba800700880060b9867a0e883ae03882520c8a212001801e185867a9354323001801e18584de4098f929fa96460c880060078616a76863e58284de405a0c600194f627c963d0c8c006007861613790263e4869613a91729fa960a591867a18c84de001801e405a0c640a90124038a8653da2f28a4964e58f8daa58d8d3a2389632104872267e425313790263e490123c18a4e1518006007861619e901e9faa9da1a5863e13682520b6953a9358d4e105832230b96450c8c00600786160b9802219e84620c383220cd849e04e99b9118c36e0eaa65607b99b9105cdca14e4253001965209496090ebc67a18a801eac180050d7c29a0cfc26670e430390395e10a7e26e58f400703884de406905e4048f06007829e4b9867a0d7831211880060cf9d920938fde0c0863e985864a9df965258c84fe3848e8e35b8c6259184ee7eb4303038852613790263e4a87259142cf9fb9171001c462100835e0c4830203884de4048f06293829e4b98022001867a764833609384169df82ce0cf81b203786322cc83ae6a69dce1d1a2aa777a40677643af001829e00780e20d7867a18c84f64b984de0c084620cf8416405902a403990a143852618f9faa17483ad149c33e118850e038835e4b980de13790123c18a4e0c4833604e900e642a84205da48613fe80658d44f719e866e9d09dc50ebc0de1248dc613d863e7ea85320eb44f72da8312267a8750cfc29e008833d118c01e038901e54e441703884de403990aa14835d0ebcb962eaa0763a34303578835e0c080e2167863e192a316594435f0a794210b3c9be0b3430303884de403990a0c09e225b780e20a7a616167430303884de4098f92007829e0c084f50b0c1825a6429f4b980e20d7801e0a785ea18484de4098f924048f060b0953a582814282c832a224824e911435f0dc91710a7c4de4098f920dca66e45c427f05a8a7695d41e300381e1038c02259040cf37fa8b5021c7aa777402300880860e392e5023d3421ab9345008c022033963e2968312099a09a038408703383120088086192829e4618a5a02384ee991a1e2a0681763188c665e5a8c247c408f008829e4618a5a03383120d0808e19e91fa877815a09f90ba47a979647b91f221286ae8be83350a7c0ce021802258f8a5a7de428b2968a625a1427f23090b9056c8da42e4087023828a384829e9ce8c62033834219e90ba212827e0568086329802258f8a5a0c4851e89784eea1c9d02a068f8a131a5410a7c0ce16b827e45b428b481827f033808e594802258f8a5a0c4827e84b863e702427f02184fe033a91e5824087023827e0a28e120a7a73a4638c620338342023867a42e80224618086007a1de9f888da31f8c769de91aa46c8fea46b429f47e80ce0d0808e19e90ba2128022461a1de9f888da9e18d920c4829e4769c9a491429f296801e264890a0c4829ea0181521dd8f023c3990a3ed9e221ec86ae474429f2a491d64899e220aea4ed0a2d20609fc27e0a280ce0d0808e19e90ba2128e129ce8dc60a7835e05a851e13a8142a04998a0e68ac25a7881e7af435f21280ce22aa8125a7429f023a1de9f88c7e31d88da9de808e38480ce0c480860a7aa7a57c429f5d488ae5ce428b5b480ce0d0808e19e90ba23088da5a4aa7a617427f0338342023867a42e884a13aa812a4796222309789033d4220de80cd09dc862091cb7209f424377a86da6e440cf008963e03392e5) (packedGroup 6 0x2c18bde1e4a47e3d186be77385561f48cae77546bf3e68b3e00e86be4008f322468d22151a07d1b2c612155c7d21b29dd60539bbd152cf321519da215285567639ece70e46cb0159f6d184da9a1849dcd1a2c1ea6ef46877e4ab01162c1d61e487de9659dce100871a1629dda8db9da20baa4ce70e458b00c84021179da2739807202e8eaa3ab9eee3e686ba2b283e216285928899d8d184e96aa32a8a2184467f8d58d7288c416f2c9aa56778816e014a5969809f1674b9f6e10084567769dd62f89bbe7398cb605346737ac8c5d109dce61099da119ac45276846671089da1111c44676846473339a9d18eda9a773a96a00c8afa756a50a95e461332aa55517fcb26693410b042810617f9d2d182cb228ca46037daa59669245ff7ac9bbd17ac8267a3408777380866de45cf45e80b244d453f0a683d270e453312f9b7914aca5e89e44ef5318c1a53543b70508152495435f2b78aea313433b0018a6229998bd09de83a62f412b296a6f23fc8fe63c5909e7f28339013ca66931404b012804e13d812a0d783b257e404b013824a13d812a0b9804a093829a0bba2ca6de8142054853e46d91c646ba70a3109e767969cc646e88aa14c91aa1328d5646c827646f404b0d7804a46d81426de816a94d8529013c24a13d812a0b9826270e829a0bb8a7a0ed84ee013a4ca69185ab0859a4913bdb7a13b853f77784d619f43b70b9826270e829a0bba2ca6de81420ed85ea173926913be70a73184be18043b76de82b618243236d49ca21359d9d092c322092812a13d835e0ed839657e43b70b983b646d81426de816a14a84ee94d452b46d82e65d080aa6a6852700faa410edde760ad9cc601282ee8b29b7a050815213584be46b9dde74b88da0cfcbf28a2404b0ad9cc679d82e20129b7a6b98169012c14205484d601291ad092c32213d812a0b980065cb824a0ec829a0cf97290ecc2b614f424b0b98006469852a0509c3a6de826605a972a29b82490c8c4f66819a0a04a82e60989c3a0a685fe16a83220ed85260ec9d5e1849cc616984ce817804e7778a76357881603643b30bb829a6819a0a141863a20583c673183b25da8d5e24a95d630780da777452704a82e613d826270e85fe149987918ec04e016860a6de43b70c881b216a812a0b984f60989c3a0a68ca61449d5e1849cc616983b6133a05e777879229d88e21f787ca7759dce6ba88a26a646130bba70a78084a6ac0432304a82e613d826270e85fe0bb829a8b29b7a05092720c88d5e77f860b73184d612f9dde180deae74b45ab04a82e613d826270e85fe0a69a06682800663798e2299a2ba37f98da16a98d6307a8b677790a69c28c563c49cc629d8d5e31380da2fc830e74b84be0ce45ab001826270e86020b9829a26ea37a16a97b5180d59a1809da117fc2ee0a69e760ad9cc614fa2ca1699b7a13584be7779d2e3408c561f08bf2a38453f26c9e7674288f2086822a1b2452b0a682b67319e7621289b20bb80068b29b7a05086f613592224879e5a838a4967778a668bd920a48592121f3a96a31986ee14b452761da2ba61f44f718a82a218d44ef0bba2c90c8d26e8ae92690afe58618d42472b7aa2104ad64219c812a0af82461498322961839229c83120e59e5a435931a0509b7a092963e8b58a5a4ca83362258f02775990a3ef88aa7c993210c8c4ee0c8852513bc3921a243230e4832279683960e48a7226c82b6838a4960a89cc613b824a6de814213290fa439827643b424b26c824913bd0f64f481420609b7aa859bbd091c2be0e484ee09189c6abb9e5a7e09d0a7a284f614a90fe1a393d514ac31237fa0be307a8b670590da42890ee36d905e319a88637d44f72719d0aabb852913bd2de36084ee0e5816aa8b82b66de86a26d0831a94e44ef0c484ee13d963d13bc9b20e5a0e214a9e5a79da49621284ee1a39c3e4f544ef43e90fe4398d9637f84ed14ad3ea70f90f5149c3920e5aa2e05a82a26de43230a883210afc392ad1415b05693ea30a93c5091c39605aaa2e18d9b79056cc1e30893c904ac6721ad85fe04a8832091a64e19a838e056424720c884a2718006abb9d0a23388aa35582465cc91a65c981827dd42470c4800609182be461a62648242bf0c480061a398c2989989d091c31200198aa98998cd04ac5fe04a824609fc38e007424709186f605a9b7a1bd816a001827e48392163088e526e7427f1bd816a0eb84f2a1e42470c48342001824609f838e4e585264c5427f05a8159091e1ba79d838e993815b1bd862a6de412b04a8006191412b04a89b2742412b0d0831217f815a001839a04a86665cc973613c800626c9e5a92597225c98896091412b17f827e0d083120568006485921a26c839a18a812a0b29e5a14a412b001921a0d0812a0af90b909fc14218a82b626c8a966dea82209f8e1614fa08d056c006877a0e2056838e4e089b24c5a6264e345ff0c48342001863a18286121be85fe315870e1a1838e00193160a683d270d4687)) (q (packedGroup 6 0x46dede23b9d5d00fdcc6777803e1339d5d00fdcc60469dde07b803e7e4847900fc06a1199dda10081ee777803e14183e100fc06a1199dda777840207b821211e9de232a800600f813207c821e6ef9dd620f88026314213100850e0f8411b01a81ee98881ee7319dde778836a084811a7768caa55485120f8c03e11e411b01a81ee7779a0a681a5f60469ed6024411b04684790dac00654f8213731821201a41ef01a836a0f8415f07b815d0f8c3e2a61443b024a5f50f8ddde74b84c69b49b79084dda210e843e084436ba618456ac04213776a5ba6a641eb349a68d057c08a0da9cad025c0320099b65024cb4e96d8096024414f371aa8d046c466144a5b601dc00aa8f406b0579dde01a9d5e01d88ce7399dde04684027399d5e7768cc60539bbe07a848d053c0066a781be0719a9a0849dd5046c11a7579dde0538cb23279de1053dd5e1529bbe16c88c901deb0201ac14e777815e01d9dda01a9d2e0f88caa9609de10f8c402141803e6de850a1d5403f2bd9f9205a9e927788792015803e184406b73985060f88caa778806a1319b7901ac06a05a43e32bd850610084c21319cc66de846e01485ea8eaa16e6ef4077053815e1419ce6777840211c9cc61309d2e11e9dde7e4816a21e9de299580766ef414f77783e275788ce0539dda77783e27578cc60019ce605784021668482ac0881e07a81b26a79bbd120c14e0f88482057459b05383e2123815d0f8ddde057859a6de83e211b88a10f8c59a6de9ce60539dda777815e1a183e27769dde3309dd6329822a14743e37689a9a100814205483e277586ca08a891d1b2c50e156468722b859b0539dde057859a083846e00f9e92a60459b7768af6739840216680527db9bbe17aa16e32a8cc27789dd601a9f1517ada9aa5a8722a949dd5166ddda7399cc61668caa1c49de1166c3ae2bd8402143816a1e4806a7788bde1b2414f777814e75788ce777814e757859a32c8686778459b057859a2ee83ad166ddde0539d5e233814e7579dde05784021ca8ca632c8cca7789dd62d0859a7738eea11d9a9a7ad870a21d9bbe17aab0121dc0322c09d5a3ab8f9a30886b91cadd5e7399dde1529bbe3baab0216cc1ee207454b00184021339cc611d9a9a12e81be74b85023d78e96a119f92778414f777815e11c9cc6053847b1359b79053dce6057814e329847a07c851d11ec472731847a6a6802e7778b061009bbe1309d2e7e4854a778414f04e9ce6057847a6a6807213680060539bbe07c85b221d891e05a8a4e1ca8ede629886e22998c516cc11207c847a6a684727778402341a3aa8b2a65601585b1053c15e7399dde10083ae3418cf2775814e778492b0559109248dee6a11481f046a469205c6ae4824757050918d1cfcebe3aa45b3205873e1d5881e1c685b27258029247c006485415f0578eea245dd5e777ab0223bc4d26dea41297f48cf1349b79232c4ce731487b21e8169057c15e2329b7a77784c69719d2d232c15e22bdb7a77788a31359cc5108db066d4842268b480704c8c9a7e2a29e201440f2859ef9057c15e1039f927779de214681f20879bbe77581322008cae20f969d21eca7e691440f10381f2087820e7779ce674b9bbe7759a9a1309cc69808c067768af610a8cc2a5aa16d21dc006635440f146815f21d9f927399de2001815e07c821e1449bbe7758132200883e596415f7e49de2777811a05aa46a0578792731805600f8b067739a9a10386127768d061af9dd521de9869809ce6776800621d820e1449a9a19a953d21dcc06773a6027769dde05aa46a1e4806a8f88d0a6a688d2a5c40930249c85218d9a6677484fa24a47520acb5a75fa5d20fd865637180963a08a2e2fd9841208cbf6324481f6fb9bd61309c35205dd1276784c272848072d58839102c40a6999cd9102c40a1039c5e728440b695840a6a147c38b6a9e91eed14a56880aa4b145cf4ad85ce43447571d59dc91cfc73e77447b33ac90491e3def299c8ad60f343ef0fc83ee2b5800a0f3478b3008e7d1e1cc023a1476ba0094451d5dcba1309d211cfdd261309cbd12bc9b220a41972ff9e8e06584ad178c73e178474f2d08b5237d43c70f18d620f347438979ed11cfc1d60729b69109c4266a481c66904737782895e925472f25b8a2639f468b8d5874a79d45e368b81d26a9414f2f7814d15ac0aa56b442707581be6ed406b01a866a6a6a57e109406b1c49cc62bd806a6a6820e95f846e7398c06773851a3298cf6775871685b868901ac712731879201a9ce615a9dd60f89da115ac7921f484078f89dcd0f8c0722ce85e21c8903240d903e7bb8f9a3ad83e2a32802a1649dce70e9d8e15aa23101ac09e2d6845675f83f63019bbe01a9dcea5aa8ca00c8f9e3ae80ba06c81c210185191caddde9809cc61c4df92a3647072cd9a9a1e487da1f79dd6773a96a32d8afa2e1a8c91bec2323d1866696242333a482327b19d8d1afcb0a00e840e01c871a787a47d155c06e070818d01dc076) (packedGroup 6 0x99341af7399a9a00a9d5e00c9dda1068ca6001803e3399dd60759a9e06b9bbd00cc41a001803e3388cfa77883ba775402b739802a00c835a0819dd9101c4be73181523018405081da9a1628206775842a1ca95525538882551458b6a6842a01c9bbe0429dd60708722120aa4e3aa410b00f81f66de810a6a681b610a807200f8f963d08f4e1c2a96a3b187ce0f7c18e1ff88f50d6c03200a9a9a739807200f8b0e0f79eb274b835a778820677580566de810a00984be73183ce01686fa70e405700f81f29659f6e05a9cc601587921af9dcd081c206146435b00f8b0e0d687a6837a4290f7c03e2c3803200a9ce66a69bbe0f79de21629dd61998802070807200fa58a3d38eb63b18482063871a043810a7739d2ea5d9b79162c66600f81f66de81b604280729628f4e3ad8ec6a51818e1c287fe08a89010f7c03e2c3803200a9f1a0f79e66a9543df2d09f0107dc7da7c541a300f8eaa3ab9eee3e683de2b286ba1e4aa5500cc02a7399a9a001803e757841a00c81a2778a8460ee8f52775900a1629dda07d8af22c8a96a95e458b00f8b0e07dc03e07d821f162803d068dce600a80326a69d5e00f81a206be29e692821e31741a300f8b0e06881ae775448300fa54a02e9b7a00ba59673140336a69d5e106800600f9bbe1209dda2c38032778a8460ee8f4e7758eb617a8bce6b487da162da5ea4885a5120dd5e6a6841a00fa7be3d38eb6180811b6a69b7a169a946301a96900cc03e2f98b0e0d69f1a2d08c962f99e667f1a03100adce66a684020468032141802a7768482778878e6de81421d5858a209ccb6775478f00f872f1c18169162da9a00f8f42054a96a1f3917d120da9a046803200a9dda00f85061009ce61629dd6120872b1e4872201c803e3e5a3e23d39dce3ad87de9529b79162e9e642d8826824a8267c0402b00f9eb274b85061009ce601c9a0611c9da2731858a778a58a12f8f4e6de8eb6044816a8b287de1f69c3a7739dd61c68029162cb0ea9599362d087a629fa0923849f02851a82a7f8403304684026a69ce6001803e757a52600c9dd611fc3ba06b9de10eec1d608641af757803e8a7a33a692858a31740330469ce66a6848e757840201c803e0689de2a118f4e3ad820200c87da19c4033241870a1d29dce00c80ba072a64e6de41a32f988268cb411b6a6803e6ef81a214181ae0469dd607083ba11f9dda1a1c722120918a463917a21a9e6646044837759a9a00faa5605a8b226de9dce1d89ded0eeddd66ef9de2200918a46391822239e6245e411b06b81a21419ce66a6803e0469dda0ee848607b43bb6a69ce6068850606b811a776803e121aa562c98489046dbbe100807200f8b0e11c9da2731802e11f9de2046a58a1f687ce3d18f4e6de9dce3cd8eb606d8b0a0ee99be02d447f2c3aa562d0a8a67c041af06885066ef9a9a11f9dd607081ae77687c28b6872248d923263d886a832922906bc506136803e3038b6a2f081ad11fc03e2c79da206885066ef84027399a9a11f9dda122a4ce70e82ea120811a121c7921f38405120ddda6a6803ea9584821e487ce6de9dce06da36d11fc506136803e3038b6a2f086866de81b606bd18a463917a293a641068dbbe1009ce66a6800600f9d5e94981be06b9dd60869de22f986467768b4232581a22f19e6631441a30019a9a739840275781be0869de21919dda2d0803e2f9847e0688c5e1629ce9086ccbe24841af6ef9ce67579a9a06f803e949840206b821a1219de2a118f4e3ad85ea9cb9ad21f69f5a31745eb1c2874a756803277344872128be61e98b422f18c9679988be80c9192462a222017899e45b863e8948929086dd5e06b803e2e78bc211f81a2317821a1a143ef1f69ce906bdce67579a9a06f840200f9dda121821e6de8c5e3d09d461f3a969068cbf27f1a461022c4567bc8b622b88b260f3800e75f808a06b8c4e31685123408d8e06841af115a56a0fb9ef22d78b260f381ae0038c067d3808a17a872a1448d021e381a21d88d720b6837632089da2889d351cac1fe14647132f98b5a32486567c341732f98171184cad618446cb2c7a0c281643fb2d39f722c38bce2738be6846a43e83083f91a1c7da24146132b88c59053c72e2a7a892213814e0fc8a1628d8ad603645eb3569c69053c14e83e45e32d68be6324a5d27c0a22220a88b2315447b11e9a2d16cca9e3398ce22d6837e910a6ae39ea68a0ff8b26116800a005801a81d822e0c989127cf459b9dea41d152dca6a3244cfa088325130c5964b844831f6a9662c8a33911eda7212f9a550f8c016920436b2c38bbaa48421f123a595084c5e269d9b320739d5507bcb1e046cc522fb88fd01ade2a05a403f01a9dde07b803e7b79d5e0469f92233411b777803e01a811a1179dda07b9ede7578cc61169a9a343821e1a982126ef815e233421318f81be5ae918e055838a084943d087c03e01a811a1179dda77781ee7b78d0e7578cc60eb411b00f81ee01a811a77742138679301))) (q (q (packedGroup 6 0x64a8f421ca8f4e6de816e3ad9cc600b80b9015dbbe042802500ada9a6ef806e10080260008472731802e0159dd600a9de2200a48e3d38eb63b180b606482e6351402b6ef803e00a80567759a9a0098472731802e00f8b0e01b840212f9b7aa9587de773871a06880b9015c02611c9cc600f81f66de84be00adf5a74b40270099d5e0009a9a001802a776844e54f402b009803e2c3802a6819a0a10e402b6a69d5e739841a000800654f80277579a9a00f8056009803e7ac805a00a9dd67579dda33380020019a9a1c898aa1d89216635802600f808a631885262e87de317408b7759d5e7768cce001872262a819a274a2fe534405b009803e016845e7ac9a49016c03e2c3802a77580261009d5e6a6800611f9ce500ac0260008202156402775780026a6800600f9bbe06f8026776802a7758cce1c898d648598aa08b87621f7843662e86f29a7402b0099dda7579a9a6ef81be100800600f802a7788cba18e85022c887ce3d68f560d69d2e2f8810e126402b02480267769d5e6a69bbe06f8402001803e739a5266a7864632e9dd677884868ce40271009d5e00080060099de200a845e0169dd632f9661016c03e6928bf22c385a61f68c5100add5e6ef9de200f9a9a06f806e0019ce6923821a3d39dd63ad8ec617a9f5a00f9d2e317810e1f683dd009c03e2f984a22d0803e2f99d5e3179a4a1669935000da9a00f802a00080261448cea340850a33f9de27759dda1c880960169eb20229d2e73184be1cb9b79016dde26ef81c22008059025c00200f802633f9dda19a9a99016d146859914d009c00200a803e0419f5a74b80260229cc614681f214c40270009a9a00f9bbe046803e7d69d2e0099a9a016866a776405b041802a6829a0600f8b0e10e40276a6802a00081066ef8162778805a776806e0099dd61c8831e1ec8481009c1060009a9a00a9bbe0589de20169dda00f81f66de80260578152053955a554954622c9549016c06e00f8b0ea8e870a7d69d2e043805a7758802120873e155405b043870a00f8b0e01b81f61d29b7a025a9463ab84be73182320f3805a70e4163041800200a803e1788519041c00200f81067ac9d2e00a8456731846677685061008162778878e14c4163041802a000803e7c38172888aa59041c0026a6803e6ef8106046c1c206d9dd607d9b79041da9a00a80021159cc600b846677685061008106778811a057da9a6ef806e00f81ee1e487ce773a96a152411b209918d041c00200a8466776845673185066a6803e05c874274b80621a19dd5018c03e00cc1f614c400300a9a9a00f9d5e00c800201884321139cc6776a5962d38ce233e9b7a7789dd6084810619c9bbd041e5962c98ca601b8106200818e3b28fda31781520da889e1c28bd1018c00200c9d5e00a9a9a00f80626ef805675f90f2346820244d406300080323299d5e6a6800600f81be0189de21408f5e3d68eb23af815e776863aa408c06731802e756818a046415f01b803e2c38cfa7758802120818e1c2871a0419dce6de87de8ca406306f806e329800600f8ce63389dd677687220588481015c1b207281d66dea9ae77540030008032757802a00f815e910400310080323299d5e00a9a9a001803e6ef81be0159dda0009de2346863a1f385020878f5e3ac8062731802e1329d5a6de818b1c28609018cbf22c887ce018a35692f8d7231640036ef9d5e06f80567768402329800600f8ce677587220009d2e7da9b7aa5181633ad8f6214040036ef9d5e06f8056776803e3399dd61c8806e1008ca6001810e1408f5e3d6903a3ac8ebe2e2a9467568002063818a26b825e1ffa3ba32885b24624033757802a6a6803e00c9dda113816206b817675f9de232e95d20ee915a07281d66de820677543bb0df838a50492d20aa89a289d435b7b6803d058dd5e6a68032776802a00f81ae0d69de20589dd61c881d632e8b36113800614096ba59d8f5e3d6876240e8eb2401a57a0008ace31ca26e214963e1b09689058c03e00a81ae0d69de27579a9a00c9dda11383ba06c81ca6de81121c1816201484910eedd5e00f835a7788cba080918d0d6c7121a941af7579a9a00c9dda11380066ef81be06b9de22cd8cba18e85023d78f5a40e90060d69dd61c8880269aa5790d6c03e2c887ce7b6821f757a64e31741af7579a9a6ef81be00c9dda00a803e2f98b5a0248c967758cce1c8918e59d822e6af8761024cb5a00f8be63248742757803e31783ee69240337579a9a111802a00c809206b9d5e00a803e1a9815f057867106bdd5e7789dd632f803e2c38b4e6ef880201595c67988bcd024c03e2c3805608787da9658c522fc9a49015c03e1179a4a7da85a500cda0a681803e00c845e1a987a61959ed269240332c380920fe402b6a6803e739802a00c851233a8d021428cfe7789dd6776842a06b9bbe7ac9d2e10180566de41af070913500cc02a3299ce66a6800600f9d5e106803277681ae7788d1aa119eee3d685020729b7a081c706) (packedGroup 6 0x5e5803508cc206087823201882370998235092cc5605a815aa8b9b9d08dc39243742330819195087c0060819175086c2aa16e420708184f5084c14600dc56629a80a615e854626c9e762469b4e6df9b5e6bf858e15f8d760b89ade1b7803609e82ea68e4207104857a1a8814202981b205a9afe6d084b294e9f666c9420389f817679a41f30c193a907bcaa601241eb0019656029c0a60e4838e156800602989ca92583925ff80a60e48a6e272a0e22b1884a0eb868e00180a60de839250941afaac9499029c1ae02941d32eb942506bc396104416300198c9043c00653540a729b80a6271aaee2b184121a882a2058810e434416302984121a6a4260a88aa6058824a796aaee29b89c60e182a247a8ac6212a49647e81ae073cd66aac963d06bd132449912e3198dfe1bb8a66307853a14ba08a444416302984121a6a4260a88aa6092816202a8a6e27182a21a883862b1aaee07381ae06294b9073c0aa52c81af05b82dd058c2a20e19e5a2a9824a044cd6658faab252740a710480a6925895e7a58a6e22a838679d877a79680d399c85f68dd40a7029937603480a643440d3029841203482a21a89e76236810f4c1818a4dc40d3104963e03481ce36040d310480d20e180a6189937a043928e08f9371043c6a21a6810d034c4f6104963e02986260e1937a034810b4a79c3e4f640d37968a5a4de80d27a2928e06081120a440d379688da1a8810a219928e06082923c08f16957a34e42aa789029c0a646480a610483860a896d633594b60aaa906299a9c1029c412029838629b9e5a06b9e7623686a20a8869a034816207481fa3a08e868928dc236e9e328fe89f68bd81ea124a5e24089106a3e9139074de76236918e0639e7621289b279690723e8917a2dc857e88b41630a89195034c41206b816203482a21a89e76236818a5a740d3058841206b82a21a89e76236838679680d2062c14213c8c1e6d0a4da94840d350f80d260a416310482a25a9841206b869a0a886a279d88da212890e26b80a60e18a6e7968a9605881fa3a08e868928dba318a7128fe824e0bba2f6a568a3a1dc8efe9a3a6f653b952652494160ab8fad058c2a21a89e762369e5a058818a09381426b99a7e15ea6f613884f257641af10480a60e1963e06b81d2017863e2eb9115074c41202981ae58f838641aaab244b41af58f81ae073ddc296141af06b963e41a9859062c1420ca8f0a3c38c3a3b6818906bd63e0e19e5a1a8869a0438266050832a3c28f0e30e8fe63b6a1f2062d88621c9afa077818253b410f29b9e5a83888da25881ad029c4120a8810e10480a665599524988dfe0629e762368386651950a0c49c15062c10e0299262796990e02a841258f816e0e1950905bc3120aa8189029c10e1049e5a05b9e7623691fe0e181ce33580a654c82927e6a6c9029c0a662041cf648952e659996a0c482aa0f2416f04391fe104810e58f83863359c6e3c0990a9b29441043c4120a8816e47c816e10481ce0e19e76236884a796985a60798525298b7204341cf58f985a0998a5a08d985d05bd1721049e5a07281ce03488660e196467209afa54d8fa230e8f06416816d073c1ca79681ce60a9e76212983260d8c6637f9c21073c1ca796963e60d98323f89829072e0e226c963e06fc26606f8f0a27941bf3f98c79034c6ee2198a8a26b82aa06080d20b190b2375aacd06bce823a28a2e3878c7e30c86e1068e322abda95e2e8408302085c901bd12e54594ee53f950e264814a01b419b2658266aa98329064ca660998d665a182fa461418f3078185062c99671b8266aa9417300194cd048c00653040f3001920901fdfce24380fe03ca33601f812105bc2920f98cdd029d1fe03390a241790a63c482920299509058c0fe2a5890e26c8d760a080f201fa71a15ea335057cc1e6d6414f4e7939a4e185524e2412b0c490a63c483320998d66600411b31b9351044cf023c5a34ea4e410f0a4a79e337410b43981074ef9c3e4a540b758380b502eda6e87c40b796a947902cca660be91e5029cc6621c8e41028cc1a14a40972b88ae6389409359a808b099806101bca521a04063264805b29596e9015c1c60749a1500fc1ce6ac4033099812900bc02e02980ae4ed402f48e80b243e402b56a92d5009c02a0098002145402b00980026a6800600f802a06c802e6ef80320159dd662981ce1d89b7a1f7a559015c02600f802a07d80a100cda9a009802a00b9bbe06c8002001803277598a60739b7a0ea83a60d881128b29e8500cc4727319a9a00b9bbe00f9eb200c9d2d00bc11a00f402b00a8026000a74d00ac0260009a9a0019bbe00a9ce61199dda0159de200b9dd632d872220098aa79898c500bc056009802a739846677684567319a9a00b840208a815d015c02600a9ce61199dda1159cc66a6802e6ef806e100803e2f98b5a05c8c961ff874274b810e0159dd61c880ba9798ea9015c062009402b100802a7769bbe0099a9a0159dd61c88b3a01b803e)) (q (packedGroup 6 0x1e19e3a3888c5a0bd407b339a5820bd40638438a1600788e627086a21a68e823ea89762e9a74900dca7286f8962876401f13d806200783960e4807a00d80a6359963e94380ae7a89d8502bc06200783960e4807a02993ce0329259018c01e0e5839201e80b2018803602b80e2044812a48183122988146a9ea1c63c08f0e3c5990a3ed90aa05281622228c1a8e541634fb991e080994d052d3f66498202656412b29883960e492b244c953654a9472051888a30682620d4411329889c63da94f24ef92425d38312a9e885a64495b22308ffd038c0ae00786a20e5839201e80b20188036029816a0388c56044988a9be81ce440411344c953630a87be54a40e33da983502bc0ae01ec07a13d40c70c4810101ec01e00d8d6658f807a03880c601883920e58152044831204a8102437412b07390e5044d11e13e90c9038c0a6031801e0e591ed031c4f6044812a0c4a1c63c38fb6038887e05180c602c803600780a6359963e1ab859e1ed8392056412b04480e203184f600786a20e481b202c806200d80a6359816a315963e9be859e4aa411304a80e3031807a02c806200d801e0e480e205283128718f1642a816204484f5058d3ba02893b1052ca6253982fa53b40e301e806200d80a653793a281280e1031c14a031814606c807a00d801e27180a60e481660c4aa7aaa7a1c63c38eda058819258f9e7629a8d6618b860e230934a8de84ae4b29a1a70741938718f0a3f99061059c01e0e480624a3816305280c600d859e038414b13d801e0e480c6051807a00d8d6658fa06a4d740c7031812b00d80e200783920299362032c06202980aa05b94a1031c07a00780a603183924e840c702c807a029990229980625378036812963e79d8d66230973a63c826275840b30a8801d01ec07a032801e0e580a60e482a2092407b01e801e0a880c60e580360298aa602c9202028804a06490a63c4a61102cc07a032801e0e591f901ec01e03180ca0e5803627180a605180b29db9e6aa8386f222d8a6a05d812a71f963e099832a3c28f0e3f98eda17086aa9d5875a027807a2f081da968879e6b640b30318a6202c82fa031801e0a8806252eaa7a61640b3031814600782a229880ca018803605281620c4aa7a02ca3f607395c62169761058c06203294b1038c0e258f414b652aa7a549412b2c7a67903cc31219b40c700d80c6038cd6613d40c7007963e02dc39602981be47b40af0299691018c38600740230569b9d007c0360078d5a13d401f03884f6018838e00d801e018837a00880a60ce814a05980ae02d80b30c483363c08f1664290aa785816102bc006535911a0be94d1008cd66029838e3da80b202b802202d8dfe0c4890a2a3800604a8da20ae864eaa79e1603c8f1e3c8898e39280c625492121dc86ea0d5412b00191ce5e98146a9e86ae21f97ae230824102dc312001921eaa797bd02bc90a2a3833a001920e62698be5ea94c62638dfe3689e160ae831219381aa3c7880a1ba8ffa14898b5018c01e001803602980ae01880b64e692924cf93864e4a0e602840b700d801e02b800602d8d6604a414b00194c60c4827504ac172634a2025ec40b700780ae00180b6074406300189c6029a1be86e8a1204a88f23da80624e692924cf93864e0938e37f8312785898e242a5b23c781aa3188e4a1ba88364e24063001806205c98a25ec82aa78589aa0528f22565a0c617ba71d018c006099820601882ae91e81222b485ee0529409018c00651e80625e9420700197aa91e94c504ae1ba00180a602c812a4a4933e438aaae4e140b300181724619686aab97b102bc0ae0e080064d680a602c8035059c00605191e5058c0a258840af029833a0018036271838235980ca05893824e390e24e186ae263814621f80ae2ee8d6237da3ce4e288c20d340af4e09386438887e4e3898e1ab80fe4b080ae801938a2309a361b69aa1058cd660e0855e04ac0a631e8ff23c582661bd8329007c0362718db637d856615f801e0b2a1f6172846a4c9401f00192ea00780a60ce812a0018996aac82665ba94d504ac036359817200198d2029833a04a9fa5007c38200d856600180a6058801e02cc166359800608198d202c98cd081d06a13a4167359800662f906a5a1416336d82da17289c637d8b6a3598a96924aad603f9fc296d8a0e0598ac62308d0605885ae2c593824e180c24e2416365ba85a65d414b23c8bba143a40aab4410f05286b1032cf6a00d4093054869500dc0920e5803608191fd024c03611840630c480c900dcaa60128036189820602980620438092053cd7258f409329c9f2a0e380064ba8152099800676197f5018c626156403700d839603880360e580362a9804a0248062001963e79d857a23a88f2089822a10ba6f655b410f0019655018c062099827d024cd9600d800602998be02498d279d88ea23c88c60e0838e62b98e60538162086810d024c0360e38006024939900dc20648180a62a9804a087816a0818232461869a) (packedGroup 6 0x9f994b1018e7d6404a0123c18a660c4833638c813a30384d615e9cc9008c0220189375008c022018988e464815200796be2219e0e4048f063eca1c627f9ef5018c022018920200791f6029e7d636a9011018d64e30a80ae2219c89008c0ba43780ba00893624dd806200786a21a6839e02d80b24de8a4e9f5900e4048fbe3c1a7ee4d7936627fa8ae98e817602940bb00880ba1a692023ea906a35d963d02ec02202b963600786a21a6839e02c964a293814202498322249e2602a901240590263c1a0c63b8a30293c82da5e740b7321930e90e40b36d18fa902bc01e5904093299809101fdc0e4048f068049b21018c01e4db40430baa0ea7ef403702b8ef9008c01e0e7869a00d806201080224de9202303814213c807e29389a2226aada623817669480a731887d501fc01e5b040430189885008d37a480801e0e786a205084f20088a4e268889aab68aae6238176405aaf640a9d72010979d008c4f2007839e1a8995e0089d5217c97eaa2481a27e18ba2abd9f0620b8a1690086d28ea402300780226c785f25fa406300d806202991fa5b28c0e299807e9f590123c1a012a55a7ed029c01e0e786a202990de13c86a2007818a75a889a4bf40a702991fe303801e462a7d602bc18640440a713c80a61f680ae02c889a75a40b300796bd02bc01e41a9d5275a963e17c889622682d25f185668c440a713c99ed018c03601891fa6208a6601f80939f590123c1a7ee2809fd501fc01e61c407b6d79d521349db5018c6a201e8062437407b01e8c1e1a8806247f9db602e963e0b485266aa82ea15f9c4d01ecc1e1a686a275c9b9e12d80ae74c4037611803660f404317ca30a8724037007839e1a88c5605a80223079b1249490ea9bb91d5008e8924c7a311007c412008a1960074023104839600840332de80c1008c4120a884120e4801e104838600d80a62a580222439e7626c8a6a1a6803207e8e823a1897636ea3fa0bb8042206a95a28e40430bb890e23e86c628e823a0109f1e8f08d7d00cc03600880a605a803201e91fa104869a084407b00c815200c8c22029816a00d8c566e74033029841205a8036315802229a857a1a889b279d83862a5807a00c88b601fa6f62f5809264e98fe56eaa264af8b7a6e5409300d80a663e80b24f190ea02493c902cc0a6104816a00d8c5615e86a202c924e495914a186815d02cc0a605a803602c95b6050861a6d540b3029841205a86a202483b613c9b39024c4121a89e7600d818901ecc5644894fe53e806330780b100cc036029841231580221a89e76212806200c93c643a815a02c4063494993a1a3992d00cc01e00d84121a68566029816a29a9e7623e806600c8c5615e86a2018924e49591d617c815d018c036029983e10486a279d884a00d80a6062868e64c4033a24a24a37185c616f8a2e28d9e4a960a95e04d4023360963e029807a01880220248031008c0a600d816a00840930a280c609980f205d9e6a41a9679018c07a029841205a8036315838601880324ab810e432403300d84120e1963e52c807a029816a31586a29be815244b803244a406301e80360298c5658f806202d80924dd40b7029803623e831205a963e71b8f0a3f987a2170406301e80a605a80363158062008cc560548021018c9c20c480a605a963e0078bae099816e71b863e0278f023c28fe617086aa02d8e823a1896e25d875e2af84122a5a58e1a882f6054857601840b70c48a9258f890a029828a37e8a061e5879a6e7407b104963e029838652883124d8816e71b809e3c28fe617086aa01ea756038407b104963e02980360e1807a52893620c49c6e3c28fe617086aa05b809e0a2826603c80ca02d884a49781c21d8925249591d62da8349038c3120999c6e3c2a0c63f985c203892668499251038c2aa8369671032c412007a24a285865602980360e1963e01e94a205a8c5603288fa4978ac61a8a6ea02d85626bd40cb2708ac621280b643a868e4f040b70c49c6e3c28fe602d925287c925502dc3121a3814264c9e7e64b407b4f1906a64f406f0019292534817253287ae04840636189ac500dc0620a8803618d406318a80370388036018806e02d801e9f893760e396a2a9e91fd00dc0e201b80360e194b5018c07a58faab2038806e00d807a58f838602d8cd6018810253a406f00d807a58f862602d801e029806201b8392054a7e24bb82fe4bd4093054937a03290ee4e9887e02440cb0bfaa7a439406f01b8312031a12659e407b00d862601e801d01bc3869f8839624682e6374815200c806d00dc63235c963e18c801e87780ca02d8152298a7e200186b60d0831200d89ca0e3a1d621283363c38fb65ffaa7a2058fcd032c0b6001801e0b98632877803635c838258f91e6001859e5fd40b707a80ca58f80b602983924d840cb07a801e0328e2a01ec0a679d857a99386a21a68079038cef200740cb07a80a6189968d02cc4f275c406f4ab912e53b952e02a806d02be5821e1407b01e8e86)))) (q (q (q (packedGroup 6 0x26280c62ac829204f823201890263b8901640a900e81481b2097831206096362218146a23963a05a96366e488ba8ef9f4258c4183365a0460848dfa58ea29a21b818218f8de2376a6aa910953908cc2c2592413f58f82c209e80c658f898a097957a591963e03182920978312079829e0b0813e59441e7888805e18f82bd04fc25a093898a2938ab24048f060c4813e4098ee2405902a4038546397a0360ab964a0b28d9622682e6293800605084f209281e605f817a0278e927a18f7658c8232187a0f10a7d63e2628a4e0318ab2097829e4b942c358fa03e0b042c729382ad006c01a34442c37198293593829209742bf90d96090abe03a594429358f80c62628a4e2ac90123c182910a7d01683190123c1900e642831209982aa89fa9d6a7b428b0e291150a0e186a2d427f1a98222009427b5929e3e57840c709c80c509dc0f651242730e29171097c0f6508424b2269be908eca4e0d940f7001806658b40d72348a761b080d635080f503ac0ea009423329388921a49045019c37601940b72588dba7d4406702d92e6019823208e82623be90160928efa4048f0609889e5092e0c640aa2ea47f42436929a46169423f0a8a44108ecd560a742335938066aca92e5077ea2e6de41572e480a104ad3768e9933902ed37e37f8a4e79c936280589baa429e2621b935e09c9365019c06657840b70df841102acefa4048f064139885019c066104407f9719a5d019c06601f8156142819101fc0622a980aa0df865a01f80b63be901683180ba04a81de2ec9b2e55941df5e6aa9656140bb44fa9be47240b77688002771a5be1309ce502ac0aa4b98efa405a0c6898953aaa5960902ac0664b98aa602a8efa405902a268964a54e9652365861a37840ab018a4920df8231019c066591407f1968ba2a8daaf5019c066898889a196805e7039016409a0c63b880ba02d807e05084f207980aa077814206c979e60c85f283f963e34ea705077d0263b881de05daaf502dc06689880b6196805e623807e89840bb196805e02e40b7196806236b8d6693f86a658f8a36136898a02d81760db8966175a42a37d423303f800107cc9be07c421f04584cd086c0520f142131c9a045053c4d205342070189f35080c062998411ba49811907aca6a12b41db01882bd074c06213d41cf00783b106ac68a3b941a3018a6ad066c0620c6419301886a5063c062919418b35c8495061c062acd4173007a2d5059c06218d41630189d4d057c062682415b1519c11035c286035414f73e85f903ccdb286840230088585026c0623d9407301c8f39019d64603c92e60dfa206594809a3748065026cefa405a0c6582a0fe05340670558efa4098ee24048f0629382da5928d96a26917254e814213c889a78481e605d80aa0db9632286830e026a9ee1db806658f414b2f087c103cc37e03c412b359829d03cc0f24c09886268a6c603840f303c964e3be9012804807e033920503cd0d202ec07e4de40b72938142226aad9018c006008862658b4023593801e590800600880ba59b802203c80ba52f80b60c4806262480c2040406300880f202e94be0c48062359986e04a92061a88142987886e2128892617983614d86ca813412b0e280b5048c00653640b702e80f2008937e52f80b619ea2fd02dc0ba00880f252f8122624a7d64048f062928062605812a48185120c4833604e857a02d412302e802203c81ce52f40bb04880f2052863202e8dfe0e29c3e7f591fd052cdfe7f594b6359963e26280e104dc312030412337f81224b9412b018802204a8092624412b0508a4a04a97a20ab82de05083da066984a02780aa0cb983504ae492359983661ba59a41140f303c802259440f3001962e0dd80f237f812326880e103cc0ba37f9fd64dd40bb3599a0e58f40b702b9f5a94e9d1a73240af2498a9a3f5406301880ad02cc00663b4063593964601880f202d406300180b602e8dfe292806202c807e043c38a47f40bb37f8a4a02c80ba4dd40b702d802262240b7001802202d403700d810d02dc0b659b807e04040b74df80b63be40f337f8d6603c963d043ca4a62294be01f920604381130e2937d00dd88a307807e481837200d937d043c31294790123c19c6e0b741030e2920502ecefa79b80cd018d80a0088a4a59b8dfe30780625994023001801e590962e02e8022423962e02e8d6659396463078e32800963d03cca42307a8be5bb40e32928751032e582706402302b86320088d66031d63e89b92e502ed64e02e964901fca6601f40bb00880ba031837e50840c70078376445809252b40c3299a5929f540bb00880ba0e28ca60c48a6600780c2031902e4048f060b340c70c491f65e482920ae8f02642a22a0d1a3f218f81760b0a33261340c3159844902ec0220e2831229980ba40b90123c1a0129fba7e647e40bb00791f608f987102dc18e404402300892e502ccc1e018e8be9f54023593802202b806241a963e1a6828d018d64a1a8837e018a7d6404a012) (packedGroup 6 0x76d9d961649ced013c0c601082b2031804235981fa8d98c628e7863e89280360139a7a2da838a58d80b6220a236698a909013c31283480aa4ce804e220a07288a4043593803603d804204f809202894a208e8289028c036010813e02480a20c480f62938dfe1b99fe9024c1120c480e206080cd010c0c626e8aa636d813e01082ca024a4928deaaaa0e2801a80385ca7df869a000401b7d19eca0068309024c04200d825e02480a3612823a040409336d80c626e803658d80920e295a6a42901280480a202dc23a47e40930b28312031890e0e2a20e02488522918776a4291fa8b1900d024c23a47c404304f825e03189ba024a37a02d937e5c7804256340b7024825e03d8aa607981b20e7409304f825e0c480924df81825c7409300d825e0c4813e01380aa2208155013d7020609361010c9a2454403759380c629d804e02481fa010825e00d80ba89295e2592902e7f5a3a64039012797a8aa5e2824e02da38902ec0420978312024803603195e206080ba04a89be030902e8e990124059e5e588902a30e824e226a5361859781030c04259240bb024804e01080c629d86564b984fe7d18449013d64e010825e00d804e0c480c2624404f010a156592404300d825e024804207ea36631889368e7863e89280c6357a94a350869a0138316768824e3d2404f8f99705010d64e05180c626e825e0c4809200d8a4e01080e206080baaaa804e04d80d660d413726682ad038c6425c7404305180c626e825e0c4809200d81b229d8aa6924a37a35086ce04d8182013937e563828601080029a4a9b9013c3122938dfea31804e0389092429893e642a09ea398345051d64e04d825e00d80c6063814694d824e8e39e5e3c5901242a9c0ea319889051c312293814662298365e8889a703899a0ae9012405a2763c1a01230e817e05ea38e0cd824e09b825606da61a1aa80e238c873a3808e063058b6d051cdfe88081465e0418f09780c6063819294d824e7d1831618fa00d064d65237f814658c418f097831204d8036060809229380aa4df9c0e37fa01504dc092578410f03d980e514409359380360438136024410f0318d66592409303180f6359809252d40cf4dfa2024ce40430b28db68de869a803a6ce7d1a6920c2403709c964e4b98036010a40e03395e2097a19e18f80c60a3a19e03da5161b997a1039c61a54e40cf00d92e60c092e600d80420979172867863e018902e403990a89f81760aa9016831899e031851208481a258c96520c4902e404a0123c1900e814a2b6318a44e2388a4e58e885e064404359380e60c4803640b901640a810e4b9a40e01080aa468818e5b7824a9d780cd063c31202a81fa40b900e642a27e05da19e18f901630e90123c18a4e203823206380cd08ccdd2799a7a9010d2e6039803640b901640a80c6010823247e91ca34ea75e47a423340b901630e90123c18a4e0928232945818e588424b40b900e642a27e05d82aa405a0c64048f0626780c634ea5362359622093a3d20bc908a04e809e54e850608b42339459781010c0e64b9803640b901630e90123c18a4e01091fa08c818e47a4233031a83294d4043867863e0aa803640b9016831899e03180420849631010d02e4058c3a4048f068e38a4e0109645039c03603d902e405902a04380c652c928e44594ba039947634ea75e52740e703da40e51494b2031865608c89b694d86c2235824e15c908a85280e6501423303d94b240b901630e8a4e527804240b90128048f060a0421326da5361b088d60938231063e38e010c88e2dca1c22678041043c03603d8a4e40b900e4049016814a01240a810e0849202621937a6259bfa86782aa562863e91c818e5c6421329380f600d902e403a052404a012405902a04391720848302855937d084caa601892e6867863e09f410f26794be52ca3fe52e4037031803608482b204380f6031803608482b2335988e4dd94b6867818218f828e5c5421300d821259242330bc8572027a239084c2720318d668e7863e07ea24a29381120c4a19e02a933a88a8316642824e403a5362aa935d044c0f64a394528e0947500dc0360449649064c33689e84d27554113044810204482760c49896481937e144a19e060863e064971d044c0c626e8112aaa838a4808dfe035814647a411303189ba04481e6480937a23882aa3ff958a3599c265c641e70c48a4e37fa0be7fa863e079851245c41e706481e65b781824ce41e7064a492033814726680e1044c0c603d94ba4a38d66aca945100dc03659240cf07996fd00dc0ce09d8312625920600d971e0608111033c13e05180ce03140ab4dc80aa5c441e74d79832060e0ce3be40cf03d81824b99646033963294d824e7d1831618fa00e1b940cf2938aaa404a012033964d060cefa5788262a0f414703180f6293911652e94b203390a68278efa2aa928e760949d04fcd66031c0c658f82c209e40c709780c60c4963e262829207982c5031c0c60a4a22259440c7293963e)) (q (packedGroup 6 0x7d69a5d02ec01e0e5802e05a85de608839600b816a007894a06aaafe2c685de03f8abe12880ba9b540ff9608d15039c12214280e697180e604b839600b816a00788ae2fc9f61039c12e1a7850a0e5802e05a83860e48dd200780e603f81662cb85d207a8d7a3eaa2a6091a6fe6d886e654e83f2943842104bc50a0e5802e0e4801e877817a04b8165053c14e6c9416703f816a110847a0609b7904bca720078ff5048c50a0e5802e05a801e33f812229c817a3968c0274741233419e761428dd2aa280e700b8dd284380e629a82469ad40e7239839600b816a00781220399ddd048c5de2528d163478bfe2ef8ba661a40e70e5802e05a801e14280e66d484c61359d129719ca1039c39600b816a0e4801e077850a03940eb04c8c0204b4057a4b88c206940470e482b60a6a23206c802e05a869e0e185de0158b2e932aaba003804600f84a62af8aea02e80f9035da4aac0a41e69740d3691894902ecae22ba9a8102cc41e1914093035aac1022cd2e2bb402f00181860b980d229baaee236801e059808a486a10e73f838644a8bae05b863e00ba442457408b236818602480b20229cfd02cc16603480ba480409300180d203aaaee02c809249e839663a40b303480ea02e927e0e580b1024c00606180ea04880920e5959e299818a0e094d9062c61a26b8a6eabaa132093963e94d89b21cc98b1024c122001818603480ea23692224599cfe0e1861a0244123001818603480ea236801e048922273f8386142970a44c412306180ea0e583820488312849aa7e58f41870628006061418b03480ea29baaee23680ba00783960e4a0e28439cfe44090fe43e89864398a5637f8d9687b82522df863e91090cd061c0d219292e9034c8da79d80d20e1837a001963e06f92e9042d9ca67384ba6804107177a46a71c40d306c8a6e23681061de9e5a8389e7625780d27a5410702e810604281b20698a6e23696a68439bc62199679042c1b21da410706c8a6e2368ac62729e5a06980ea072813e6f1810a219810503ac00603a413f9dd928103ac8da79d963e03a81be03a88da79d963e05991e60e1aab244540eb059a0e227290d283889ca4baa0e227283864a0a0e2272a7e29dda7e2059838683881a605089ca2369e7629ba10e0079ab6149a38610980ea1429ba903ae0e22728a6e843816604f89622369e760078186a08a82e03a8c3e8fb818903ac7e603a87823a0a46a1a78ee9062e596080418779d8a6e00781e21fb87ea28b8e821a78189059e0e227283960e088da79d800658f81ae4ba4147781a46904feaee02eaa7e3604057230813266c8702067a58220f403f00f9aa601581ba68f403f070803d02ac84220f895e9164057015a5726a9407b059807aa87800e0189d06076a4ce3949ec6127813d01ec0aa303807a0189d06076a4ce2cb9ec605140aba87800e31a807a0189d0693381da06184d202a418774f81d902adb4e1539add01ec06274180aa01e405795c805502ae4ce018a232061aa1e011800aa9280aa0844187394806207c8c560d7a61a6eb40ab0618e52018819a0818246184a62a6eb80aa0ff42130188e52933aa1e2cba232084800e0769eae97a41f30188e529b8a979075d18648286ae48341bb07181ba68841c307081f100fdaba075803d08ce0aa28e421334b80f9076c1da01884dd006cdc62a782caa4589d68b0a37231da05a908801a7f041f395c9aba06d9b35079c0266939d5d064ccce776418f67299ce12c99b5060c1521ee417b2cba5ee0a880020a88b2e97f9b7a0a8a4ce2cba5ee060818e0e49a9a7689d2e70e839613182ea146817a777418f2cb83ce00382a20648a7206341a368e9b826c3a3e26e641930a88b2e97b8001063deae37341830a88b2e0f3800e97f8182062deae69741830a8891500ac02e00a417f0e5851905ecc42a8b417300194c500ecb0a00e843e1c58f3e2bf415b115a5fd055e8263138be60b5414f14c9cc5051c146055854e0539be5055ce566c5414761884ba131854e6ca413f66e8146153813d051dd3a6d284b6743413f6189bf504dc2a2059412b2b5a54d03aca1694640c72759f5675e407f1f6a6a1019d8025fd86ae5fe403700d807e01980c6141838a0a886a618f92e68679421031caa6019839e00d82a200d80c60628a7a03a869e09040eb00d80c60b28aa601f8d5608f841603a8d4a35c8a7a0098d6a8ec81f2040de2a396407f019812a04080360318aa629e8002088820a01f8241040c1022a9839d040c12a03189be00d8d7229e98560b2890e2a9810254e412b0a88035044e8f2464410f1319d01040c002682a45ea6e40e32529e9271c40d7301ab21033cb9e12340c31b9937d02eea7e05c40b705695e1028c0a246640ab26ea379029cb2a37d40a39b79109024e13244c404b03d8049013c0c6012404315a916100dd64e010803658d80a6592404359380420318d6607ea24a36ba39e26e803624380f601394a251d810e69ea94a0ac9fda2fa94b219d8c1a) (packedGroup 6 0x32a9b8d02fc06205140930838d35023cc4200d407b136a53a023807a6de408f13684d201e9ddd020df326b940733e98101019c4aaa6140472fc8d35008c08e005c01a00780162588dba3708dc6011803601fa6a21f39f5a34d8b1e29ba226933aafe78a802203e40470e580162588dc6370897625b897e0e1801a0078a9e011816a01d821e0e4802e29b9e5a9a883fe1499e321f18e7634c86a62cb848a1464047006801636e80720198396258801e1779d1e0118a6a024869e91080bd01cc01e05b9f2e06180479b58d7a1288b2e74740170058ada12880462cb801ea6140472c780170e5801600b816a0e1a7e2069801a02e811200b801ea899ab5005c046841869e005406f04f90d1005c04629c801a007a6b200d9e5a8ac839683e9f5a888839238483862a7801601ba46a697406f938818e066401700583e2893848e05e818ea6c9a5d011c01e2a7808201183961a986560e48eea01ba58239e85de042810605a8a6e781406f006801e39f878a2858e1e07e85de041816aa0885420329582008404701c804629b801a01b8e1e031a41a35e80cb26c9e761f4ab21031c046020801e10388de02fdb7a1d580be050919502fc01ea2c40737d78082007807274740833139f123888e7d01cc04679683921a78e823a28e1e82aa6060e58b5a1468526122406f1a78e81011c01e0e5816a5e59b79006c046006869e9094033a5b95e1006c01a00c851e011403f2af803d011c04610440670078065011c01a90b80462c78155011c9c6032838600c8dae0078a9e3ba85de04281062cb821a05a821e0478df62e78a6e08c4033011839600c404735981cd00cc382271801a74280722fa804636b801e90980320e388c62b18a12285a3663238c8a82186622e6a0561818b9a0659f2e8a7822e20e897a02040330e3a42618f89c60069d0a0118a9e00180c62858a2638881fa2b1ab42198a08608985b603c80ce0a9803201b80be8f7406f01b8171031c006271801a74280722fa8046007a366188812a36280c605c929253494ca58f84ee01b87762158266265a26a23a9c4604e858225240c7001a42618f92ea93d80bf854965d01cc9c6742801a0078a72354a36a8cea6b1011c9c6742801a0118bea08a8831011c01e011806729ca6b1011c01a08a839608880460528515011cdae08a9e762719d0a8ef8ac6285a36608582220e5838e06c801a0079cb637d874ea8e98067478c9e0c89582001870e7389c366a59cc27728b0a01c40334c0963e4b093864e080324e2401b00b801e3bca39e00680360e580ca05a869e177401b0ac8ef2578804600b801e02fa3be0199186006837a434829a09a9c3200181d5019c2b200b80be8ef8ef2007838e0a695e200183d20199c31006cef28e786620068399011c0060ac801e01183860de8ef20314047271a12206ca7e2011a5ca069801e6ef40478e7802e0078036032804604b40c714f95e102fcdae8164063243963e6818162018408f085851d018c90e0238a0e2898062396a055023dd16018da120188456a929a05018e4cea918a22283890e02f8e9e03187f6a5f896e25c85ca24380be3a7813601881daa6a808e679999265f99a267a87aa1c7826a4e8408f02385da054814e66341531538592667414f24380be3a799d665e99da1ea871e4e8408f24380be3a7814e054826a153808e675415324380be3a799aa66b99721ea871e5f0414f24380be3a7999a661826a0234137a5f896e25c85ca67199d26778592218890e02f8e9e4d1808e0549999031e4ce014aa1e980890e02f8e9e25b897267799f667499fe2cb92ce056a97e660886217299c61c785924d040bf03180be68140ff665a94e67340c7031982e255896a1d98b1a244890e8358bc236140c70189a0500dc0360679f5a06b86a202b83965e540af00085fe34d403704d803606780fd00dc19e02b80361a8869e144850a06a817a0f3800a031824617f8d02062a56a174802279d8001031c6120fd8cfe30185fe3408762062a56a031856e16f814e6c09b0a687845254e414f1739a321689a2500dc0ae06a8c5604d8c528ce817a00d867e06b84da17f850611ca2e2356a2da0f5800a00381e60e1883293a884500dc1367d6819e00d869e697403702b8c5605e8136067805e00d83960e1839219f86a6abf845658f974616f9b7e02886e64c2a04a5124037315805e59181aa3148bee02b817a8ce8136067814e06e81ae17f8456141867e6e89b9a5918cb66df9b5e6c39b9216588fe8cf81a200d81761fea95258741bb6db8cba6dd41af0679f5a04d9a5d053dad202b8bca03dc1361a94037462803603d80a102bdf5a067814e0679f5a02b41ab2c99f5a06780ae2c99f5a067814f1a8814d067c19e0828169067c13605a8396000419b0879f39062cb2686441872a5890e29a80e9060c8ae7cba98505bc01e29c8f6d059d23e30a922504bdd1e71c851205a41232fc8b2631640e729c895a87540bb37480e602e801e0e5802e05a80ff))) (q (q (packedGroup 6 0x271963e00daaaa013869e2cba4ce815805e0f3800a0fd85be00c400f000801a005800605e8b260f38012003a8267c280362a583862718a6e79699c225b83267ba401b00580060868065005c006000839200580ee00a8079005c0020018c06abf801a05e8016009874601340170008006301aafe006817a034851a05e8b2e9b583ce0038015009c006146801b000802e02eaa2605a8051005c4a6013400700080062a5801e0f0a46a05a811e0458a6e00b801601f895600e401700180162078089001c0261a78005005c69e009400700580020019f5a01a40170058001001c04e04c801a2a5816e03a8abe0e180065918806011a5f2012803e01d9195012c126a4b40070138d1e001805697c803d00eca3a39180d9009c0022a5801e03d83c20ef806211c846e1428456591802600ea6569609f5a06180ea029816e29b8abe0eda35602a80c61d8925d00ec026000838600e81a6999804a00d8065012ca6e92588aa1de89b28dd403b009803a01e805206d917100cc00200580860328266030402703d806200083860e480160078a9617da822087816a29b80be0238d723e9829600c87da01f80260124033000801e35c963e796801659183860e49e46326803202d805a6ab9bce0ba806d016d646099806e0168caa6f2408f0008a6e00596462a580da029809620887361da9aee6f3408705080a101dc0a6591406b0749a5d017c1d26d8405b0749bb9014c1d26de403b0749bbd006c1d203f4003074801a000ab027cb80cd000c01a00e805207480664b38001014c1d200e9a2a136a5c60f0850a079403b0748182006df5a074803a6819a0a000854600d80d602b820e86285fe1f8801a0459e067ba81fa9b9403b01780527d681d200d87920009a0a68180ae083a18a17f87de1f687e20459cc677380767ba9da200e9dda33fa0a5014df5a074806a00d9a5e692a59601487da17d80027579bbe7769dd6116805901ac1d2021806a69240870749f6a169806b97c8001016c1d219e8059017c1d2017803629f824205e8c460239f5a69787da59181d200081e67758476064405f07484da00d8c4602381e600d80437d680230748d3600880820578a7e010805ea088202391809e967405f07485a9010c1d216a80420208c420088d4e01a805e057809e066406b07486520df87f20b6806a1058519017ce46020404b3268b65010c1d269281d2010821634d404307480421479a49010c1d2310a985009c77a1bf4023074801a16a8d35006c1d2010801aa618c42147401b0749a4a34d8082310801e006804a6829a060088e46066401b006805e1a78041006c042074a88214781d2006a882008c1d20248025006c1d2021a8820068022147838e046a56d02cc1d234d408702180de74280b23849f860e840df0748086762895e02180de78a81d2384a88208881fe0748dc67e18e82a3580267a58621037c1d225980de02ca882145808610583ea19782220e8848a796a2b1037c1d2a2085160218a7e9acaa0230d8df27f183ea024848902cc1d2a208516021838e0378025021c1d2a20851d016dce607180b1001c05a00180e5016c02e03c855a05a803600780fa3da8d6635886d646181d200d80e2059898e0168086495405b00d80160388c2a496823601640fb074816a4949276a89a99903cc00603c40e700b80e603cc0ba45d40e745d81d20078d5aa898fd1038c1d277740d3048802e91840b70749da1027c1d268140770749dd5010c1d2692402b05a81d2010802e796964601d802a2f5ab1501dc1d20278392796802e5918042007821a35689c6102807601f844202d80f297640430e4801e05a802e7969646034802a35689c6010807e02940d30749e5a00b8dd22f59dda9a184f21469d5d02dc1d202780a6010844283b8409029c1d2a2c402b05a83927968029022c1d2ac0405704c81268a78055020c1d2a61404301092d901ec1d26a6407307488ad019c1d26b2404f01e9d720439b41011c04677d9df232c9d6d011ddfa75c8caa3319d7500cdc4e7148caa712401b00681ed007c39200c8a6a26c804e011a1d602080361f389320bb80660ad801e7ab8d35013c0320ad801e00b806601c404700c82b6013801e0198046020c0320ad80fa019c0320e48396a08808205a403301380320f583920a6801e00480b5011c046313403303483860e5803205a808a0198e4607d87ca08780e5019c032022839605a8a6e0078e5a3868065022c39605a8a6ea0883860138a963628d822048d2a8a084e6781832501cc03622b4033007803200d9d1e05baa32128403300ca51200784a234d403300b8a6e0e4829a013801600789c67e080720298b9e32680320138d2e022a8f678a8e1a1df816e30240a700b817e03440730298df634f8db201c40d300785a6034801e6e940d30e5801e038894a71c800e05a8a6e034aa32129404f00581020ad804d040cb1e2b6801e01980fb00788ad03cc9c617940cf01e9d5d032dace6b585a26b040c76e29b86) (packedGroup 2 0x10480020e5800e00180827cb800a003c036004800200b80160cf800d005c0360018041004c00200d80067da80221f687e200783928a09e76026a822a0b400f00180b1002c072001c00a001a5c5002c0060058c0605e821a0038002abf83920e1802e)) (packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h29 h30 h64 h78 h86 h87 h92 h93 h122 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xac:=zu 5 0 [7,13,21] (by decide)
  have Xad:=zs 14 (by decide)
  have Xaf:=zu 6 0 [7,14,38] (by decide)
  have Xag:=zu 7 0 [6,3,39] (by decide)
  have Xak:=zu 7 1 [5,3,39] (by decide)
  have Xal:=zu 12 0 [13,14,44] (by decide)
  have Xan:=zu 5 0 [13,21,37] (by decide)
  have Xao:=zu 9 0 [8,11,13] (by decide)
  have Xap:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xar:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xas:=zu 7 0 [5,23,39] (by decide)
  have Xat:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xax:=zu 9 0 [11,13,25] (by decide)
  have Xay:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xaz:=zl 9 1 [11,13,1,25,41] (by decide)
  have XaA:=zu 3 1 [7,11,35] (by decide)
  have XaB:=zl 7 0 [6,3,15,23,39] (by decide)
  have XaC:=zl 18 0 [19,16,26,2,50] (by decide)
  have XaF:=zl 13 0 [12,15,9,29,45] (by decide)
  have XaH:=zl 5 1 [7,1,13,21,37] (by decide)
  have XaI:=zu 9 0 [13,1,41] (by decide)
  have XaJ:=zs 7 (by decide)
  have XaL:=zl 3 1 [2,1,7,11,35] (by decide)
  have XaM:=zl 11 0 [10,9,15,3,43] (by decide)
  have XaN:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XaP:=zu 5 0 [7,13,37] (by decide)
  have XaQ:=zl 14 0 [15,12,10,6,46] (by decide)
  have XaS:=zu 6 0 [4,14,38] (by decide)
  have XaU:=zl 17 1 [16,19,21,25,1] (by decide)
  have XaX:=zl 14 0 [12,10,6,30,46] (by decide)
  have XaZ:=zu 6 1 [7,4,38] (by decide)
  have Xba:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xbc:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xbf:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xbg:=zu 9 0 [11,13,41] (by decide)
  have Xbh:=zl 6 1 [7,4,14,22,38] (by decide)
  have Xbi:=zs 10 (by decide)
  have Xbj:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xbk:=zs 11 (by decide)
  have Xbl:=zu 18 1 [19,26,2] (by decide)
  have Xbm:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xbn:=zs 6 (by decide)
  have Xbo:=zu 9 0 [13,25,41] (by decide)
  have Xbq:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xbr:=zu 7 1 [6,5,39] (by decide)
  have Xbu:=zl 11 1 [10,9,3,27,43] (by decide)
  have Xbw:=zu 5 0 [7,21,37] (by decide)
  have Xby:=zl 14 0 [15,12,10,30,46] (by decide)
  have XbA:=zu 9 1 [11,25,41] (by decide)
  have XbB:=zu 3 1 [2,7,11] (by decide)
  have XbD:=zl 17 1 [16,19,21,25,49] (by decide)
  have XbH:=zu 5 1 [7,1,37] (by decide)
  have XbI:=zl 2 1 [3,6,10,18,34] (by decide)
  have XbJ:=zu 6 1 [7,14,38] (by decide)
  have XbK:=zl 9 1 [8,11,13,25,41] (by decide)
  have XbL:=zu 3 1 [1,7,11] (by decide)
  have XbM:=zl 7 0 [6,5,3,15,39] (by decide)
  have XbP:=zl 13 0 [12,15,9,5,29] (by decide)
  have XbQ:=zl 5 1 [4,7,13,21,37] (by decide)
  have XbR:=zu 9 0 [11,25,41] (by decide)
  have XbS:=zu 3 0 [7,11,35] (by decide)
  have XbT:=zl 6 1 [7,2,14,22,38] (by decide)
  have XbV:=zu 3 1 [11,19,35] (by decide)
  have XbW:=zu 7 1 [6,5,3] (by decide)
  have XbX:=zu 11 0 [9,3,27] (by decide)
  have XbY:=zu 18 1 [19,26,50] (by decide)
  have XbZ:=zs 5 (by decide)
  have Xcb:=zl 13 0 [12,9,5,29,45] (by decide)
  have Xcd:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xcf:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xch:=zs 12 (by decide)
  have Xcj:=zs 9 (by decide)
  have Xck:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xcn:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xcp:=zu 7 1 [5,23,39] (by decide)
  have Xcs:=zl 5 1 [4,7,1,13,21] (by decide)
  have Xct:=zs 3 (by decide)
  have Xcu:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xcv:=zu 3 1 [7,11,19] (by decide)
  have Xcw:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xcz:=zl 7 1 [6,5,3,23,39] (by decide)
  have XcA:=zl 13 0 [12,15,9,5,45] (by decide)
  have XcB:=zl 5 1 [4,1,13,21,37] (by decide)
  have XcC:=zl 14 1 [12,10,6,30,46] (by decide)
  have XcD:=zu 3 0 [7,19,35] (by decide)
  have XcE:=zl 6 1 [4,2,14,22,38] (by decide)
  have XcG:=zs 17 (by decide)
  have XcH:=zl 3 1 [2,1,7,11,19] (by decide)
  have XcK:=zl 13 0 [15,9,5,29,45] (by decide)
  have XcL:=zu 9 1 [8,11,41] (by decide)
  have XcM:=zl 3 0 [2,1,11,19,35] (by decide)
  have XcO:=zl 3 1 [2,7,11,19,35] (by decide)
  have XcP:=zs 19 (by decide)
  have XcT:=zu 53 1 [55,61,37] (by decide)
  have XcU:=zu 57 1 [56,59,41] (by decide)
  have XcV:=zu 30 0 [31,26,14] (by decide)
  have XcX:=zu 35 1 [34,39,51] (by decide)
  have XcZ:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xda:=zu 54 1 [55,50,38] (by decide)
  have Xdb:=zu 25 1 [17,9,57] (by decide)
  have Xdc:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xdd:=zl 57 1 [56,59,61,41,25] (by decide)
  have Xde:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xdf:=zu 21 0 [20,17,53] (by decide)
  have Xdg:=zu 39 1 [38,47,55] (by decide)
  have Xdj:=zu 33 1 [35,37,41] (by decide)
  have Xdk:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xdl:=zu 23 1 [31,7,55] (by decide)
  have Xdm:=zu 27 0 [31,19,59] (by decide)
  have Xdp:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xdq:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xdr:=zu 57 1 [59,61,49] (by decide)
  have Xds:=zu 30 1 [31,26,14] (by decide)
  have Xdu:=zu 35 1 [33,51,3] (by decide)
  have Xdv:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xdw:=zu 39 0 [35,47,7] (by decide)
  have Xdy:=zs 58 (by decide)
  have Xdz:=zs 37 (by decide)
  have XdA:=zu 51 1 [50,55,59] (by decide)
  have XdB:=zu 21 0 [23,5,53] (by decide)
  have XdC:=zu 39 1 [37,35,55] (by decide)
  have XdE:=zs 59 (by decide)
  have XdF:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XdG:=zl 51 1 [50,49,59,35,19] (by decide)
  have XdH:=zu 53 0 [55,37,21] (by decide)
  have XdI:=zl 23 1 [22,19,31,7,55] (by decide)
  have XdJ:=zl 41 0 [40,43,45,33,9] (by decide)
  have XdK:=zl 27 0 [26,25,19,11,59] (by decide)
  have XdL:=zu 19 1 [18,23,3] (by decide)
  have XdM:=zu 39 0 [38,35,55] (by decide)
  have XdN:=zs 54 (by decide)
  have XdO:=zu 25 1 [24,29,17] (by decide)
  have XdQ:=zu 57 1 [59,49,25] (by decide)
  have XdR:=zl 30 1 [31,28,26,22,14] (by decide)
  have XdS:=zu 45 0 [44,37,13] (by decide)
  have XdU:=zl 20 1 [21,22,16,28,52] (by decide)
  have XdV:=zl 54 1 [52,50,62,38,22] (by decide)
  have XdW:=zu 26 0 [24,30,18] (by decide)
  have XdZ:=zu 37 0 [39,33,5] (by decide)
  have Xea:=zu 51 1 [49,55,59] (by decide)
  have Xeb:=zu 39 1 [37,55,7] (by decide)
  have Xec:=zu 27 0 [26,31,19] (by decide)
  have Xee:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xeg:=zu 38 1 [34,54,6] (by decide)
  have Xeh:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xei:=zl 29 1 [28,31,21,13,61] (by decide)
  have Xek:=zu 19 1 [17,23,51] (by decide)
  have Xel:=zu 39 0 [38,55,7] (by decide)
  have Xem:=zu 25 1 [24,9,57] (by decide)
  have Xen:=zu 57 1 [61,41,25] (by decide)
  have Xeo:=zl 30 1 [31,26,22,14,62] (by decide)
  have Xeq:=zs 36 (by decide)
  have Xer:=zu 51 0 [55,59,35] (by decide)
  have Xes:=zu 21 0 [20,23,17] (by decide)
  have Xev:=zu 33 0 [35,41,49] (by decide)
  have Xew:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xex:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xey:=zu 51 1 [49,59,19] (by decide)
  have Xez:=zu 23 0 [21,7,55] (by decide)
  have XeA:=zu 39 1 [47,55,7] (by decide)
  have XeB:=zu 27 0 [26,11,59] (by decide)
  have XeD:=zl 18 1 [19,16,22,26,50] (by decide)
  have XeE:=zl 37 1 [36,39,45,53,5] (by decide)
  have XeG:=zl 38 0 [39,36,34,46,54] (by decide)
  have XeI:=zu 23 1 [19,31,7] (by decide)
  have XeJ:=zu 55 1 [51,39,23] (by decide)
  have XeK:=zu 27 0 [25,19,59] (by decide)
  have XeL:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XeM:=zl 34 1 [35,32,38,50,2] (by decide)
  have XeN:=zu 19 0 [23,27,3] (by decide)
  have XeO:=zl 38 1 [36,34,46,54,6] (by decide)
  have XeP:=zs 25 (by decide)
  have XeR:=zu 57 1 [56,59,25] (by decide)
  have XeS:=zu 30 0 [31,26,62] (by decide)
  have XeV:=zu 39 0 [37,47,7] (by decide)
  have XeW:=zu 54 1 [55,62,38] (by decide)
  have XeX:=zs 43 (by decide)
  have XeY:=zl 57 1 [56,59,49,41,25] (by decide)
  have Xfa:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xfb:=zu 21 0 [20,5,53] (by decide)
  have Xfc:=zu 39 1 [38,47,7] (by decide)
  have Xfd:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xfg:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xfh:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xfi:=zu 19 0 [18,23,27] (by decide)
  have Xfj:=zu 53 0 [55,49,61] (by decide)
  have Xfk:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xfl:=zu 27 0 [31,11,59] (by decide)
  have Xfo:=zu 19 1 [18,17,23] (by decide)
  have Xfp:=zu 39 0 [38,37,55] (by decide)
  have Xfq:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xfr:=zu 25 0 [27,17,9] (by decide)
  have Xfs:=zu 57 1 [59,61,41] (by decide)
  have Xft:=zu 30 1 [31,26,62] (by decide)
  have Xfv:=zu 35 1 [39,43,51] (by decide)
  have Xfx:=zs 20 (by decide)
  have Xfy:=zu 39 0 [35,55,7] (by decide)
  have Xfz:=zl 54 1 [55,52,50,38,22] (by decide)
  have XfC:=zu 37 0 [36,33,53] (by decide)
  have XfD:=zu 51 1 [50,55,19] (by decide)
  have XfE:=zu 21 0 [17,5,53] (by decide)
  have XfF:=zl 55 0 [54,53,63,39,23] (by decide)
  have XfG:=zu 27 0 [26,25,31] (by decide)
  have XfI:=zu 59 0 [58,51,27] (by decide)
  have XfJ:=zl 33 1 [32,35,37,41,49] (by decide)
  have XfL:=zl 51 1 [50,55,59,35,19] (by decide)
  have XfM:=zu 19 0 [18,27,51] (by decide)
  have XfN:=zu 38 1 [39,54,6] (by decide)
  have XfO:=zl 41 0 [40,43,45,57,9] (by decide)
  have XfP:=zu 29 1 [31,25,61] (by decide)
  have XfQ:=zl 35 0 [34,33,39,43,51] (by decide)
  have XfS:=zu 39 0 [38,35,7] (by decide)
  have XfT:=zu 54 0 [55,62,38] (by decide)
  have XfU:=zu 25 1 [24,29,57] (by decide)
  have XfW:=zu 57 1 [59,41,25] (by decide)
  have XfX:=zl 30 1 [31,28,26,22,62] (by decide)
  have XfY:=zu 45 0 [44,61,13] (by decide)
  have XfZ:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xga:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xgb:=zs 55 (by decide)
  have Xgd:=zs 47 (by decide)
  have Xge:=zu 37 0 [39,53,5] (by decide)
  have Xgf:=zu 51 1 [49,55,35] (by decide)
  have Xgg:=zu 23 0 [21,19,55] (by decide)
  have Xgh:=zu 39 1 [35,47,55] (by decide)
  have Xgi:=zu 55 1 [54,53,39] (by decide)
  have Xgj:=zu 27 0 [26,31,11] (by decide)
  have Xgl:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xgn:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xgp:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xgq:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xgs:=zl 29 1 [28,25,21,13,61] (by decide)
  have Xgu:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xgw:=zu 19 1 [17,3,51] (by decide)
  have Xgx:=zu 54 1 [55,52,62] (by decide)
  have Xgy:=zu 25 1 [29,17,9] (by decide)
  have XgA:=zu 57 1 [49,41,25] (by decide)
  have XgB:=zl 30 1 [28,26,22,14,62] (by decide)
  have XgE:=zu 51 0 [55,59,19] (by decide)
  have XgF:=zu 21 0 [20,23,5] (by decide)
  have XgG:=zu 39 1 [38,35,47] (by decide)
  have XgH:=zu 26 1 [30,18,10] (by decide)
  have XgK:=zu 33 0 [35,41,1] (by decide)
  have XgL:=zl 47 0 [46,45,39,63,15] (by decide)
  have XgM:=zl 37 0 [36,39,33,53,5] (by decide)
  have XgN:=zu 51 1 [55,59,35] (by decide)
  have XgO:=zu 23 0 [19,31,7] (by decide)
  have XgP:=zu 27 0 [25,31,19] (by decide)
  have XgQ:=zl 59 1 [58,63,51,43,27] (by decide)
  have XgS:=zl 18 1 [19,16,22,2,50] (by decide)
  have XgT:=zl 37 1 [36,33,45,53,5] (by decide)
  have XgV:=zc 4 (by decide)
  have XgW:=zu 19 0 [18,17,27] (by decide)
  have XgX:=zl 38 0 [39,36,34,46,6] (by decide)
  have XgY:=zl 52 1 [53,54,60,36,20] (by decide)
  have XgZ:=zu 23 1 [19,31,55] (by decide)
  have Xha:=zu 27 0 [25,11,59] (by decide)
  have Xhb:=zs 35 (by decide)
  have Xhc:=zu 19 0 [23,27,51] (by decide)
  have Xhd:=zs 39 (by decide)
  have Xhe:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xhf:=zu 25 0 [24,27,17] (by decide)
  have Xhh:=zu 57 1 [56,61,41] (by decide)
  have Xhi:=zu 30 0 [31,14,62] (by decide)
  have Xhl:=zu 39 0 [37,55,7] (by decide)
  have Xhm:=zu 54 1 [52,62,38] (by decide)
  have Xhn:=zs 26 (by decide)
  have Xhp:=zl 57 1 [56,61,49,41,25] (by decide)
  have Xhq:=zu 21 0 [23,17,5] (by decide)
  have Xhr:=zu 39 1 [38,55,7] (by decide)
  have Xhs:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xhu:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xhv:=zu 53 0 [55,61,37] (by decide)
  have Xhw:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xhx:=zs 41 (by decide)
  have Xhy:=zl 55 1 [54,51,63,39,23] (by decide)
  have XhB:=zu 39 0 [38,37,7] (by decide)
  have XhC:=zl 53 1 [52,49,61,37,21] (by decide)
  have XhD:=zu 57 1 [59,61,25] (by decide)
  have XhE:=zu 30 1 [31,14,62] (by decide)
  have XhF:=zu 45 0 [44,41,13] (by decide)
  have XhG:=zl 35 1 [34,33,39,43,51] (by decide)
  have XhI:=zu 39 0 [47,55,7] (by decide)
  have XhJ:=zl 54 1 [55,52,62,38,22] (by decide)
  have XhK:=zu 26 0 [27,30,10] (by decide)
  have XhN:=zu 37 0 [36,33,5] (by decide)
  have XhO:=zu 51 1 [50,59,35] (by decide)
  have XhP:=zs 23 (by decide)
  have XhQ:=zu 39 1 [37,47,55] (by decide)
  have XhR:=zl 55 0 [54,51,63,39,23] (by decide)
  have XhS:=zu 27 0 [26,25,11] (by decide)
  have XhT:=zl 59 0 [58,57,63,51,43] (by decide)
  have XhU:=zl 33 1 [32,35,37,41,1] (by decide)
  have XhW:=zu 37 1 [39,53,5] (by decide)
  have XhX:=zl 51 1 [49,55,59,35,19] (by decide)
  have XhY:=zu 53 0 [61,37,21] (by decide)
  have XhZ:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xia:=zl 29 1 [28,31,25,21,13] (by decide)
  have Xib:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xid:=zu 19 1 [18,3,51] (by decide)
  have Xie:=zu 39 0 [38,47,55] (by decide)
  have Xif:=zu 54 0 [52,62,38] (by decide)
  have Xig:=zu 57 1 [61,49,41] (by decide)
  have Xii:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xij:=zs 51 (by decide)
  have Xik:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xil:=zu 39 1 [38,37,47] (by decide)
  have Xim:=zu 55 0 [54,53,51] (by decide)
  have Xip:=zs 33 (by decide)
  have Xiq:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xir:=zu 37 0 [33,53,5] (by decide)
  have Xis:=zu 51 1 [49,55,19] (by decide)
  have Xit:=zu 23 0 [21,31,7] (by decide)
  have Xiu:=zu 39 1 [35,47,7] (by decide)
  have Xiv:=zu 27 0 [26,31,59] (by decide)
  have Xix:=zs 34 (by decide)
  have XiA:=zl 38 1 [39,36,34,46,6] (by decide)
  have XiB:=zu 53 1 [55,49,61] (by decide)
  have XiC:=zl 24 1 [25,26,28,16,56] (by decide)
  have XiF:=zl 29 1 [31,25,21,13,61] (by decide)
  have XiG:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XiH:=zl 35 0 [33,39,43,51,3] (by decide)
  have XiJ:=zu 39 0 [37,35,55] (by decide)
  have XiK:=zu 54 1 [55,52,38] (by decide)
  have XiL:=zu 25 1 [29,17,57] (by decide)
  have XiN:=zl 57 1 [56,59,61,49,41] (by decide)
  have XiO:=zs 31 (by decide)
  have XiR:=zu 51 0 [55,35,19] (by decide)
  have XiS:=zu 21 0 [20,23,53] (by decide)
  have XiV:=zl 33 0 [32,35,37,49,1] (by decide)
  have XiW:=zl 47 0 [46,43,39,63,15] (by decide)
  have XiX:=zl 37 0 [36,39,45,53,5] (by decide)
  have XiY:=zu 51 1 [55,59,19] (by decide)
  have XiZ:=zl 39 1 [38,37,35,55,7] (by decide)
  have Xjb:=zs 60 (by decide)
  have Xjd:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xje:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xjg:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xjh:=zs 53 (by decide)
  have Xji:=zu 23 1 [19,7,55] (by decide)
  have Xjj:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xjk:=zu 27 0 [31,19,11] (by decide)
  have Xjl:=zu 35 0 [34,33,51] (by decide)
  have Xjm:=zu 39 0 [38,37,35] (by decide)
  have Xjn:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xjo:=zu 25 0 [24,27,9] (by decide)
  have Xjq:=zu 57 1 [56,61,25] (by decide)
  have Xjr:=zu 30 0 [26,14,62] (by decide)
  have Xjs:=zu 45 0 [44,47,13] (by decide)
  have Xjt:=zu 35 1 [33,39,3] (by decide)
  have Xjv:=zl 19 1 [18,23,27,3,51] (by decide)
  have Xjw:=zu 39 0 [35,47,55] (by decide)
  have Xjx:=zu 54 1 [50,62,38] (by decide)
  have Xjz:=zl 57 1 [59,61,49,41,25] (by decide)
  have XjA:=zl 31 0 [30,29,23,15,63] (by decide)
  have XjB:=zl 36 1 [37,38,32,52,4] (by decide)
  have XjC:=zu 21 0 [23,17,53] (by decide)
  have XjD:=zu 39 1 [37,35,47] (by decide)
  have XjE:=zl 26 1 [27,30,18,10,58] (by decide)
  have XjG:=zl 51 1 [50,49,55,35,19] (by decide)
  have XjH:=zu 53 0 [55,61,21] (by decide)
  have XjI:=zl 41 0 [40,43,45,33,57] (by decide)
  have XjJ:=zl 55 1 [53,51,63,39,23] (by decide)
  have XjK:=zu 35 0 [33,51,3] (by decide)
  have XjM:=zu 39 0 [38,35,47] (by decide)
  have XjN:=zl 53 1 [55,49,61,37,21] (by decide)
  have XjP:=zu 57 1 [59,49,41] (by decide)
  have XjQ:=zu 30 1 [26,14,62] (by decide)
  have XjS:=zl 35 1 [34,33,39,43,3] (by decide)
  have XjU:=zl 20 1 [21,22,16,28,4] (by decide)
  have XjV:=zl 54 1 [55,50,62,38,22] (by decide)
  have XjW:=zu 26 0 [27,30,58] (by decide)
  have XjY:=zu 37 0 [39,33,53] (by decide)
  have XjZ:=zu 51 1 [50,59,19] (by decide)
  have Xka:=zu 39 1 [37,47,7] (by decide)
  have Xkb:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xkc:=zu 27 0 [26,25,59] (by decide)
  have Xkd:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xkf:=zu 19 0 [17,23,27] (by decide)
  have Xkg:=zu 38 1 [36,54,6] (by decide)
  have Xkh:=zu 53 1 [52,55,61] (by decide)
  have Xki:=zu 41 1 [33,57,9] (by decide)
  have Xkk:=zl 29 1 [28,31,25,13,61] (by decide)
  have Xkn:=zu 19 1 [17,23,3] (by decide)
  have Xko:=zu 54 0 [50,62,38] (by decide)
  have Xkp:=zu 25 1 [24,17,57] (by decide)
  have Xkq:=zu 57 1 [61,49,25] (by decide)
  have Xkr:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xkt:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xku:=zu 39 1 [38,37,55] (by decide)
  have Xkx:=zu 33 0 [35,37,41] (by decide)
  have Xky:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xkz:=zl 37 0 [36,39,33,45,53] (by decide)
  have XkA:=zu 51 1 [49,59,35] (by decide)
  have XkB:=zu 23 0 [21,31,55] (by decide)
  have XkC:=zu 39 1 [35,55,7] (by decide)
  have XkD:=zu 55 1 [54,51,39] (by decide)
  have XkE:=zu 27 0 [26,19,11] (by decide)
  have XkG:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XkH:=zl 18 1 [19,16,22,26,2] (by decide)
  have XkI:=zl 37 1 [36,39,33,53,5] (by decide)
  have XkJ:=zu 19 0 [17,27,51] (by decide)
  have XkK:=zu 53 1 [55,49,37] (by decide)
  have XkL:=zl 24 1 [25,28,16,8,56] (by decide)
  have XkN:=zu 57 1 [56,59,61] (by decide)
  have XkO:=zs 30 (by decide)
  have XkP:=zs 45 (by decide)
  have XkQ:=zl 19 1 [18,17,23,27,3] (by decide)
  have XkR:=zu 39 0 [37,35,7] (by decide)
  have XkS:=zu 54 1 [55,50,62] (by decide)
  have XkT:=zu 25 1 [29,9,57] (by decide)
  have XkV:=zl 57 1 [56,59,61,49,25] (by decide)
  have XkY:=zu 51 0 [59,35,19] (by decide)
  have XkZ:=zu 21 0 [20,17,5] (by decide)
  have Xlb:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xlc:=zu 23 0 [31,7,55] (by decide)
  have Xld:=zu 55 1 [53,51,23] (by decide)
  have Xlg:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xlj:=zu 38 0 [39,54,6] (by decide)
  have Xlk:=zl 23 0 [22,19,31,7,55] (by decide)
  have Xll:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xlm:=zu 55 1 [53,39,23] (by decide)
  have Xln:=zu 7 1 [6,15,39] (by decide)
  have Xlo:=zu 27 0 [25,19,11] (by decide)
  have Xlp:=zu 11 1 [10,9,15] (by decide)
  have Xlr:=zu 19 0 [17,3,51] (by decide)
  have Xls:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xlt:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xlw:=zu 39 0 [37,47,55] (by decide)
  have Xlx:=zu 9 1 [8,25,41] (by decide)
  have Xly:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xlz:=zl 45 1 [47,41,37,61,13] (by decide)
  have XlA:=zu 15 1 [14,7,47] (by decide)
  have XlC:=zl 3 0 [2,7,11,19,35] (by decide)
  have XlD:=zu 55 0 [53,51,39] (by decide)
  have XlE:=zl 26 1 [27,24,30,18,58] (by decide)
  have XlF:=zu 47 1 [43,39,15] (by decide)
  have XlG:=zu 17 1 [19,25,49] (by decide)
  have XlH:=zu 37 1 [36,39,53] (by decide)
  have XlI:=zu 51 1 [59,35,19] (by decide)
  have XlJ:=zu 19 0 [18,17,51] (by decide)
  have XlK:=zu 53 0 [52,61,37] (by decide)
  have XlM:=zl 55 1 [54,53,51,39,23] (by decide)
  have XlN:=zu 35 0 [34,51,3] (by decide)
  have XlO:=zu 19 0 [27,3,51] (by decide)
  have XlP:=zu 39 0 [38,37,47] (by decide)
  have XlQ:=zu 25 0 [24,17,9] (by decide)
  have XlS:=zl 54 1 [55,52,50,62,22] (by decide)
  have XlT:=zl 6 0 [7,2,14,22,38] (by decide)
  have XlU:=zu 26 0 [27,24,18] (by decide)
  have XlV:=zl 31 0 [30,27,23,15,63] (by decide)
  have XlX:=zu 15 1 [11,31,47] (by decide)
  have XlY:=zu 3 1 [2,11,35] (by decide)
  have XlZ:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xma:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xmc:=zu 33 1 [37,49,1] (by decide)
  have Xmd:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xme:=zu 37 1 [39,33,5] (by decide)
  have Xmf:=zc 10 (by decide)
  have Xmg:=zu 19 0 [18,27,3] (by decide)
  have Xmh:=zu 38 1 [39,34,6] (by decide)
  have Xmi:=zs 56 (by decide)
  have Xmj:=zu 7 1 [3,15,23] (by decide)
  have Xml:=zu 35 0 [39,51,3] (by decide)
  have Xmn:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xmo:=zu 14 1 [15,10,6] (by decide)
  have Xmp:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xmq:=zu 3 0 [2,11,35] (by decide)
  have Xmr:=zl 39 0 [37,35,47,55,7] (by decide)
  have Xms:=zu 31 1 [29,23,15] (by decide)
  have Xmu:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xmv:=zu 23 0 [21,19,7] (by decide)
  have Xmw:=zu 55 1 [54,53,51] (by decide)
  have Xmx:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xmy:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xmz:=zu 37 1 [45,53,5] (by decide)
  have XmC:=zu 19 0 [17,23,3] (by decide)
  have XmD:=zu 53 1 [52,55,37] (by decide)
  have XmE:=zu 24 1 [25,26,56] (by decide)
  have XmG:=zl 35 0 [34,33,43,51,3] (by decide)
  have XmI:=zl 54 0 [55,52,50,38,22] (by decide)
  have XmK:=zu 15 1 [14,11,7] (by decide)
  have XmL:=zu 3 0 [11,19,35] (by decide)
  have XmM:=zu 39 1 [38,37,7] (by decide)
  have XmN:=zu 55 0 [54,53,23] (by decide)
  have XmO:=zl 26 0 [27,30,18,10,58] (by decide)
  have XmP:=zu 17 0 [19,21,25] (by decide)
  have XmQ:=zu 55 1 [54,51,23] (by decide)
  have XmR:=zu 7 1 [6,5,23] (by decide)
  have XmT:=zu 59 1 [57,51,43] (by decide)
  have XmU:=zs 49 (by decide)
  have XmV:=zu 19 0 [18,17,23] (by decide)
  have XmX:=zl 39 1 [37,35,47,55,7] (by decide)
  have XmY:=zu 7 1 [6,23,39] (by decide)
  have XmZ:=zu 11 1 [9,15,3] (by decide)
  have Xnb:=zu 53 1 [49,61,37] (by decide)
  have Xnd:=zu 35 1 [34,39,3] (by decide)
  have Xne:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xnf:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xng:=zu 9 1 [11,1,41] (by decide)
  have Xnh:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xnj:=zu 15 1 [14,31,47] (by decide)
  have Xnk:=zl 3 0 [1,7,11,19,35] (by decide)
  have Xnl:=zu 55 0 [53,51,23] (by decide)
  have Xnm:=zu 7 0 [6,23,39] (by decide)
  have Xnn:=zu 33 1 [35,37,1] (by decide)
  have Xno:=zu 37 1 [36,39,5] (by decide)
  have Xnp:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xnr:=zl 23 1 [22,21,19,31,55] (by decide)
  have Xnt:=zu 7 1 [5,15,23] (by decide)
  have Xnu:=zu 12 0 [13,8,44] (by decide)
  have Xnv:=zu 35 0 [33,39,51] (by decide)
  have Xnw:=zu 5 1 [4,7,37] (by decide)
  have Xny:=zu 9 0 [8,13,25] (by decide)
  have Xnz:=zu 26 0 [27,30,18] (by decide)
  have XnA:=zl 31 0 [29,27,23,15,63] (by decide)
  have XnC:=zc 2 (by decide)
  have XnD:=zu 15 1 [7,31,47] (by decide)
  have XnE:=zc 11 (by decide)
  have XnF:=zu 3 1 [2,19,35] (by decide)
  have XnG:=zu 39 1 [37,35,7] (by decide)
  have XnH:=zu 7 0 [3,23,39] (by decide)
  have XnI:=zu 37 1 [39,45,5] (by decide)
  have XnJ:=zu 53 0 [49,61,37] (by decide)
  have XnK:=zs 24 (by decide)
  have XnM:=zu 7 1 [3,15,39] (by decide)
  have XnO:=zl 1 1 [3,5,9,17,33] (by decide)
  have XnP:=zu 19 1 [18,23,51] (by decide)
  have XnQ:=zl 5 1 [4,7,1,21,37] (by decide)
  have XnR:=zu 14 1 [15,10,30] (by decide)
  have XnS:=zl 50 1 [51,54,58,34,18] (by decide)
  have XnT:=zu 3 0 [7,11,19] (by decide)
  have XnU:=zu 39 1 [38,37,35] (by decide)
  have XnV:=zu 26 0 [24,30,10] (by decide)
  have XnX:=zl 31 1 [30,29,27,23,63] (by decide)
  have XnY:=zl 15 1 [14,13,7,31,47] (by decide)
  have XnZ:=zu 3 1 [7,19,35] (by decide)
  have Xoa:=zl 59 0 [58,57,51,43,27] (by decide)
  have Xoc:=zu 19 0 [17,23,51] (by decide)
  have Xod:=zu 53 1 [52,61,37] (by decide)
  have Xoe:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xoi:=zu 39 0 [37,35,47] (by decide)
  have Xoj:=zu 15 1 [14,11,31] (by decide)
  have Xok:=zl 3 0 [2,1,7,11,19] (by decide)
  have Xol:=zu 55 0 [54,51,39] (by decide)
  have Xom:=zu 7 0 [6,5,3] (by decide)
  have Xon:=zu 17 0 [21,25,49] (by decide)
  have Xoo:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xop:=zu 55 1 [54,39,23] (by decide)
  have Xor:=zl 11 0 [10,9,15,27,43] (by decide)
  have Xou:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xov:=zu 7 1 [5,3,15] (by decide)
  have Xoy:=zu 35 1 [33,39,51] (by decide)
  have Xoz:=zl 19 1 [18,17,27,3,51] (by decide)
  have XoA:=zl 6 0 [7,4,2,14,22] (by decide)
  have XoB:=zl 31 0 [30,29,27,15,63] (by decide)
  have XoD:=zu 15 1 [11,7,31] (by decide)
  have XoF:=zl 51 0 [50,55,59,35,19] (by decide)
  have XoG:=zu 55 0 [53,39,23] (by decide)
  have XoH:=zu 7 0 [5,3,23] (by decide)
  have XoJ:=zu 33 1 [35,41,1] (by decide)
  have XoL:=zu 37 1 [36,53,5] (by decide)
  have XoM:=zu 19 0 [18,23,3] (by decide)
  have XoN:=zu 38 1 [39,36,54] (by decide)
  have XoO:=zu 7 1 [5,15,39] (by decide)
  have XoP:=zu 27 0 [19,11,59] (by decide)
  have XoQ:=zu 12 0 [13,4,44] (by decide)
  have XoR:=zu 35 0 [33,39,3] (by decide)
  have XoS:=zu 19 1 [18,17,3] (by decide)
  have XoT:=zl 25 0 [24,27,29,9,57] (by decide)
  have XoV:=zu 9 0 [8,13,41] (by decide)
  have XoW:=zu 14 1 [15,12,6] (by decide)
  have XoX:=zl 20 0 [22,16,28,4,52] (by decide)
  have XoY:=zu 31 1 [30,29,15] (by decide)
  have Xpa:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xpb:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xpc:=zs 18 (by decide)
  have Xpe:=zu 19 0 [18,3,51] (by decide)
  have Xpf:=zu 38 1 [36,34,6] (by decide)
  have Xpg:=zu 41 1 [45,57,9] (by decide)
  have Xpi:=zu 7 1 [15,23,39] (by decide)
  have Xpk:=zs 2 (by decide)
  have Xpl:=zu 25 1 [24,17,9] (by decide)
  have Xpn:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xpo:=zu 14 1 [15,6,30] (by decide)
  have Xpp:=zu 26 0 [24,18,10] (by decide)
  have Xpq:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xpr:=zu 55 1 [54,53,23] (by decide)
  have Xps:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xpt:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xpv:=zu 19 0 [17,27,3] (by decide)
  have Xpw:=zu 19 1 [23,3,51] (by decide)
  have Xpx:=zu 6 0 [7,4,14] (by decide)
  have Xpy:=zu 15 1 [14,11,47] (by decide)
  have Xpz:=zl 3 0 [2,1,7,19,35] (by decide)
  have XpA:=zu 39 1 [38,35,55] (by decide)
  have XpB:=zu 55 0 [54,51,23] (by decide)
  have XpC:=zu 7 0 [6,5,39] (by decide)
  have XpD:=zu 26 1 [30,18,58] (by decide)
  have XpE:=zl 17 0 [16,19,25,1,49] (by decide)
  have XpF:=zu 23 0 [19,31,55] (by decide)
  have XpG:=zu 55 1 [53,51,39] (by decide)
  have XpH:=zu 7 1 [6,3,15] (by decide)
  have XpI:=zu 27 0 [25,31,11] (by decide)
  have XpJ:=zl 11 0 [10,15,3,27,43] (by decide)
  have XpL:=zu 19 0 [18,17,3] (by decide)
  have XpO:=zu 7 1 [5,3,23] (by decide)
  have XpR:=zu 19 0 [23,3,51] (by decide)
  have XpS:=zu 5 0 [1,13,37] (by decide)
  have XpT:=zl 6 0 [7,4,2,22,38] (by decide)
  have XpU:=zu 26 0 [27,24,30] (by decide)
  have XpV:=zu 9 1 [1,25,41] (by decide)
  have XpX:=zu 15 1 [11,7,47] (by decide)
  have XpY:=zl 51 0 [49,55,59,35,19] (by decide)
  have XpZ:=zu 3 1 [2,7,35] (by decide)
  have Xqa:=zu 55 0 [51,39,23] (by decide)
  have Xqb:=zu 7 0 [5,3,39] (by decide)
  have Xqc:=zl 58 1 [59,56,62,50,26] (by decide)
  have Xqd:=zu 33 1 [37,41,1] (by decide)
  have Xqf:=zu 37 1 [39,33,53] (by decide)
  have Xqg:=zu 19 0 [18,23,51] (by decide)
  have Xqh:=zu 38 1 [39,34,54] (by decide)
  have Xqj:=zl 23 1 [22,21,31,7,55] (by decide)
  have Xqk:=zl 27 0 [26,25,31,19,11] (by decide)
  have Xqm:=zu 19 1 [18,17,51] (by decide)
  have Xqn:=zl 25 0 [27,29,17,9,57] (by decide)
  have Xqo:=zu 9 0 [11,13,1] (by decide)
  have Xqp:=zu 14 1 [15,12,30] (by decide)
  have Xqq:=zl 39 0 [38,37,35,55,7] (by decide)
  have Xqr:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xqt:=zu 31 1 [30,23,15] (by decide)
  have Xqv:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xqw:=zu 23 0 [21,19,31] (by decide)
  have Xqy:=zl 59 0 [58,57,63,51,27] (by decide)
  have Xqz:=zl 18 0 [19,16,22,2,50] (by decide)
  have XqA:=zu 37 1 [33,53,5] (by decide)
  have XqD:=zl 24 0 [25,28,16,8,56] (by decide)
  have XqE:=zl 35 0 [34,33,39,51,3] (by decide)
  have XqG:=zu 39 0 [38,47,7] (by decide)
  have XqI:=zu 9 0 [13,1,25] (by decide)
  have XqJ:=zl 35 1 [33,39,43,51,3] (by decide)
  have XqK:=zu 51 0 [50,55,35] (by decide)
  have XqL:=zu 55 0 [54,53,39] (by decide)
  have XqM:=zl 26 0 [27,24,30,10,58] (by decide)
  have XqN:=zu 7 1 [6,5,15] (by decide)
  have XqP:=zl 59 0 [57,63,51,43,27] (by decide)
  have XqQ:=zl 11 0 [10,9,15,3,27] (by decide)
  have XqS:=zl 38 1 [39,36,46,54,6] (by decide)
  have XqT:=zu 5 0 [7,1,13] (by decide)
  have XqU:=zu 35 1 [34,33,3] (by decide)
  have XqX:=zu 6 0 [7,2,14] (by decide)
  have XqY:=zu 31 0 [30,27,23] (by decide)
  have XqZ:=zu 15 1 [14,7,31] (by decide)
  have Xra:=zu 39 1 [38,35,7] (by decide)
  have Xrb:=zu 55 0 [54,39,23] (by decide)
  have Xrc:=zu 7 0 [6,3,23] (by decide)
  have Xrd:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xrf:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xrg:=zu 47 1 [45,39,15] (by decide)
  have Xrh:=zu 17 1 [19,25,1] (by decide)
  have Xri:=zu 51 1 [55,35,19] (by decide)
  have Xrj:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xrk:=zu 7 1 [6,15,23] (by decide)
  have Xrl:=zu 27 0 [25,31,59] (by decide)
  have Xrm:=zl 11 0 [9,15,3,27,43] (by decide)
  have Xro:=zs 38 (by decide)
  have Xrp:=zu 3 1 [1,7,19] (by decide)
  have Xrq:=zs 1 (by decide)
  have Xrr:=zl 7 1 [6,5,15,23,39] (by decide)
  have Xrs:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xrt:=zu 6 1 [7,4,14] (by decide)
  have Xru:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xrv:=zu 3 1 [1,11,19] (by decide)
  have Xrw:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xrx:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xry:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xrz:=zu 9 1 [11,1,25] (by decide)
  have XrA:=zu 3 1 [2,7,19] (by decide)
  have XrB:=zl 11 1 [10,9,15,3,43] (by decide)
  have XrC:=zl 11 1 [9,15,3,27,43] (by decide)
  have XrD:=zl 7 1 [6,5,3,15,23] (by decide)
  have XrE:=zu 7 0 [6,5,23] (by decide)
  have XrF:=zl 7 1 [5,3,15,23,39] (by decide)
  have XrG:=zl 14 1 [15,12,6,30,46] (by decide)
  have XrH:=zu 6 1 [7,2,14] (by decide)
  have XrI:=zl 11 1 [10,9,15,27,43] (by decide)
  have XrJ:=zu 7 1 [6,3,39] (by decide)
  have XrK:=zu 9 1 [8,11,25] (by decide)
  have XrL:=zu 5 0 [1,13,21] (by decide)
  have XrM:=zl 14 1 [15,10,6,30,46] (by decide)
  have XrN:=zb 44 0 (by decide)
  have XrO:=zp true [28,31,41] [] 0 0 (by decide)
  have XrP:=zp true [14,37,62] [] 0 0 (by decide)
  have XrQ:=zp true [35,37,61] [] 0 0 (by decide)
  have XrR:=zp true [7,28,61] [] 0 0 (by decide)
  have XrS:=zp true [25,28,37] [] 0 0 (by decide)
  have XrT:=zb 13 0 (by decide)
  have XrU:=zb 51 5 (by decide)
  have XrV:=zp true [14,22,59] [] 0 0 (by decide)
  have XrW:=zp true [28,37,59] [] 0 0 (by decide)
  have XrX:=zp true [19,22,35] [] 0 0 (by decide)
  have XrY:=zp true [22,28,47] [] 0 0 (by decide)
  have XrZ:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xsa:=zp true [11,26,35] [] 0 0 (by decide)
  have Xsb:=zp true [25,35,47] [] 0 0 (by decide)
  have Xsc:=zp false [5,23,63] [] 0 0 (by decide)
  have Xsd:=zb 18 0 (by decide)
  have Xse:=zb 59 4 (by decide)
  have Xsf:=zp true [14,26,37] [] 0 0 (by decide)
  have Xsg:=zp true [28,55,59] [] 0 0 (by decide)
  have Xsh:=zp true [22,37,38] [] 0 0 (by decide)
  have Xsi:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xsj:=zp true [11,31,35] [] 0 0 (by decide)
  have Xsk:=zp true [26,28,35] [] 0 0 (by decide)
  have Xsl:=zb 31 1 (by decide)
  have Xsm:=zb 62 4 (by decide)
  have Xsn:=zp true [14,31,35] [] 0 0 (by decide)
  have Xso:=zp true [31,38,41] [] 0 0 (by decide)
  have Xsp:=zp true [7,25,61] [] 0 0 (by decide)
  have Xsq:=zp true [11,19,31] [] 0 0 (by decide)
  have Xsr:=zp true [22,47,61] [] 0 0 (by decide)
  have Xss:=zp true [11,37,38] [] 0 0 (by decide)
  have Xst:=zb 38 1 (by decide)
  have Xsu:=zb 47 1 (by decide)
  have Xsv:=zp true [14,19,55] [] 0 0 (by decide)
  have Xsw:=zp true [28,31,61] [] 0 0 (by decide)
  have Xsx:=zp true [7,14,26] [] 0 0 (by decide)
  have Xsy:=zp true [35,38,62] [] 0 0 (by decide)
  have Xsz:=zp true [7,31,38] [] 0 0 (by decide)
  have XsB:=zp false [5,20,23] [] 0 0 (by decide)
  have XsC:=zb 13 4 (by decide)
  have XsD:=zp true [28,38,55] [] 0 0 (by decide)
  have XsE:=zp true [7,37,59] [] 0 0 (by decide)
  have XsF:=zp true [22,28,62] [] 0 0 (by decide)
  have XsG:=zu 61 1 [57,53,29] (by decide)
  have XsH:=zp true [25,37,38] [] 0 0 (by decide)
  have XsI:=zb 61 0 (by decide)
  have XsJ:=zp true [14,26,61] [] 0 0 (by decide)
  have XsK:=zp true [28,59,62] [] 0 0 (by decide)
  have XsL:=zp false [17,23,63] [] 0 0 (by decide)
  have XsM:=zp true [7,22,59] [] 0 0 (by decide)
  have XsN:=zp true [11,14,31] [] 0 0 (by decide)
  have XsO:=zp true [22,37,62] [] 0 0 (by decide)
  have XsP:=zp true [11,31,55] [] 0 0 (by decide)
  have XsQ:=zp true [26,28,47] [] 0 0 (by decide)
  have XsR:=zp false [5,39,63] [] 0 0 (by decide)
  have XsS:=zb 31 5 (by decide)
  have XsT:=zp true [7,11,22] [] 0 0 (by decide)
  have XsU:=zp true [14,31,55] [] 0 0 (by decide)
  have XsV:=zp true [31,41,61] [] 0 0 (by decide)
  have XsW:=zp true [22,55,62] [] 0 0 (by decide)
  have XsX:=zb 7 1 (by decide)
  have XsY:=zp true [11,38,55] [] 0 0 (by decide)
  have XsZ:=zp false [9,17,23] [] 0 0 (by decide)
  have Xta:=zp true [14,22,28] [] 0 0 (by decide)
  have Xtb:=zp true [28,35,41] [] 0 0 (by decide)
  have Xtc:=zp true [35,59,61] [] 0 0 (by decide)
  have Xtd:=zp true [22,26,55] [] 0 0 (by decide)
  have Xtf:=zp false [5,20,53] [] 0 0 (by decide)
  have Xtg:=zb 14 2 (by decide)
  have Xth:=zc 9 (by decide)
  have Xti:=zp true [14,25,41] [] 0 0 (by decide)
  have Xtj:=zp true [28,41,47] [] 0 0 (by decide)
  have Xtk:=zp false [17,18,51] [] 0 0 (by decide)
  have Xtl:=zp true [19,25,47] [] 0 0 (by decide)
  have Xtm:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xtn:=zp true [11,28,37] [] 0 0 (by decide)
  have Xto:=zb 61 3 (by decide)
  have Xtp:=zp true [14,28,37] [] 0 0 (by decide)
  have Xtq:=zp true [31,35,41] [] 0 0 (by decide)
  have Xtr:=zp true [7,25,28] [] 0 0 (by decide)
  have Xts:=zp true [19,35,37] [] 0 0 (by decide)
  have Xtt:=zp true [22,38,59] [] 0 0 (by decide)
  have Xtu:=zp false [3,33,39] [] 0 0 (by decide)
  have Xtv:=zp true [11,35,37] [] 0 0 (by decide)
  have Xtw:=zp true [26,28,62] [] 0 0 (by decide)
  have Xtx:=zb 35 1 (by decide)
  have Xty:=zp true [7,11,31] [] 0 0 (by decide)
  have Xtz:=zp true [7,26,62] [] 0 0 (by decide)
  have XtA:=zp true [22,25,28] [] 0 0 (by decide)
  have XtB:=zp true [11,22,26] [] 0 0 (by decide)
  have XtC:=zp false [5,17,20] [] 0 0 (by decide)
  have XtD:=zb 7 5 (by decide)
  have XtE:=zb 41 1 (by decide)
  have XtF:=zp true [28,35,61] [] 0 0 (by decide)
  have XtG:=zp true [37,38,61] [] 0 0 (by decide)
  have XtH:=zp false [20,53,63] [] 0 0 (by decide)
  have XtI:=zp true [22,28,35] [] 0 0 (by decide)
  have XtJ:=zl 61 0 [60,63,57,53,29] (by decide)
  have XtK:=zp true [11,25,61] [] 0 0 (by decide)
  have XtL:=zb 59 1 (by decide)
  have XtM:=zp true [28,47,55] [] 0 0 (by decide)
  have XtN:=zp true [7,22,28] [] 0 0 (by decide)
  have XtO:=zp false [23,53,63] [] 0 0 (by decide)
  have XtP:=zp true [22,35,37] [] 0 0 (by decide)
  have XtQ:=zl 62 0 [60,58,54,46,30] (by decide)
  have XtR:=zp true [11,28,55] [] 0 0 (by decide)
  have XtS:=zc 6 (by decide)
  have XtT:=zp true [14,28,55] [] 0 0 (by decide)
  have XtU:=zp true [11,35,55] [] 0 0 (by decide)
  have XtV:=zp true [26,31,41] [] 0 0 (by decide)
  have XtW:=zb 37 1 (by decide)
  have XtX:=zp true [14,35,62] [] 0 0 (by decide)
  have XtY:=zp false [20,23,24] [] 0 0 (by decide)
  have XtZ:=zp true [7,28,38] [] 0 0 (by decide)
  have Xua:=zp false [51,53,63] [] 0 0 (by decide)
  have Xub:=zp true [11,22,37] [] 0 0 (by decide)
  have Xuc:=zp true [25,26,61] [] 0 0 (by decide)
  have Xud:=zb 11 2 (by decide)
  have Xue:=zb 41 5 (by decide)
  have Xuf:=zb 44 1 (by decide)
  have Xug:=zp true [14,19,28] [] 0 0 (by decide)
  have Xuh:=zp true [28,31,47] [] 0 0 (by decide)
  have Xui:=zp true [7,28,62] [] 0 0 (by decide)
  have Xuj:=zp true [22,25,62] [] 0 0 (by decide)
  have Xuk:=zp true [11,22,61] [] 0 0 (by decide)
  have Xul:=zp true [25,28,38] [] 0 0 (by decide)
  have Xum:=zb 13 1 (by decide)
  have Xun:=zp true [14,22,61] [] 0 0 (by decide)
  have Xuo:=zp true [28,37,61] [] 0 0 (by decide)
  have Xup:=zp true [22,28,55] [] 0 0 (by decide)
  have Xuq:=zp true [11,26,37] [] 0 0 (by decide)
  have Xur:=zp true [28,55,61] [] 0 0 (by decide)
  have Xus:=zp true [7,22,41] [] 0 0 (by decide)
  have Xut:=zp true [22,37,41] [] 0 0 (by decide)
  have Xuu:=zl 62 1 [63,60,54,46,30] (by decide)
  have Xuv:=zp true [11,31,37] [] 0 0 (by decide)
  have Xuw:=zp true [26,28,37] [] 0 0 (by decide)
  have Xux:=zb 62 5 (by decide)
  have Xuy:=zp true [14,31,37] [] 0 0 (by decide)
  have Xuz:=zp true [31,38,55] [] 0 0 (by decide)
  have XuA:=zp true [22,47,62] [] 0 0 (by decide)
  have XuB:=zp false [5,9,20] [] 0 0 (by decide)
  have XuC:=zp true [11,37,55] [] 0 0 (by decide)
  have XuD:=zp true [26,35,47] [] 0 0 (by decide)
  have XuE:=zb 38 2 (by decide)
  have XuF:=zb 47 2 (by decide)
  have XuG:=zp true [14,19,61] [] 0 0 (by decide)
  have XuH:=zp true [28,31,62] [] 0 0 (by decide)
  have XuI:=zp true [7,14,28] [] 0 0 (by decide)
  have XuJ:=zp true [14,41,61] [] 0 0 (by decide)
  have XuL:=zb 13 5 (by decide)
  have XuM:=zp true [14,25,35] [] 0 0 (by decide)
  have XuN:=zp true [28,38,59] [] 0 0 (by decide)
  have XuO:=zp false [17,18,23] [] 0 0 (by decide)
  have XuP:=zp true [7,19,47] [] 0 0 (by decide)
  have XuQ:=zp true [7,37,61] [] 0 0 (by decide)
  have XuR:=zp true [22,31,37] [] 0 0 (by decide)
  have XuS:=zp true [25,37,47] [] 0 0 (by decide)
  have XuT:=zb 61 1 (by decide)
  have XuU:=zp true [28,61,62] [] 0 0 (by decide)
  have XuV:=zp true [7,22,61] [] 0 0 (by decide)
  have XuW:=zp true [19,31,41] [] 0 0 (by decide)
  have XuX:=zp true [11,14,35] [] 0 0 (by decide)
  have XuY:=zp true [26,28,55] [] 0 0 (by decide)
  have XuZ:=zp true [14,31,61] [] 0 0 (by decide)
  have Xva:=zp false [18,23,51] [] 0 0 (by decide)
  have Xvb:=zp true [7,26,37] [] 0 0 (by decide)
  have Xvc:=zp true [11,38,61] [] 0 0 (by decide)
  have Xvd:=zb 47 5 (by decide)
  have Xve:=zp true [14,22,31] [] 0 0 (by decide)
  have Xvf:=zp true [28,35,47] [] 0 0 (by decide)
  have Xvg:=zp true [14,55,61] [] 0 0 (by decide)
  have Xvh:=zp true [35,61,62] [] 0 0 (by decide)
  have Xvi:=zp true [22,26,61] [] 0 0 (by decide)
  have Xvj:=zp true [28,41,55] [] 0 0 (by decide)
  have Xvk:=zp false [17,20,23] [] 0 0 (by decide)
  have Xvl:=zp true [7,19,62] [] 0 0 (by decide)
  have Xvm:=zp true [19,26,28] [] 0 0 (by decide)
  have Xvn:=zp true [7,41,61] [] 0 0 (by decide)
  have Xvo:=zp true [22,31,59] [] 0 0 (by decide)
  have Xvp:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xvq:=zp true [11,28,38] [] 0 0 (by decide)
  have Xvr:=zb 61 4 (by decide)
  have Xvs:=zp true [22,38,61] [] 0 0 (by decide)
  have Xvt:=zp true [11,35,38] [] 0 0 (by decide)
  have Xvu:=zp true [26,31,35] [] 0 0 (by decide)
  have Xvv:=zb 35 2 (by decide)
  have Xvw:=zp true [7,11,35] [] 0 0 (by decide)
  have Xvx:=zp true [14,35,55] [] 0 0 (by decide)
  have Xvy:=zp true [31,55,61] [] 0 0 (by decide)
  have Xvz:=zp true [7,28,31] [] 0 0 (by decide)
  have XvA:=zp true [22,25,31] [] 0 0 (by decide)
  have XvB:=zp false [30,51,63] [] 0 0 (by decide)
  have XvC:=zp true [11,22,28] [] 0 0 (by decide)
  have XvD:=zp true [25,26,37] [] 0 0 (by decide)
  have XvE:=zp false [5,17,23] [] 0 0 (by decide)
  have XvF:=zb 9 4 (by decide)
  have XvG:=zp false [9,20,23] [] 0 0 (by decide)
  have XvH:=zb 41 2 (by decide)
  have XvI:=zb 51 1 (by decide)
  have XvJ:=zp true [28,35,62] [] 0 0 (by decide)
  have XvK:=zp true [7,35,55] [] 0 0 (by decide)
  have XvL:=zp true [22,28,37] [] 0 0 (by decide)
  have XvM:=zp false [3,5,39] [] 0 0 (by decide)
  have XvN:=zl 61 0 [60,63,57,45,29] (by decide)
  have XvO:=zb 59 2 (by decide)
  have XvP:=zp true [14,26,28] [] 0 0 (by decide)
  have XvQ:=zp true [28,47,59] [] 0 0 (by decide)
  have XvR:=zp false [17,20,53] [] 0 0 (by decide)
  have XvS:=zp true [22,35,55] [] 0 0 (by decide)
  have XvT:=zp true [11,28,59] [] 0 0 (by decide)
  have XvU:=zb 27 1 (by decide)
  have XvV:=zb 62 1 (by decide)
  have XvW:=zp true [14,28,59] [] 0 0 (by decide)
  have XvX:=zp true [31,37,38] [] 0 0 (by decide)
  have XvY:=zp true [7,25,47] [] 0 0 (by decide)
  have XvZ:=zp true [19,37,55] [] 0 0 (by decide)
  have Xwa:=zp true [22,41,62] [] 0 0 (by decide)
  have Xwb:=zp true [11,35,59] [] 0 0 (by decide)
  have Xwc:=zb 37 3 (by decide)
  have Xwd:=zp true [7,11,55] [] 0 0 (by decide)
  have Xwe:=zp true [14,37,38] [] 0 0 (by decide)
  have Xwf:=zp true [7,28,47] [] 0 0 (by decide)
  have Xwg:=zp true [11,22,38] [] 0 0 (by decide)
  have Xwh:=zp true [28,31,35] [] 0 0 (by decide)
  have Xwi:=zp false [9,20,53] [] 0 0 (by decide)
  have Xwj:=zb 42 0 (by decide)
  have Xwk:=zp true [14,19,31] [] 0 0 (by decide)
  have Xwl:=zp false [9,23,53] [] 0 0 (by decide)
  have Xwm:=zp true [7,14,22] [] 0 0 (by decide)
  have Xwn:=zp true [14,38,59] [] 0 0 (by decide)
  have Xwo:=zp true [7,31,35] [] 0 0 (by decide)
  have Xwp:=zp true [22,26,28] [] 0 0 (by decide)
  have Xwr:=zp true [11,22,62] [] 0 0 (by decide)
  have Xws:=zb 13 2 (by decide)
  have Xwt:=zp true [14,22,62] [] 0 0 (by decide)
  have Xwu:=zp true [28,37,62] [] 0 0 (by decide)
  have Xwv:=zp true [38,55,61] [] 0 0 (by decide)
  have Xww:=zp true [22,28,59] [] 0 0 (by decide)
  have Xwx:=zc 0 (by decide)
  have Xwy:=zp true [28,55,62] [] 0 0 (by decide)
  have Xwz:=zp false [17,23,51] [] 0 0 (by decide)
  have XwA:=zp true [7,22,47] [] 0 0 (by decide)
  have XwB:=zp true [19,28,61] [] 0 0 (by decide)
  have XwC:=zp true [22,37,55] [] 0 0 (by decide)
  have XwD:=zl 62 1 [63,58,54,46,30] (by decide)
  have XwE:=zp true [11,31,38] [] 0 0 (by decide)
  have XwF:=zp true [26,28,38] [] 0 0 (by decide)
  have XwG:=zb 31 3 (by decide)
  have XwH:=zp true [14,31,38] [] 0 0 (by decide)
  have XwI:=zp true [31,38,61] [] 0 0 (by decide)
  have XwJ:=zp false [17,53,63] [] 0 0 (by decide)
  have XwK:=zp true [7,26,28] [] 0 0 (by decide)
  have XwL:=zp true [22,55,59] [] 0 0 (by decide)
  have XwM:=zp false [5,9,23] [] 0 0 (by decide)
  have XwN:=zp true [11,37,61] [] 0 0 (by decide)
  have XwO:=zp true [26,35,61] [] 0 0 (by decide)
  have XwP:=zb 38 3 (by decide)
  have XwQ:=zb 47 3 (by decide)
  have XwR:=zp true [14,22,25] [] 0 0 (by decide)
  have XwS:=zp true [28,35,37] [] 0 0 (by decide)
  have XwT:=zp true [7,14,31] [] 0 0 (by decide)
  have XwV:=zp true [25,28,61] [] 0 0 (by decide)
  have XwW:=zb 14 0 (by decide)
  have XwX:=zp true [14,25,37] [] 0 0 (by decide)
  have XwY:=zp true [28,38,61] [] 0 0 (by decide)
  have XwZ:=zp true [19,22,62] [] 0 0 (by decide)
  have Xxa:=zp true [38,61,62] [] 0 0 (by decide)
  have Xxb:=zp true [7,37,62] [] 0 0 (by decide)
  have Xxc:=zp true [11,28,31] [] 0 0 (by decide)
  have Xxd:=zp true [25,37,61] [] 0 0 (by decide)
  have Xxe:=zc 7 (by decide)
  have Xxf:=zp true [14,28,31] [] 0 0 (by decide)
  have Xxg:=zp true [31,35,37] [] 0 0 (by decide)
  have Xxh:=zp false [17,24,53] [] 0 0 (by decide)
  have Xxi:=zp true [7,22,62] [] 0 0 (by decide)
  have Xxj:=zp true [22,38,47] [] 0 0 (by decide)
  have Xxk:=zb 0 4 (by decide)
  have Xxl:=zp true [11,31,61] [] 0 0 (by decide)
  have Xxm:=zp true [26,28,59] [] 0 0 (by decide)
  have Xxn:=zb 33 1 (by decide)
  have Xxo:=zp true [14,31,62] [] 0 0 (by decide)
  have Xxp:=zp true [19,55,61] [] 0 0 (by decide)
  have Xxq:=zp true [11,19,61] [] 0 0 (by decide)
  have Xxr:=zp true [22,61,62] [] 0 0 (by decide)
  have Xxs:=zp false [5,9,53] [] 0 0 (by decide)
  have Xxt:=zb 7 3 (by decide)
  have Xxu:=zp true [11,38,62] [] 0 0 (by decide)
  have Xxv:=zb 48 1 (by decide)
  have Xxw:=zp true [14,22,35] [] 0 0 (by decide)
  have Xxx:=zp true [28,35,55] [] 0 0 (by decide)
  have Xxy:=zp true [37,38,55] [] 0 0 (by decide)
  have Xxz:=zp true [7,35,38] [] 0 0 (by decide)
  have XxA:=zs 61 (by decide)
  have XxB:=zb 14 4 (by decide)
  have XxC:=zp true [28,41,59] [] 0 0 (by decide)
  have XxD:=zp false [17,20,24] [] 0 0 (by decide)
  have XxE:=zp true [7,22,25] [] 0 0 (by decide)
  have XxF:=zp true [22,31,61] [] 0 0 (by decide)
  have XxG:=zl 62 0 [63,60,54,46,30] (by decide)
  have XxH:=zp true [11,28,41] [] 0 0 (by decide)
  have XxI:=zb 24 4 (by decide)
  have XxJ:=zb 61 5 (by decide)
  have XxK:=zp true [31,35,55] [] 0 0 (by decide)
  have XxL:=zp true [7,25,35] [] 0 0 (by decide)
  have XxM:=zp true [22,38,62] [] 0 0 (by decide)
  have XxN:=zb 3 0 (by decide)
  have XxO:=zp true [26,31,37] [] 0 0 (by decide)
  have XxP:=zp true [7,11,37] [] 0 0 (by decide)
  have XxQ:=zp true [14,35,59] [] 0 0 (by decide)
  have XxR:=zp true [7,28,35] [] 0 0 (by decide)
  have XxS:=zp false [33,39,63] [] 0 0 (by decide)
  have XxT:=zp true [11,22,31] [] 0 0 (by decide)
  have XxU:=zp true [25,26,38] [] 0 0 (by decide)
  have XxV:=zp true [11,55,61] [] 0 0 (by decide)
  have XxW:=zb 41 3 (by decide)
  have XxX:=zp true [14,22,47] [] 0 0 (by decide)
  have XxY:=zp true [28,37,47] [] 0 0 (by decide)
  have XxZ:=zp true [19,22,28] [] 0 0 (by decide)
  have Xya:=zp true [37,55,59] [] 0 0 (by decide)
  have Xyb:=zp false [23,24,53] [] 0 0 (by decide)
  have Xyc:=zp true [22,28,38] [] 0 0 (by decide)
  have Xyd:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xye:=zp true [11,26,28] [] 0 0 (by decide)
  have Xyf:=zp true [25,35,37] [] 0 0 (by decide)
  have Xyg:=zc 8 (by decide)
  have Xyh:=zp true [14,26,31] [] 0 0 (by decide)
  have Xyi:=zp true [28,47,61] [] 0 0 (by decide)
  have Xyj:=zp true [7,22,35] [] 0 0 (by decide)
  have Xyk:=zp true [22,35,61] [] 0 0 (by decide)
  have Xyl:=zp true [11,28,61] [] 0 0 (by decide)
  have Xym:=zc 5 (by decide)
  have Xyn:=zb 62 2 (by decide)
  have Xyo:=zp true [14,28,61] [] 0 0 (by decide)
  have Xyp:=zp true [31,37,55] [] 0 0 (by decide)
  have Xyq:=zp true [22,47,55] [] 0 0 (by decide)
  have Xyr:=zb 3 5 (by decide)
  have Xys:=zp true [11,35,61] [] 0 0 (by decide)
  have Xyt:=zb 37 4 (by decide)
  have Xyu:=zp true [14,37,55] [] 0 0 (by decide)
  have Xyv:=zp true [35,37,55] [] 0 0 (by decide)
  have Xyw:=zp true [7,28,55] [] 0 0 (by decide)
  have Xyx:=zp true [22,25,47] [] 0 0 (by decide)
  have Xyy:=zp true [25,28,31] [] 0 0 (by decide)
  have Xyz:=zp false [5,17,53] [] 0 0 (by decide)
  have XyA:=zp false [9,23,24] [] 0 0 (by decide)
  have XyB:=zb 42 2 (by decide)
  have XyC:=zb 47 0 (by decide)
  have XyD:=zp true [28,31,59] [] 0 0 (by decide)
  have XyE:=zp true [7,14,25] [] 0 0 (by decide)
  have XyF:=zp true [14,38,61] [] 0 0 (by decide)
  have XyG:=zp true [35,38,59] [] 0 0 (by decide)
  have XyH:=zp false [20,24,53] [] 0 0 (by decide)
  have XyI:=zp true [7,31,37] [] 0 0 (by decide)
  have XyJ:=zp true [22,26,31] [] 0 0 (by decide)
  have XyL:=zp true [25,28,47] [] 0 0 (by decide)
  have XyM:=zb 13 3 (by decide)
  have XyN:=zp true [14,25,26] [] 0 0 (by decide)
  have XyO:=zp true [28,38,47] [] 0 0 (by decide)
  have XyP:=zp true [7,37,55] [] 0 0 (by decide)
  have XyQ:=zp true [22,28,61] [] 0 0 (by decide)
  have XyR:=zc 1 (by decide)
  have XyS:=zp true [28,59,61] [] 0 0 (by decide)
  have XyT:=zp false [17,23,53] [] 0 0 (by decide)
  have XyU:=zp true [7,22,55] [] 0 0 (by decide)
  have XyV:=zp true [19,28,62] [] 0 0 (by decide)
  have XyW:=zp true [11,14,28] [] 0 0 (by decide)
  have XyX:=zp true [22,37,61] [] 0 0 (by decide)
  have XyY:=zl 62 1 [60,58,54,46,30] (by decide)
  have XyZ:=zp true [11,31,41] [] 0 0 (by decide)
  have Xza:=zp true [26,28,41] [] 0 0 (by decide)
  have Xzb:=zb 31 4 (by decide)
  have Xzc:=zp true [14,31,41] [] 0 0 (by decide)
  have Xzd:=zp true [31,41,55] [] 0 0 (by decide)
  have Xze:=zp true [7,26,31] [] 0 0 (by decide)
  have Xzf:=zp true [22,55,61] [] 0 0 (by decide)
  have Xzg:=zb 7 0 (by decide)
  have Xzh:=zp true [26,35,62] [] 0 0 (by decide)
  have Xzi:=zb 47 4 (by decide)
  have Xzj:=zp true [28,35,38] [] 0 0 (by decide)
  have Xzk:=zp true [7,14,35] [] 0 0 (by decide)
  have Xzl:=zp true [7,31,61] [] 0 0 (by decide)
  have Xzm:=zp true [22,26,47] [] 0 0 (by decide)
  have Xzo:=zb 14 1 (by decide)
  have Xzp:=zb 55 3 (by decide)
  have Xzq:=zp true [14,25,38] [] 0 0 (by decide)
  have Xzr:=zp true [28,38,62] [] 0 0 (by decide)
  have Xzs:=zp true [19,25,28] [] 0 0 (by decide)
  have Xzt:=zp true [22,31,41] [] 0 0 (by decide)
  have Xzu:=zs 62 (by decide)
  have Xzv:=zp true [11,28,35] [] 0 0 (by decide)
  have Xzw:=zb 61 2 (by decide)
  have Xzx:=zp true [14,28,35] [] 0 0 (by decide)
  have Xzy:=zp true [31,35,38] [] 0 0 (by decide)
  have Xzz:=zp true [7,25,26] [] 0 0 (by decide)
  have XzA:=zp true [11,14,38] [] 0 0 (by decide)
  have XzB:=zp true [22,38,55] [] 0 0 (by decide)
  have XzC:=zp true [11,31,62] [] 0 0 (by decide)
  have XzD:=zp true [26,28,61] [] 0 0 (by decide)
  have XzE:=zp false [5,53,63] [] 0 0 (by decide)
  have XzF:=zb 33 5 (by decide)
  have XzG:=zp true [7,11,28] [] 0 0 (by decide)
  have XzH:=zp true [7,26,61] [] 0 0 (by decide)
  have XzI:=zp true [22,25,26] [] 0 0 (by decide)
  have XzJ:=zp true [25,26,28] [] 0 0 (by decide)
  have XzK:=zb 41 0 (by decide)
  have XzL:=zb 48 4 (by decide)
  have XzM:=zp true [14,22,37] [] 0 0 (by decide)
  have XzN:=zp true [28,35,59] [] 0 0 (by decide)
  have XzO:=zp true [7,14,61] [] 0 0 (by decide)
  have XzP:=zp true [14,59,61] [] 0 0 (by decide)
  have XzQ:=zp true [37,38,59] [] 0 0 (by decide)
  have XzR:=zp true [22,28,31] [] 0 0 (by decide)
  have XzS:=zl 61 0 [60,63,57,53,45] (by decide)
  have XzT:=zb 14 5 (by decide)
  have XzU:=zb 59 0 (by decide)
  have XzV:=zp true [14,25,61] [] 0 0 (by decide)
  have XzW:=zp true [28,41,62] [] 0 0 (by decide)
  have XzX:=zp true [7,22,26] [] 0 0 (by decide)
  have XzY:=zp true [22,31,62] [] 0 0 (by decide)
  have XzZ:=zl 62 0 [63,58,54,46,30] (by decide)
  have XAa:=zp true [11,28,47] [] 0 0 (by decide)
  have XAb:=zp true [25,47,61] [] 0 0 (by decide)
  have XAc:=zb 62 0 (by decide)
  have XAd:=zp true [14,28,47] [] 0 0 (by decide)
  have XAe:=zp true [31,35,61] [] 0 0 (by decide)
  have XAf:=zp true [7,25,37] [] 0 0 (by decide)
  have XAg:=zp true [19,35,61] [] 0 0 (by decide)
  have XAh:=zp true [11,14,61] [] 0 0 (by decide)
  have XAi:=zb 3 1 (by decide)
  have XAj:=zp true [11,35,47] [] 0 0 (by decide)
  have XAk:=zp true [26,31,38] [] 0 0 (by decide)
  have XAl:=zp true [7,11,38] [] 0 0 (by decide)
  have XAm:=zp true [14,35,61] [] 0 0 (by decide)
  have XAn:=zp true [31,61,62] [] 0 0 (by decide)
  have XAo:=zp true [7,28,37] [] 0 0 (by decide)
  have XAp:=zp true [22,25,37] [] 0 0 (by decide)
  have XAq:=zp false [39,53,63] [] 0 0 (by decide)
  have XAr:=zp true [11,22,35] [] 0 0 (by decide)
  have XAs:=zb 11 1 (by decide)
  have XAt:=zp true [11,55,62] [] 0 0 (by decide)
  have XAu:=zb 41 4 (by decide)
  have XAv:=zp true [14,22,55] [] 0 0 (by decide)
  have XAw:=zp true [28,37,55] [] 0 0 (by decide)
  have XAx:=zp true [37,55,61] [] 0 0 (by decide)
  have XAy:=zp true [7,35,61] [] 0 0 (by decide)
  have XAz:=zp true [22,28,41] [] 0 0 (by decide)
  have XAA:=zl 61 0 [60,57,53,45,29] (by decide)
  have XAB:=zp true [11,26,31] [] 0 0 (by decide)
  have XAC:=zp false [5,23,53] [] 0 0 (by decide)
  have XAD:=zp true [28,47,62] [] 0 0 (by decide)
  have XAE:=zp false [17,23,24] [] 0 0 (by decide)
  have XAF:=zp true [7,22,37] [] 0 0 (by decide)
  have XAG:=zp true [19,28,47] [] 0 0 (by decide)
  have XAH:=zp true [7,61,62] [] 0 0 (by decide)
  have XAI:=zp true [22,35,62] [] 0 0 (by decide)
  have XAJ:=zl 62 1 [63,60,58,54,46] (by decide)
  have XAK:=zp true [11,28,62] [] 0 0 (by decide)
  have XAL:=zb 31 0 (by decide)
  have XAM:=zp true [14,28,62] [] 0 0 (by decide)
  have XAN:=zp true [31,37,61] [] 0 0 (by decide)
  have XAO:=zp true [11,19,28] [] 0 0 (by decide)
  have XAP:=zp true [22,47,59] [] 0 0 (by decide)
  have XAQ:=zp true [11,35,62] [] 0 0 (by decide)
  have XAR:=zp true [26,31,61] [] 0 0 (by decide)
  have XAS:=zb 38 0 (by decide)
  have XAT:=zp true [7,11,61] [] 0 0 (by decide)
  have XAU:=zp true [14,37,61] [] 0 0 (by decide)
  have XAV:=zp false [20,23,53] [] 0 0 (by decide)
  have XAW:=zp true [7,28,59] [] 0 0 (by decide)
  have XAX:=zp true [22,25,55] [] 0 0 (by decide)
  have XAZ:=zp true [25,28,35] [] 0 0 (by decide)
  have XBa:=zp false [5,17,63] [] 0 0 (by decide)
  have XBb:=zb 42 4 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u58 := (R u122 (zs 57 (by decide)) 122)
  have u17 := (R (R (R (R (zp true [22,28] [16] 0 0 (by decide)) u23 23) u29 29) u87 87) u93 93)
  have u81 := (R (R (R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u29 29) u87 87) u93 93)
  have u33 := (R (R (R (R (zp true [22,28] [32] 0 0 (by decide)) u23 23) u29 29) u87 87) u93 93)
  have u97 := (R (R (R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u29 29) u87 87) u93 93)
  have u14 := (R (R (R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u23 23) u29 29) u78 78) u87 87) u93 93)
  have u22 := (R (R (R (R (R (zp true [21,22,28] [] 0 0 (by decide)) u23 23) u29 29) u86 86) u87 87) u93 93)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xab:=bk65.1.2.1.2.2.1
  have Xae:=bk65.2.1.2.1.1
  have Xah:=bk107.1.1.1.1.1
  have Xai:=bk65.1.1.1.2.2.1
  have Xaj:=bk65.2.2.1.2.1.2
  have Xam:=bk65.1.2.1.2.2.2
  have Xaq:=bk65.2.1.1.1.2.1
  have Xau:=bk65.2.2.1.2.2.1
  have Xav:=bk109.1.1.1.1.2
  have Xaw:=bk65.1.2.1.1.2.1
  have XaD:=bk65.2.2.1.1.1
  have XaE:=bk1.2.2.2.2.1.2
  have XaG:=bk1.2.1.2.1.1
  have XaK:=bk43.1.1.2.1.1
  have XaO:=bk65.1.2.1.1.2.2
  have XaR:=bk65.2.1.2.1.2.1
  have XaT:=bk107.1.1.1.1.2.1
  have XaV:=bk65.1.1.2.1.2.1
  have XaW:=bk65.1.2.2.1.1
  have XaY:=bk65.2.1.1.1.2.2
  have Xbb:=bk107.1.1.1.2.1.2
  have Xbd:=bk1.1.2.1.2.1.2
  have Xbe:=bk65.2.2.1.2.2.2
  have Xbp:=bk43.1.1.1.2.1.2
  have Xbs:=bk65.1.1.1.1.2.1
  have Xbt:=bk1.2.2.1.1.2.2
  have Xbv:=bk65.1.2.1.2.1.1
  have Xbx:=bk65.2.2.2.2.1.1
  have Xbz:=bk65.2.1.1.2.1.2
  have XbC:=bk107.1.1.1.1.2.2
  have XbE:=bk65.1.1.2.1.2.2
  have XbF:=bk65.2.2.1.1.2.2
  have XbG:=bk65.1.2.2.1.2.2
  have XbN:=bk107.1.1.1.2.2.1
  have XbO:=bk65.2.2.2.1.1
  have XbU:=bk43.1.1.1.1.1
  have Xca:=bk65.2.2.2.2.2.2
  have Xcc:=bk65.2.1.2.1.2.2
  have Xce:=bk43.1.1.1.2.2.1
  have Xcg:=bk65.1.1.1.2.1
  have Xci:=bk65.1.2.2.1.2.1
  have Xcl:=bk65.2.1.1.2.2.1
  have Xcm:=bk107.1.1.2.1.1
  have Xco:=bk65.1.1.2.2.2.1
  have Xcq:=bk109.1.1.1.2.1
  have Xcr:=bk65.1.2.2.2.1.1
  have Xcx:=bk107.1.1.1.2.2.2
  have Xcy:=bk65.2.1.2.2.2.2
  have XcF:=bk43.1.1.1.1.2.2
  have XcI:=bk65.1.2.1.2.1.2
  have XcJ:=bk65.2.2.2.2.1.2
  have XcN:=bk107.1.1.1.2.1.1
  have XcQ:=bk113.2.1.2.2.2.2
  have XcR:=bk45.2.1.1.2.2.2
  have XcS:=bk49.1.2.2.1.2.2
  have XcW:=bk45.2.2.1.1.2.1
  have XcY:=bk113.2.1.2.1.2.2
  have Xdh:=bk107.2.1.2.2.2.1
  have Xdi:=bk107.2.2.2.2.2.2
  have Xdn:=bk109.1.2.2.2.1
  have Xdo:=bk113.1.2.2.1.2.1
  have Xdt:=bk45.2.1.2.2.1
  have Xdx:=bk43.2.1.2.2.1.1
  have XdD:=bk107.2.1.1.2.2.1
  have XdP:=bk107.2.1.1.1.1
  have XdT:=bk113.2.1.1.1.2.1
  have XdX:=bk43.2.1.2.2.1.2
  have XdY:=bk43.2.2.2.2.2.1
  have Xed:=bk45.1.2.2.2.1
  have Xef:=bk113.1.1.2.1.2.2
  have Xej:=bk109.1.2.1.1.2
  have Xep:=bk109.2.2.1.1.2
  have Xet:=bk107.2.1.2.1.2.2
  have Xeu:=bk107.2.2.2.1.2.2
  have XeC:=bk107.1.1.2.1.2.2
  have XeF:=bk113.2.2.1.1.1
  have XeH:=bk113.2.1.2.2.2.1
  have XeQ:=bk43.1.2.1.2.2.2
  have XeT:=bk45.2.2.1.1.1
  have XeU:=bk113.2.1.2.2.1
  have XeZ:=bk109.1.1.2.2.2.2
  have Xfe:=bk107.2.1.2.2.2.2
  have Xff:=bk107.2.2.2.2.2.1
  have Xfm:=bk109.2.1.1.1.1
  have Xfn:=bk113.1.2.1.2.2.2
  have Xfu:=bk45.2.1.2.2.2.1
  have Xfw:=bk113.2.1.1.2.1
  have XfA:=bk43.2.1.2.1.1
  have XfB:=bk43.2.2.2.2.1.2
  have XfH:=bk107.2.2.1.1.1
  have XfK:=bk113.1.1.1.2.1
  have XfR:=bk113.1.2.2.1.2.2
  have XfV:=bk107.1.2.2.2.1.1
  have Xgc:=bk43.2.1.1.2.2.2
  have Xgk:=bk45.2.1.1.1.1
  have Xgm:=bk113.1.1.2.2.1
  have Xgo:=bk113.2.2.1.2.1
  have Xgr:=bk113.2.2.2.2.1.2
  have Xgt:=bk109.2.1.2.1.1
  have Xgv:=bk49.2.1.2.1.2.1
  have Xgz:=bk107.1.2.1.2.2.2
  have XgC:=bk109.2.1.2.2.1
  have XgD:=bk45.1.1.2.2.1
  have XgI:=bk107.2.1.2.1.2.1
  have XgJ:=bk107.2.2.2.1.2.1
  have XgR:=bk49.1.2.1.2.2.2
  have XgU:=bk113.2.2.2.1.1
  have Xhg:=bk43.1.2.1.2.2.1
  have Xhj:=bk45.2.2.1.1.2.2
  have Xhk:=bk113.2.1.2.1.2.1
  have Xho:=bk43.2.1.2.1.2.2
  have Xht:=bk107.2.1.2.2.1.2
  have Xhz:=bk109.1.2.2.1.2
  have XhA:=bk113.1.2.1.2.2.1
  have XhH:=bk113.2.1.1.1.2.2
  have XhL:=bk43.2.1.2.2.2.1
  have XhM:=bk43.2.2.2.1.2.1
  have XhV:=bk113.1.1.1.2.2.1
  have Xic:=bk113.2.1.1.1.1
  have Xih:=bk109.2.2.1.1.1
  have Xin:=bk43.2.1.1.2.2.1
  have Xio:=bk107.2.2.2.2.1.1
  have Xiw:=bk45.1.2.2.1.2.2
  have Xiy:=bk113.1.2.1.1.1
  have Xiz:=bk113.2.2.1.1.2.2
  have XiD:=bk43.2.1.1.1.1
  have XiE:=bk113.2.2.2.2.2.2
  have XiI:=bk49.2.1.1.2.2.2
  have XiM:=bk107.1.2.1.2.2.1
  have XiP:=bk109.2.1.2.2.2.1
  have XiQ:=bk109.1.1.2.1.1
  have XiT:=bk107.2.1.2.2.1.1
  have XiU:=bk107.2.2.2.1.1
  have Xja:=bk45.1.2.1.2.2.1
  have Xjc:=bk49.1.2.1.2.2.1
  have Xjf:=bk113.2.2.1.2.2.2
  have Xjp:=bk43.2.1.1.2.1.2
  have Xju:=bk113.2.1.2.1.1
  have Xjy:=bk43.2.1.2.1.2.1
  have XjF:=bk107.2.1.1.2.2.2
  have XjL:=bk113.1.2.2.2.2.1
  have XjO:=bk107.1.2.2.2.1.2
  have XjR:=bk45.2.1.2.1.2.1
  have XjT:=bk113.2.1.1.2.2.2
  have XjX:=bk43.2.1.2.2.2.2
  have Xke:=bk113.1.1.1.2.2.2
  have Xkj:=bk113.2.2.2.1.2.1
  have Xkl:=bk109.1.2.1.2.1
  have Xkm:=bk113.1.2.2.2.2.2
  have Xks:=bk109.2.1.2.2.2.2
  have Xkv:=bk43.2.2.1.1.1
  have Xkw:=bk107.2.2.2.2.1.2
  have XkF:=bk43.1.1.2.1.2.2
  have XkM:=bk43.1.2.2.2.1.1
  have XkU:=bk107.2.1.1.2.1.2
  have XkW:=bk109.2.1.2.1.2
  have XkX:=bk109.1.1.2.2.1
  have Xla:=bk107.2.1.2.1.1
  have Xle:=bk45.1.2.1.2.1
  have Xlf:=bk107.1.1.2.2.2.2
  have Xlh:=bk113.2.2.1.2.2.1
  have Xli:=bk1.1.1.1.1.2.1
  have Xlq:=bk107.1.1.2.2.2.1
  have Xlu:=bk43.2.1.1.1.2.1
  have Xlv:=bk65.2.2.2.1.2.2
  have XlB:=bk109.1.1.2.1.2
  have XlL:=bk107.1.2.1.2.1.1
  have XlR:=bk113.2.1.1.2.2.1
  have XlW:=bk43.2.2.1.1.2.1
  have Xmb:=bk107.1.1.2.1.2.1
  have Xmk:=bk109.1.2.1.2.2.2
  have Xmm:=bk113.1.2.2.2.1
  have Xmt:=bk107.2.2.1.1.2.1
  have XmA:=bk49.2.2.1.2.1
  have XmB:=bk1.1.2.1.2.1.1
  have XmF:=bk113.2.2.2.2.2.1
  have XmH:=bk113.1.2.1.2.1
  have XmJ:=bk107.1.2.2.1.1
  have XmS:=bk45.1.2.2.1.2.1
  have XmW:=bk1.2.2.1.2.1.2
  have Xna:=bk49.1.2.2.1.2.1
  have Xnc:=bk65.2.2.2.1.2.1
  have Xni:=bk43.2.2.1.2.1.2
  have Xnq:=bk65.2.2.1.1.2.1
  have Xns:=bk107.1.2.1.2.1.2
  have Xnx:=bk107.1.2.2.2.2.1
  have XnB:=bk107.2.2.1.2.1.2
  have XnL:=bk113.2.2.2.1.2.2
  have XnN:=bk109.1.2.2.1.1
  have XnW:=bk43.2.2.1.2.2.1
  have Xob:=bk1.1.2.2.1.2.2
  have Xof:=bk43.1.2.2.2.1.2
  have Xog:=bk65.2.2.2.2.2.1
  have Xoh:=bk1.2.1.1.2.1.2
  have Xoq:=bk45.1.2.1.2.2.2
  have Xos:=bk107.1.1.2.2.1.2
  have Xot:=bk43.1.2.1.1.2.1
  have Xow:=bk109.1.2.2.2.2.2
  have Xox:=bk49.1.2.1.1.2.2
  have XoC:=bk43.2.2.1.1.2.2
  have XoE:=bk109.1.1.2.2.2.1
  have XoI:=bk107.2.2.1.2.2.1
  have XoK:=bk49.1.1.1.1.2.2
  have XoU:=bk107.1.2.2.2.2.2
  have XoZ:=bk107.2.2.1.1.2.2
  have Xpd:=bk1.1.2.1.2.2.1
  have Xph:=bk113.2.2.2.2.1.1
  have Xpj:=bk109.1.2.1.2.2.1
  have Xpm:=bk107.1.2.2.1.2.1
  have Xpu:=bk1.1.2.1.1.2.1
  have XpK:=bk107.1.1.2.2.1.1
  have XpM:=bk1.2.2.1.2.2.2
  have XpN:=bk107.1.2.1.1.2.1
  have XpP:=bk109.1.2.2.2.2.1
  have XpQ:=bk113.1.2.2.1.1
  have XpW:=bk43.2.2.1.2.1.1
  have Xqe:=bk49.1.1.1.2.1
  have Xqi:=bk65.2.2.1.2.1.1
  have Xql:=bk109.2.1.1.2.2.2
  have Xqs:=bk43.2.2.1.2.2.2
  have Xqu:=bk107.2.2.1.2.1.1
  have Xqx:=bk45.1.2.2.2.2.1
  have XqB:=bk49.2.2.1.1.2.2
  have XqC:=bk1.1.2.1.1.2.2
  have XqF:=bk1.2.1.2.1.2.2
  have XqH:=bk107.1.2.2.1.2.2
  have XqO:=bk45.1.2.2.1.1
  have XqR:=bk113.2.2.1.1.2.1
  have XqV:=bk49.2.1.1.1.2.1
  have XqW:=bk65.2.1.1.2.2.2
  have Xre:=bk107.2.2.1.2.2.2
  have Xrn:=bk49.1.2.1.2.1
  by_cases h80 : (∃ i, (z i).2.val=15 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
    have good : Claims4 f s28635 := ⟨⟨⟨⟨⟨⟨Xli,XrN,Xli,Xli⟩,⟨XcP,(zp true [14,19,26] [] 0 0 (by decide)),XcP,XcP⟩,⟨Xlj,(R (R XrO u29 29) u93 93),Xlj,Xlj⟩,⟨XcQ,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),XcQ,XcQ⟩⟩,⟨⟨Xaa,(zp true [7,11,62] [] 0 0 (by decide)),Xaa,Xaa⟩,⟨(R Xlk u23 23),XrP,(R Xlk u23 23),(R Xlk u23 23)⟩,⟨Xll,XrQ,Xll,Xll⟩,⟨Xlm,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xlm,Xlm⟩⟩,⟨⟨(R u80 Xln 80),(R (R XrR u29 29) u93 93),(R u80 Xln 80),(R u80 Xln 80)⟩,⟨Xlo,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u23 23) u87 87),Xlo,Xlo⟩,⟨XcR,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),XcR,XcR⟩,bk45.2.2.2.1.2.2⟩,⟨⟨(R u80 Xlp 80),(R (R (zp true [11,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R u80 Xlp 80),(R u80 Xlp 80)⟩,⟨Xlq,(R (R XrS u29 29) u93 93),Xlq,Xlq⟩,⟨XcS,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),XcS,XcS⟩,XrT⟩⟩,⟨⟨⟨Xab,XrU,Xab,Xab⟩,⟨Xlr,(R (R XrV u23 23) u87 87),Xlr,Xlr⟩,⟨Xls,(R (R XrW u29 29) u93 93),Xls,Xls⟩,⟨XcT,(R (R (zp false [9,30,63] [] 0 0 (by decide)) u64 64) u128 128),XcT,XcT⟩⟩,⟨⟨(R u22 (R u14 Xac 14) 22),(zp true [7,19,31] [] 0 0 (by decide)),(R u22 (R u14 Xac 14) 22),(R u22 (R u14 Xac 14) 22)⟩,⟨(R (R Xlt u81 81) u93 93),(R (R XrX u23 23) u87 87),(R (R Xlt u81 81) u93 93),(R (R Xlt u81 81) u93 93)⟩,⟨Xlu,(zp true [37,59,61] [] 0 0 (by decide)),Xlu,Xlu⟩,⟨(R u122 XcU 122),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R u122 XcU 122),(R u122 XcU 122)⟩⟩,⟨⟨Xlv,(zp true [7,35,62] [] 0 0 (by decide)),Xlv,Xlv⟩,⟨XcV,(R (R (R (R XrY u23 23) u29 29) u87 87) u93 93),XcV,XcV⟩,⟨XcW,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),XcW,XcW⟩,(R (R (R XrZ u30 30) u58 58) u64 64)⟩,⟨⟨Xad,Xsa,Xad,Xad⟩,⟨XcX,Xsb,XcX,XcX⟩,⟨XcY,(R (R Xsc u64 64) u128 128),XcY,XcY⟩,Xsd⟩⟩,⟨⟨⟨Xae,Xse,Xae,Xae⟩,⟨(R XcZ u92 92),Xsf,(R XcZ u92 92),(R XcZ u92 92)⟩,⟨Xlw,(R (R Xsg u29 29) u93 93),Xlw,Xlw⟩,⟨Xda,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Xda,Xda⟩⟩,⟨⟨Xaf,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u23 23) u87 87),Xaf,Xaf⟩,⟨(R u122 Xdb 122),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R u122 Xdb 122),(R u122 Xdb 122)⟩,⟨(R u107 Xdc 107),(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),(R u107 Xdc 107),(R u107 Xdc 107)⟩,⟨(R u122 Xdd 122),(R (R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R u122 Xdd 122),(R u122 Xdd 122)⟩⟩,⟨⟨Xlx,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u23 23) u87 87),Xlx,Xlx⟩,⟨(R (R Xly u16 16) u30 30),(R (R Xsh u23 23) u87 87),(R (R Xly u16 16) u30 30),(R (R Xly u16 16) u30 30)⟩,⟨(R Xlz u78 78),(zp false [3,24,30] [] 0 0 (by decide)),(R Xlz u78 78),(R Xlz u78 78)⟩,(R Xsi u128 128)⟩,⟨⟨(R u80 XlA 80),Xsj,(R u80 XlA 80),(R u80 XlA 80)⟩,⟨XlB,(R (R Xsk u29 29) u93 93),XlB,XlB⟩,⟨Xde,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xde,Xde⟩,Xsl⟩⟩,⟨⟨⟨XlC,Xsm,XlC,XlC⟩,⟨(R u22 Xdf 22),Xsn,(R u22 Xdf 22),(R u22 Xdf 22)⟩,⟨Xdg,Xso,Xdg,Xdg⟩,⟨XlD,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),XlD,XlD⟩⟩,⟨⟨Xag,Xsp,Xag,Xag⟩,⟨(R XlE u92 92),(zp true [19,38,41] [] 0 0 (by decide)),(R XlE u92 92),(R XlE u92 92)⟩,⟨Xdh,(zp false [18,24] [40] 1 0 (by decide)),Xdh,Xdh⟩,⟨Xdi,(R (zp false [29,30,53] [] 0 0 (by decide)) u30 30),Xdi,Xdi⟩⟩,⟨⟨Xah,Xsq,Xah,Xah⟩,⟨Xdj,(R (R Xsr u23 23) u87 87),Xdj,Xdj⟩,⟨(R u80 XlF 80),(zp false [5,9,18] [] 0 0 (by decide)),(R u80 XlF 80),(R u80 XlF 80)⟩,(zb 6 1 (by decide))⟩,⟨⟨XlG,Xss,XlG,XlG⟩,⟨XlH,(zp true [26,35,37] [] 0 0 (by decide)),XlH,XlH⟩,⟨XlI,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),XlI,XlI⟩,Xst⟩⟩⟩,⟨⟨⟨⟨Xai,Xsu,Xai,Xai⟩,⟨XlJ,Xsv,XlJ,XlJ⟩,⟨Xdk,(R (R Xsw u29 29) u93 93),Xdk,Xdk⟩,⟨XlK,(zp false [9,24,30] [] 0 0 (by decide)),XlK,XlK⟩⟩,⟨⟨Xaj,Xsx,Xaj,Xaj⟩,⟨Xdl,(zp true [14,38,62] [] 0 0 (by decide)),Xdl,Xdl⟩,⟨(R u109 XlL 109),Xsy,(R u109 XlL 109),(R u109 XlL 109)⟩,⟨XlM,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),XlM,XlM⟩⟩,⟨⟨Xak,Xsz,Xak,Xak⟩,⟨Xdm,(R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u87 87),Xdm,Xdm⟩,⟨Xdn,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),Xdn,Xdn⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u45 (R u14 Xal 14) 45),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u29 29) u93 93),(R u45 (R u14 Xal 14) 45),(R u45 (R u14 Xal 14) 45)⟩,⟨XlN,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u29 29) u93 93),XlN,XlN⟩,⟨(R u122 Xdo 122),XsB,(R u122 Xdo 122),(R u122 Xdo 122)⟩,XsC⟩⟩,⟨⟨⟨Xam,(zb 55 0 (by decide)),Xam,Xam⟩,⟨XlO,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u29 29) u93 93),XlO,XlO⟩,⟨XlP,(R (R XsD u29 29) u93 93),XlP,XlP⟩,⟨(R Xdp u86 86),(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xdp u86 86),(R Xdp u86 86)⟩⟩,⟨⟨(R u22 (R u14 Xan 14) 22),(zp true [7,19,41] [] 0 0 (by decide)),(R u22 (R u14 Xan 14) 22),(R u22 (R u14 Xan 14) 22)⟩,⟨XlQ,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u23 23) u87 87),XlQ,XlQ⟩,⟨(R u43 Xdq 43),(zp true [38,59,61] [] 0 0 (by decide)),(R u43 Xdq 43),(R u43 Xdq 43)⟩,⟨(R u122 Xdr 122),(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R u122 Xdr 122),(R u122 Xdr 122)⟩⟩,⟨⟨(R u14 Xao 14),XsE,(R u14 Xao 14),(R u14 Xao 14)⟩,⟨Xds,(R (R (R (R XsF u23 23) u29 29) u87 87) u93 93),Xds,Xds⟩,⟨Xdt,(zp false [3,17,23] [] 0 0 (by decide)),Xdt,Xdt⟩,(R u122 XsG 122)⟩,⟨⟨(R Xap u16 16),(zp true [11,26,59] [] 0 0 (by decide)),(R Xap u16 16),(R Xap u16 16)⟩,⟨Xdu,XsH,Xdu,Xdu⟩,⟨XlR,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),XlR,XlR⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Xaq,XsI,Xaq,Xaq⟩,⟨(R Xdv u92 92),XsJ,(R Xdv u92 92),(R Xdv u92 92)⟩,⟨Xdw,(R (R XsK u29 29) u93 93),Xdw,Xdw⟩,⟨(R XlS u87 87),(R (R XsL u64 64) u128 128),(R XlS u87 87),(R XlS u87 87)⟩⟩,⟨⟨(R XlT u23 23),(R (R XsM u23 23) u87 87),(R XlT u23 23),(R XlT u23 23)⟩,⟨XlU,(zp true [19,31,35] [] 0 0 (by decide)),XlU,XlU⟩,⟨Xdx,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Xdx,Xdx⟩,⟨Xdy,(zp false [24,30,53] [] 0 0 (by decide)),Xdy,Xdy⟩⟩,⟨⟨(R Xar u78 78),XsN,(R Xar u78 78),(R Xar u78 78)⟩,⟨(R (R XlV u16 16) u64 64),(R (R XsO u23 23) u87 87),(R (R XlV u16 16) u64 64),(R (R XlV u16 16) u64 64)⟩,⟨(R u45 XlW 45),(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),(R u45 XlW 45),(R u45 XlW 45)⟩,(zb 0 1 (by decide))⟩,⟨⟨(R u80 XlX 80),XsP,(R u80 XlX 80),(R u80 XlX 80)⟩,⟨Xdz,(R (R XsQ u29 29) u93 93),Xdz,Xdz⟩,⟨XdA,(R (R XsR u64 64) u128 128),XdA,XdA⟩,XsS⟩⟩,⟨⟨⟨XlY,(R (R XsT u23 23) u87 87),XlY,XlY⟩,⟨(R u22 XdB 22),XsU,(R u22 XdB 22),(R u22 XdB 22)⟩,⟨XdC,XsV,XdC,XdC⟩,⟨(R XlZ u64 64),(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),(R XlZ u64 64),(R XlZ u64 64)⟩⟩,⟨⟨Xas,(zp true [7,26,35] [] 0 0 (by decide)),Xas,Xas⟩,⟨Xma,(zp true [19,47,55] [] 0 0 (by decide)),Xma,Xma⟩,⟨XdD,(R (zp false [24,29] [40] 1 0 (by decide)) u30 30),XdD,XdD⟩,⟨XdE,(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),XdE,XdE⟩⟩,⟨⟨Xmb,(zp true [11,19,55] [] 0 0 (by decide)),Xmb,Xmb⟩,⟨Xmc,(R (R XsW u23 23) u87 87),Xmc,Xmc⟩,⟨(R u49 (R (R XdF u17 17) u33 33) 49),(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),(R u49 (R (R XdF u17 17) u33 33) 49),(R u49 (R (R XdF u17 17) u33 33) 49)⟩,XsX⟩,⟨⟨(R Xmd u81 81),XsY,(R Xmd u81 81),(R Xmd u81 81)⟩,⟨Xme,(zp true [26,37,61] [] 0 0 (by decide)),Xme,Xme⟩,⟨XdG,XsZ,XdG,XdG⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Xat 65) u81 81) u97 97),Xmf,(R (R (R u65 Xat 65) u81 81) u97 97),(R (R (R u65 Xat 65) u81 81) u97 97)⟩,⟨Xmg,(R (R (R (R Xta u23 23) u29 29) u87 87) u93 93),Xmg,Xmg⟩,⟨Xmh,(R (R Xtb u29 29) u93 93),Xmh,Xmh⟩,⟨(R u22 XdH 22),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),(R u22 XdH 22),(R u22 XdH 22)⟩⟩,⟨⟨Xau,(zp true [7,14,37] [] 0 0 (by decide)),Xau,Xau⟩,⟨(R XdI u87 87),(zp true [14,47,62] [] 0 0 (by decide)),(R XdI u87 87),(R XdI u87 87)⟩,⟨XdJ,Xtc,XdJ,XdJ⟩,⟨Xmi,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Xmi,Xmi⟩⟩,⟨⟨(R u80 Xmj 80),(zp true [7,31,62] [] 0 0 (by decide)),(R u80 Xmj 80),(R u80 Xmj 80)⟩,⟨XdK,(R (R Xtd u23 23) u87 87),XdK,XdK⟩,⟨Xmk,(zp false [3,5,23] [] 0 0 (by decide)),Xmk,Xmk⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Xav,(zp true [11,25,38] [] 0 0 (by decide)),Xav,Xav⟩,⟨Xml,(zp true [25,31,35] [] 0 0 (by decide)),Xml,Xml⟩,⟨Xmm,Xtf,Xmm,Xmm⟩,Xtg⟩⟩,⟨⟨⟨Xaw,Xth,Xaw,Xaw⟩,⟨XdL,Xti,XdL,XdL⟩,⟨XdM,(R (R Xtj u29 29) u93 93),XdM,XdM⟩,⟨XdN,Xtk,XdN,XdN⟩⟩,⟨⟨(R Xmn u78 78),(zp true [7,19,61] [] 0 0 (by decide)),(R Xmn u78 78),(R Xmn u78 78)⟩,⟨XdO,Xtl,XdO,XdO⟩,⟨XdP,(zp true [47,61,62] [] 0 0 (by decide)),XdP,XdP⟩,⟨(R u122 XdQ 122),(zp false [23,30,53] [] 0 0 (by decide)),(R u122 XdQ 122),(R u122 XdQ 122)⟩⟩,⟨⟨(R u14 Xax 14),(zp true [7,38,59] [] 0 0 (by decide)),(R u14 Xax 14),(R u14 Xax 14)⟩,⟨(R (R XdR u87 87) u93 93),(R (R (zp true [22,31,55] [] 0 0 (by decide)) u23 23) u87 87),(R (R XdR u87 87) u93 93),(R (R XdR u87 87) u93 93)⟩,⟨(R u45 (R u14 XdS 14) 45),(zp false [3,18,23] [] 0 0 (by decide)),(R u45 (R u14 XdS 14) 45),(R u45 (R u14 XdS 14) 45)⟩,(R Xtm u64 64)⟩,⟨⟨(R u80 Xmo 80),(R (R Xtn u29 29) u93 93),(R u80 Xmo 80),(R u80 Xmo 80)⟩,⟨Xmp,(zp true [25,38,55] [] 0 0 (by decide)),Xmp,Xmp⟩,⟨XdT,(R (zp false [5,29,30] [] 0 0 (by decide)) u30 30),XdT,XdT⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨Xmq,Xto,Xmq,Xmq⟩,⟨(R (R (R (R XdU u81 81) u86 86) u87 87) u93 93),(R (R Xtp u29 29) u93 93),(R (R (R (R XdU u81 81) u86 86) u87 87) u93 93),(R (R (R (R XdU u81 81) u86 86) u87 87) u93 93)⟩,⟨Xmr,Xtq,Xmr,Xmr⟩,⟨(R XdV u87 87),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R XdV u87 87),(R XdV u87 87)⟩⟩,⟨⟨(R Xay u87 87),(R (R Xtr u29 29) u93 93),(R Xay u87 87),(R Xay u87 87)⟩,⟨XdW,Xts,XdW,XdW⟩,⟨XdX,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),XdX,XdX⟩,⟨XdY,(R (R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u30 30) u64 64) u92 92) u128 128),XdY,XdY⟩⟩,⟨⟨(R Xaz u78 78),(zp true [11,14,41] [] 0 0 (by decide)),(R Xaz u78 78),(R Xaz u78 78)⟩,⟨(R u80 Xms 80),(R (R Xtt u23 23) u87 87),(R u80 Xms 80),(R u80 Xms 80)⟩,⟨(R u109 Xmt 109),Xtu,(R u109 Xmt 109),(R u109 Xmt 109)⟩,Xmf⟩,⟨⟨(R u80 (R Xmu u78 78) 80),Xtv,(R u80 (R Xmu u78 78) 80),(R u80 (R Xmu u78 78) 80)⟩,⟨XdZ,(R (R Xtw u29 29) u93 93),XdZ,XdZ⟩,⟨Xea,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xea,Xea⟩,Xtx⟩⟩,⟨⟨⟨XaA,Xty,XaA,XaA⟩,⟨(R u22 Xmv 22),(zp true [14,35,38] [] 0 0 (by decide)),(R u22 Xmv 22),(R u22 Xmv 22)⟩,⟨Xeb,(zp true [31,47,62] [] 0 0 (by decide)),Xeb,Xeb⟩,⟨Xmw,(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),Xmw,Xmw⟩⟩,⟨⟨(R XaB u16 16),Xtz,(R XaB u16 16),(R XaB u16 16)⟩,⟨Xec,(R (R (R (R XtA u23 23) u29 29) u87 87) u93 93),Xec,Xec⟩,⟨Xed,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),Xed,Xed⟩,⟨(R (R Xmx u58 58) u64 64),(R (R (R (zp false [29,54,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R (R Xmx u58 58) u64 64),(R (R Xmx u58 58) u64 64)⟩⟩,⟨⟨Xmy,(R (R XtB u23 23) u87 87),Xmy,Xmy⟩,⟨(R Xee u97 97),(zp true [25,26,31] [] 0 0 (by decide)),(R Xee u97 97),(R Xee u97 97)⟩,⟨Xef,XtC,Xef,Xef⟩,XtD⟩,⟨⟨(R XaC u17 17),(zp true [11,47,61] [] 0 0 (by decide)),(R XaC u17 17),(R XaC u17 17)⟩,⟨Xmz,(zp true [26,38,62] [] 0 0 (by decide)),Xmz,Xmz⟩,⟨XmA,(zp false [9,18,30] [] 0 0 (by decide)),XmA,XmA⟩,XtE⟩⟩⟩,⟨⟨⟨⟨XmB,(zb 51 0 (by decide)),XmB,XmB⟩,⟨XmC,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u23 23) u87 87),XmC,XmC⟩,⟨Xeg,(R (R XtF u29 29) u93 93),Xeg,Xeg⟩,⟨XmD,(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),XmD,XmD⟩⟩,⟨⟨XaD,(zp true [7,14,62] [] 0 0 (by decide)),XaD,XaD⟩,⟨XmE,(zp true [14,59,62] [] 0 0 (by decide)),XmE,XmE⟩,⟨Xeh,XtG,Xeh,Xeh⟩,⟨XmF,(R (R XtH u64 64) u128 128),XmF,XmF⟩⟩,⟨⟨XaE,(zp true [7,35,47] [] 0 0 (by decide)),XaE,XaE⟩,⟨(R (R (R Xei u78 78) u86 86) u93 93),(R (R (R (R XtI u23 23) u29 29) u87 87) u93 93),(R (R (R Xei u78 78) u86 86) u93 93),(R (R (R Xei u78 78) u86 86) u93 93)⟩,⟨Xej,(zp false [3,5,30] [] 0 0 (by decide)),Xej,Xej⟩,(R (R (R XtJ u30 30) u58 58) u64 64)⟩,⟨⟨(R (R (R u14 XaF 14) u16 16) u30 30),XtK,(R (R (R u14 XaF 14) u16 16) u30 30),(R (R (R u14 XaF 14) u16 16) u30 30)⟩,⟨XmG,(zp true [25,31,55] [] 0 0 (by decide)),XmG,XmG⟩,⟨XmH,(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),XmH,XmH⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨XaG,XtL,XaG,XaG⟩,⟨Xek,(zp true [14,25,62] [] 0 0 (by decide)),Xek,Xek⟩,⟨Xel,(R (R XtM u29 29) u93 93),Xel,Xel⟩,⟨(R XmI u23 23),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),(R XmI u23 23),(R XmI u23 23)⟩⟩,⟨⟨(R (R XaH u78 78) u86 86),(R (R (R (R XtN u23 23) u29 29) u87 87) u93 93),(R (R XaH u78 78) u86 86),(R (R XaH u78 78) u86 86)⟩,⟨(R u122 Xem 122),(R (R (zp true [19,28,35] [] 0 0 (by decide)) u29 29) u93 93),(R u122 Xem 122),(R u122 Xem 122)⟩,⟨XmJ,(zp false [3,9] [40] 1 0 (by decide)),XmJ,XmJ⟩,⟨(R u122 Xen 122),(R (R XtO u64 64) u128 128),(R u122 Xen 122),(R u122 Xen 122)⟩⟩,⟨⟨(R u14 XaI 14),(zp true [7,47,62] [] 0 0 (by decide)),(R u14 XaI 14),(R u14 XaI 14)⟩,⟨(R Xeo u87 87),(R (R XtP u23 23) u87 87),(R Xeo u87 87),(R Xeo u87 87)⟩,⟨Xep,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),Xep,Xep⟩,XtQ⟩,⟨⟨(R u80 XmK 80),(R (R XtR u29 29) u93 93),(R u80 XmK 80),(R u80 XmK 80)⟩,⟨Xeq,(zp true [25,47,62] [] 0 0 (by decide)),Xeq,Xeq⟩,⟨Xer,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),Xer,Xer⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨XmL,XtS,XmL,XmL⟩,⟨(R u22 Xes 22),(R (R XtT u29 29) u93 93),(R u22 Xes 22),(R u22 Xes 22)⟩,⟨XmM,(zp true [31,35,62] [] 0 0 (by decide)),XmM,XmM⟩,⟨XmN,(R (R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XmN,XmN⟩⟩,⟨⟨XaJ,(zp true [7,25,38] [] 0 0 (by decide)),XaJ,XaJ⟩,⟨XmO,(zp true [19,35,62] [] 0 0 (by decide)),XmO,XmO⟩,⟨Xet,(zp false [17,20] [46] 0 1 (by decide)),Xet,Xet⟩,⟨Xeu,(R (R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xeu,Xeu⟩⟩,⟨⟨XaK,(zp true [11,14,62] [] 0 0 (by decide)),XaK,XaK⟩,⟨Xev,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u23 23) u87 87),Xev,Xev⟩,⟨(R (R Xew u16 16) u64 64),(zp false [5,6,23] [] 0 0 (by decide)),(R (R Xew u16 16) u64 64),(R (R Xew u16 16) u64 64)⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u22 XmP 22),XtU,(R u22 XmP 22),(R u22 XmP 22)⟩,⟨Xex,XtV,Xex,Xex⟩,⟨Xey,(R (R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xey,Xey⟩,XtW⟩⟩,⟨⟨⟨XaL,(zp true [7,11,41] [] 0 0 (by decide)),XaL,XaL⟩,⟨(R u22 Xez 22),XtX,(R u22 Xez 22),(R u22 Xez 22)⟩,⟨XeA,(zp true [35,37,38] [] 0 0 (by decide)),XeA,XeA⟩,⟨XmQ,XtY,XmQ,XmQ⟩⟩,⟨⟨XmR,(R (R XtZ u29 29) u93 93),XmR,XmR⟩,⟨XeB,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u23 23) u87 87),XeB,XeB⟩,⟨XmS,(R (R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92) u128 128),XmS,XmS⟩,⟨(R u122 XmT 122),(R (R Xua u64 64) u128 128),(R u122 XmT 122),(R u122 XmT 122)⟩⟩,⟨⟨(R XaM u16 16),(R (R Xub u23 23) u87 87),(R XaM u16 16),(R XaM u16 16)⟩,⟨XeC,Xuc,XeC,XeC⟩,⟨XmU,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),XmU,XmU⟩,Xud⟩,⟨⟨(R (R XeD u81 81) u87 87),(zp true [11,59,61] [] 0 0 (by decide)),(R (R XeD u81 81) u87 87),(R (R XeD u81 81) u87 87)⟩,⟨XeE,(zp true [26,61,62] [] 0 0 (by decide)),XeE,XeE⟩,⟨XeF,(zp false [9,20,30] [] 0 0 (by decide)),XeF,XeF⟩,Xue⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 XaN 1) u17 17) u33 33),Xuf,(R (R (R u1 XaN 1) u17 17) u33 33),(R (R (R u1 XaN 1) u17 17) u33 33)⟩,⟨XmV,(R (R Xug u29 29) u93 93),XmV,XmV⟩,⟨XeG,(R (R Xuh u29 29) u93 93),XeG,XeG⟩,⟨XeH,(zp false [9,23,30] [] 0 0 (by decide)),XeH,XeH⟩⟩,⟨⟨XmW,(zp true [7,14,19] [] 0 0 (by decide)),XmW,XmW⟩,⟨XeI,(zp true [14,38,55] [] 0 0 (by decide)),XeI,XeI⟩,⟨XmX,(zp true [35,38,41] [] 0 0 (by decide)),XmX,XmX⟩,⟨XeJ,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),XeJ,XeJ⟩⟩,⟨⟨XmY,(R (R Xui u29 29) u93 93),XmY,XmY⟩,⟨XeK,(R (R Xuj u23 23) u87 87),XeK,XeK⟩,⟨(R u45 XeL 45),(R (R (R (zp false [29,63] [40] 1 0 (by decide)) u30 30) u64 64) u128 128),(R u45 XeL 45),(R u45 XeL 45)⟩,bk45.2.2.2.1.2.1⟩,⟨⟨(R u80 XmZ 80),(R (R Xuk u23 23) u87 87),(R u80 XmZ 80),(R u80 XmZ 80)⟩,⟨(R XeM u97 97),(R (R Xul u29 29) u93 93),(R XeM u97 97),(R XeM u97 97)⟩,⟨Xna,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),Xna,Xna⟩,Xum⟩⟩,⟨⟨⟨XaO,(zb 54 0 (by decide)),XaO,XaO⟩,⟨XeN,(R (R Xun u23 23) u87 87),XeN,XeN⟩,⟨XeO,(R (R Xuo u29 29) u93 93),XeO,XeO⟩,⟨Xnb,(zp false [9,39,53] [] 0 0 (by decide)),Xnb,Xnb⟩⟩,⟨⟨(R u14 XaP 14),(zp true [7,19,35] [] 0 0 (by decide)),(R u14 XaP 14),(R u14 XaP 14)⟩,⟨XeP,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u87 87),XeP,XeP⟩,⟨XeQ,(zp true [38,55,59] [] 0 0 (by decide)),XeQ,XeQ⟩,⟨(R u122 XeR 122),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u122 XeR 122),(R u122 XeR 122)⟩⟩,⟨⟨Xnc,(zp true [7,37,38] [] 0 0 (by decide)),Xnc,Xnc⟩,⟨XeS,(R (R (R (R Xup u23 23) u29 29) u87 87) u93 93),XeS,XeS⟩,⟨XeT,(zp false [3,9,17] [] 0 0 (by decide)),XeT,XeT⟩,(R u122 (zu 61 1 [60,57,53] (by decide)) 122)⟩,⟨⟨(R XaQ u16 16),Xuq,(R XaQ u16 16),(R XaQ u16 16)⟩,⟨Xnd,(zp true [25,35,59] [] 0 0 (by decide)),Xnd,Xnd⟩,⟨XeU,(zp false [5,24,30] [] 0 0 (by decide)),XeU,XeU⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨XaR,(zb 59 5 (by decide)),XaR,XaR⟩,⟨Xne,(zp true [14,26,38] [] 0 0 (by decide)),Xne,Xne⟩,⟨XeV,(R (R Xur u29 29) u93 93),XeV,XeV⟩,⟨XeW,(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),XeW,XeW⟩⟩,⟨⟨XaS,(R (R Xus u23 23) u87 87),XaS,XaS⟩,⟨(R Xnf u92 92),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R Xnf u92 92),(R Xnf u92 92)⟩,⟨XeX,(zp false [5,9] [40] 1 0 (by decide)),XeX,XeX⟩,⟨(R u122 XeY 122),(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),(R u122 XeY 122),(R u122 XeY 122)⟩⟩,⟨⟨Xng,(zp true [11,14,25] [] 0 0 (by decide)),Xng,Xng⟩,⟨(R (R Xnh u30 30) u64 64),(R (R Xut u23 23) u87 87),(R (R Xnh u30 30) u64 64),(R (R Xnh u30 30) u64 64)⟩,⟨(R u45 Xni 45),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R u45 Xni 45),(R u45 Xni 45)⟩,(R Xuu u128 128)⟩,⟨⟨(R u80 Xnj 80),Xuv,(R u80 Xnj 80),(R u80 Xnj 80)⟩,⟨XeZ,(R (R Xuw u29 29) u93 93),XeZ,XeZ⟩,⟨Xfa,(zp false [5,39,51] [] 0 0 (by decide)),Xfa,Xfa⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Xnk,Xux,Xnk,Xnk⟩,⟨(R u22 Xfb 22),Xuy,(R u22 Xfb 22),(R u22 Xfb 22)⟩,⟨Xfc,Xuz,Xfc,Xfc⟩,⟨Xnl,(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xnl,Xnl⟩⟩,⟨⟨Xnm,(zp true [7,25,62] [] 0 0 (by decide)),Xnm,Xnm⟩,⟨(R Xfd u92 92),(zp true [19,38,55] [] 0 0 (by decide)),(R Xfd u92 92),(R Xfd u92 92)⟩,⟨Xfe,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),Xfe,Xfe⟩,⟨Xff,(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xff,Xff⟩⟩,⟨⟨XaT,(zp true [11,19,37] [] 0 0 (by decide)),XaT,XaT⟩,⟨Xnn,(R (R XuA u23 23) u87 87),Xnn,Xnn⟩,⟨(R Xfg u128 128),XuB,(R Xfg u128 128),(R Xfg u128 128)⟩,(zb 6 4 (by decide))⟩,⟨⟨(R (R XaU u81 81) u86 86),XuC,(R (R XaU u81 81) u86 86),(R (R XaU u81 81) u86 86)⟩,⟨Xno,XuD,Xno,Xno⟩,⟨Xfh,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xfh,Xfh⟩,XuE⟩⟩⟩,⟨⟨⟨⟨XaV,XuF,XaV,XaV⟩,⟨Xfi,XuG,Xfi,Xfi⟩,⟨Xnp,(R (R XuH u29 29) u93 93),Xnp,Xnp⟩,⟨Xfj,(zp false [9,24,39] [] 0 0 (by decide)),Xfj,Xfj⟩⟩,⟨⟨Xnq,(R (R XuI u29 29) u93 93),Xnq,Xnq⟩,⟨(R (R Xnr u86 86) u87 87),XuJ,(R (R Xnr u86 86) u87 87),(R (R Xnr u86 86) u87 87)⟩,⟨(R u109 Xns 109),(zp true [35,41,61] [] 0 0 (by decide)),(R u109 Xns 109),(R u109 Xns 109)⟩,⟨(R Xfk u128 128),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Xfk u128 128),(R Xfk u128 128)⟩⟩,⟨⟨(R u80 Xnt 80),(zp true [7,31,55] [] 0 0 (by decide)),(R u80 Xnt 80),(R u80 Xnt 80)⟩,⟨Xfl,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),Xfl,Xfl⟩,⟨Xfm,(zp false [3,5,6] [] 0 0 (by decide)),Xfm,Xfm⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u45 (R u14 Xnu 14) 45),(zp true [11,25,31] [] 0 0 (by decide)),(R u45 (R u14 Xnu 14) 45),(R u45 (R u14 Xnu 14) 45)⟩,⟨Xnv,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u29 29) u93 93),Xnv,Xnv⟩,⟨Xfn,(zp false [5,20,24] [] 0 0 (by decide)),Xfn,Xfn⟩,XuL⟩⟩,⟨⟨⟨XaW,(zb 55 1 (by decide)),XaW,XaW⟩,⟨Xfo,XuM,Xfo,Xfo⟩,⟨Xfp,(R (R XuN u29 29) u93 93),Xfp,Xfp⟩,⟨(R Xfq u86 86),XuO,(R Xfq u86 86),(R Xfq u86 86)⟩⟩,⟨⟨Xnw,XuP,Xnw,Xnw⟩,⟨Xfr,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u87 87),Xfr,Xfr⟩,⟨Xnx,(zp true [38,59,62] [] 0 0 (by decide)),Xnx,Xnx⟩,⟨(R u122 Xfs 122),(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),(R u122 Xfs 122),(R u122 Xfs 122)⟩⟩,⟨⟨(R u14 Xny 14),XuQ,(R u14 Xny 14),(R u14 Xny 14)⟩,⟨Xft,(R (R XuR u23 23) u87 87),Xft,Xft⟩,⟨Xfu,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Xfu,Xfu⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨XaX,(zp true [11,26,62] [] 0 0 (by decide)),XaX,XaX⟩,⟨Xfv,XuS,Xfv,Xfv⟩,⟨Xfw,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Xfw,Xfw⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨XaY,XuT,XaY,XaY⟩,⟨Xfx,(zp true [14,26,62] [] 0 0 (by decide)),Xfx,Xfx⟩,⟨Xfy,(R (R XuU u29 29) u93 93),Xfy,Xfy⟩,⟨(R Xfz u87 87),(zp false [17,24,39] [] 0 0 (by decide)),(R Xfz u87 87),(R Xfz u87 87)⟩⟩,⟨⟨XaZ,(R (R XuV u23 23) u87 87),XaZ,XaZ⟩,⟨Xnz,XuW,Xnz,Xnz⟩,⟨XfA,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),XfA,XfA⟩,⟨XfB,(R (R (zp false [24,53,63] [] 0 0 (by decide)) u64 64) u128 128),XfB,XfB⟩⟩,⟨⟨(R Xba u78 78),XuX,(R Xba u78 78),(R Xba u78 78)⟩,⟨(R (R (R XnA u16 16) u30 30) u64 64),(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R XnA u16 16) u30 30) u64 64),(R (R (R XnA u16 16) u30 30) u64 64)⟩,⟨(R u109 XnB 109),(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),(R u109 XnB 109),(R u109 XnB 109)⟩,XnC⟩,⟨⟨(R u80 XnD 80),(zp true [11,31,59] [] 0 0 (by decide)),(R u80 XnD 80),(R u80 XnD 80)⟩,⟨XfC,(R (R XuY u29 29) u93 93),XfC,XfC⟩,⟨XfD,(zp false [5,51,53] [] 0 0 (by decide)),XfD,XfD⟩,XnE⟩⟩,⟨⟨⟨XnF,(zp true [7,11,25] [] 0 0 (by decide)),XnF,XnF⟩,⟨(R u22 XfE 22),XuZ,(R u22 XfE 22),(R u22 XfE 22)⟩,⟨XnG,(zp true [31,47,55] [] 0 0 (by decide)),XnG,XnG⟩,⟨(R XfF u64 64),Xva,(R XfF u64 64),(R XfF u64 64)⟩⟩,⟨⟨XnH,Xvb,XnH,XnH⟩,⟨XfG,(zp true [19,47,61] [] 0 0 (by decide)),XfG,XfG⟩,⟨XfH,(zp false [24,33] [40] 1 0 (by decide)),XfH,XfH⟩,⟨XfI,(R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XfI,XfI⟩⟩,⟨⟨Xbb,(zp true [11,19,59] [] 0 0 (by decide)),Xbb,Xbb⟩,⟨(R XfJ u97 97),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u23 23) u87 87),(R XfJ u97 97),(R XfJ u97 97)⟩,⟨XfK,(zp false [5,9,30] [] 0 0 (by decide)),XfK,XfK⟩,(zb 7 2 (by decide))⟩,⟨⟨(R (R Xbc u81 81) u86 86),Xvc,(R (R Xbc u81 81) u86 86),(R (R Xbc u81 81) u86 86)⟩,⟨XnI,(zp true [26,37,62] [] 0 0 (by decide)),XnI,XnI⟩,⟨XfL,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),XfL,XfL⟩,(zb 39 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xbd,Xvd,Xbd,Xbd⟩,⟨XfM,(R (R Xve u23 23) u87 87),XfM,XfM⟩,⟨XfN,(R (R Xvf u29 29) u93 93),XfN,XfN⟩,⟨XnJ,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),XnJ,XnJ⟩⟩,⟨⟨Xbe,(zp true [7,14,38] [] 0 0 (by decide)),Xbe,Xbe⟩,⟨XnK,Xvg,XnK,XnK⟩,⟨(R XfO u58 58),Xvh,(R XfO u58 58),(R XfO u58 58)⟩,⟨(R u122 XnL 122),(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),(R u122 XnL 122),(R u122 XnL 122)⟩⟩,⟨⟨(R u80 XnM 80),(zp true [7,35,37] [] 0 0 (by decide)),(R u80 XnM 80),(R u80 XnM 80)⟩,⟨XfP,(R (R Xvi u23 23) u87 87),XfP,XfP⟩,⟨XnN,(zp false [3,5,24] [] 0 0 (by decide)),XnN,XnN⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨(R (R Xbf u78 78) u93 93),(zp true [11,25,47] [] 0 0 (by decide)),(R (R Xbf u78 78) u93 93),(R (R Xbf u78 78) u93 93)⟩,⟨XfQ,(zp true [25,31,38] [] 0 0 (by decide)),XfQ,XfQ⟩,⟨XfR,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),XfR,XfR⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨XnO,(zb 55 4 (by decide)),XnO,XnO⟩,⟨XnP,(zp true [14,25,47] [] 0 0 (by decide)),XnP,XnP⟩,⟨XfS,(R (R Xvj u29 29) u93 93),XfS,XfS⟩,⟨XfT,Xvk,XfT,XfT⟩⟩,⟨⟨(R XnQ u86 86),Xvl,(R XnQ u86 86),(R XnQ u86 86)⟩,⟨(R u122 XfU 122),(R (R Xvm u29 29) u93 93),(R u122 XfU 122),(R u122 XfU 122)⟩,⟨XfV,(zp true [55,59,61] [] 0 0 (by decide)),XfV,XfV⟩,⟨(R u122 XfW 122),(zp false [23,33,39] [] 0 0 (by decide)),(R u122 XfW 122),(R u122 XfW 122)⟩⟩,⟨⟨(R u14 Xbg 14),Xvn,(R u14 Xbg 14),(R u14 Xbg 14)⟩,⟨(R (R XfX u87 87) u93 93),(R (R Xvo u23 23) u87 87),(R (R XfX u87 87) u93 93),(R (R XfX u87 87) u93 93)⟩,⟨(R u45 (R u14 XfY 14) 45),(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),(R u45 (R u14 XfY 14) 45),(R u45 (R u14 XfY 14) 45)⟩,(R Xvp u64 64)⟩,⟨⟨(R u80 XnR 80),(R (R Xvq u29 29) u93 93),(R u80 XnR 80),(R u80 XnR 80)⟩,⟨XfZ,(zp true [25,38,61] [] 0 0 (by decide)),XfZ,XfZ⟩,⟨XnS,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),XnS,XnS⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨XnT,Xvr,XnT,XnT⟩,⟨(R (R (R Xga u81 81) u86 86) u87 87),(R (R (zp true [14,28,38] [] 0 0 (by decide)) u29 29) u93 93),(R (R (R Xga u81 81) u86 86) u87 87),(R (R (R Xga u81 81) u86 86) u87 87)⟩,⟨XnU,(zp true [31,35,47] [] 0 0 (by decide)),XnU,XnU⟩,⟨Xgb,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Xgb,Xgb⟩⟩,⟨⟨(R Xbh u87 87),(zp true [7,25,31] [] 0 0 (by decide)),(R Xbh u87 87),(R Xbh u87 87)⟩,⟨XnV,(zp true [19,35,41] [] 0 0 (by decide)),XnV,XnV⟩,⟨Xgc,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Xgc,Xgc⟩,⟨XnW,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),XnW,XnW⟩⟩,⟨⟨Xbi,(zp true [11,14,47] [] 0 0 (by decide)),Xbi,Xbi⟩,⟨(R (R XnX u92 92) u128 128),(R (R Xvs u23 23) u87 87),(R (R XnX u92 92) u128 128),(R (R XnX u92 92) u128 128)⟩,⟨Xgd,(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xgd,Xgd⟩,XnE⟩,⟨⟨(R u80 (R XnY u78 78) 80),Xvt,(R u80 (R XnY u78 78) 80),(R u80 (R XnY u78 78) 80)⟩,⟨Xge,Xvu,Xge,Xge⟩,⟨Xgf,(zp false [6,9,20] [] 0 0 (by decide)),Xgf,Xgf⟩,Xvv⟩⟩,⟨⟨⟨XnZ,Xvw,XnZ,XnZ⟩,⟨(R u22 Xgg 22),Xvx,(R u22 Xgg 22),(R u22 Xgg 22)⟩,⟨Xgh,Xvy,Xgh,Xgh⟩,⟨Xgi,(R (R (R (zp false [18,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xgi,Xgi⟩⟩,⟨⟨(R Xbj u16 16),(R (R Xvz u29 29) u93 93),(R Xbj u16 16),(R Xbj u16 16)⟩,⟨Xgj,(R (R XvA u23 23) u87 87),Xgj,Xgj⟩,⟨Xgk,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Xgk,Xgk⟩,⟨(R Xoa u58 58),(R (R XvB u64 64) u128 128),(R Xoa u58 58),(R Xoa u58 58)⟩⟩,⟨⟨Xbk,(R (R (R (R XvC u23 23) u29 29) u87 87) u93 93),Xbk,Xbk⟩,⟨(R Xgl u97 97),XvD,(R Xgl u97 97),(R Xgl u97 97)⟩,⟨Xgm,XvE,Xgm,Xgm⟩,XvF⟩,⟨⟨Xbl,(zp true [11,47,62] [] 0 0 (by decide)),Xbl,Xbl⟩,⟨Xgn,(zp true [26,41,62] [] 0 0 (by decide)),Xgn,Xgn⟩,⟨Xgo,XvG,Xgo,Xgo⟩,XvH⟩⟩⟩,⟨⟨⟨⟨Xob,XvI,Xob,Xob⟩,⟨Xoc,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),Xoc,Xoc⟩,⟨Xgp,(R (R XvJ u29 29) u93 93),Xgp,Xgp⟩,⟨Xod,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),Xod,Xod⟩⟩,⟨⟨Xoe,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u87 87),Xoe,Xoe⟩,⟨(R (R Xgq u81 81) u93 93),(zp true [14,61,62] [] 0 0 (by decide)),(R (R Xgq u81 81) u93 93),(R (R Xgq u81 81) u93 93)⟩,⟨Xof,(zp true [37,47,61] [] 0 0 (by decide)),Xof,Xof⟩,⟨Xgr,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Xgr,Xgr⟩⟩,⟨⟨Xog,XvK,Xog,Xog⟩,⟨(R (R (R Xgs u78 78) u86 86) u93 93),(R (R (R (R XvL u23 23) u29 29) u87 87) u93 93),(R (R (R Xgs u78 78) u86 86) u93 93),(R (R (R Xgs u78 78) u86 86) u93 93)⟩,⟨Xgt,XvM,Xgt,Xgt⟩,(R (R (R XvN u30 30) u58 58) u64 64)⟩,⟨⟨(R (R (R u14 Xbm 14) u16 16) u30 30),(zp true [11,25,62] [] 0 0 (by decide)),(R (R (R u14 Xbm 14) u16 16) u30 30),(R (R (R u14 Xbm 14) u16 16) u30 30)⟩,⟨Xgu,(zp true [25,31,59] [] 0 0 (by decide)),Xgu,Xgu⟩,⟨Xgv,(zp false [5,23,39] [] 0 0 (by decide)),Xgv,Xgv⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Xoh,XvO,Xoh,Xoh⟩,⟨Xgw,(R (R XvP u29 29) u93 93),Xgw,Xgw⟩,⟨Xoi,(R (R XvQ u29 29) u93 93),Xoi,Xoi⟩,⟨Xgx,XvR,Xgx,Xgx⟩⟩,⟨⟨Xbn,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u23 23) u87 87),Xbn,Xbn⟩,⟨Xgy,(R (R (zp true [19,28,37] [] 0 0 (by decide)) u29 29) u93 93),Xgy,Xgy⟩,⟨Xgz,(zp false [3,23] [40] 1 0 (by decide)),Xgz,Xgz⟩,⟨(R u122 XgA 122),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u122 XgA 122),(R u122 XgA 122)⟩⟩,⟨⟨(R u14 Xbo 14),(zp true [7,59,61] [] 0 0 (by decide)),(R u14 Xbo 14),(R u14 Xbo 14)⟩,⟨(R (R XgB u87 87) u93 93),(R (R XvS u23 23) u87 87),(R (R XgB u87 87) u93 93),(R (R XgB u87 87) u93 93)⟩,⟨XgC,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),XgC,XgC⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R u80 Xoj 80),(R (R XvT u29 29) u93 93),(R u80 Xoj 80),(R u80 Xoj 80)⟩,⟨XgD,(zp true [25,55,61] [] 0 0 (by decide)),XgD,XgD⟩,⟨XgE,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),XgE,XgE⟩,XvU⟩⟩,⟨⟨⟨Xok,XvV,Xok,Xok⟩,⟨(R u22 XgF 22),(R (R XvW u29 29) u93 93),(R u22 XgF 22),(R u22 XgF 22)⟩,⟨XgG,XvX,XgG,XgG⟩,⟨Xol,(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),Xol,Xol⟩⟩,⟨⟨Xom,XvY,Xom,Xom⟩,⟨XgH,XvZ,XgH,XgH⟩,⟨XgI,(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),XgI,XgI⟩,⟨XgJ,(R (R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XgJ,XgJ⟩⟩,⟨⟨Xbp,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u23 23) u87 87),Xbp,Xbp⟩,⟨XgK,(R (R Xwa u23 23) u87 87),XgK,XgK⟩,⟨(R (R XgL u16 16) u64 64),(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),(R (R XgL u16 16) u64 64),(R (R XgL u16 16) u64 64)⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u22 Xon 22),Xwb,(R u22 Xon 22),(R u22 Xon 22)⟩,⟨XgM,(zp true [26,31,47] [] 0 0 (by decide)),XgM,XgM⟩,⟨XgN,(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),XgN,XgN⟩,Xwc⟩⟩,⟨⟨⟨Xbq,Xwd,Xbq,Xbq⟩,⟨XgO,Xwe,XgO,XgO⟩,⟨Xoo,(zp true [35,37,47] [] 0 0 (by decide)),Xoo,Xoo⟩,⟨Xop,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Xop,Xop⟩⟩,⟨⟨Xbr,(R (R Xwf u29 29) u93 93),Xbr,Xbr⟩,⟨XgP,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u23 23) u87 87),XgP,XgP⟩,⟨Xoq,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),Xoq,Xoq⟩,⟨(R (R XgQ u92 92) u128 128),(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XgQ u92 92) u128 128),(R (R XgQ u92 92) u128 128)⟩⟩,⟨⟨(R Xor u16 16),(R (R Xwg u23 23) u87 87),(R Xor u16 16),(R Xor u16 16)⟩,⟨Xos,(zp true [25,26,62] [] 0 0 (by decide)),Xos,Xos⟩,⟨XgR,(zp false [5,17,39] [] 0 0 (by decide)),XgR,XgR⟩,(zb 11 3 (by decide))⟩,⟨⟨(R (R XgS u81 81) u87 87),(zp true [11,61,62] [] 0 0 (by decide)),(R (R XgS u81 81) u87 87),(R (R XgS u81 81) u87 87)⟩,⟨XgT,(R (R Xwh u29 29) u93 93),XgT,XgT⟩,⟨XgU,Xwi,XgU,XgU⟩,Xwj⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbs,XgV,Xbs,Xbs⟩,⟨XgW,Xwk,XgW,XgW⟩,⟨XgX,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u29 29) u93 93),XgX,XgX⟩,⟨XgY,Xwl,XgY,XgY⟩⟩,⟨⟨Xbt,(R (R Xwm u23 23) u87 87),Xbt,Xbt⟩,⟨XgZ,Xwn,XgZ,XgZ⟩,⟨(R u45 Xot 45),(zp true [35,38,55] [] 0 0 (by decide)),(R u45 Xot 45),(R u45 Xot 45)⟩,⟨(R Xou u128 128),(zp false [20,24,30] [] 0 0 (by decide)),(R Xou u128 128),(R Xou u128 128)⟩⟩,⟨⟨(R u80 Xov 80),Xwo,(R u80 Xov 80),(R u80 Xov 80)⟩,⟨Xha,(R (R (R (R Xwp u23 23) u29 29) u87 87) u93 93),Xha,Xha⟩,⟨Xow,(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u30 30) u64 64) u128 128),Xow,Xow⟩,bk45.2.2.2.2.2.2⟩,⟨⟨(R Xbu u92 92),(R (R Xwr u23 23) u87 87),(R Xbu u92 92),(R Xbu u92 92)⟩,⟨Xhb,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u29 29) u93 93),Xhb,Xhb⟩,⟨Xox,(zp false [5,18,51] [] 0 0 (by decide)),Xox,Xox⟩,Xws⟩⟩,⟨⟨⟨Xbv,(zb 54 2 (by decide)),Xbv,Xbv⟩,⟨Xhc,(R (R Xwt u23 23) u87 87),Xhc,Xhc⟩,⟨Xhd,(R (R Xwu u29 29) u93 93),Xhd,Xhd⟩,⟨Xhe,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xhe,Xhe⟩⟩,⟨⟨(R u22 Xbw 22),(zp true [7,19,37] [] 0 0 (by decide)),(R u22 Xbw 22),(R u22 Xbw 22)⟩,⟨Xhf,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u87 87),Xhf,Xhf⟩,⟨Xhg,Xwv,Xhg,Xhg⟩,⟨(R u122 Xhh 122),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u122 Xhh 122),(R u122 Xhh 122)⟩⟩,⟨⟨Xbx,(zp true [7,37,47] [] 0 0 (by decide)),Xbx,Xbx⟩,⟨Xhi,(R (R (R (R Xww u23 23) u29 29) u87 87) u93 93),Xhi,Xhi⟩,⟨Xhj,(zp false [3,9,20] [] 0 0 (by decide)),Xhj,Xhj⟩,(R u122 (zu 61 1 [60,57,29] (by decide)) 122)⟩,⟨⟨(R Xby u16 16),(zp true [11,26,38] [] 0 0 (by decide)),(R Xby u16 16),(R Xby u16 16)⟩,⟨Xoy,(zp true [25,35,61] [] 0 0 (by decide)),Xoy,Xoy⟩,⟨Xhk,(zp false [5,24,53] [] 0 0 (by decide)),Xhk,Xhk⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Xbz,Xwx,Xbz,Xbz⟩,⟨(R Xoz u92 92),(zp true [14,26,41] [] 0 0 (by decide)),(R Xoz u92 92),(R Xoz u92 92)⟩,⟨Xhl,(R (R Xwy u29 29) u93 93),Xhl,Xhl⟩,⟨Xhm,Xwz,Xhm,Xhm⟩⟩,⟨⟨(R XoA u23 23),(R (R XwA u23 23) u87 87),(R XoA u23 23),(R XoA u23 23)⟩,⟨Xhn,(R (R XwB u29 29) u93 93),Xhn,Xhn⟩,⟨Xho,(zp false [5,23] [40] 1 0 (by decide)),Xho,Xho⟩,⟨(R u122 Xhp 122),(R (zp false [24,29,39] [] 0 0 (by decide)) u30 30),(R u122 Xhp 122),(R u122 Xhp 122)⟩⟩,⟨⟨XbA,(zp true [11,14,26] [] 0 0 (by decide)),XbA,XbA⟩,⟨(R (R (R XoB u16 16) u30 30) u64 64),(R (R XwC u23 23) u87 87),(R (R (R XoB u16 16) u30 30) u64 64),(R (R (R XoB u16 16) u30 30) u64 64)⟩,⟨(R u45 XoC 45),(R (R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R u45 XoC 45),(R u45 XoC 45)⟩,(R XwD u128 128)⟩,⟨⟨(R u80 XoD 80),XwE,(R u80 XoD 80),(R u80 XoD 80)⟩,⟨XoE,(R (R XwF u29 29) u93 93),XoE,XoE⟩,⟨XoF,(zp false [5,39,53] [] 0 0 (by decide)),XoF,XoF⟩,XwG⟩⟩,⟨⟨⟨XbB,(zp true [7,11,14] [] 0 0 (by decide)),XbB,XbB⟩,⟨(R u22 Xhq 22),XwH,(R u22 Xhq 22),(R u22 Xhq 22)⟩,⟨Xhr,XwI,Xhr,Xhr⟩,⟨XoG,(R (R XwJ u64 64) u128 128),XoG,XoG⟩⟩,⟨⟨XoH,(R (R XwK u29 29) u93 93),XoH,XoH⟩,⟨(R Xhs u92 92),(zp true [19,41,61] [] 0 0 (by decide)),(R Xhs u92 92),(R Xhs u92 92)⟩,⟨Xht,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),Xht,Xht⟩,⟨XoI,(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),XoI,XoI⟩⟩,⟨⟨XbC,(zp true [11,19,38] [] 0 0 (by decide)),XbC,XbC⟩,⟨XoJ,(R (R XwL u23 23) u87 87),XoJ,XoJ⟩,⟨XoK,XwM,XoK,XoK⟩,(zb 6 5 (by decide))⟩,⟨⟨(R (R XbD u81 81) u86 86),XwN,(R (R XbD u81 81) u86 86),(R (R XbD u81 81) u86 86)⟩,⟨XoL,XwO,XoL,XoL⟩,⟨Xhu,(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xhu,Xhu⟩,XwP⟩⟩⟩,⟨⟨⟨⟨XbE,XwQ,XbE,XbE⟩,⟨XoM,(R (R XwR u23 23) u87 87),XoM,XoM⟩,⟨XoN,(R (R XwS u29 29) u93 93),XoN,XoN⟩,⟨Xhv,(R (R (zp false [9,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xhv,Xhv⟩⟩,⟨⟨XbF,XwT,XbF,XbF⟩,⟨(R (R Xhw u86 86) u87 87),(zp true [14,41,62] [] 0 0 (by decide)),(R (R Xhw u86 86) u87 87),(R (R Xhw u86 86) u87 87)⟩,⟨Xhx,(zp true [35,41,62] [] 0 0 (by decide)),Xhx,Xhx⟩,⟨(R Xhy u128 128),(R (R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R Xhy u128 128),(R Xhy u128 128)⟩⟩,⟨⟨(R u80 XoO 80),(zp true [7,31,59] [] 0 0 (by decide)),(R u80 XoO 80),(R u80 XoO 80)⟩,⟨XoP,(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),XoP,XoP⟩,⟨Xhz,(zp false [3,5,17] [] 0 0 (by decide)),Xhz,Xhz⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u45 (R u14 XoQ 14) 45),(zp true [11,25,35] [] 0 0 (by decide)),(R u45 (R u14 XoQ 14) 45),(R u45 (R u14 XoQ 14) 45)⟩,⟨XoR,(R (R XwV u29 29) u93 93),XoR,XoR⟩,⟨XhA,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),XhA,XhA⟩,XwW⟩⟩,⟨⟨⟨XbG,(zb 55 2 (by decide)),XbG,XbG⟩,⟨XoS,XwX,XoS,XoS⟩,⟨XhB,(R (R XwY u29 29) u93 93),XhB,XhB⟩,⟨(R XhC u86 86),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R XhC u86 86),(R XhC u86 86)⟩⟩,⟨⟨XbH,(zp true [7,19,55] [] 0 0 (by decide)),XbH,XbH⟩,⟨(R (R XoT u30 30) u58 58),(R (R XwZ u23 23) u87 87),(R (R XoT u30 30) u58 58),(R (R XoT u30 30) u58 58)⟩,⟨XoU,Xxa,XoU,XoU⟩,⟨(R u122 XhD 122),(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),(R u122 XhD 122),(R u122 XhD 122)⟩⟩,⟨⟨(R u14 XoV 14),Xxb,(R u14 XoV 14),(R u14 XoV 14)⟩,⟨XhE,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),XhE,XhE⟩,⟨(R u45 (R u14 XhF 14) 45),(zp false [3,17,51] [] 0 0 (by decide)),(R u45 (R u14 XhF 14) 45),(R u45 (R u14 XhF 14) 45)⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u128 128)⟩,⟨⟨(R u80 XoW 80),(R (R Xxc u29 29) u93 93),(R u80 XoW 80),(R u80 XoW 80)⟩,⟨XhG,Xxd,XhG,XhG⟩,⟨XhH,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),XhH,XhH⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨XbI,Xxe,XbI,XbI⟩,⟨(R (R (R XoX u17 17) u23 23) u29 29),(R (R Xxf u29 29) u93 93),(R (R (R XoX u17 17) u23 23) u29 29),(R (R (R XoX u17 17) u23 23) u29 29)⟩,⟨XhI,Xxg,XhI,XhI⟩,⟨(R XhJ u87 87),Xxh,(R XhJ u87 87),(R XhJ u87 87)⟩⟩,⟨⟨XbJ,(R (R Xxi u23 23) u87 87),XbJ,XbJ⟩,⟨XhK,(zp true [19,31,47] [] 0 0 (by decide)),XhK,XhK⟩,⟨XhL,(zp false [5,33] [40] 1 0 (by decide)),XhL,XhL⟩,⟨XhM,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92),XhM,XhM⟩⟩,⟨⟨(R XbK u78 78),(zp true [11,14,37] [] 0 0 (by decide)),(R XbK u78 78),(R XbK u78 78)⟩,⟨(R u80 XoY 80),(R (R Xxj u23 23) u87 87),(R u80 XoY 80),(R u80 XoY 80)⟩,⟨(R u109 XoZ 109),(R (R (R (zp false [3,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R u109 XoZ 109),(R u109 XoZ 109)⟩,Xxk⟩,⟨⟨(R u80 (R Xpa u78 78) 80),Xxl,(R u80 (R Xpa u78 78) 80),(R u80 (R Xpa u78 78) 80)⟩,⟨XhN,(R (R Xxm u29 29) u93 93),XhN,XhN⟩,⟨XhO,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),XhO,XhO⟩,Xxn⟩⟩,⟨⟨⟨XbL,(zp true [7,11,26] [] 0 0 (by decide)),XbL,XbL⟩,⟨XhP,Xxo,XhP,XhP⟩,⟨XhQ,(zp true [31,47,59] [] 0 0 (by decide)),XhQ,XhQ⟩,⟨(R XhR u64 64),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R XhR u64 64),(R XhR u64 64)⟩⟩,⟨⟨(R XbM u16 16),(zp true [7,26,38] [] 0 0 (by decide)),(R XbM u16 16),(R XbM u16 16)⟩,⟨XhS,Xxp,XhS,XhS⟩,⟨Xpb,(zp false [24,51] [40] 1 0 (by decide)),Xpb,Xpb⟩,⟨(R (R XhT u58 58) u64 64),(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R (R XhT u58 58) u64 64),(R (R XhT u58 58) u64 64)⟩⟩,⟨⟨XbN,Xxq,XbN,XbN⟩,⟨(R XhU u97 97),(R (R Xxr u23 23) u87 87),(R XhU u97 97),(R XhU u97 97)⟩,⟨XhV,Xxs,XhV,XhV⟩,Xxt⟩,⟨⟨Xpc,Xxu,Xpc,Xpc⟩,⟨XhW,(zp true [26,38,41] [] 0 0 (by decide)),XhW,XhW⟩,⟨XhX,(zp false [9,17,39] [] 0 0 (by decide)),XhX,XhX⟩,(zb 39 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xpd,Xxv,Xpd,Xpd⟩,⟨Xpe,(R (R Xxw u23 23) u87 87),Xpe,Xpe⟩,⟨Xpf,(R (R Xxx u29 29) u93 93),Xpf,Xpf⟩,⟨(R u22 XhY 22),(R (R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R u22 XhY 22),(R u22 XhY 22)⟩⟩,⟨⟨XbO,(zp true [7,14,59] [] 0 0 (by decide)),XbO,XbO⟩,⟨(R (R XhZ u17 17) u29 29),(zp true [14,55,62] [] 0 0 (by decide)),(R (R XhZ u17 17) u29 29),(R (R XhZ u17 17) u29 29)⟩,⟨(R u122 Xpg 122),Xxy,(R u122 Xpg 122),(R u122 Xpg 122)⟩,⟨(R u122 Xph 122),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),(R u122 Xph 122),(R u122 Xph 122)⟩⟩,⟨⟨(R u80 Xpi 80),Xxz,(R u80 Xpi 80),(R u80 Xpi 80)⟩,⟨(R (R (R Xia u78 78) u86 86) u93 93),(R (R (zp true [22,26,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R Xia u78 78) u86 86) u93 93),(R (R (R Xia u78 78) u86 86) u93 93)⟩,⟨Xpj,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Xpj,Xpj⟩,XxA⟩,⟨⟨(R (R (R u14 XbP 14) u16 16) u30 30),(zp true [11,25,55] [] 0 0 (by decide)),(R (R (R u14 XbP 14) u16 16) u30 30),(R (R (R u14 XbP 14) u16 16) u30 30)⟩,⟨Xib,(zp true [25,31,41] [] 0 0 (by decide)),Xib,Xib⟩,⟨(R u122 Xic 122),(zp false [5,23,24] [] 0 0 (by decide)),(R u122 Xic 122),(R u122 Xic 122)⟩,XxB⟩⟩,⟨⟨⟨Xpk,XnC,Xpk,Xpk⟩,⟨Xid,(zp true [14,25,55] [] 0 0 (by decide)),Xid,Xid⟩,⟨Xie,(R (R XxC u29 29) u93 93),Xie,Xie⟩,⟨Xif,XxD,Xif,Xif⟩⟩,⟨⟨(R (R XbQ u78 78) u86 86),(R (R XxE u23 23) u87 87),(R (R XbQ u78 78) u86 86),(R (R XbQ u78 78) u86 86)⟩,⟨Xpl,(zp true [19,26,62] [] 0 0 (by decide)),Xpl,Xpl⟩,⟨Xpm,(zp true [59,61,62] [] 0 0 (by decide)),Xpm,Xpm⟩,⟨(R u122 Xig 122),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u122 Xig 122),(R u122 Xig 122)⟩⟩,⟨⟨XbR,(zp true [7,47,59] [] 0 0 (by decide)),XbR,XbR⟩,⟨(R Xpn u93 93),(R (R XxF u23 23) u87 87),(R Xpn u93 93),(R Xpn u93 93)⟩,⟨Xih,(zp false [3,18,30] [] 0 0 (by decide)),Xih,Xih⟩,(R XxG u64 64)⟩,⟨⟨(R u80 Xpo 80),(R (R XxH u29 29) u93 93),(R u80 Xpo 80),(R u80 Xpo 80)⟩,⟨Xii,(zp true [25,47,55] [] 0 0 (by decide)),Xii,Xii⟩,⟨Xij,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),Xij,Xij⟩,XxI⟩⟩,⟨⟨⟨XbS,XxJ,XbS,XbS⟩,⟨(R (R (R Xik u81 81) u86 86) u93 93),(R (R (zp true [14,28,41] [] 0 0 (by decide)) u29 29) u93 93),(R (R (R Xik u81 81) u86 86) u93 93),(R (R (R Xik u81 81) u86 86) u93 93)⟩,⟨Xil,XxK,Xil,Xil⟩,⟨Xim,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Xim,Xim⟩⟩,⟨⟨(R XbT u87 87),XxL,(R XbT u87 87),(R XbT u87 87)⟩,⟨Xpp,(zp true [19,35,59] [] 0 0 (by decide)),Xpp,Xpp⟩,⟨Xin,(zp false [9,33] [40] 1 0 (by decide)),Xin,Xin⟩,⟨Xio,(R (R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xio,Xio⟩⟩,⟨⟨XbU,(zp true [11,14,55] [] 0 0 (by decide)),XbU,XbU⟩,⟨Xip,(R (R XxM u23 23) u87 87),Xip,Xip⟩,⟨(R Xiq u64 64),(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xiq u64 64),(R Xiq u64 64)⟩,XxN⟩,⟨⟨(R u80 (R Xpq u78 78) 80),(zp true [11,35,41] [] 0 0 (by decide)),(R u80 (R Xpq u78 78) 80),(R u80 (R Xpq u78 78) 80)⟩,⟨Xir,XxO,Xir,Xir⟩,⟨Xis,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),Xis,Xis⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨XbV,XxP,XbV,XbV⟩,⟨(R u22 Xit 22),XxQ,(R u22 Xit 22),(R u22 Xit 22)⟩,⟨Xiu,(zp true [31,59,62] [] 0 0 (by decide)),Xiu,Xiu⟩,⟨Xpr,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xpr,Xpr⟩⟩,⟨⟨XbW,(R (R XxR u29 29) u93 93),XbW,XbW⟩,⟨Xiv,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u23 23) u87 87),Xiv,Xiv⟩,⟨Xiw,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Xiw,Xiw⟩,⟨(R Xps u64 64),(R (R XxS u64 64) u128 128),(R Xps u64 64),(R Xps u64 64)⟩⟩,⟨⟨XbX,(R (R XxT u23 23) u87 87),XbX,XbX⟩,⟨Xix,XxU,Xix,Xix⟩,⟨Xiy,(zp false [5,17,24] [] 0 0 (by decide)),Xiy,Xiy⟩,(zb 11 0 (by decide))⟩,⟨⟨XbY,XxV,XbY,XbY⟩,⟨Xpt,(zp true [26,47,61] [] 0 0 (by decide)),Xpt,Xpt⟩,⟨Xiz,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Xiz,Xiz⟩,XxW⟩⟩⟩,⟨⟨⟨⟨Xpu,(zb 51 2 (by decide)),Xpu,Xpu⟩,⟨Xpv,(R (R XxX u23 23) u87 87),Xpv,Xpv⟩,⟨XiA,(R (R XxY u29 29) u93 93),XiA,XiA⟩,⟨XiB,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XiB,XiB⟩⟩,⟨⟨XbZ,(zp true [7,19,25] [] 0 0 (by decide)),XbZ,XbZ⟩,⟨(R (R XiC u81 81) u93 93),(R (R (R (R XxZ u23 23) u29 29) u87 87) u93 93),(R (R XiC u81 81) u93 93),(R (R XiC u81 81) u93 93)⟩,⟨XiD,Xya,XiD,XiD⟩,⟨XiE,Xyb,XiE,XiE⟩⟩,⟨⟨Xca,(zp true [7,35,59] [] 0 0 (by decide)),Xca,Xca⟩,⟨(R (R XiF u78 78) u86 86),(R (R (R (R Xyc u23 23) u29 29) u87 87) u93 93),(R (R XiF u78 78) u86 86),(R (R XiF u78 78) u86 86)⟩,⟨(R u109 XiG 109),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 XiG 109),(R u109 XiG 109)⟩,(R (R Xyd u30 30) u64 64)⟩,⟨⟨(R (R u14 Xcb 14) u30 30),(R (R Xye u29 29) u93 93),(R (R u14 Xcb 14) u30 30),(R (R u14 Xcb 14) u30 30)⟩,⟨XiH,Xyf,XiH,XiH⟩,⟨XiI,(zp false [5,23,51] [] 0 0 (by decide)),XiI,XiI⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Xcc,Xyg,Xcc,Xcc⟩,⟨Xpw,Xyh,Xpw,Xpw⟩,⟨XiJ,(R (R Xyi u29 29) u93 93),XiJ,XiJ⟩,⟨XiK,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),XiK,XiK⟩⟩,⟨⟨Xpx,(R (R Xyj u23 23) u87 87),Xpx,Xpx⟩,⟨(R u122 XiL 122),(R (R (zp true [19,28,41] [] 0 0 (by decide)) u29 29) u93 93),(R u122 XiL 122),(R u122 XiL 122)⟩,⟨XiM,(zp false [3,24] [40] 1 0 (by decide)),XiM,XiM⟩,⟨(R u122 XiN 122),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u122 XiN 122),(R u122 XiN 122)⟩⟩,⟨⟨Xcd,(zp true [7,59,62] [] 0 0 (by decide)),Xcd,Xcd⟩,⟨XiO,(R (R Xyk u23 23) u87 87),XiO,XiO⟩,⟨XiP,(zp false [3,23,51] [] 0 0 (by decide)),XiP,XiP⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u80 Xpy 80),(R (R Xyl u29 29) u93 93),(R u80 Xpy 80),(R u80 Xpy 80)⟩,⟨XiQ,(zp true [25,55,62] [] 0 0 (by decide)),XiQ,XiQ⟩,⟨XiR,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XiR,XiR⟩,Xym⟩⟩,⟨⟨⟨Xpz,Xyn,Xpz,Xpz⟩,⟨(R u22 XiS 22),(R (R Xyo u29 29) u93 93),(R u22 XiS 22),(R u22 XiS 22)⟩,⟨XpA,Xyp,XpA,XpA⟩,⟨XpB,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),XpB,XpB⟩⟩,⟨⟨XpC,(zp true [7,25,55] [] 0 0 (by decide)),XpC,XpC⟩,⟨XpD,(zp true [19,37,59] [] 0 0 (by decide)),XpD,XpD⟩,⟨XiT,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),XiT,XiT⟩,⟨XiU,(R (zp false [29,30,33] [] 0 0 (by decide)) u30 30),XiU,XiU⟩⟩,⟨⟨Xce,(zp true [11,19,26] [] 0 0 (by decide)),Xce,Xce⟩,⟨(R XiV u33 33),(R (R Xyq u23 23) u87 87),(R XiV u33 33),(R XiV u33 33)⟩,⟨(R (R XiW u16 16) u64 64),(zp false [5,6,39] [] 0 0 (by decide)),(R (R XiW u16 16) u64 64),(R (R XiW u16 16) u64 64)⟩,Xyr⟩,⟨⟨(R XpE u17 17),Xys,(R XpE u17 17),(R XpE u17 17)⟩,⟨XiX,(zp true [26,31,59] [] 0 0 (by decide)),XiX,XiX⟩,⟨XiY,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),XiY,XiY⟩,Xyt⟩⟩,⟨⟨⟨Xcf,(zp true [7,11,59] [] 0 0 (by decide)),Xcf,Xcf⟩,⟨XpF,Xyu,XpF,XpF⟩,⟨XiZ,Xyv,XiZ,XiZ⟩,⟨XpG,(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),XpG,XpG⟩⟩,⟨⟨(R u80 XpH 80),(R (R Xyw u29 29) u93 93),(R u80 XpH 80),(R u80 XpH 80)⟩,⟨XpI,(R (R Xyx u23 23) u87 87),XpI,XpI⟩,⟨Xja,(R (zp false [29,39] [40] 0 0 (by decide)) u30 30),Xja,Xja⟩,⟨Xjb,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xjb,Xjb⟩⟩,⟨⟨(R XpJ u16 16),(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R XpJ u16 16),(R XpJ u16 16)⟩,⟨XpK,(R (R Xyy u29 29) u93 93),XpK,XpK⟩,⟨Xjc,Xyz,Xjc,Xjc⟩,(zb 11 4 (by decide))⟩,⟨⟨(R Xjd u81 81),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u87 87),(R Xjd u81 81),(R Xjd u81 81)⟩,⟨Xje,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u29 29) u93 93),Xje,Xje⟩,⟨Xjf,XyA,Xjf,Xjf⟩,XyB⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xcg,XyC,Xcg,Xcg⟩,⟨XpL,(zp true [14,19,41] [] 0 0 (by decide)),XpL,XpL⟩,⟨Xjg,(R (R XyD u29 29) u93 93),Xjg,Xjg⟩,⟨Xjh,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xjh,Xjh⟩⟩,⟨⟨XpM,XyE,XpM,XpM⟩,⟨Xji,XyF,Xji,Xji⟩,⟨(R u109 XpN 109),XyG,(R u109 XpN 109),(R u109 XpN 109)⟩,⟨(R Xjj u128 128),XyH,(R Xjj u128 128),(R Xjj u128 128)⟩⟩,⟨⟨XpO,XyI,XpO,XpO⟩,⟨Xjk,(R (R XyJ u23 23) u87 87),Xjk,Xjk⟩,⟨XpP,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),XpP,XpP⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Xch,(zp true [11,25,26] [] 0 0 (by decide)),Xch,Xch⟩,⟨Xjl,(R (R XyL u29 29) u93 93),Xjl,Xjl⟩,⟨XpQ,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),XpQ,XpQ⟩,XyM⟩⟩,⟨⟨⟨Xci,(zb 54 5 (by decide)),Xci,Xci⟩,⟨XpR,XyN,XpR,XpR⟩,⟨Xjm,(R (R XyO u29 29) u93 93),Xjm,Xjm⟩,⟨(R Xjn u86 86),(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xjn u86 86),(R Xjn u86 86)⟩⟩,⟨⟨(R u14 XpS 14),(zp true [7,19,38] [] 0 0 (by decide)),(R u14 XpS 14),(R u14 XpS 14)⟩,⟨Xjo,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u87 87),Xjo,Xjo⟩,⟨Xjp,(zp true [38,55,62] [] 0 0 (by decide)),Xjp,Xjp⟩,⟨(R u122 Xjq 122),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u122 Xjq 122),(R u122 Xjq 122)⟩⟩,⟨⟨Xcj,XyP,Xcj,Xcj⟩,⟨Xjr,(R (R (R (R XyQ u23 23) u29 29) u87 87) u93 93),Xjr,Xjr⟩,⟨(R u45 (R u14 Xjs 14) 45),(zp false [3,17,18] [] 0 0 (by decide)),(R u45 (R u14 Xjs 14) 45),(R u45 (R u14 Xjs 14) 45)⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R Xck u16 16),(zp true [11,26,47] [] 0 0 (by decide)),(R Xck u16 16),(R Xck u16 16)⟩,⟨Xjt,(zp true [25,35,62] [] 0 0 (by decide)),Xjt,Xjt⟩,⟨Xju,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xju,Xju⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Xcl,XyR,Xcl,Xcl⟩,⟨(R Xjv u92 92),(zp true [14,26,47] [] 0 0 (by decide)),(R Xjv u92 92),(R Xjv u92 92)⟩,⟨Xjw,(R (R XyS u29 29) u93 93),Xjw,Xjw⟩,⟨Xjx,XyT,Xjx,Xjx⟩⟩,⟨⟨(R XpT u23 23),(R (R XyU u23 23) u87 87),(R XpT u23 23),(R XpT u23 23)⟩,⟨XpU,(R (R XyV u29 29) u93 93),XpU,XpU⟩,⟨Xjy,(zp false [5,24] [40] 1 0 (by decide)),Xjy,Xjy⟩,⟨(R u122 Xjz 122),(R (R (R (zp false [24,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R u122 Xjz 122),(R u122 Xjz 122)⟩⟩,⟨⟨XpV,(R (R XyW u29 29) u93 93),XpV,XpV⟩,⟨(R (R (R XjA u16 16) u30 30) u64 64),(R (R XyX u23 23) u87 87),(R (R (R XjA u16 16) u30 30) u64 64),(R (R (R XjA u16 16) u30 30) u64 64)⟩,⟨(R u45 XpW 45),(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),(R u45 XpW 45),(R u45 XpW 45)⟩,XyY⟩,⟨⟨(R u80 XpX 80),XyZ,(R u80 XpX 80),(R u80 XpX 80)⟩,⟨(R XjB u97 97),(R (R Xza u29 29) u93 93),(R XjB u97 97),(R XjB u97 97)⟩,⟨XpY,(zp false [5,39,54] [] 0 0 (by decide)),XpY,XpY⟩,Xzb⟩⟩,⟨⟨⟨XpZ,(zp true [7,11,19] [] 0 0 (by decide)),XpZ,XpZ⟩,⟨(R u22 XjC 22),Xzc,(R u22 XjC 22),(R u22 XjC 22)⟩,⟨XjD,Xzd,XjD,XjD⟩,⟨Xqa,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Xqa,Xqa⟩⟩,⟨⟨Xqb,Xze,Xqb,Xqb⟩,⟨(R XjE u92 92),(zp true [19,41,62] [] 0 0 (by decide)),(R XjE u92 92),(R XjE u92 92)⟩,⟨XjF,(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),XjF,XjF⟩,⟨Xqc,(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xqc,Xqc⟩⟩,⟨⟨Xcm,(zp true [11,19,41] [] 0 0 (by decide)),Xcm,Xcm⟩,⟨Xqd,(R (R Xzf u23 23) u87 87),Xqd,Xqd⟩,⟨Xqe,(zp false [5,9,24] [] 0 0 (by decide)),Xqe,Xqe⟩,Xzg⟩,⟨⟨(R (R Xcn u81 81) u86 86),(zp true [11,37,62] [] 0 0 (by decide)),(R (R Xcn u81 81) u86 86),(R (R Xcn u81 81) u86 86)⟩,⟨Xqf,Xzh,Xqf,Xqf⟩,⟨XjG,(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),XjG,XjG⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xco,Xzi,Xco,Xco⟩,⟨Xqg,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87),Xqg,Xqg⟩,⟨Xqh,(R (R Xzj u29 29) u93 93),Xqh,Xqh⟩,⟨(R u22 XjH 22),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R u22 XjH 22),(R u22 XjH 22)⟩⟩,⟨⟨Xqi,Xzk,Xqi,Xqi⟩,⟨(R (R Xqj u86 86) u87 87),(zp true [14,47,61] [] 0 0 (by decide)),(R (R Xqj u86 86) u87 87),(R (R Xqj u86 86) u87 87)⟩,⟨(R XjI u58 58),(zp true [35,55,62] [] 0 0 (by decide)),(R XjI u58 58),(R XjI u58 58)⟩,⟨(R XjJ u128 128),(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),(R XjJ u128 128),(R XjJ u128 128)⟩⟩,⟨⟨Xcp,Xzl,Xcp,Xcp⟩,⟨Xqk,(R (R Xzm u23 23) u87 87),Xqk,Xqk⟩,⟨Xql,(zp false [3,5,18] [] 0 0 (by decide)),Xql,Xql⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Xcq,(zp true [11,25,37] [] 0 0 (by decide)),Xcq,Xcq⟩,⟨XjK,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u29 29) u93 93),XjK,XjK⟩,⟨(R u122 XjL 122),(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),(R u122 XjL 122),(R u122 XjL 122)⟩,Xzo⟩⟩,⟨⟨⟨Xcr,Xzp,Xcr,Xcr⟩,⟨Xqm,Xzq,Xqm,Xqm⟩,⟨XjM,(R (R Xzr u29 29) u93 93),XjM,XjM⟩,⟨(R XjN u86 86),(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),(R XjN u86 86),(R XjN u86 86)⟩⟩,⟨⟨(R (R Xcs u78 78) u86 86),(zp true [7,19,59] [] 0 0 (by decide)),(R (R Xcs u78 78) u86 86),(R (R Xcs u78 78) u86 86)⟩,⟨(R (R Xqn u30 30) u58 58),(R (R Xzs u29 29) u93 93),(R (R Xqn u30 30) u58 58),(R (R Xqn u30 30) u58 58)⟩,⟨XjO,(zp true [47,59,61] [] 0 0 (by decide)),XjO,XjO⟩,⟨(R u122 XjP 122),(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R u122 XjP 122),(R u122 XjP 122)⟩⟩,⟨⟨(R u14 Xqo 14),(zp true [7,38,55] [] 0 0 (by decide)),(R u14 Xqo 14),(R u14 Xqo 14)⟩,⟨XjQ,(R (R Xzt u23 23) u87 87),XjQ,XjQ⟩,⟨XjR,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),XjR,XjR⟩,Xzu⟩,⟨⟨(R u80 Xqp 80),(R (R Xzv u29 29) u93 93),(R u80 Xqp 80),(R u80 Xqp 80)⟩,⟨XjS,(zp true [25,38,41] [] 0 0 (by decide)),XjS,XjS⟩,⟨XjT,(R (R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XjT,XjT⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Xct,Xzw,Xct,Xct⟩,⟨(R (R (R (R XjU u81 81) u86 86) u87 87) u93 93),(R (R Xzx u29 29) u93 93),(R (R (R (R XjU u81 81) u86 86) u87 87) u93 93),(R (R (R (R XjU u81 81) u86 86) u87 87) u93 93)⟩,⟨Xqq,Xzy,Xqq,Xqq⟩,⟨(R XjV u87 87),(R (R (zp false [17,24,63] [] 0 0 (by decide)) u64 64) u128 128),(R XjV u87 87),(R XjV u87 87)⟩⟩,⟨⟨(R Xqr u87 87),Xzz,(R Xqr u87 87),(R Xqr u87 87)⟩,⟨XjW,(zp true [19,31,62] [] 0 0 (by decide)),XjW,XjW⟩,⟨XjX,(zp false [9,18] [40] 1 0 (by decide)),XjX,XjX⟩,⟨Xqs,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),Xqs,Xqs⟩⟩,⟨⟨(R Xcu u78 78),XzA,(R Xcu u78 78),(R Xcu u78 78)⟩,⟨(R u80 Xqt 80),(R (R XzB u23 23) u87 87),(R u80 Xqt 80),(R u80 Xqt 80)⟩,⟨(R u109 Xqu 109),(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 Xqu 109),(R u109 Xqu 109)⟩,XgV⟩,⟨⟨(R u80 (R Xqv u78 78) 80),XzC,(R u80 (R Xqv u78 78) 80),(R u80 (R Xqv u78 78) 80)⟩,⟨XjY,(R (R XzD u29 29) u93 93),XjY,XjY⟩,⟨XjZ,(R (R XzE u64 64) u128 128),XjZ,XjZ⟩,XzF⟩⟩,⟨⟨⟨Xcv,(R (R XzG u29 29) u93 93),Xcv,Xcv⟩,⟨(R u22 Xqw 22),(zp true [14,35,37] [] 0 0 (by decide)),(R u22 Xqw 22),(R u22 Xqw 22)⟩,⟨Xka,(zp true [31,47,61] [] 0 0 (by decide)),Xka,Xka⟩,⟨(R Xkb u64 64),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Xkb u64 64),(R Xkb u64 64)⟩⟩,⟨⟨(R Xcw u16 16),XzH,(R Xcw u16 16),(R Xcw u16 16)⟩,⟨Xkc,(R (R XzI u23 23) u87 87),Xkc,Xkc⟩,⟨Xqx,(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),Xqx,Xqx⟩,⟨(R (R Xqy u58 58) u64 64),(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R (R Xqy u58 58) u64 64),(R (R Xqy u58 58) u64 64)⟩⟩,⟨⟨Xcx,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u23 23) u87 87),Xcx,Xcx⟩,⟨(R Xkd u97 97),(R (R XzJ u29 29) u93 93),(R Xkd u97 97),(R Xkd u97 97)⟩,⟨Xke,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u128 128),Xke,Xke⟩,(zb 7 4 (by decide))⟩,⟨⟨(R (R Xqz u17 17) u23 23),(zp true [11,41,61] [] 0 0 (by decide)),(R (R Xqz u17 17) u23 23),(R (R Xqz u17 17) u23 23)⟩,⟨XqA,(zp true [26,38,61] [] 0 0 (by decide)),XqA,XqA⟩,⟨XqB,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),XqB,XqB⟩,XzK⟩⟩⟩,⟨⟨⟨⟨XqC,XzL,XqC,XqC⟩,⟨Xkf,(R (R XzM u23 23) u87 87),Xkf,Xkf⟩,⟨Xkg,(R (R XzN u29 29) u93 93),Xkg,Xkg⟩,⟨Xkh,(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),Xkh,Xkh⟩⟩,⟨⟨Xcy,XzO,Xcy,Xcy⟩,⟨(R (R XqD u17 17) u29 29),XzP,(R (R XqD u17 17) u29 29),(R (R XqD u17 17) u29 29)⟩,⟨(R u122 Xki 122),XzQ,(R u122 Xki 122),(R u122 Xki 122)⟩,⟨(R u122 Xkj 122),(R (R (R (zp false [20,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),(R u122 Xkj 122),(R u122 Xkj 122)⟩⟩,⟨⟨Xcz,(zp true [7,35,41] [] 0 0 (by decide)),Xcz,Xcz⟩,⟨(R (R Xkk u78 78) u93 93),(R (R (R (R XzR u23 23) u29 29) u87 87) u93 93),(R (R Xkk u78 78) u93 93),(R (R Xkk u78 78) u93 93)⟩,⟨Xkl,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),Xkl,Xkl⟩,(R (R XzS u58 58) u64 64)⟩,⟨⟨(R (R u14 XcA 14) u16 16),(zp true [11,25,59] [] 0 0 (by decide)),(R (R u14 XcA 14) u16 16),(R (R u14 XcA 14) u16 16)⟩,⟨XqE,(zp true [25,31,47] [] 0 0 (by decide)),XqE,XqE⟩,⟨(R u122 Xkm 122),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u122 Xkm 122),(R u122 Xkm 122)⟩,XzT⟩⟩,⟨⟨⟨XqF,XzU,XqF,XqF⟩,⟨Xkn,XzV,Xkn,Xkn⟩,⟨XqG,(R (R XzW u29 29) u93 93),XqG,XqG⟩,⟨Xko,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Xko,Xko⟩⟩,⟨⟨(R (R XcB u78 78) u86 86),(R (R XzX u23 23) u87 87),(R (R XcB u78 78) u86 86),(R (R XcB u78 78) u86 86)⟩,⟨(R u122 Xkp 122),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u29 29) u93 93),(R u122 Xkp 122),(R u122 Xkp 122)⟩,⟨XqH,(zp false [3,5] [40] 1 0 (by decide)),XqH,XqH⟩,⟨(R u122 Xkq 122),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u122 Xkq 122),(R u122 Xkq 122)⟩⟩,⟨⟨(R u14 XqI 14),(zp true [7,47,61] [] 0 0 (by decide)),(R u14 XqI 14),(R u14 XqI 14)⟩,⟨(R (R Xkr u87 87) u93 93),(R (R XzY u23 23) u87 87),(R (R Xkr u87 87) u93 93),(R (R Xkr u87 87) u93 93)⟩,⟨Xks,(zp false [3,18,51] [] 0 0 (by decide)),Xks,Xks⟩,(R XzZ u64 64)⟩,⟨⟨XcC,(R (R XAa u29 29) u93 93),XcC,XcC⟩,⟨XqJ,XAb,XqJ,XqJ⟩,⟨XqK,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),XqK,XqK⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨XcD,XAc,XcD,XcD⟩,⟨(R (R (R Xkt u81 81) u87 87) u93 93),(R (R XAd u29 29) u93 93),(R (R (R Xkt u81 81) u87 87) u93 93),(R (R (R Xkt u81 81) u87 87) u93 93)⟩,⟨Xku,XAe,Xku,Xku⟩,⟨XqL,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),XqL,XqL⟩⟩,⟨⟨(R XcE u87 87),XAf,(R XcE u87 87),(R XcE u87 87)⟩,⟨XqM,XAg,XqM,XqM⟩,⟨Xkv,(zp false [9,51] [40] 1 0 (by decide)),Xkv,Xkv⟩,⟨Xkw,(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Xkw,Xkw⟩⟩,⟨⟨XcF,XAh,XcF,XcF⟩,⟨Xkx,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87),Xkx,Xkx⟩,⟨(R Xky u16 16),(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xky u16 16),(R Xky u16 16)⟩,XAi⟩,⟨⟨XcG,XAj,XcG,XcG⟩,⟨Xkz,XAk,Xkz,Xkz⟩,⟨XkA,(zp false [6,23,39] [] 0 0 (by decide)),XkA,XkA⟩,(zb 35 5 (by decide))⟩⟩,⟨⟨⟨XcH,XAl,XcH,XcH⟩,⟨(R u22 XkB 22),XAm,(R u22 XkB 22),(R u22 XkB 22)⟩,⟨XkC,XAn,XkC,XkC⟩,⟨XkD,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),XkD,XkD⟩⟩,⟨⟨(R u80 XqN 80),(R (R XAo u29 29) u93 93),(R u80 XqN 80),(R u80 XqN 80)⟩,⟨XkE,(R (R XAp u23 23) u87 87),XkE,XkE⟩,⟨XqO,(R (R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u92 92) u128 128),XqO,XqO⟩,⟨(R (R XqP u58 58) u64 64),(R (R XAq u64 64) u128 128),(R (R XqP u58 58) u64 64),(R (R XqP u58 58) u64 64)⟩⟩,⟨⟨(R XqQ u16 16),(R (R XAr u23 23) u87 87),(R XqQ u16 16),(R XqQ u16 16)⟩,⟨XkF,(zp true [25,26,59] [] 0 0 (by decide)),XkF,XkF⟩,⟨(R u113 (R (R XkG u81 81) u97 97) 113),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u113 (R (R XkG u81 81) u97 97) 113),(R u113 (R (R XkG u81 81) u97 97) 113)⟩,XAs⟩,⟨⟨(R (R XkH u81 81) u87 87),XAt,(R (R XkH u81 81) u87 87),(R (R XkH u81 81) u87 87)⟩,⟨XkI,(zp true [26,47,62] [] 0 0 (by decide)),XkI,XkI⟩,⟨XqR,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),XqR,XqR⟩,XAu⟩⟩⟩,⟨⟨⟨⟨XcI,(zb 51 4 (by decide)),XcI,XcI⟩,⟨XkJ,(R (R XAv u23 23) u87 87),XkJ,XkJ⟩,⟨XqS,(R (R XAw u29 29) u93 93),XqS,XqS⟩,⟨XkK,(zp false [9,30,53] [] 0 0 (by decide)),XkK,XkK⟩⟩,⟨⟨(R u14 XqT 14),(R (R (zp true [7,19,28] [] 0 0 (by decide)) u29 29) u93 93),(R u14 XqT 14),(R u14 XqT 14)⟩,⟨(R (R XkL u81 81) u93 93),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u87 87),(R (R XkL u81 81) u93 93),(R (R XkL u81 81) u93 93)⟩,⟨XkM,XAx,XkM,XkM⟩,⟨(R u122 XkN 122),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128),(R u122 XkN 122),(R u122 XkN 122)⟩⟩,⟨⟨XcJ,XAy,XcJ,XcJ⟩,⟨XkO,(R (R (R (R XAz u23 23) u29 29) u87 87) u93 93),XkO,XkO⟩,⟨XkP,(zp false [3,6,23] [] 0 0 (by decide)),XkP,XkP⟩,(R (R XAA u30 30) u58 58)⟩,⟨⟨(R (R (R u14 XcK 14) u16 16) u30 30),XAB,(R (R (R u14 XcK 14) u16 16) u30 30),(R (R (R u14 XcK 14) u16 16) u30 30)⟩,⟨XqU,(zp true [25,35,41] [] 0 0 (by decide)),XqU,XqU⟩,⟨XqV,XAC,XqV,XqV⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨XqW,(zb 59 3 (by decide)),XqW,XqW⟩,⟨(R XkQ u92 92),(zp true [14,26,35] [] 0 0 (by decide)),(R XkQ u92 92),(R XkQ u92 92)⟩,⟨XkR,(R (R XAD u29 29) u93 93),XkR,XkR⟩,⟨XkS,XAE,XkS,XkS⟩⟩,⟨⟨XqX,(R (R XAF u23 23) u87 87),XqX,XqX⟩,⟨(R u122 XkT 122),(R (R XAG u29 29) u93 93),(R u122 XkT 122),(R u122 XkT 122)⟩,⟨XkU,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),XkU,XkU⟩,⟨(R u122 XkV 122),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u122 XkV 122),(R u122 XkV 122)⟩⟩,⟨⟨XcL,XAH,XcL,XcL⟩,⟨XqY,(R (R XAI u23 23) u87 87),XqY,XqY⟩,⟨XkW,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u128 128),XkW,XkW⟩,(R XAJ u128 128)⟩,⟨⟨(R u80 XqZ 80),(R (R XAK u29 29) u93 93),(R u80 XqZ 80),(R u80 XqZ 80)⟩,⟨XkX,(zp true [25,61,62] [] 0 0 (by decide)),XkX,XkX⟩,⟨XkY,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u128 128),XkY,XkY⟩,XAL⟩⟩,⟨⟨⟨XcM,(zb 62 3 (by decide)),XcM,XcM⟩,⟨(R u22 XkZ 22),(R (R XAM u29 29) u93 93),(R u22 XkZ 22),(R u22 XkZ 22)⟩,⟨Xra,XAN,Xra,Xra⟩,⟨Xrb,(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),Xrb,Xrb⟩⟩,⟨⟨Xrc,(zp true [7,25,59] [] 0 0 (by decide)),Xrc,Xrc⟩,⟨(R Xrd u92 92),(zp true [19,37,61] [] 0 0 (by decide)),(R Xrd u92 92),(R Xrd u92 92)⟩,⟨Xla,(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),Xla,Xla⟩,⟨Xre,(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),Xre,Xre⟩⟩,⟨⟨XcN,(R (R XAO u29 29) u93 93),XcN,XcN⟩,⟨(R Xrf u33 33),(R (R XAP u23 23) u87 87),(R Xrf u33 33),(R Xrf u33 33)⟩,⟨(R u80 Xrg 80),(zp false [5,9,17] [] 0 0 (by decide)),(R u80 Xrg 80),(R u80 Xrg 80)⟩,(zb 6 0 (by decide))⟩,⟨⟨Xrh,XAQ,Xrh,Xrh⟩,⟨Xlb,XAR,Xlb,Xlb⟩,⟨Xri,(R (R (R (zp false [6,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xri,Xri⟩,XAS⟩⟩,⟨⟨⟨XcO,XAT,XcO,XcO⟩,⟨Xlc,XAU,Xlc,Xlc⟩,⟨Xrj,(zp true [35,37,59] [] 0 0 (by decide)),Xrj,Xrj⟩,⟨Xld,XAV,Xld,Xld⟩⟩,⟨⟨(R u80 Xrk 80),(R (R XAW u29 29) u93 93),(R u80 Xrk 80),(R u80 Xrk 80)⟩,⟨Xrl,(R (R XAX u23 23) u87 87),Xrl,Xrl⟩,⟨Xle,(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),Xle,Xle⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R Xrm u16 16),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R Xrm u16 16),(R Xrm u16 16)⟩,⟨Xlf,(R (R XAZ u29 29) u93 93),Xlf,Xlf⟩,⟨Xrn,(R (R XBa u64 64) u128 128),Xrn,Xrn⟩,(zb 11 5 (by decide))⟩,⟨⟨(R (R Xlg u81 81) u87 87),(zp true [14,19,25] [] 0 0 (by decide)),(R (R Xlg u81 81) u87 87),(R (R Xlg u81 81) u87 87)⟩,⟨Xro,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u29 29) u93 93),Xro,Xro⟩,⟨Xlh,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Xlh,Xlh⟩,XBb⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1part1 branch1check1)
  · have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
    have u41 := (R (R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128)
    have u105 := (R (R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u80 80) u128 128)
    have u47 := (R (R (R (R (zp false [15,63] [46] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128)
    have u111 := (R (R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80) u128 128)
    have u28 := (R (R (R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u92 92) u128 128)
    have u94 := (R (R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u30 30) u64 64) u80 80) u128 128)
    have good : Claims4 f s15143 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 XaN 1) u17 17) u33 33),(zp true [26,41,55] [] 0 0 (by decide)),(R (R (R u1 XaN 1) u17 17) u33 33),(R (R (R u1 XaN 1) u17 17) u33 33)⟩,(R u28 (zu 27 0 [26,19,59] (by decide)) 28),Xgf,(R (R XwA u23 23) u87 87)⟩,⟨⟨(R (R XcB u78 78) u86 86),(zp true [35,55,59] [] 0 0 (by decide)),(R (R XcB u78 78) u86 86),(R (R XcB u78 78) u86 86)⟩,XfZ,(R Xhy u128 128),(R (R Xzv u29 29) u93 93)⟩,⟨⟨XbN,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),XbN,XbN⟩,Xeb,(R XtQ u47 47),(R (R XAM u29 29) u93 93)⟩,⟨Xfx,(R u45 (R u14 Xjs 14) 45),XyB,(R (R XzY u23 23) u87 87)⟩⟩,⟨⟨⟨XaW,(R (R (zp true [28,37,41] [] 0 0 (by decide)) u29 29) u93 93),XaW,XaW⟩,XcV,Xjf,Xtz⟩,⟨⟨Xas,XvM,Xas,Xas⟩,Xex,(R u122 Xig 122),Xtv⟩,⟨⟨(R (R (R u14 XbP 14) u16 16) u30 30),XuO,(R (R (R u14 XbP 14) u16 16) u30 30),(R (R (R u14 XbP 14) u16 16) u30 30)⟩,Xjp,XvF,Xwn⟩,⟨(R (R u22 (zl 21 0 [23,17,29,5,53] (by decide)) 22) u30 30),(R (R (R Xew u16 16) u47 47) u64 64),XvI,(R (R Xvs u23 23) u87 87)⟩⟩,⟨⟨⟨XcM,(R (R XtM u29 29) u93 93),XcM,XcM⟩,(R u94 (zu 31 1 [30,29,23] (by decide)) 94),(R Xjn u86 86),XvK⟩,⟨⟨Xca,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),Xca,Xca⟩,Xkg,Xeu,Xwk⟩,⟨⟨(R XcC u111 111),Xyb,(R XcC u111 111),(R XcC u111 111)⟩,XdX,(zb 24 2 (by decide)),Xts⟩,⟨(R (R XiC u81 81) u93 93),XgR,Xto,XxU⟩⟩,⟨⟨⟨Xaj,Xyp,Xaj,Xaj⟩,Xlf,(R Xfz u87 87),Xxq⟩,⟨⟨(R Xba u78 78),XsZ,(R Xba u78 78),(R Xba u78 78)⟩,XeV,bk109.2.2.2.2.2.2,XuM⟩,⟨(R u28 Xfi 28),Xiw,(zb 37 0 (by decide)),(R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u87 87)⟩,⟨(R u28 XhK 28),Xfw,XAT,(R (R XwF u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨XaV,(R (R XyD u29 29) u93 93),XaV,XaV⟩,(R u28 Xha 28),XgN,(R (R Xxi u23 23) u87 87)⟩,⟨⟨XaS,Xvh,XaS,XaS⟩,XiQ,XiE,(R (R XAa u29 29) u93 93)⟩,⟨⟨(R XaM u16 16),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),(R XaM u16 16),(R XaM u16 16)⟩,XeA,(R (R XwD u111 111) u128 128),Xzc⟩,⟨(R (R (R Xik u81 81) u86 86) u93 93),XjR,Xuf,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨XaG,(R (R Xuo u29 29) u93 93),XaG,XaG⟩,(R (R (zl 30 0 [31,28,26,22,62] (by decide)) u23 23) u29 29),XgY,(R (R XtZ u29 29) u93 93)⟩,⟨⟨(R Xbj u16 16),Xtu,(R Xbj u16 16),(R Xbj u16 16)⟩,Xlb,(R u122 XiN 122),Xwb⟩,⟨⟨(R (R u14 Xcb 14) u30 30),XvR,(R (R u14 Xcb 14) u30 30),(R (R u14 Xcb 14) u30 30)⟩,XfV,Xum,Xvg⟩,⟨(R u22 XkB 22),(R (R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80) u111 111),XnC,(R (R Xwa u23 23) u87 87)⟩⟩,⟨⟨⟨Xrp,(R (R Xsg u29 29) u93 93),Xrp,Xrp⟩,Xev,(R XjN u86 86),XuQ⟩,⟨⟨(R u14 Xao 14),Xyz,(R u14 Xao 14),(R u14 Xao 14)⟩,(R XeO u111 111),Xff,XuG⟩,⟨⟨(R (R Xcn u81 81) u86 86),(R (R XxS u64 64) u128 128),(R (R Xcn u81 81) u86 86),(R (R Xcn u81 81) u86 86)⟩,Xet,Xym,(zp true [19,59,61] [] 0 0 (by decide))⟩,⟨(R u28 Xjo 28),Xfn,XtS,(R (R XrS u29 29) u93 93)⟩⟩,⟨⟨⟨XbO,XwI,XbO,XbO⟩,XjK,Xgb,(R (R XAr u23 23) u87 87)⟩,⟨⟨Xbi,XyA,Xbi,Xbi⟩,Xfy,(R (R (R XtJ u30 30) u58 58) u64 64),XzV⟩,⟨(R u28 XeN 28),(R (R u45 (R XeL u41 41) 45) u47 47),XAS,(R (R (R (R XvL u23 23) u29 29) u87 87) u93 93)⟩,⟨XgH,Xij,(R (R XuI u29 29) u93 93),(R (R Xxm u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Xrq,(R (R Xzj u29 29) u93 93),Xrq,Xrq⟩,(R u28 XdK 28),XjG,XAf⟩,⟨⟨XbJ,(zp true [37,38,62] [] 0 0 (by decide)),XbJ,XbJ⟩,Xdz,(R u122 Xhh 122),(R (R XAK u29 29) u93 93)⟩,⟨⟨(R Xbu u92 92),(R (R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),(R Xbu u92 92),(R Xbu u92 92)⟩,(R XdJ u41 41),XgV,Xvx⟩,⟨(R u22 XiS 22),Xks,Xsu,(R (R Xut u23 23) u87 87)⟩⟩,⟨⟨⟨Xbz,(R (R XsD u29 29) u93 93),Xbz,Xbz⟩,XjQ,(R u22 XjH 22),(R (R XAW u29 29) u93 93)⟩,⟨⟨Xak,XwM,Xak,Xak⟩,XeE,(R u122 Xhp 122),XuC⟩,⟨⟨(R (R Xby u16 16) u47 47),(R (R XsL u64 64) u128 128),(R (R Xby u16 16) u47 47),(R (R Xby u16 16) u47 47)⟩,(R (R u107 (R Xdc u105 105) 107) u111 111),XuL,(R (R XwZ u23 23) u87 87)⟩,⟨XeI,(R u49 (R (R XdF u17 17) u33 33) 49),Xyg,(R (R XuA u23 23) u87 87)⟩⟩,⟨⟨⟨XbV,(R (R XsK u29 29) u93 93),XbV,XbV⟩,(R XfJ u97 97),Xko,XAH⟩,⟨⟨(R u14 XaI 14),XAC,(R u14 XaI 14),(R u14 XaI 14)⟩,XhB,(R (R XgQ u92 92) u128 128),(R (R Xxw u23 23) u87 87)⟩,⟨⟨XbY,(R (R Xua u64 64) u128 128),XbY,XbY⟩,Xdh,Xzb,(R (R XAp u23 23) u87 87)⟩,⟨(R u122 (R u94 XfU 94) 122),(R u122 Xic 122),Xux,Xyf⟩⟩,⟨⟨⟨(R u22 (R u14 Xac 14) 22),Xvy,(R u22 (R u14 Xac 14) 22),(R u22 (R u14 Xac 14) 22)⟩,XiH,(R XhR u64 64),(R (R Xuk u23 23) u87 87)⟩,⟨⟨Xbp,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),Xbp,Xbp⟩,XgG,(R (R (R XrZ u30 30) u58 58) u64 64),XsJ⟩,⟨Xid,Xkl,XzK,(R (R (R (R Xup u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u28 XfG 28),XkY,XuP,XxO⟩⟩⟩,⟨⟨⟨⟨XaO,(R (R XzN u29 29) u93 93),XaO,XaO⟩,(R u94 (R (R (R Xei u78 78) u86 86) u93 93) 94),Xgo,Xze⟩,⟨⟨(R XcE u87 87),Xwv,(R XcE u87 87),(R XcE u87 87)⟩,XdZ,(R u122 XhD 122),XyZ⟩,⟨⟨(R u45 (R u14 Xal 14) 45),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),(R u45 (R u14 Xal 14) 45),(R u45 (R u14 Xal 14) 45)⟩,XiD,Xzg,Xwe⟩,⟨(R u22 Xhq 22),XkW,Xmf,(R (R XsO u23 23) u87 87)⟩⟩,⟨⟨⟨XbI,(R (R Xtj u29 29) u93 93),XbI,XbI⟩,(R Xeo u87 87),XiB,XyI⟩,⟨⟨(R Xrr u80 80),(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R Xrr u80 80),(R Xrr u80 80)⟩,(R XgX u47 47),XhM,Xxu⟩,⟨⟨(R (R Xrs u80 80) u111 111),XtY,(R (R Xrs u80 80) u111 111),(R (R Xrs u80 80) u111 111)⟩,Xdx,XxB,(R (R XAG u29 29) u93 93)⟩,⟨(R (R Xhw u86 86) u87 87),Xef,XsI,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨Xcf,Xtq,Xcf,Xcf⟩,(R Xgl u97 97),Xda,XzA⟩,⟨⟨XcL,(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),XcL,XcL⟩,Xie,bk45.2.2.2.2.2.1,(R (R XrV u23 23) u87 87)⟩,⟨(R Xjd u81 81),XdD,XzF,(R (R (R (R Xwp u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u122 (R u94 XiL 94) 122),XcY,Xvw,Xxd⟩⟩,⟨⟨⟨(R u22 (R u14 Xan 14) 22),XrQ,(R u22 (R u14 Xan 14) 22),(R u22 (R u14 Xan 14) 22)⟩,Xfv,Xld,XAB⟩,⟨⟨XaT,(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),XaT,XaT⟩,XjD,(R (R Xtm u47 47) u64 64),(R (R XAd u29 29) u93 93)⟩,⟨(R XkQ u92 92),XkP,XAu,(R (R XuR u23 23) u87 87)⟩,⟨(R u28 Xec 28),XfD,(R (R (R (R XtN u23 23) u29 29) u87 87) u93 93),XuD⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbs,(R (R Xwh u29 29) u93 93),Xbs,Xbs⟩,(R u28 XeB 28),Xis,(R (R XyU u23 23) u87 87)⟩,⟨⟨(R (R XaH u78 78) u86 86),(zp true [35,55,61] [] 0 0 (by decide)),(R (R XaH u78 78) u86 86),(R (R XaH u78 78) u86 86)⟩,Xii,(R XjJ u128 128),(R (R Xtn u29 29) u93 93)⟩,⟨⟨Xcx,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Xcx,Xcx⟩,Xgh,(R (R XAJ u111 111) u128 128),Xsn⟩,⟨(R (R (R (R XjU u81 81) u86 86) u87 87) u93 93),Xdt,(zb 42 3 (by decide)),(R (R XtP u23 23) u87 87)⟩⟩,⟨⟨⟨XbG,(R (R XxY u29 29) u93 93),XbG,XbG⟩,XeS,Xlh,(R (R Xvz u29 29) u93 93)⟩,⟨⟨(R XbM u16 16),(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R XbM u16 16),(R XbM u16 16)⟩,XgM,(R u122 Xkq 122),Xvt⟩,⟨⟨(R (R u14 XcA 14) u16 16),Xtk,(R (R u14 XcA 14) u16 16),(R (R u14 XcA 14) u16 16)⟩,(R (R u43 (R Xdq u41 41) 43) u47 47),XAs,XyF⟩,⟨XhP,(R (R (R XgL u16 16) u47 47) u64 64),XrU,(R (R XxM u23 23) u87 87)⟩⟩,⟨⟨⟨XbB,(R (R XvQ u29 29) u93 93),XbB,XbB⟩,(R (R (R (zl 31 1 [30,27,23,15,63] (by decide)) u80 80) u92 92) u128 128),(R Xdp u86 86),XAy⟩,⟨⟨XcJ,(R (R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XcJ,XcJ⟩,Xeg,XgJ,(zp true [14,19,35] [] 0 0 (by decide))⟩,⟨⟨XcG,(zp false [23,51,53] [] 0 0 (by decide)),XcG,XcG⟩,Xgc,XxI,XAg⟩,⟨(R (R XkL u81 81) u93 93),Xjc,Xvr,Xuc⟩⟩,⟨⟨⟨XbF,XAN,XbF,XbF⟩,(R XeM u97 97),(R XhJ u87 87),(R (R XtB u23 23) u87 87)⟩,⟨⟨(R XbK u78 78),(zp false [9,17,53] [] 0 0 (by decide)),(R XbK u78 78),(R XbK u78 78)⟩,Xhl,bk109.2.2.2.2.2.1,XwX⟩,⟨(R u28 XfM 28),Xja,XtW,(R (R Xvi u23 23) u87 87)⟩,⟨(R u28 XjW 28),XhH,(R (R Xwm u23 23) u87 87),(R (R Xza u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨XbE,(R (R Xsw u29 29) u93 93),XbE,XbE⟩,(R u28 Xjk 28),XiY,Xzz⟩,⟨⟨Xrt,Xxy,Xrt,Xrt⟩,XkX,(R u122 XkN 122),(R (R XtR u29 29) u93 93)⟩,⟨⟨(R (R Xru u80 80) u92 92),(R (R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),(R (R Xru u80 80) u92 92),(R (R Xru u80 80) u92 92)⟩,XiZ,(R XyY u111 111),XsU⟩,⟨(R (R (R Xkt u81 81) u87 87) u93 93),(R u45 (R u14 XdS 14) 45),(zb 44 2 (by decide)),(R (R Xyk u23 23) u87 87)⟩⟩,⟨⟨⟨Xcc,(R (R Xwu u29 29) u93 93),Xcc,Xcc⟩,Xds,Xjh,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u29 29) u93 93)⟩,⟨⟨XbW,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),XbW,XbW⟩,XhW,(R u122 XkV 122),Xys⟩,⟨⟨(R (R (R u14 XcK 14) u16 16) u30 30),XAE,(R (R (R u14 XcK 14) u16 16) u30 30),(R (R (R u14 XcK 14) u16 16) u30 30)⟩,Xgz,Xws,XzP⟩,⟨(R u22 Xez 22),(R (R (R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80) u111 111) u128 128),XzU,(R (R Xyq u23 23) u87 87)⟩⟩,⟨⟨⟨Xrv,(R (R Xur u29 29) u93 93),Xrv,Xrv⟩,XgK,XdN,Xxb⟩,⟨⟨(R u14 Xax 14),(R (R XBa u64 64) u128 128),(R u14 Xax 14),(R u14 Xax 14)⟩,Xhd,XdE,(R (R XwR u23 23) u87 87)⟩,⟨⟨(R (R Xbc u81 81) u86 86),(zp false [33,51,53] [] 0 0 (by decide)),(R (R Xbc u81 81) u86 86),(R (R Xbc u81 81) u86 86)⟩,XgI,XAL,(R (R XzI u23 23) u87 87)⟩,⟨(R u28 Xfr 28),XhA,XvV,(R (R Xul u29 29) u93 93)⟩⟩,⟨⟨⟨Xcy,Xzd,Xcy,Xcy⟩,XfQ,Xim,(R (R Xub u23 23) u87 87)⟩,⟨⟨XbU,Xwl,XbU,XbU⟩,XhI,(R (R (R XvN u30 30) u58 58) u64 64),(R (R XvP u29 29) u93 93)⟩,⟨(R u28 Xhc 28),Xdn,Xst,(R (R (R (R Xyc u23 23) u29 29) u87 87) u93 93)⟩,⟨(R Xfd u92 92),Xer,XwT,(R (R XzD u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Xbd,(R (R Xtb u29 29) u93 93),Xbd,Xbd⟩,(R u94 XfP 94),XdG,XvY⟩,⟨⟨(R Xay u87 87),Xya,(R Xay u87 87),(R Xay u87 87)⟩,XfC,(R u122 Xjq 122),Xsj⟩,⟨⟨(R (R Xrw u80 80) u92 92),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),(R (R Xrw u80 80) u92 92),(R (R Xrw u80 80) u92 92)⟩,(R (R XfO u41 41) u58 58),XxN,XxQ⟩,⟨(R u22 XkZ 22),Xep,XuF,(R (R XwC u23 23) u87 87)⟩⟩,⟨⟨⟨Xcl,(R (R XuN u29 29) u93 93),Xcl,Xcl⟩,(R (R XdR u87 87) u93 93),(R u22 XdH 22),(R (R XrR u29 29) u93 93)⟩,⟨⟨Xcp,Xxs,Xcp,Xcp⟩,XgT,(R u122 Xjz 122),XwN⟩,⟨⟨(R (R Xck u16 16) u47 47),Xxh,(R (R Xck u16 16) u47 47),(R (R Xck u16 16) u47 47)⟩,XeX,XwW,(R (R Xzs u29 29) u93 93)⟩,⟨XgZ,XfK,Xse,(R (R XwL u23 23) u87 87)⟩⟩,⟨⟨⟨XcH,(R (R XuU u29 29) u93 93),XcH,XcH⟩,(R XhU u97 97),Xgx,(R (R XyW u29 29) u93 93)⟩,⟨⟨(R u14 Xbo 14),(R (R Xsc u64 64) u128 128),(R u14 Xbo 14),(R u14 Xbo 14)⟩,XjM,Xjb,(R (R XzM u23 23) u87 87)⟩,⟨(R (R XkH u81 81) u87 87),Xfe,XsS,(R (R Xyx u23 23) u87 87)⟩,⟨(R u122 Xkp 122),(R u122 Xkm 122),(R (R XsT u23 23) u87 87),Xsb⟩⟩,⟨⟨⟨(R u14 XaP 14),(zp true [31,59,61] [] 0 0 (by decide)),(R u14 XaP 14),(R u14 XaP 14)⟩,XcX,(R Xkb u64 64),(R (R Xwr u23 23) u87 87)⟩,⟨⟨Xce,(R (R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xce,Xce⟩,Xdg,(R u122 (R u94 XsG 94) 122),(R (R Xxf u29 29) u93 93)⟩,⟨Xkn,Xej,XtE,(R (R (R (R Xww u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u28 (zu 27 0 [26,25,19] (by decide)) 28),Xde,Xvl,XAk⟩⟩⟩,⟨⟨⟨⟨Xbv,(R (R XtF u29 29) u93 93),Xbv,Xbv⟩,(R u94 (R (R (R Xgs u78 78) u86 86) u93 93) 94),Xiz,Xvb⟩,⟨⟨XaJ,Xxa,XaJ,XaJ⟩,Xge,(R u122 XjP 122),XsP⟩,⟨⟨Xcq,(R (R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xcq,Xcq⟩,XkM,XsX,Xyu⟩,⟨(R u22 XjC 22),Xgd,Xvd,(R (R Xxj u23 23) u87 87)⟩⟩,⟨⟨⟨Xct,(R (R Xvj u29 29) u93 93),Xct,Xct⟩,(R (R XgB u87 87) u93 93),XkK,Xsz⟩,⟨⟨(R Xrx u80 80),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R Xrx u80 80),(R Xrx u80 80)⟩,(R Xjg u47 47),XdY,XxV⟩,⟨⟨(R (R Xry u80 80) u111 111),XAV,(R (R Xry u80 80) u111 111),(R (R Xry u80 80) u111 111)⟩,XfA,XzT,(R (R XwB u29 29) u93 93)⟩,⟨(R XdI u87 87),Xgm,XuT,(R (R Xxr u23 23) u87 87)⟩⟩,⟨⟨⟨XcO,XxK,XcO,XcO⟩,Xix,XeW,XAh⟩,⟨⟨Xrz,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Xrz,Xrz⟩,Xel,bk109.2.2.2.1.2.2,(R (R Xun u23 23) u87 87)⟩,⟨(R (R Xlg u81 81) u87 87),XfH,(zb 35 0 (by decide)),(R (R XyJ u23 23) u87 87)⟩,⟨(R u122 (R u94 XkT 94) 122),XeU,XxP,XAb⟩⟩,⟨⟨⟨XbH,(zp true [35,37,62] [] 0 0 (by decide)),XbH,XbH⟩,(zu 35 1 [39,51,3] (by decide)),XeJ,Xsa⟩,⟨⟨XbC,(R (R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XbC,XbC⟩,XdC,(R (R Xvp u47 47) u64 64),(R (R XtT u29 29) u93 93)⟩,⟨(R XcZ u92 92),XcW,Xue,(R (R Xzt u23 23) u87 87)⟩,⟨(R u28 Xgj 28),XhO,(R (R Xyj u23 23) u87 87),XwO⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xcg,(R (R XrO u29 29) u93 93),Xcg,Xcg⟩,(R u28 XgP 28),XkA,(R (R XsM u23 23) u87 87)⟩,⟨⟨Xbn,Xtc,Xbn,Xbn⟩,Xeq,(R u122 Xkj 122),(R (R Xvq u29 29) u93 93)⟩,⟨⟨Xbk,(R (R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xbk,Xbk⟩,Xiu,(R (R Xsi u111 111) u128 128),Xuy⟩,⟨(R (R (R (R XdU u81 81) u86 86) u87 87) u93 93),Xfu,XBb,(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨Xcr,(R (R XAw u29 29) u93 93),Xcr,Xcr⟩,Xhi,XcQ,(R (R XxR u29 29) u93 93)⟩,⟨⟨(R Xcw u16 16),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R Xcw u16 16),(R Xcw u16 16)⟩,XiX,(R u122 Xen 122),XAj⟩,⟨⟨(R (R (R u14 XaF 14) u16 16) u30 30),Xvk,(R (R (R u14 XaF 14) u16 16) u30 30),(R (R (R u14 XaF 14) u16 16) u30 30)⟩,XjO,Xud,XuJ⟩,⟨(R u22 Xgg 22),(R (R (R XiW u16 16) u47 47) u64 64),Xzp,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨XrA,(R (R Xyi u29 29) u93 93),XrA,XrA⟩,Xip,(R Xfq u86 86),XyP⟩,⟨⟨Xbx,XtC,Xbx,Xbx⟩,(R Xgp u111 111),XiU,Xsv⟩,⟨⟨(R (R XaU u81 81) u86 86),(R (R XtO u64 64) u128 128),(R (R XaU u81 81) u86 86),(R (R XaU u81 81) u86 86)⟩,Xin,XvU,XvZ⟩,⟨XeP,XcS,XxJ,(R (R Xyy u29 29) u93 93)⟩⟩,⟨⟨⟨Xau,Xso,Xau,Xau⟩,Xhb,(R XjV u87 87),(R (R (R (R XvC u23 23) u29 29) u87 87) u93 93)⟩,⟨⟨(R Xcu u78 78),XvG,(R Xcu u78 78),(R Xcu u78 78)⟩,Xjw,XxA,Xzq⟩,⟨(R u28 Xkf 28),Xle,Xwc,(R (R (R (R XzR u23 23) u29 29) u87 87) u93 93)⟩,⟨XdW,XjT,XyE,(R (R XsQ u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Xco,(R (R XuH u29 29) u93 93),Xco,Xco⟩,(R u28 Xdm 28),Xfh,(R (R Xtr u29 29) u93 93)⟩,⟨⟨XaZ,XzQ,XaZ,XaZ⟩,XeZ,(R u122 XcU 122),(R (R XvT u29 29) u93 93)⟩,⟨⟨(R XrB u80 80),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),(R XrB u80 80),(R XrB u80 80)⟩,Xhx,(zb 0 0 (by decide)),XuZ⟩,⟨(R u22 Xes 22),(R u45 (R u14 XfY 14) 45),XgV,(R (R XAI u23 23) u87 87)⟩⟩,⟨⟨⟨Xae,(R (R (zp true [28,38,41] [] 0 0 (by decide)) u29 29) u93 93),Xae,Xae⟩,Xft,Xfj,(R (R Xwf u29 29) u93 93)⟩,⟨⟨Xbr,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u80 80),Xbr,Xbr⟩,Xgn,(R u122 Xdd 122),XAQ⟩,⟨⟨Xad,Xwz,Xad,Xad⟩,XiM,XyM,(R (R (R (R XxZ u23 23) u29 29) u87 87) u93 93)⟩,⟨XgO,(R (R (R (zl 47 1 [46,45,39,63,15] (by decide)) u80 80) u111 111) u128 128),XtL,(R (R XAP u23 23) u87 87)⟩⟩,⟨⟨⟨Xcv,(R (R Xwy u29 29) u93 93),Xcv,Xcv⟩,(R XiV u33 33),XfT,Xvn⟩,⟨⟨(R u14 Xbg 14),XsB,(R u14 Xbg 14),(R u14 Xbg 14)⟩,Xjm,(R u28 XfI 28),(R (R (R (R Xta u23 23) u29 29) u87 87) u93 93)⟩,⟨⟨(R XaC u17 17),(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R XaC u17 17),(R XaC u17 17)⟩,XiT,Xsl,(R (R (R (R XtA u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u94 XdO 94),(R u122 XjL 122),Xyn,(R (R XyL u29 29) u93 93)⟩⟩,⟨⟨⟨XaD,XsV,XaD,XaD⟩,Xib,(R (zl 55 0 [54,53,51,63,23] (by decide)) u64 64),(R (R Xwg u23 23) u87 87)⟩,⟨⟨XcF,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),XcF,XcF⟩,Xil,(R (R Xyd u30 30) u64 64),Xyh⟩,⟨Xfo,Xfm,XuE,(R (R (R (R XAz u23 23) u29 29) u87 87) u93 93)⟩,⟨(R Xhs u92 92),XgE,Xzk,(R (R Xtw u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨XcI,(R (R Xvf u29 29) u93 93),XcI,XcI⟩,(R u94 (R (R (R Xia u78 78) u86 86) u93 93) 94),XfL,Xsp⟩,⟨⟨(R Xbh u87 87),XAx,(R Xbh u87 87),(R Xbh u87 87)⟩,XhN,(R u122 Xdr 122),Xuv⟩,⟨⟨(R (R XrC u80 80) u92 92),(R (R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),(R (R XrC u80 80) u92 92),(R (R XrC u80 80) u92 92)⟩,(R u122 Xki 122),XAi,XAm⟩,⟨(R u22 Xdf 22),XgC,XwQ,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨Xaq,(R (R XwY u29 29) u93 93),Xaq,Xaq⟩,(R (R XfX u87 87) u93 93),(R u22 XhY 22),(R (R Xui u29 29) u93 93)⟩,⟨⟨(R XrD u80 80),(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R XrD u80 80),(R XrD u80 80)⟩,Xje,Xdy,XsY⟩,⟨⟨(R (R Xap u16 16) u47 47),(R (R XwJ u64 64) u128 128),(R (R Xap u16 16) u47 47),(R (R Xap u16 16) u47 47)⟩,Xho,Xzo,Xtl⟩,⟨Xji,XhV,Xwx,(R (R Xzf u23 23) u87 87)⟩⟩,⟨⟨⟨XaL,Xxg,XaL,XaL⟩,(R Xkd u97 97),XiK,XsN⟩,⟨⟨Xcd,(R (R XsR u64 64) u128 128),Xcd,Xcd⟩,XdM,bk45.2.2.2.2.1.1,(R (R XxX u23 23) u87 87)⟩,⟨(R (R XeD u81 81) u87 87),Xht,XnE,(R (R XAX u23 23) u87 87)⟩,⟨(R u122 Xem 122),Xgv,(R (R XzG u29 29) u93 93),XsH⟩⟩,⟨⟨⟨(R u22 Xbw 22),XAn,(R u22 Xbw 22),(R u22 Xbw 22)⟩,Xjt,Xgi,XtK⟩,⟨⟨XcN,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),XcN,XcN⟩,Xfc,(R u122 (R u94 (zu 61 1 [57,45,29] (by decide)) 94) 122),(R (R Xzx u29 29) u93 93)⟩,⟨Xek,Xgt,XvH,(R (R (R (R XyQ u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u28 XhS 28),Xfa,(R (R XxE u23 23) u87 87),XtV⟩⟩⟩,⟨⟨⟨⟨Xci,(R (R XvJ u29 29) u93 93),Xci,Xci⟩,(R u94 (R (R XiF u78 78) u86 86) 94),XeF,(zp true [7,26,41] [] 0 0 (by decide))⟩,⟨⟨XrE,(zp true [55,61,62] [] 0 0 (by decide)),XrE,XrE⟩,Xir,(R u122 XdQ 122),Xxl⟩,⟨⟨Xav,(R (R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xav,Xav⟩,XeQ,Xxt,XAU⟩,⟨(R u22 XdB 22),(R (R Xiq u47 47) u64 64),Xxv,(R (R XzB u23 23) u87 87)⟩⟩,⟨⟨⟨XbS,(R (R XxC u29 29) u93 93),XbS,XbS⟩,XiO,XcT,Xzl⟩,⟨⟨(R XrF u80 80),(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),(R XrF u80 80),(R XrF u80 80)⟩,(R Xdk u47 47),Xio,XAt⟩,⟨⟨(R (R XrG u80 80) u111 111),XyH,(R (R XrG u80 80) u111 111),(R (R XrG u80 80) u111 111)⟩,XhL,Xsd,(R (R XyV u29 29) u93 93)⟩,⟨(R (R XhZ u17 17) u29 29),Xiy,Xxe,(R (R XzJ u29 29) u93 93)⟩⟩,⟨⟨⟨Xaa,XAe,Xaa,Xaa⟩,XkF,Xhm,(R (R XAO u29 29) u93 93)⟩,⟨⟨XbA,(R (R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XbA,XbA⟩,XiJ,bk109.2.2.2.1.2.1,(R (R Xwt u23 23) u87 87)⟩,⟨XcP,Xed,Xtx,(R (R Xzm u23 23) u87 87)⟩,⟨(R u122 Xdb 122),Xhk,XAl,(R (R Xsk u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Xcs u78 78) u86 86),XyG,(R (R Xcs u78 78) u86 86),(R (R Xcs u78 78) u86 86)⟩,XhG,(R Xjj u128 128),Xuq⟩,⟨⟨Xcm,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),Xcm,Xcm⟩,XhQ,(R (R XxG u47 47) u64 64),(R (R XvW u29 29) u93 93)⟩,⟨(R Xjv u92 92),XeT,Xwj,(R (R Xvo u23 23) u87 87)⟩,⟨(R u28 Xiv 28),XjZ,(R (R XAF u23 23) u87 87),Xzh⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xai,(R (R Xuh u29 29) u93 93),Xai,Xai⟩,(R u28 XeK 28),Xey,(R (R XuV u23 23) u87 87)⟩,⟨⟨Xaf,(zp true [35,59,62] [] 0 0 (by decide)),Xaf,Xaf⟩,XgD,Xgr,(R (R XxH u29 29) u93 93)⟩,⟨⟨(R u28 XbX 28),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),(R u28 XbX 28),(R u28 XbX 28)⟩,XkC,(R (R Xuu u111 111) u128 128),XwH⟩,⟨(R (R (R Xga u81 81) u86 86) u87 87),(R u45 (R u14 XhF 14) 45),XrN,(R (R XvS u23 23) u87 87)⟩⟩,⟨⟨⟨Xaw,(R (R XrW u29 29) u93 93),Xaw,Xaw⟩,Xjr,XeH,(R (R XAo u29 29) u93 93)⟩,⟨⟨(R XaB u16 16),(R (R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),(R XaB u16 16),(R XaB u16 16)⟩,(zl 37 0 [36,33,45,53,5] (by decide)),(R u122 XgA 122),XtU⟩,⟨⟨(R (R (R u14 Xbm 14) u16 16) u30 30),XxD,(R (R (R u14 Xbm 14) u16 16) u30 30),(R (R (R u14 Xbm 14) u16 16) u30 30)⟩,XdP,XrT,(zp true [14,55,59] [] 0 0 (by decide))⟩,⟨(R u22 Xit 22),(R (R Xfg u111 111) u128 128),Xth,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨XbL,(R (R XAD u29 29) u93 93),XbL,XbL⟩,Xkx,(R XhC u86 86),XsE⟩,⟨⟨Xcj,XvE,Xcj,Xcj⟩,(R XiA u111 111),Xdi,(zp true [14,19,59] [] 0 0 (by decide))⟩,⟨⟨(R (R XbD u81 81) u86 86),(R (R XvB u64 64) u128 128),(R (R XbD u81 81) u86 86),(R (R XbD u81 81) u86 86)⟩,Xkv,(zb 30 2 (by decide)),Xxp⟩,⟨(R u28 Xhf 28),(R u122 Xdo 122),XAc,(R (R XAZ u29 29) u93 93)⟩⟩,⟨⟨⟨Xbe,Xuz,Xbe,Xbe⟩,Xjl,(R XdV u87 87),(R (R XxT u23 23) u87 87)⟩,⟨⟨(R Xaz u78 78),Xwi,(R Xaz u78 78),(R Xaz u78 78)⟩,Xdw,(R (R XzS u58 58) u64 64),Xti⟩,⟨(R u28 XkJ 28),XcR,Xyt,(R (R (R (R XtI u23 23) u29 29) u87 87) u93 93)⟩,⟨(zu 26 1 [24,30,18] (by decide)),XdT,Xsx,(R (R XuY u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Xat 65) u81 81) u97 97),(R (R XwS u29 29) u93 93),(R (R (R u65 Xat 65) u81 81) u97 97),(R (R (R u65 Xat 65) u81 81) u97 97)⟩,(R u28 Xfl 28),Xhu,XxL⟩,⟨⟨XrH,XtG,XrH,XrH⟩,(R XjB u97 97),(R u122 XeR 122),(R (R Xyl u29 29) u93 93)⟩,⟨⟨(R (R XrI u80 80) u92 92),(R (R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),(R (R XrI u80 80) u92 92),(R (R XrI u80 80) u92 92)⟩,(R (R XjI u41 41) u58 58),Xxk,Xxo⟩,⟨(R u22 XgF 22),Xih,XyC,(R (R Xsh u23 23) u87 87)⟩⟩,⟨⟨⟨XaR,(R (R XyO u29 29) u93 93),XaR,XaR⟩,XhE,Xhv,(R (R Xyw u29 29) u93 93)⟩,⟨⟨XrJ,XuB,XrJ,XrJ⟩,XkI,(R u122 XeY 122),Xss⟩,⟨⟨(R (R XaQ u16 16) u47 47),XyT,(R (R XaQ u16 16) u47 47),(R (R XaQ u16 16) u47 47)⟩,XkU,XsC,(R (R XrX u23 23) u87 87)⟩,⟨Xlc,(R (R (R (zl 47 1 [46,43,39,63,15] (by decide)) u80 80) u111 111) u128 128),XvO,(R (R Xsr u23 23) u87 87)⟩⟩,⟨⟨⟨XaA,(R (R XyS u29 29) u93 93),XaA,XaA⟩,Xdj,Xif,(zp true [7,55,61] [] 0 0 (by decide))⟩,⟨⟨XbR,Xtf,XbR,XbR⟩,Xfp,(R (R XhT u58 58) u64 64),(R (R Xve u23 23) u87 87)⟩,⟨⟨Xbl,(R (R XAq u64 64) u128 128),Xbl,Xbl⟩,Xla,XwG,(R (R XvA u23 23) u87 87)⟩,⟨(R u94 (zu 25 1 [24,29,9] (by decide)) 94),XfR,Xsm,(R (R XwV u29 29) u93 93)⟩⟩,⟨⟨⟨XbZ,(zp true [31,41,62] [] 0 0 (by decide)),XbZ,XbZ⟩,Xgu,(R XfF u64 64),(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87)⟩,⟨⟨XaK,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),XaK,XaK⟩,Xku,(R (R XAA u30 30) u58 58),Xsf⟩,⟨XdL,Xhz,XwP,(R (R (R (R XrY u23 23) u29 29) u87 87) u93 93)⟩,⟨(R XjE u92 92),XiR,XzO,Xvu⟩⟩⟩,⟨⟨⟨⟨Xab,(R (R Xxx u29 29) u93 93),Xab,Xab⟩,(R u94 (R (R Xkk u78 78) u93 93) 94),XhX,(R (R XwK u29 29) u93 93)⟩,⟨⟨(R XbT u87 87),(zp true [37,55,62] [] 0 0 (by decide)),(R XbT u87 87),(R XbT u87 87)⟩,XjY,(R u122 Xfs 122),XwE⟩,⟨⟨Xch,(R (R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xch,Xch⟩,(R Xeh u105 105),Xyr,XtX⟩,⟨(R u22 Xfb 22),XiP,Xzi,(R (R XyX u23 23) u87 87)⟩⟩,⟨⟨⟨XaY,(R (R Xzr u29 29) u93 93),XaY,XaY⟩,(R (R Xkr u87 87) u93 93),Xkh,Xwo⟩,⟨⟨Xcz,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),Xcz,Xcz⟩,(R XeG u47 47),XfB,Xvc⟩,⟨⟨(R XaX u47 47),Xva,(R XaX u47 47),(R XaX u47 47)⟩,Xjy,Xtg,(R (R Xvm u29 29) u93 93)⟩,⟨Xdl,Xke,XyR,(R (R XsW u23 23) u87 87)⟩⟩,⟨⟨⟨Xbq,Xzy,Xbq,Xbq⟩,(R Xee u97 97),XkS,XuX⟩,⟨⟨XrK,(R (R XzE u64 64) u128 128),XrK,XrK⟩,XfS,bk45.2.2.2.2.2.2,(R (R XAv u23 23) u87 87)⟩,⟨(R (R XgS u81 81) u87 87),XjF,Xxn,(R (R Xuj u23 23) u87 87)⟩,⟨(R u94 Xgy 94),XiI,Xty,XuS⟩⟩,⟨⟨⟨(R u22 (R u14 XrL 14) 22),Xyv,(R u22 (R u14 XrL 14) 22),(R u22 (R u14 XrL 14) 22)⟩,Xdu,XkD,(R (R Xye u29 29) u93 93)⟩,⟨⟨Xah,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),Xah,Xah⟩,Xhr,Xzu,(R (R Xtp u29 29) u93 93)⟩,⟨Xgw,(R (R u109 (R XiG u105 105) 109) u111 111),XxW,(R (R (R (R XsF u23 23) u29 29) u87 87) u93 93)⟩,⟨(R u28 Xkc 28),XdA,(R (R XzX u23 23) u87 87),XAR⟩⟩⟩,⟨⟨⟨⟨Xam,(R (R (zp true [28,37,38] [] 0 0 (by decide)) u29 29) u93 93),Xam,Xam⟩,XkO,XgU,XzH⟩,⟨⟨Xag,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),Xag,Xag⟩,Xkz,(R u122 XfW 122),XzC⟩,⟨⟨(R (R Xbf u78 78) u93 93),(R (R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),(R (R Xbf u78 78) u93 93),(R (R Xbf u78 78) u93 93)⟩,Xhg,XtD,XrP⟩,⟨(R u22 XfE 22),(R (R Xky u16 16) u47 47),XzL,(R (R Xtt u23 23) u87 87)⟩⟩,⟨⟨⟨XcD,(R (R XzW u29 29) u93 93),XcD,XcD⟩,(R (R (R XjA u16 16) u30 30) u64 64),Xhe,Xxz⟩,⟨⟨XaE,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),XaE,XaE⟩,XfN,Xkw,(R (R Xug u29 29) u93 93)⟩,⟨⟨(R (R XrM u80 80) u111 111),(R (R XtH u64 64) u128 128),(R (R XrM u80 80) u111 111),(R (R XrM u80 80) u111 111)⟩,XjX,(zb 21 3 (by decide)),XuW⟩,⟨(R (R Xgq u81 81) u93 93),(R u113 (R (R XkG u81 81) u97 97) 113),Xzw,XvD⟩⟩,⟨⟨⟨Xbt,XvX,Xbt,Xbt⟩,XeC,Xjx,Xsq⟩,⟨⟨(R Xar u78 78),(zp false [9,17,20] [] 0 0 (by decide)),(R Xar u78 78),(R Xar u78 78)⟩,XkR,bk109.2.2.2.1.1,XyN⟩,⟨(R u28 XgW 28),Xgk,Xvv,(R (R Xtd u23 23) u87 87)⟩,⟨Xhn,Xju,Xwd,(R (R Xuw u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R XbQ u78 78) u86 86),Xsy,(R (R XbQ u78 78) u86 86),(R (R XbQ u78 78) u86 86)⟩,XjS,(R Xfk u128 128),(R (R Xxc u29 29) u93 93)⟩,⟨⟨Xbb,(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),Xbb,Xbb⟩,Xka,(R (R XzZ u47 47) u64 64),(R (R Xyo u29 29) u93 93)⟩,⟨(R Xdv u92 92),Xhj,(zb 42 1 (by decide)),(R (R XxF u23 23) u87 87)⟩,⟨(R u28 XkE 28),Xea,(R (R Xus u23 23) u87 87),(zp true [26,37,41] [] 0 0 (by decide))⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p15143 ok15143)
