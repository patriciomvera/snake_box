import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s38846 : Store4 := (N (N (N (N (N (L 3589 32300607 3589 3589) (L 20492642436106 55617571 20492642436106 20492642436106) (L 60661447 8878989144779800 60661447 60661447) (L 31248999 15349987703844 31248999 31248999)) (N (L 27017941637 199973 27017941637 27017941637) (L 16518490708136 13426115510326 16518490708136 16518490708136) (L 10892383815 8739489411272734 10892383815 10892383815) (L 65918635 31197024316 65918635 65918635)) (N (L 48049811 211277 48049811 48049811) (L 16255308313 33862776856 16255308313 16255308313) (L 32805858002 16522784333920 32805858002 32805858002) (L 34557255405 34396993550 34557255405 34557255405)) (N (L 10351222039006754 207221 10351222039006754 10351222039006754) (L 16545335 27432884296 16545335 16545335) (L 33612735690 8458844703336520 33612735690 33612735690) (L 31780407 16243326221372 31780407 31780407))) (N (N (L 99975 17694793523424 99975 99975) (L 46488229 66143868 46488229 46488229) (L 5911824443228325896 7895888303269912 5911824443228325896 5911824443228325896) (L 8671741968485542 15972892725286 8671741968485542 8671741968485542)) (N (L 53288587 208171 53288587 53288587) (L 64320179 13770118172736 64320179 64320179) (L 7825252091006094 16515803963432 7825252091006094 7825252091006094) (L 32408721101 16247781644368 32408721101 32408721101)) (N (L 8140307 217431 8140307 8140307) (L 48583321 25008567336 48583321 48583321) (L 111255 8457467897872438 111255 111255) (L 34557252273 34402760740 34557252273 34557252273)) (N (L 6587436581 221565 6587436581 6587436581) (L 8740172337 33340059726 8740172337 8740172337) (L 59093713 15343537888264 59093713 59093713) (L 13237654830231608 34421659708 13237654830231608 13237654830231608))) (N (N (L 84613 209815 84613 84613) (L 44912271 12528165340702 44912271 44912271) (L 7614145052117128 12804949570590 7614145052117128 7614145052117128) (L 33481412265 15348380230704 33481412265 33481412265)) (N (L 41754251 198969 41754251 41754251) (L 8470154775 14183643782220 8470154775 8470154775) (L 30253883085 7472853348814888 30253883085 30253883085) (L 8882986311850156 8174062599686152 8882986311850156 8882986311850156)) (N (L 98975 197987 98975 98975) (L 8471209515 55662676 8471209515 8471209515) (L 25473609 7050093540704314 25473609 25473609) (L 64874163 8316591358901290 64874163 64874163)) (N (L 7663276553 42810398 7663276553 7663276553) (L 99907 6766277536267288 99907 99907) (L 117443 16797518587912 117443 117443) (L 9024343486091448 17624989755472 9024343486091448 9024343486091448))) (N (N (L 43855495 199957 43855495 43855495) (L 15183667753 17343522076702 15183667753 15183667753) (L 14649955909 8878989950086174 14649955909 14649955909) (L 8742248285573288 29978818616 8742248285573288 8742248285573288)) (N (L 11415071237 219457 11415071237 11415071237) (L 6697699689188502 17074693664880 6697699689188502 6697699689188502) (L 42563 16517147189302 42563 42563) (L 123505 16236078462984 123505 123505)) (N (L 84517 209261 84517 84517) (L 33604335274 26892341306 33604335274 33604335274) (L 47699 8742241948459066 47699 47699) (L 65399539 34406430770 65399539 65399539)) (N (L 31319216805 48793146 31319216805 31319216805) (L 28641168005 12804947997720 28641168005 28641168005) (L 28625445 29974088724 28625445 28625445) (lf 65922747)))) (N (N (N (L 9735 51303210046 9735 9735) (L 61692587 58769443 61692587 61692587) (L 14112034373 7894101596861464 14112034373 14112034373) (L 29150759 16247770109988 29150759 29150759)) (N (L 13766479907972 208165 13766479907972 13766479907972) (L 10774259140674578 15419383005238 10774259140674578 10774259140674578) (L 14918915599 8739764289181726 14918915599 14918915599) (L 15195231821 32804497468 15195231821 15195231821)) (N (L 6414433838244998 218445 6414433838244998 6414433838244998) (L 48590505 25005945886 48590505 48590505) (L 45591 17349565544560 45591 45591) (L 32409244369 31703726100 32409244369 32409244369)) (N (L 48059047 213369 48059047 48059047) (L 50691771 32264740936 50691771 50691771) (L 24422989 8459669873934412 24422989 24422989) (L 60983 16244131530812 60983 60983))) (N (N (L 99987 17694254547136 99987 99987) (L 16241464267940 23128256536 16241464267940 16241464267940) (L 31325523653 8741137873420312 31325523653 31325523653) (L 16270021161 34418281510 16270021161 16270021161)) (N (L 53828235 204081 53828235 53828235) (L 32797451428 16518897262656 32797451428 32797451428) (L 107089 7893828866436136 107089 107089) (L 34020383461 16386432490600 34020383461 34020383461)) (N (L 15480331 212315 15480331 15480331) (L 33470902937 27692932136 33470902937 33470902937) (L 114375 7895067696074806 114375 114375) (L 9023792654438576 17624978221092 9023792654438576 9023792654438576)) (N (L 7663276583 215423 7663276583 7663276583) (L 21998972989488 33341632596 21998972989488 21998972989488) (L 52837 15347295998984 52837 52837) (L 33485089513 17618542561342 33485089513 33485089513))) (N (N (L 3936775 198921 3936775 3936775) (L 62740111 12803044296222 62740111 62740111) (L 8177645701662856 16515801341982 8177645701662856 8177645701662856) (L 32407669417 15350796159024 32407669417 32407669417)) (N (L 27824823943 212283 27824823943 27824823943) (L 5588619561848556566 17069861826636 5588619561848556566 5588619561848556566) (L 32405562063 8880228242853928 32405562063 32405562063) (L 29679211 8174200038640648 29679211 29679211)) (N (L 98969 207203 98969 98969) (L 16524273195 66148476 16524273195 16524273195) (L 23368217 7894518477127738 23368217 23368217) (L 16808995443 13080339183664 16808995443 16808995443)) (N (L 23800925861 44074536 23800925861 23800925861) (L 101059 7892177451498520 101059 101059) (L 124651 15346760698894 124651 124651) (L 9024343214502072 17624996046952 9024343214502072 9024343214502072))) (N (N (L 5509485063 211225 5509485063 5509485063) (L 40831582257 26220255286 40831582257 40831582257) (L 11687544482993220 7260783699850270 11687544482993220 11687544482993220) (L 32299627 14527775154232 32299627 32299627)) (N (L 18977856170500 200005 18977856170500 18977856170500) (L 8668436978551958 22588444696 8668436978551958 8668436978551958) (L 108227 14043782879290 108227 108227) (L 15195755089 17617723096072 15195755089 15195755089)) (N (L 10280713976038404 205711 10280713976038404 10280713976038404) (L 21732014455354 30113579066 21732014455354 21732014455354) (L 63059 7473131447949376 63059 63059) (L 34022484709 13493731358776 34022484709 34022484709)) (N (L 24876765833 50366016 24876765833 24876765833) (L 8036632798268098 14591654406168 8036632798268098 8036632798268098) (L 62247653 55343124 62247653 62247653) (lf 16807942717)))) (N (N (N (L 4650039322884967428 34560406241 4650039322884967428 4650039322884967428) (L 61699755 62971939 61699755 61699755) (L 14112034313 7190826466705432 14112034313 14112034313) (L 64869095 15347303863334 64869095 64869095)) (N (L 71179 204071 71179 71179) (L 63794867 14594750326842 63794867 63794867) (L 11759150178276366 8881051534403614 11759150178276366 11759150178276366) (L 16806894157 15350799829054 16806894157 16806894157)) (N (L 7656974857 211285 7656974857 7656974857) (L 25952611993 27690310686 25952611993 25952611993) (L 60999 7894105623393334 60999 60999) (L 32409232049 34423760916 32409232049 32409232049)) (N (L 31052354215 221561 31052354215 31052354215) (L 25684700831 28507678796 25684700831 25684700831) (L 114383 8458845508642894 114383 114383) (L 64874167 16245742149692 64874167 64874167))) (N (N (L 9703941 199939 9703941 9703941) (L 62743211 13770107686936 62743211 62743211) (L 28104297097 6415121812836382 28104297097 28104297097) (L 6489131342348980264 15349989276714 6489131342348980264 6489131342348980264)) (N (L 27425576068 202035 27425576068 27425576068) (L 93751 14183106911304 93751 93751) (L 13040393801 7260785042027560 13040393801 13040393801) (L 34020383405 34421718636 34020383405 34020383405)) (N (L 19662099985430 207763 19662099985430 19662099985430) (L 8471737907 33330098216 8471737907 8471737907) (L 102039 8880504999811126 102039 102039) (L 9023792384942256 16240104994854 9023792384942256 9023792384942256)) (N (L 14107824679 99875 14107824679 14107824679) (L 34544647865 33881651296 34544647865 34544647865) (L 58983 29966235656 58983 58983) (L 34559355625 17624985036862 34559355625 34559355625))) (N (N (L 10235399 208137 10235399 10235399) (L 62750351 13426109218846 62750351 62750351) (L 20223499 6767927609027614 20223499 20223499) (L 33483510473 16247773255728 33483510473 33483510473)) (N (L 75283 203069 75283 75283) (L 33201943223 17070130262094 33201943223 33201943223) (L 32405562057 8740315387177000 32405562057 32405562057) (L 29150799 8174887233413128 29150799 29150799)) (N (L 18979 202089 18979 18979) (L 5660817894048289818 27428165686 5660817894048289818 5660817894048289818) (L 65385173 7895068232945722 65385173 65385173) (L 16808995413 34405906480 16808995413 16808995413)) (N (L 24876765863 88131 24876765863 24876765863) (L 11428729413 6555858496933912 11428729413 11428729413) (L 8530729332999330 29967808526 8530729332999330 8530729332999330) (lf 32831083))) (N (N (L 9293627404848132 220441 9293627404848132 9293627404848132) (L 63267501 28505364564 63267501 63267501) (L 11688645606021700 8738527338591262 11688645606021700 11688645606021700) (L 28087851 16385214307384 28087851 28087851)) (N (L 8138259 209221 8138259 8138259) (L 8739122713 25809682456 8739122713 8739122713) (L 12504566293 16518489366592 12504566293 12504566293) (L 15195230769 8177086256685064 15195230769 15195230769)) (N (L 44386949 210291 44386949 44386949) (L 97855 26893914176 97855 97855) (L 63003 8741143242129472 63003 63003) (L 65399509 34408003640 65399509 65399509)) (N (L 6486041818646664 52465731 6486041818646664 6486041818646664) (L 8036632797480068 17340433496088 8036632797480068 8036632797480068) (L 64346853 31733897236 64346853 64346853) (lf 34560407285)))) (N (N (N (L 83589 34560393921 83589 83589) (L 31856089771 65073187 31856089771 31856089771) (L 11964549641 8880226095370264 11964549641 11964549641) (L 62770887 29974100006 62770887 62770887)) (N (L 19682827 199979 19682827 19682827) (L 25146779283 17343529416762 25146779283 25146779283) (L 28105873039 8742238190362654 28105873039 28105873039) (L 12814822679300172 16385215880254 12814822679300172 12814822679300172)) (N (L 24870465161 218453 24870465161 24870465161) (L 33468804761 33327476766 33468804761 33468804761) (L 111315 7050093003833398 111315 111315) (L 34557254353 8174890991509540 34557254353 34557254353)) (N (L 60640903 212349 60640903 60640903) (L 98881 33876408396 98881 98881) (L 24202299093072 8883532683341908 24202299093072 24202299093072) (L 16271069753 16386402865212 16271069753 16271069753))) (N (N (L 18106885 205711 18106885 18106885) (L 50160271 16518886776856 50160271 50160271) (L 29180138121 7470652983365662 29180138121 29180138121) (L 33483510503 16247771682858 33483510503 33483510503)) (N (L 18558289187846 213303 18558289187846 18558289187846) (L 8470687255 15420057501768 8470687255 8470687255) (L 15187876425 7050091124785192 15187876425 15187876425) (L 34019318445 14311925753864 34019318445 34019318445)) (N (L 41758351 217441 41758351 41758351) (L 8202774059 50419776 8202774059 8202774059) (L 25473621 8459666921144374 25473621 25473621) (L 6669628066400871474 8175441552633898 6669628066400871474 6669628066400871474)) (N (L 14105727525 39863832 14105727525 14105727525) (L 50688689 5921852599843864 50688689 50688689) (L 6381115388755739682 15352396292104 6381115388755739682 6381115388755739682) (L 34559349433 17624986609732 34559349433 34559349433))) (N (N (L 43848327 206095 43848327 43848327) (L 16380783056014 15415081746462 16380783056014 16380783056014) (L 61710027 7471615056047134 61710027 61710027) (L 8742248285587656 15349186064434 8742248285587656 8742248285587656)) (N (L 13383187 211265 13383187 13383187) (L 33201942195 17345813477460 33201942195 33201942195) (L 16522794081484 13218612281398 16522794081484 16522794081484) (L 32409243343 6908799584595976 32409243343 32409243343)) (N (L 84643 200045 84643 84643) (L 33738815147 32260022326 33738815147 33738815147) (L 65385161 7895892866672698 65385161 65385161) (L 13096848487663700 17623907620912 13096848487663700 13096848487663700)) (N (L 31321313959 47744566 31321313959 31321313959) (L 5840188786643076100 7470652178059288 5840188786643076100 5840188786643076100) (L 27576901 15972886433806 27576901 27576901) (lf 63035))) (N (N (L 22722974343 217375 22722974343 22722974343) (L 25950509737 32263460976 25950509737 25950509737) (L 62235341 8879677144858654 62235341 62235341) (L 62248619 28371355708 62248619 62248619)) (N (L 41759383 216393 41759383 41759383) (L 16255315481 28494047256 16255315481 16255315481) (L 6128138514200037396 16520099979340 6128138514200037396 6128138514200037396) (L 12955629021876272 17620139024392 12955629021876272 12955629021876272)) (N (L 60115589 199029 60115589 60115589) (L 8740695583 30115151936 8740695583 8740695583) (L 128735 8883529998987328 128735 128735) (L 64342741 17623372845112 64342741 64342741)) (N (L 8175442375035016 53577292 8175442375035016 8175442375035016) (L 20745735 7190139271932952 20745735 20745735) (L 64342693 15348108648484 64342693 64342693) (lf 34426189044))))) (N (N (N (N (L 5637 31252031 5637 5637) (L 10492234942923786 55658068 10492234942923786 10492234942923786) (L 54365831 6768201681630232 54365831 54365831) (L 27577927 15350793013284 27577927 27577927)) (N (L 27022144137 202021 27022144137 27022144137) (L 91699 13770115551286 91699 91699) (L 10892381711 8880226900676638 10892381711 10892381711) (L 61707947 31730751548 61707947 61707947)) (N (L 41758343 212301 41758343 41758343) (L 10981929802813464 22590017566 10981929802813464 10981929802813464) (L 32805070020 17072540151904 32805070020 32805070020) (L 32409246417 34402748436 32409246417 32409246417)) (N (L 10351220159693830 209269 10351220159693830 10351220159693830) (L 16545311 27701320776 16545311 16545311) (L 25475669 8881057171548232 25475669 25475669) (L 61043 16380765699132 61043 61043))) (N (N (L 75403 17694793523392 75403 75403) (L 31856089765 66123843 31856089765 31856089765) (L 5912387942937561096 8458838260885528 5912387942937561096 5912387942937561096) (L 119401 16247770634278 119401 119401)) (N (L 53302923 198961 53302923 53302923) (L 64317093 14044996081728 64317093 64317093) (L 8389164252632206 17340437690408 8389164252632206 8389164252632206) (L 32408721069 16385220598864 32408721069 32408721069)) (N (L 8140299 218455 8140299 8140299) (L 65368745 25813876776 65368745 65368745) (L 108231 8738942876680246 108231 108231) (L 32407659185 17617730436132 32407659185 32407659185)) (N (L 7661178405 210303 7661178405 7661178405) (L 11263474171670576 33876932686 11263474171670576 11263474171670576) (L 67486425 29966215176 67486425 67486425) (L 6777679273082794040 16799526607932 6777679273082794040 6777679273082794040))) (N (N (L 100997 215971 100997 100997) (L 62740135 12528863702046 62740135 62740135) (L 8177095005538440 13767022252062 8177095005538440 8177095005538440) (L 31333388969 15349185540144 31333388969 31333388969)) (N (L 27824823947 201017 27824823947 27824823947) (L 5588619561984091158 14595960645708 5588619561984091158 5588619561984091158) (L 32401366733 7895065817026600 32401366733 32401366733) (L 8882779749193900 17614233421832 8882779749193900 8882779749193900)) (N (L 115359 200035 115359 115359) (L 8471209499 58808416 8471209499 8471209499) (L 31769177 7190831030108218 31769177 31769177) (L 65922739 12668021796912 65922739 65922739)) (N (L 14107828777 41453086 14107828777 14107828777) (L 35395 7047752515075096 35395 35395) (L 120551 34415120392 120551 120551) (L 9024343486083256 8601235755161704 9024343486083256 9024343486083256))) (N (N (L 52252295 202005 52252295 52252295) (L 40818991656 13426111840296 40818991656 40818991656) (L 14651005509 6768202486936606 14651005509 14651005509) (L 8742248285049000 15349992946744 8742248285049000 8742248285049000)) (N (L 18969802318852 220481 18969802318852 18969802318852) (L 8668436978558118 17349571573872 8668436978558118 8668436978558118) (L 58963 17066903007286 58963 58963) (L 15195757161 34395420680 15195757161 15195757161)) (N (L 20071465632772 197999 20071465632772 20071465632772) (L 33603544234 27429214266 33603544234 33603544234) (L 47691 8883529193680954 47691 47691) (L 34021435093 8316592432643122 34021435093 34021435093)) (N (L 24874666633 51213370 24874666633 24874666633) (L 30791801541 13217264861208 30791801541 30791801541) (L 30722629 29975139348 30722629 30722629) (lf 65918651)))) (N (N (N (L 34311 51302161470 34311 34311) (L 25144153739 58803808 25144153739 25144153739) (L 9816541705 8457051554477080 9816541705 9816541705) (L 31247911 16385209064484 31247911 31247911)) (N (L 7048439726935172 197927 7048439726935172 7048439726935172) (L 10774259677545490 13219146793018 10774259677545490 10774259677545490) (L 14918913551 8880501778585630 14918913551 14918913551) (L 16805844557 67151420 16805844557 16805844557)) (N (L 78361 210255 78361 78361) (L 48590489 25811255326 48590489 48590489) (L 42567 6768205708162102 42567 42567) (L 32409244337 67139604 32409244337 32409244337)) (N (L 44387975 214393 44387975 44387975) (L 25954186911 33338486856 25954186911 25954186911) (L 32815701 8741144852742220 32815701 32815701) (L 65400563 16793889441852 65400563 65400563))) (N (N (L 6836920372497540 9059734283993280 6836920372497540 6836920372497540) (L 46487207 26217623576 46487207 46487207) (L 28104298121 8881875362824216 28104298121 28104298121) (L 15194165801 15348110221354 15194165801 15194165801)) (N (L 88709 208177 88709 88709) (L 64057522 17068653080640 64057522 64057522) (L 10892384841 8738253802859560 10892384841 10892384841) (L 32408718029 16798749354088 32408718029 32408718029)) (N (L 81439 215387 81439 81439) (L 33468797593 28498241576 33468797593 33468797593) (L 126687 8739492632498230 126687 126687) (L 8495820645179568 8174891259944998 8495820645179568 8495820645179568)) (N (L 6587436553 217471 6587436553 6587436553) (L 21998972465200 33878505556 21998972465200 21998972465200) (L 54885 15348101308424 54885 54885) (L 34559356649 17620153180222 34559356649 34559356649))) (N (N (L 10228231 200969 10228231 10228231) (L 50155151 12803741611038 50155151 50155151) (L 104011 17065557159966 104011 104011) (L 33481411273 14527773057072 33481411273 33481411273)) (N (L 54337159 219451 54337159 54337159) (L 25684176563 17344739735628 25684176563 25684176563) (L 30253882057 7895340694935592 30253882057 30253882057) (L 29679207 17614501858312 29679207 29679207)) (N (L 115353 209251 115353 115353) (L 5658706694147429402 25012237366 5658706694147429402 5658706694147429402) (L 31765017 8457468434743354 31765017 31765017) (L 16271074901 14317294483504 16271074901 16271074901)) (N (L 24874667685 51204136 24874667685 24874667685) (L 102083 8736602387921944 102083 102083) (L 120515 15347297571854 120515 120515) (L 128635 17624997095532 128635 128635))) (N (N (L 5509485061 214297 5509485061 5509485061) (L 20905770115624 26222876736 20905770115624 20905770115624) (L 11688643994620996 7471889933956126 11688643994620996 11688643994620996) (L 28628555 15352408875064 28628555 28628555)) (N (L 77335 202053 77335 77335) (L 8668436843023510 45166616 8668436843023510 8668436843023510) (L 124627 14593538697274 124627 124627) (L 15195755057 7331836686534664 15195755057 15195755057)) (N (L 20079518696452 209263 20079518696452 20079518696452) (L 21732014455354 32261070906 21732014455354 21732014455354) (L 42523 7895343916161088 42523 42523) (L 34022484693 15967641958456 34022484693 34022484693)) (N (L 31321318057 51216448 31321318057 31321318057) (L 7473132551373956 15416288133144 7473132551373956 7473132551373956) (L 64344805 29980392468 64344805 64344805) (lf 13378667733375068)))) (N (N (N (L 69253 34560406209 69253 69253) (L 8245948021818506 62998128 8245948021818506 8245948021818506) (L 14114132549 8738938850148376 14114132549 14114132549) (L 61198023 15348109172774 61198023 61198023)) (N (L 11279883 207143 11279883 11279883) (L 49112723 15418170064954 49112723 49112723) (L 11759150178274318 8459663699918878 11759150178274318 11759150178274318) (L 16805841485 15352410447934 16805841485 16805841485)) (N (L 9857674860046344 212309 9857674860046344 9857674860046344) (L 33470902967 28495620126 33470902967 33470902967) (L 36375 8457055581008950 36375 36375) (L 34557254377 6203878945082404 34557254377 34557254377)) (N (L 31048683143 199555 31048683143 31048683143) (L 50165407 30118297676 50165407 50165407) (L 114335 8883531878035534 114335 114335) (L 64868023 16383181627452 64868023 64868023))) (N (N (L 18092549 201607 18092549 18092549) (L 50160295 14044985595928 50160295 50160295) (L 31329718981 6555859302240286 31329718981 31329718981) (L 6489412817325690920 15350794586154 6489412817325690920 6489412817325690920)) (N (L 73231 205107 73231 73231) (L 8470687283 14595394670627 8470687283 8470687283) (L 15187877449 7471891276133416 15187877449 15187877449) (L 32408705709 34422242926 32408705709 32408705709)) (N (L 19662099985422 211297 19662099985422 19662099985422) (L 8471737899 33866971176 8471737899 8471737899) (L 126615 7895892329801782 126615 126615) (L 124531 34403285030 124531 124531)) (N (L 14103629321 83523 14103629321 14103629321) (L 50691761 33348972656 50691761 50691761) (L 52803 15349980363784 52803 52803) (L 34559355577 8177094309748804 34559355577 34559355577))) (N (N (L 18632199 197903 18632199 18632199) (L 13080367549582 13770109259806 13080367549582 13080367549582) (L 5948486421909898250 7049402587835422 5948486421909898250 5948486421909898250) (L 33483510441 16385212210224 33483510441 33483510441)) (N (L 6040083 205117 6040083 6040083) (L 24878337687 17345008171086 24878337687 24878337687) (L 8459670569720008 8741140020903976 8459670569720008 8459670569720008) (L 12885191691914318 17615844040712 12885191691914318 12885191691914318)) (N (L 20003 207209 20003 20003) (L 5660817893911712794 27696602166 5660817893911712794 5660817893911712794) (L 56994457 8880230658773050 56994457 56994457) (L 16271067733 17617733581872 16271067733 16271067733)) (N (L 23800925833 100012 23800925833 23800925833) (L 13578310213 6766964731039768 13578310213 13578310213) (L 117349 15349981936654 117349 117349) (lf 32831035))) (N (N (L 4758337233296296964 210207 4758337233296296964 4758337233296296964) (L 50684585 30109943392 50684585 50684585) (L 53843653 8879264827995166 53843653 53843653) (L 62773995 16797531170872 62773995 62773995)) (N (L 8138247 211273 8138247 8138247) (L 16257413687 26883428376 16257413687 16257413687) (L 15727897109 17068245184576 15727897109 15727897109) (L 15195218481 8317823746088968 15195218481 15195218481)) (N (L 60117669 212339 60117669 60117669) (L 8740697655 27430787136 8740697655 8740697655) (L 12182188888462362 8881880731533376 12182188888462362 12182188888462362) (L 34021427925 17617735679032 34021427925 34021427925)) (N (L 8175442375036068 52528712 8175442375036068 8175442375036068) (L 101959 6556820569615384 101959 101959) (L 62245573 67223060 62245573 62245573) (lf 34023009005)))) (N (N (N (L 99973 34559353569 99973 99973) (L 45438629 65095288 45438629 45438629) (L 14112033289 7895338547451928 14112033289 14112033289) (L 62770855 15349988228134 62770855 62770855)) (N (L 73355 203051 73355 73355) (L 32664022707 13769684058147 32664022707 32664022707) (L 32132931215 8882975679766558 32132931215 32132931215) (L 12815647313021004 16797532743742 12815647313021004 12815647313021004)) (N (L 48575113 210263 48575113 48575113) (L 50688681 33864349726 50688681 50688681) (L 114393 7190830493237302 114393 114393) (L 34557254321 17615851380772 34557254321 34557254321)) (N (L 31052353159 213919 31052353159 31052353159) (L 8740698681 28508203086 8740698681 8740698681) (L 47270115416 8882984538136672 47270115416 47270115416) (L 16267915833 34420609084 16267915833 16267915833))) (N (N (L 70277 206083 70277 70277) (L 62750385 13422887981086 62750385 62750385) (L 31327621769 7892865451577374 31327621769 31327621769) (L 32407670473 16385210637354 32407670473 32407670473)) (N (L 18564731638790 214327 18564731638790 18564731638790) (L 7664848407 16519569137736 7664848407 7664848407) (L 15192072781 7472303592996904 15192072781 15192072781) (L 8882986311862476 5851894024521736 8882986311862476 8882986311862476)) (N (L 50151055 218465 50151055 50151055) (L 8202774043 52516936 8202774043 8202774043) (L 23374409 8741141899952182 23374409 23374409) (L 64875251 16240641865770 64875251 64875251)) (N (L 7661177353 42807320 7661177353 7661177353) (L 67470009 11840996260888 67470009 67470009) (L 118501 15972884860936 118501 118501) (L 34559341241 17623379136592 34559341241 34559341241))) (N (N (L 52236935 208143 52236935 52236935) (L 16380783053966 15419376713758 16380783053966 16380783053966) (L 54367883 7893827524258846 54367883 54367883) (L 8742248285587624 15349991373874 8742248285587624 8742248285587624)) (N (L 4938833749578622995 213313 4938833749578622995 4938833749578622995) (L 24608853655 16522790363232 24608853655 24608853655) (L 16522794081480 14180684962870 16522794081480 16522794081480) (L 63299303 7331012052807688 63299303 63299303)) (N (L 85667 203117 85667 85667) (L 33737762475 33333768246 33737762475 33737762475) (L 56988313 8459667458015290 56988313 56988313) (L 13097123365570644 17624981366832 13097123365570644 13097123365570644)) (N (L 31317118601 51211318 31317118601 31317118601) (L 5840189336398889988 7892864646271000 5840189336398889988 5840189336398889988) (L 27576869 16247764342798 27576869 27576869) (lf 66451187))) (N (N (L 27017941639 218399 27017941639 27017941639) (L 32392960681 33874073724 32392960681 32392960681) (L 62233285 7472852006637598 62233285 62233285) (L 65920747 29981968444 65920747 65920747)) (N (L 40185479 218441 40185479 40185479) (L 8739115545 30104666136 8739115545 8739115545) (L 6128983214411523092 15421662085204 6128983214411523092 6128983214411523092) (L 12955629021863984 17624970881032 12955629021863984 12955629021863984)) (N (L 8033879178167428 200053 8033879178167428 8033879178167428) (L 17071671 32262643776 17071671 17071671) (L 108235 8880507415730248 108235 108235) (L 8883537143515348 17623909718072 8883537143515348 8883537143515348)) (N (L 87595 54041635 87595 87595) (L 54366919 7893826718952472 54366919 54366919) (L 60132005 15348377084964 60132005 60132005) (lf 34426189036))))) (N (N (N (N (L 9733 51303214190 9733 9733) (L 49109675 55617603 49109675 49109675) (L 8106588688450694 7049676660438040 8106588688450694 8106588688450694) (L 27577895 15352403632164 27577895 27577895)) (N (L 11565309168772 204069 11565309168772 11565309168772) (L 10770410849977362 14182432414774 10770410849977362 10770410849977362) (L 14919441935 7895339352758302 14919441935 14919441935) (L 8812479994762410 31733897276 8812479994762410 8812479994762410)) (N (L 48053911 215373 48053911 48053911) (L 10985779033828392 45169694 10985779033828392 10985779033828392) (L 45639 17347418060896 45639 45639) (L 32409246385 24711819284 32409246385 32409246385)) (N (L 5299825683971458054 203659 5299825683971458054 5299825683971458054) (L 16543263 28506630216 16543263 16543263) (L 25475661 8881881805275208 25475661 25475661) (L 31254071 16793084132412 31254071 31254071))) (N (N (L 83595 17694793515200 83595 83595) (L 62218925 66160252 62218925 62218925) (L 5912387943877872648 8740313239693336 5912387943877872648 5912387943877872648) (L 16267921993 16385209588774 16267921993 16267921993)) (N (L 88715 201009 88715 88715) (L 64320165 14594751899712 64320165 64320165) (L 8389164252630158 6556822717099048 8389164252630158 8389164252630158) (L 34019333837 34415157328 34019333837 34019333837)) (N (L 15482395 221527 15482395 15482395) (L 65368729 26887622696 65368729 65368729) (L 126675 8879680366084150 126675 126675) (L 34557239985 17618535745572 34557239985 34557239985)) (N (L 5513169417 211867 5513169417 5513169417) (L 21998972991544 30120394836 21998972991544 21998972991544) (L 67486417 15346490689544 67486417 67486417) (L 13237654827085880 34422185020 13237654827085880 13237654827085880))) (N (N (L 51726981 222127 51726981 51726981) (L 50157199 12528168758302 50157199 50157199) (L 8177644761352328 14591655979038 8177644761352328 8177644761352328) (L 33483510501 29976721456 33483510501 33483510501)) (N (L 54337163 205113 54337163 54337163) (L 5588619149531696150 15420594372684 5588619149531696150 5588619149531696150) (L 30253883081 8458015774642216 30253883081 30253883081) (L 8882986310277292 6203875186985992 8882986310277292 8882986310277292)) (N (L 50675353 202083 50675353 50675353) (L 16525325867 63002736 16525325867 16525325867) (L 25473561 7261199774810170 25473561 25473561) (L 8813030826419378 7331017421516848 8813030826419378 8813030826419378)) (N (L 14105727497 51199006 14105727497 14105727497) (L 36419 7188490004479000 36419 36419) (L 124647 34418266120 124647 124647) (L 8777846451450040 17623922301032 8777846451450040 8777846451450040))) (N (N (L 6977933276680327 205077 6977933276680327 6977933276680327) (L 20905770115624 15419379335208 20905770115624 20905770115624) (L 14654151237 7049677465744414 14654151237 14654151237) (L 120427 14526164535352 120427 120427)) (N (L 9716662359303172 222127 9716662359303172 9716662359303172) (L 8668436978558102 17350645315704 8668436978558102 8668436978558102) (L 42515 17341780916278 42515 42515) (L 15195757137 6909211901459464 15195757137 15195757137)) (N (L 20079519484450 201071 20079519484450 20079519484450) (L 16794286651 27697650746 16794286651 16794286651) (L 63069 8458018995867712 63069 63069) (L 66448115 17623908145202 66448115 66448115)) (N (L 31321313957 50364451 31321313957 31321313957) (L 28642216581 13767020679192 28642216581 28642216581) (L 30722597 29976715284 30722597 30722597) (lf 17351060346042)))) (N (N (N (L 9739 26267245665342 9739 9739) (L 31590275755 58769475 31590275755 31590275755) (L 14114132551 8738526533284888 14114132551 14114132551) (L 27037223 16797525927972 27037223 27037223)) (N (L 13766483841670 200999 13766483841670 13766483841670) (L 49114803 13426116558906 49114803 49114803) (L 11759150178276422 7473264323501086 11759150178276422 11759150178276422) (L 16806894181 67216956 16806894181 16806894181)) (N (L 3361483273 216399 3361483273 3361483273) (L 65368759 26885001246 65368759 65368759) (L 61011 7049680686969910 61011 61011) (L 34557255377 34411153428 34557255377 34557255377)) (N (L 60641959 215971 60641959 60641959) (L 50691767 33875359816 50691767 50691767) (L 32815693 8881882342146124 32815693 32815693) (L 65400551 34411153468 65400551 65400551))) (N (N (L 68101 197891 68101 68101) (L 50160299 13424765463576 50160299 50160299) (L 31325523593 8882974874460184 31325523593 31325523593) (L 16267907625 15349183967274 16267907625 16267907625)) (N (L 105093 197939 105093 105093) (L 64054436 17343530989632 64054436 64054436) (L 13040393805 8878991292263464 13040393805 13040393805) (L 32408717997 34420670056 32408717997 32408717997)) (N (L 8463857167 218459 8463857167 8463857167) (L 8738943295639704 30108860456 8738943295639704 8738943295639704) (L 114327 8880230121902134 114327 114327) (L 9023792654426288 17615851905062 9023792654426288 9023792654426288)) (N (L 14105727527 219519 14105727527 14105727527) (L 25954185905 32271032416 25954185905 25954185905) (L 58981 15348369744904 58981 58981) (L 34559356601 17623374417982 34559356601 34559356601))) (N (N (L 10231303 201993 10231303 10231303) (L 62750375 12803046667294 62750375 62750375) (L 20748875 17340435068958 20748875 20748875) (L 33481411241 15352406777904 33481411241 33481411241)) (N (L 54345359 198973 54345359 54345359) (L 24878343847 14596229081166 24878343847 24878343847) (L 32401365705 8880640559717416 32401365705 32401365705) (L 29679183 7330049980126216 29679183 29679183)) (N (L 115393 199017 115393 115393) (L 5660817894048293930 25817546806 5660817894048293930 5660817894048293930) (L 59093717 8879680902955066 59093717 59093717) (L 16807945813 16241447172144 16807945813 16807945813)) (N (L 22726658697 88099 22726658697 22726658697) (L 104131 8877339877325848 104131 104131) (L 124611 15348102881294 124611 124611) (lf 64123))) (N (N (L 9808654857 217369 9808654857 9808654857) (L 46488233 26894751816 46488233 46488233) (L 11688645606021706 7894102402167838 11688645606021706 11688645606021706) (L 28628523 15972897443896 28628523 28628523)) (N (L 8139287 204101 8139287 8139287) (L 94777 24467500056 94777 94777) (L 108179 15418172424250 108179 108179) (L 15195742769 8598474091169800 15195742769 15195742769)) (N (L 45437605 216433 45437605 45437605) (L 42445339194 33334816826 42445339194 42445339194) (L 63051 8458293873776704 63051 63051) (L 66450165 16242520913976 66450165 66450165)) (N (L 31319216777 52465699 31319216777 31319216777) (L 8036082504795268 16515799769112 8036082504795268 8036082504795268) (L 61196997 29981968404 61196997 61196997) (lf 13378667733366844)))) (N (N (N (L 71301 34560402145 71301 71301) (L 23801976485 62971971 23801976485 23801976485) (L 10890807817 7472851201331224 10890807817 10890807817) (L 61197991 15348377609254 61197991 61197991)) (N (L 19668491 208167 19668491 19668491) (L 63796915 15419384053818 63796915 63796915) (L 11759150042745870 8741138678726686 11759150042745870 11759150042745870) (L 6561611630829422668 15972899016766 6561611630829422668 6561611630829422668)) (N (L 9857679021583380 214357 9857679021583380 9857679021583380) (L 24878338713 30106239006 24878338713 24878338713) (L 60951 8738530559816758 60951 60951) (L 32408720081 8174203796737060 32408720081 32408720081)) (N (L 48057991 201607 48057991 48057991) (L 50163359 32265789516 50163359 50163359) (L 115297 8741145926484052 115297 115297) (L 17075645566134 34414305340 17075645566134 17075645566134))) (N (N (L 9710085 201987 9710085 9710085) (L 46485135 14594741413912 46485135 46485135) (L 31325522569 6766965536346142 31325522569 31325522569) (L 6489413298765205544 15352405205034 6489413298765205544 6489413298765205544)) (N (L 10611334667 207155 10611334667 10611334667) (L 7664854567 14595394670659 7664854567 7664854567) (L 15192072783 7894103744345128 15192072783 15192072783) (L 34019330765 34423815796 34019330765 34019330765)) (N (L 19662099983374 213345 19662099983374 19662099983374) (L 8471737883 47798326 8471737883 8471737883) (L 8670640303869078 8740317266225206 8670640303869078 8670640303869078) (L 32303731 8315766725174314 32303731 32303731)) (N (L 7663276581 26212320792 7663276581 7663276581) (L 34544647857 33885845616 34544647857 34544647857) (L 58987 14311926571016 58987 58987) (L 33484559033 17620154753092 33484559033 33484559033))) (N (N (L 37556871 200975 37556871 37556871) (L 16380783056038 14182426123294 16380783056038 16380783056038) (L 54368971 7190140077239326 54368971 54368971) (L 32407655081 16797529073712 32407655081 32407655081)) (N (L 7088659 208189 7088659 7088659) (L 33200369319 15421668114516 33200369319 33200369319) (L 15421268400328 8881877510307880 15421268400328 15421268400328) (L 32409245391 7330599735944200 32409245391 32409245391)) (N (L 22051 209257 22051 22051) (L 25684698795 28501911606 25684698795 25684698795) (L 59093705 7895343110854714 59093705 59093705) (L 16807938645 17618538891312 16807938645 16807938645)) (N (L 31319216807 47737891 31319216807 31319216807) (L 13578312261 7048439709847576 13578312261 13578312261) (L 28627557 15350787246094 28627557 28627557) (lf 63091))) (N (N (L 9293627408781830 213279 9293627408781830 9293627408781830) (L 63267497 30115977312 63267497 63267497) (L 62233291 7894514719031326 62233291 62233291) (L 65919723 34418290744 65919723 65919723)) (N (L 14433815 213321 14433815 14433815) (L 7664849433 27420301336 7664849433 7664849433) (L 15725791765 16519563108424 15725791765 15725791765) (L 15194169905 8388192490790920 15194169905 15194169905)) (N (L 45435525 214387 45435525 45435525) (L 8740697631 27699223616 8740697631 8740697631) (L 114387 8742242753765440 114387 114387) (L 66448101 7331843128985656 66448101 66448101)) (N (L 8174891678910600 53560908 8174891678910600 8174891678910600) (L 20746823 6767926803721240 20746823 20746823) (L 62245541 15346766466084 62245541 62245541) (lf 34560404205)))) (N (N (N (L 71303 34559353537 71303 71303) (L 31855040165 65073219 31855040165 31855040165) (L 14114132489 8458288505067544 14114132489 14114132489) (L 64868007 15350793537574 64868007 64868007)) (N (L 87691 204075 87691 87691) (L 8527424342803602 13769707917376 8527424342803602 8527424342803602) (L 32132404879 8883525435584542 32132404879 32132404879) (L 12815647716460620 34415148094 12815647716460620 12815647716460620)) (N (L 29173822089 213335 29173822089 29173822089) (L 50688665 45174824 50688665 50688665) (L 111303 7472305472045110 111303 111303) (L 32408707761 13078728570916 32408707761 32408707761)) (N (L 8104935117636742 215421 8104935117636742 8104935117636742) (L 8740698673 30118821966 8740698673 8740698673) (L 47270115408 8883534293954656 47270115408 47270115408) (L 13237654830239832 16386939738172 13237654830239832 13237654830239832))) (N (N (L 43324037 207763 43324037 43324037) (L 62743183 23126885918 62743183 62743183) (L 31329718921 8455815409192990 31329718921 31329718921) (L 32407670441 16797527500842 32407670441 32407670441)) (N (L 18564735573510 219447 18564735573510 18564735573510) (L 15986880039 17069324955720 15986880039 15986880039) (L 15192072777 8457466018824232 15192072777 15192072777) (L 8882986311862444 6203737748031496 8882986311862444 8882986311862444)) (N (L 15281266961550 220075 15281266961550 15281266961550) (L 8202769947 53565516 8202769947 8202769947) (L 31765077 8881879389356086 31765077 31765077) (L 65923827 16790399776810 65923827 65923827)) (N (L 14107824677 39880216 14107824677 14107824677) (L 67470001 6414433812757528 67470001 67470001) (L 120549 16247762769928 120549 120549) (L 33481405113 17623916009552 33481405113 33481405113))) (N (N (L 43851399 214291 43851399 43851399) (L 16380781481102 16518888349726 16380781481102 16380781481102) (L 8247326714725514 8456777481874462 8247326714725514 8247326714725514) (L 8460291869348008 15972895871026 8460291869348008 8460291869348008)) (N (L 28232461459 215361 28232461459 28232461459) (L 33199842983 17072546181216 33199842983 33199842983) (L 16522794080456 14593001826358 16522794080456 16522794080456) (L 63299279 17616917786632 63299279 63299279)) (N (L 87715 204141 87715 87715) (L 25550480554 33870641206 25550480554 25550480554) (L 65385113 8741142436823098 65385113 65385113) (L 13097123769010260 12668290232370 13097123769010260 13097123769010260)) (N (L 24876765861 48788515 24876765861 24876765861) (L 5840189336935760900 8737289582694424 5840189336935760900 5840189336935760900) (L 30726757 16385203297294 30726757 30726757) (lf 66451179))) (N (N (L 27022135943 220447 27022135943 27022135943) (L 32397157037 13218583964707 32397157037 32397157037) (L 16245767640260 7895064474849310 16245767640260 16245767640260) (L 62772939 28374507580 62772939 62772939)) (N (L 48050839 221513 48050839 48050839) (L 16257413673 32252157976 16257413673 16257413673) (L 16796599297220 17070929539156 16796599297220 16796599297220) (L 12955628752379952 12663458394126 12955628752379952 12955628752379952)) (N (L 85543 202101 85543 85543) (L 17071647 33336389696 17071647 17071647) (L 128723 7473269960645704 128723 128723) (L 126583 17624178154552 126583 126583)) (N (L 20486199985162 54041667 20486199985162 20486199985162) (L 60658375 8456776676568088 60658375 60658375) (L 118375 15349182394404 118375 118375) (lf 34022746348))))) (N (N (N (N (L 5639 51303214142 5639 5639) (L 45438603 55674452 45438603 45438603) (L 102985 7190414149841944 102985 102985) (L 29150791 15972892200996 29150791 29150791)) (N (L 13764332424324 207141 13764332424324 13764332424324) (L 10774259678340642 14594749278262 10774259678340642 10774259678340642) (L 10622897679 8458289310373918 10622897679 10622897679) (L 121453 32002333756 121453 121453)) (N (L 48049799 216397 48049799 48049799) (L 50688695 24469072926 50688695 50688695) (L 61017 17074687635568 61017 61017) (L 34557255401 25517651988 34557255401 34557255401)) (N (L 10351222038742022 211321 10351222038742022 10351222038742022) (L 25954186935 30117249096 25954186935 25954186935) (L 32817757 8882981316911176 32817757 32817757) (L 61031 34409577532 61031 61031))) (N (N (L 99979 17694791418048 99979 99979) (L 62216869 13421544225816 62216869 62216869) (L 5912387943877871624 8459662894612504 5912387943877871624 5912387943877871624) (L 16270021193 16797526452262 16270021193 16270021193)) (N (L 105099 203057 105099 105099) (L 48325796 15419385626688 48325796 48325796) (L 8389164117101710 6767928951204904 8389164117101710 8389164117101710) (L 34019333805 16248993536104 34019333805 34019333805)) (N (L 15480339 210267 15480339 15480339) (L 33470902953 27424495656 33470902953 33470902953) (L 108183 7472855227863094 108183 108183) (L 9023792654438608 17623904475172 9023792654438608 9023792654438608)) (N (L 14103629349 213375 14103629349 14103629349) (L 21998972991536 32267886676 21998972991536 21998972991536) (L 17622443339984 15346759126024 17622443339984 17622443339984) (L 13237654558650424 34423760956 13237654558650424 13237654558650424))) (N (N (L 69127 211867 69127 69127) (L 62750379 13424767036446 62750379 62750379) (L 8177645701663880 15416289706014 8177645701663880 8177645701663880) (L 32407669449 15349990849584 32407669449 32407669449)) (N (L 41754247 210235 41754247 41754247) (L 5588619561984085014 16520106008652 5588619561984085014 5588619561984085014) (L 32401366729 8739490753450024 32401366729 32401366729) (L 122479 7329775102217224 122479 122479)) (N (L 59063961 204131 59063961 59063961) (L 7932237339 65099896 7932237339 7932237339) (L 31765065 7472306008916026 31765065 31765065) (L 125557 17616928272432 125557 125557)) (N (L 14107824649 44123688 14107824649 14107824649) (L 38467 7469964983286808 38467 38467) (L 118467 15346492262414 118467 118467) (L 9024343482937528 17624190737512 9024343482937528 9024343482937528))) (N (N (L 70153 206101 70153 70153) (L 40831574568 16518890971176 40831574568 40831574568) (L 5984586550283113540 7190414955148318 5984586550283113540 5984586550283113540) (L 29153899 15350798256184 29153899 29153899)) (N (L 18977855382532 198981 18977855382532 18977855382532) (L 8668024526163094 21246262296 8668024526163094 8668024526163094) (L 109267 13219149152314 109267 109267) (L 15195757105 7331424369671176 15195757105 15195757105)) (N (L 10280713976038404 203119 10280713976038404 10280713976038404) (L 42429610554 28502960186 42429610554 42429610554) (L 47643 8880231464079424 47643 47643) (L 64349909 13081412925496 64349909 64349909)) (N (L 31317117577 50415168 31317117577 31317117577) (L 30791797381 14179337542680 30791797381 30791797381) (L 26511909 29978816532 26511909 26511909) (lf 129661)))) (N (N (N (L 34315 34560406257 34315 34315) (L 49108619 58820192 49108619 49108619) (L 10890808841 8879264022688792 10890808841 10890808841) (L 62771943 34418280484 62771943 62771943)) (N (L 13766483841668 202023 13766483841668 13766483841668) (L 48064147 13768902611002 48064147 48064147) (L 11757088458443790 7895889108576286 11757088458443790 11757088458443790) (L 15195228749 67223100 15195228749 15195228749)) (N (L 7656975893 221519 7656975893 7656975893) (L 25952612009 27421874206 25952612009 25952612009) (L 42519 7260786921075766 42519 42519) (L 34557255345 34421659668 34557255345 34557255345)) (N (L 24606232199 219513 24606232199 24606232199) (L 50165431 27702369356 50165431 50165431) (L 115423 8742244364378188 115423 115423) (L 65400503 15970863194172 65400503 65400503))) (N (N (L 5509637 199555 5509637 5509637) (L 46487183 13426107645976 46487183 46487183) (L 31327621829 8883524630278168 31327621829 31327621829) (L 6489413298765219880 29975148586 6489413298765219880 6489413298765219880)) (N (L 105133 199987 105133 105133) (L 64057508 14045667956808 64057508 64057508) (L 15187877453 6768203829113896 15187877453 15187877453) (L 34020383437 16386969361516 34020383437 34020383437)) (N (L 19657937923086 221531 19657937923086 19657937923086) (L 95803 32256352296 95803 95803) (L 126663 7895342573983798 126663 126663) (L 9023792653377712 12666679619622 9023792653377712 9023792653377712)) (N (L 7661178377 221567 7661178377 7661178377) (L 50691769 33344778336 50691769 50691769) (L 54887 15349175054344 54887 54887) (L 33485083321 17623911290942 33485083321 33485083321))) (N (N (L 18619911 206089 18619911 18619911) (L 62738063 13425303909406 62738063 62738063) (L 28088907 6556821374921758 28088907 28088907) (L 31332864681 15972895346736 31332864681 31332864681)) (N (L 14177456166022 199997 14177456166022 14177456166022) (L 25684176551 15420862808142 25684176551 25684176551) (L 32405562061 7895890450753576 32405562061 32405562061) (L 29152847 7330462296989704 29152847 29152847)) (N (L 30115183768 201065 30115183768 30115183768) (L 5660817894048293914 26891292726 5660817894048293914 5660817894048293914) (L 56994505 7472855764734010 56994505 56994505) (L 16808995429 16791205083184 16808995429 16808995429)) (N (L 31317118629 88227 31317118629 31317118629) (L 100933 6415121007530008 100933 100933) (L 100003 15349176627214 100003 100003) (lf 32831091))) (N (N (L 9291426234108932 218393 9291426234108932 9291426234108932) (L 50684589 27431622732 50684589 50684589) (L 11688645605233732 8457052359783454 11688645605233732 11688645605233732) (L 29152811 16247775352888 29152811 29152811)) (N (L 14430743 206149 14430743 14430743) (L 8739122729 25004373016 8739122729 8739122729) (L 109141 16517684060218 109141 109141) (L 15195230801 17618528405512 15195230801 15195230801)) (N (L 30781297317 218023 30781297317 30781297317) (L 42445340733 33871689786 42445340733 42445340733) (L 38427 8880506341988416 38427 38427) (L 65399525 16379960391736 65399525 65399525)) (N (L 31321313929 52512328 31321313929 31321313929) (L 8036632260609156 17065555587096 8036632260609156 8036632260609156) (L 61196965 31197024276 61196965 61196965) (lf 13378667731269692)))) (N (N (N (L 75397 34560402113 75397 75397) (L 46488235 63014512 46488235 46488235) (L 14116229701 7895063669542936 14116229701 14116229701) (L 64872167 15349182918694 64872167 64872167)) (N (L 11286027 197931 11286027 11286027) (L 63792787 17068651507770 63792787 63792787) (L 32132931275 8881876168130590 32132931275 32132931275) (L 12815647716463716 16247776925758 12815647716463716 12815647716463716)) (N (L 9857679021583368 217429 9857679021583368 9857679021583368) (L 33468804777 32253730846 33468804777 33468804777) (L 12041175985327126 8879268049220662 12041175985327126 12041175985327126) (L 32408720049 17614509198372 32408720049 32408720049)) (N (L 60649127 211325 60649127 60649127) (L 13219823971486 33339535436 13219823971486 13219823971486) (L 24202299093072 8742245438120020 24202299093072 24202299093072) (L 127609 16248963387452 127609 127609))) (N (N (L 18098693 203659 18098693 18098693) (L 62743207 15419375140888 62743207 62743207) (L 31329723081 7048440515153950 31329723081 31329723081) (L 6489413298764681256 15972893773866 6489413298764681256 6489413298764681256)) (N (L 10611334663 210231 10611334663 10611334663) (L 8470687271 14595423774792 8470687271 8470687271) (L 13040392777 8457053701960744 13040392777 13040392777) (L 34019330733 7328125834763272 34019330733 34019330733)) (N (L 10066995192540174 215393 10066995192540174 10066995192540174) (L 16525326907 48846906 16525326907 16525326907) (L 111193 8881054755629110 111193 111193) (L 30729779 12667216490538 30729779 30729779)) (N (L 6587435529 26213893662 6587435529 6587435529) (L 67470015 33887942776 67470015 67470015) (L 54851 14527762571272 54851 54851) (L 34559349465 17623375990852 34559349465 34559349465))) (N (N (L 39654023 203023 39654023 39654023) (L 16378902432910 14594742986782 16378902432910 16378902432910) (L 61709003 7260508821941278 61709003 61709003) (L 33481396905 34418286640 33481396905 33481396905)) (N (L 13380115 209815 13380115 13380115) (L 25683650215 16521179750484 25683650215 25683650215) (L 16520780028104 8883526777761832 16520780028104 16520780028104) (L 63299307 12662653087752 63299307 63299307)) (N (L 26147 199021 26147 26147) (L 33738815155 30112530486 33738815155 33738815155) (L 65389273 8880505536682042 65389273 65389273) (L 13097123769017444 8599304093605936 13097123769017444 13097123769017444)) (N (L 24874667657 47793718 24874667657 24874667657) (L 11428727301 7189177199251480 11428727301 11428727301) (L 30724709 15352397864974 30724709 30724709) (lf 63083))) (N (N (L 9293627408781828 215327 9293627408781828 9293627408781828) (L 63275697 32257400899 63275697 63275697) (L 54893253 8457464676646942 54893253 54893253) (L 62248651 29980392508 62248651 62248651)) (N (L 40185491 214345 40185491 40185491) (L 16255315497 27688737816 16255315497 16255315497) (L 6128983214411523140 15420588343372 6128983214411523140 6128983214411523140) (L 12955629021876304 8599298724896776 12955629021876304 12955629021876304)) (N (L 60119717 219507 60119717 60119717) (L 17071675 28504533056 17071675 17071675) (L 114379 8882980243169344 114379 114379) (L 66448085 17618540988472 66448085 66448085)) (N (L 8175442375036040 53516355 8175442375036040 8175442375036040) (L 19172871 7049401782529048 19172871 19172871) (L 64342725 15347303339044 64342725 64342725) (lf 17626208790764)))) (N (N (N (L 75399 34557248193 75399 75399) (L 62216875 65111672 62216875 62216875) (L 5912387943877872708 8880500973279256 5912387943877872708 5912387943877872708) (L 60657319 15352404156454 60657319 60657319)) (N (L 104075 207147 104075 104075) (L 48588453 13769684059712 48588453 48588453) (L 8389164252632262 13217269055528 8389164252632262 8389164252632262) (L 34020383467 34418293822 34020383467 34020383467)) (N (L 14868143221896 214359 14868143221896 14868143221896) (L 65372857 24471694376 65372857 65372857) (L 126681 7894517940256822 126681 126681) (L 34557252305 16239836559396 34557252305 34557252305)) (N (L 86569 219517 86569 86569) (L 8740696625 32266313806 8740696625 8740696625) (L 47270113360 29976733232 47270113360 47270113360) (L 13237654830239800 16799258171452 13237654830239800 13237654830239800))) (N (N (L 51712645 208131 51712645 51712645) (L 50157223 23126902302 50157223 50157223) (L 8177645701663940 8878027877404702 8177645701663940 8177645701663940) (L 33481412297 34418283562 33481412297 33481412297)) (N (L 9505144613639174 220471 9505144613639174 9505144613639174) (L 8470160935 17344202864712 8470160935 8470160935) (L 28105874121 8738940997632040 28105874121 28105874121) (L 8460567284127916 7329637663262728 8460567284127916 8460567284127916)) (N (L 81561 221537 81561 81561) (L 16524801579 54089806 16524801579 16524801579) (L 23374361 8883528656810038 23374361 23374361) (L 64349875 34404333610 64349875 64349875)) (N (L 14103628297 51195928 14103628297 14103628297) (L 17618139967664 6555171302161432 17618139967664 17618139967664) (L 124645 16385201724424 124645 124645) (L 9024343486091480 17624184446032 9024343486091480 9024343486091480))) (N (N (L 52240007 198933 52240007 52240007) (L 90673 17068644167710 90673 90673) (L 105037 8738252460682270 105037 105037) (L 8741766846058664 16385212734514 8741766846058664 8741766846058664)) (N (L 11415071251 217409 11415071251 11415071251) (L 33201942183 17347424090208 33201942183 33201942183) (L 43603 15417635553334 43603 43603) (L 16524813913294 14311925774344 16524813913294 16524813913294)) (N (L 91811 207213 91811 91811) (L 33604335282 25818595386 33604335282 33604335282) (L 8741146621743256 8881879926227002 8741146621743256 8741146621743256) (L 34022484723 16241715607602 34022484723 34022484723)) (N (L 23800924809 48842298 23800924809 23800924809) (L 28642218693 12530070088728 28642218693 28642218693) (L 28625477 34418269198 28625477 28625477) (lf 66451131))) (N (N (L 22722974341 198949 22722974341 22722974341) (L 32397157033 13218609922102 32397157033 32397157033) (L 106063 8458014432464926 106063 106063) (L 62772907 29985120316 62772907 62772907)) (N (L 41758355 203083 41758355 41758355) (L 16257413657 33325903896 16257413657 16257413657) (L 29046973636 17345807448148 29046973636 29046973636) (L 32409246441 16236883769358 32409246441 32409246441)) (N (L 10347921624810502 205173 10347921624810502 10347921624810502) (L 8471211551 33873262656 8471211551 8471211551) (L 128715 7895894745720904 128715 128715) (L 62071 14319173532732 62071 62071)) (N (L 20492646372898 54101582 20492646372898 20492646372898) (L 52792967 8738251655375896 52792967 52792967) (L 29151847 29973575716 29151847 29151847) (lf 34426185964))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x651902e3984893224843683a60ef4ca914983acbf2839c2b282548932fc82b28259d9a0aa876a7679dbe224a0a644b854a4179db646687421b34893766867222460e377aa0df1289d6d4b0d0824b060db4c99115835cc1e3d88cb5834ce0277c60cf41b911d832e0c633691424a5cb724209295831ccda0ff60c335da0bf33a8cee2c060bb445932645160b72e880560cd8ba20158f2682cc20e17460af45184cd82acfea77c60a70ff8cda1139de5822d11a81ed32a44c476b1daa08a1daa0aa829a07982ac2aa43060a7430a0a31999dbd81ec4421da839281d9dd68289dee81e9db60ac80820bd8bde2fa9de27798f3276f9d7227a8bc676d87363f48eba4be906e46886d5828dd72110a07a76d854676a9dbe06b86621598736142a09b8269159430c456766476b1da9dbd423c1ae142476b4309dce1da9dee4238662224508f1109d8e4309dce4239d9a81e9db61cd856e0a984621179dea75b8c12026830e445a09b417919a1b3507341c9165423c44281e9db64309dce763856e1da9dee2fc82a675c82b219980820bd833e0f085467789daa30281ae42351878249199430c0821da9dee76f845a7668bf276382a675c844281e9db60ac82f60cf83c21519de276a8c0a06b856a19c908f142915e419911a0c048cb38d9df1224c54676a476b76384420ac88921da9de20f0a0991dac44281e9db615b9dce76f82a630283621da8fce3f49de677c8bea38d8d7a3328cf2766847275b8126816911a4199132100476b110a07a76d83623028f322eb9d724308c6620391863ae92f2417844281e9db63cc8bae75c836230290c2319880e4618eba4bf90724768c5e15e857615b8e8e1da8e6a2329dd539ac7920228bf61f648cb75c880e461844281e9db63cc8bae3a39b6a6db87861e7806e20b88121ee8a2e48d923e42390864999352281a0a239a9de62328b2e67f9df240899f539ad2823708c0a2eb82a62fa8d7e3328b7239a900d828c44267e476b75c88be1da9dd61e1806e1ee476b110a07a76d856e7739b6e1e4808a2fd87de2808aa22a68dc277c876a414518727789ea77587920228bf61f750c3110a07a76d8f322eb9d724a790664ac92f63ae8eae27789ea2da9dd61e4808a2fd87e222f88f634d9de5224dd8e0a99d72110a07a76da0a20cf83c27788bae3cc8c0a22489de27a9dd61e4808a2fd87de2038c668299299224dd8e82883c27788c0a110a07a76d8f322eb833e3a39d726dba0ae77587920228bf62248c5e3198dc220387de2808aa22a690c2182918641992f63ae8fce77c877a41550c33709d8e7788c0a76d8f322eb82a61cc9df24158fce82a8eb9224c2a64a6929e417906644590c2224800282c60af82883c27788c0a110a07a76d8f322eb833e0a99d7201ba0ae3708c5e4a6929e417906644590c2224a0b300481cd82bdd7201ba0a20f09de2302844281e9db63cc833e0a9a0a61e18bae473929a4bc87ba3178eba22f8d223f3a0b5828dd72110a07a76da07677587862f1806e27aa0a27788f32302836282b8eba3f3a0b2445905e473929a1ee8c5e22f8dc2348a0b73609de582cddb60d88c0a433c2a60c0507b41e90cd82bc36230282a682ad2f2829d05e4458301828c442827c2b2826cbde825c0820bd60934c9912d823d11a4ca915d822c46677360870048511820ca9e280607f4c291d581ec3ba81d9dd681f805a75c853e1529daa77b9dbe0ab81ae39b89ea073a07a42f607f0eea07677582b20bd853e1528ba62fa9d7276a9dee76f9de606b89ea0ab8e6e3f48eb64bca07b417915a14586721989d9a1169dcd81dc2b20228bf60bd60734ada06f4c2910581acbc201a82d5819cd0605184254a2d06e4a28b71818cd32817d12e4c992ad362cbfe3174d833608b7a362605b0aa809a0c160574d290e5259e0562598972255973d815c9665c4895e5c1605317e85e617f979d5fac5ee18097e9259d71e5ca89665c0604f0258c0a0c15ddb1e180721ee87b2776882627a9d71776ddee2099dd9812c3ee0f88bde32c60470ba855d810ce7e2f58ef580fcefe3d2875247cd3164c691b9331d2de47c4cc33318b763305d830d68342760603b2c7898222a89417fdcb227fd468f219885229a46771a3867679b603780a8dbd80cc6c680bcfc63f08ba1224cc0a0c248872248a3a221602b33e8cf62c060272ad823d808d26a31bd3364894c6b31b8b5231a601f4cd9269806c89a234601722d894d804c7266a8600f28a900d802cb221fd88aa25f8941801c40a13684b1800cfbe7ffc40a1b05ffb2c7898a7fdc7f62525ff31fd8b1e26289417fbcb1e2658b4d7facfbe3fe5fe722a88f97f8d0e64d290d17f7c24a3ec82667f6d00e7f5d0f649e93597f4ccda34b5fcf2ff8cde3695fcb3528d6a2e85fc73538d6e2e85fc32a585f23d05fbf1bc9fad7eecdd23729f2d7edc64208f5fb329c8b062cd5faf07a82617eaddea7798dce7675fa72a28b2d7e8c13e2c05f9f0aa86660ff5f9b0a882cd) (packedGroup 6 0x802a04941be10e072876a0fb860637f8bde339915a307852e7639d9a0cf82b25358ba2128852a1489d6e049809a816911e1cb8dbe41b825623f90ae05f460714b81ca1da9db64569d8e766833e7679dea337860683f90870aa911644b83060038401181c76a5349d9d14bc1ca0b681ca0b89dbe7638c1277a8b5e4569d9a0aa852e0ff840282881268379dcd14bc76a7679db61d0852e07283ee2f79d8e3049dea3058c1a2d88b5e2d4915a76682aa0cf9b6a44b91324179066460911a18286060bf8a9600380a228ba08648f9daa42185464d49d7277ba146828867e404452f0ac81ca1da83ee2f79d8e3049dea2fe8b5e76d915a76682aa767856a15b9daa1519dbe77b8742849805214b8ba23399de63f4a14a100912e854d05e46686dd852ddce77a915a8529d99849d15a76d8b522d79d8e3049dea15b9dce76682aa849905e44ba14f100a14b049a0dd849c76a76d81ca0fb8bde763856a76a9dbe1519dee158919a4a6a125851c76a76787424569d9a0aa83fe44b905e466929a4bc86d253b81ca0cf8ce68468d8a3ad61271da9d9e1d081ca0cf82b21b386de1978fd214e9de62e48d89821d15a7639d9a0aa81ca0cf8b5e2d88c0a1009de244c91360f2906641b9db6446916215aa0860bf5a1344da0ce81659e33379de953bcfd2779505b4168021456c76a76794ee76d915a534c74276f515b4569dce849813a0a9915a77394ee76d81ca0cf876a767848e1229d6e8419116417914646684ca370a14a7ea515b53b9db6072833e853905e445915a84d9d8d456d4d2456a10e07299e2072839e778876a8519d9d678c312670515b072839e77894d21b882e684394ee76d876a767856676a854676f9dee3cc915a7798de23f499e26839a12409877d851c4863759de9534c13a853905e445a15237086e207282e60b8a10e53b9db60cf876a76782b2109865e84d84ca763914a453839e0c58312121831a419906e7788e5646792a2534856676a854676f9dee1b48bae36254d353480562e88526851615353b9db6072833e1da8cf233f9dea395839e76382a615b8c120c0614f451a14d852c1ca0b9a10e0ac8cf21098d7a1978fce852614f072833e1da84c6767614b1b49dbd851cfc21af612f0a9856a143610f0b681c9841e1360269dce843830583fd32645184c553bd4ee33fa10553bc1ca0e59d8e0a983ca778876a7679dea37582da152853e76f9dee76a8bae39ba10633c9de63958fd253ba0fd841e10607282da19782b204e8425418d062008610784ba105850cbea35e613f431930a468612f84b81ca0e59d8e0a9854a77b9d7239b81ae145612f072833e0e59d8e0f29de2302915e419911a84ac2a60c0830615f809a773848a75b610f304a10d456db6e04e8cf20ac84261978082072833e6dca12e4179116456a12a76a86b614986aa773a1367638316015a13b1e68b0184dc2a615b83020bf8c120269dea1249d6d84ccdd6317612b0ab8e6e84a850d84bc76a76787426db813a33ca10a7758bc60ac842619781ca0cf919a4a686d6362cfce35e9df23708e023899dea7788f32362610b020879223d87e23618eee842612b159856a773a12711f9d8d848d30a4ad52f74bd932a4a7611f82f8d85846c9de27a9dd6845c79223d87e1844c7862f189ea1ee610b1e487e28208e69072c08207260f34c99159438c73a19986cd422c22e224d08a43841cb2249dee0729db683c8e6e84160f30729db683ca10714f9da983ce1062249dee76f9de63f48bba75c876a76782ae14181ae83c905e456851619c86627669dce8428bde2fd9de27758de21e1a0fe843c48e77a610b76f9d7206b82ae141a0f2417915a145867276682b210d82f54c0ceb6073907a4c060f32249dee76fa1067798fd22ee9d724ab92f23ad89de27a9dd61e48bf61f888be83c8d363369d99841dd720729db676f889277b82b22fa82f610e853e7669daa0aa867239b81ae145a0a6840d1624c2913583fccce2ff8d2e2dc92ae4c992813dbcc2a0ce8cb603080c63db8f5629a60fb1e487e183cc7922249dee76f9de63f48bba1da9d9e0ac9b6e6dc8d3634e8cca3708de27ea9de23078ba232d8cba3c588523a28afe36f8492250594347692d24bf41cb0729d71461d1861b441cb1da9d9e76f87420209942113889277b9de63f482ee2ee84367668cda0aa81ca27789ea77587921f888be34d92ae4ac905e419912e452a0a610086660499dce75b84d21289fa9072c76a7679dbe1d08082650844e2249dee7798fd20bb8bba10d9d9a33682aa83c83860d49de2763a0fa34b92ae4ad905e41b912e43192fa1008eba001801a18081c983ecc2a2249dee76f9de63f48bba0aa876a3709faa32d8f2e3ae92f2417912e829866683dc49a77360f32249dee76f9de63f48bba336876a767a0ea3708de27ea9de23078cb63cb8eba4be906e46886dd83acd2e132994783b92b1650c76a7679dbe1d0889277b82b20bd8bde2fa9de27798de20e18fd2650993e)) (q (packedGroup 6 0xa8847667883fd834c67a0729d7e0a8a0d277883d62f48d7e2e18cb63da9dee2f282d5837c1ca75f82a238b8e0a7789dea8348cde43f932644b83fd834c1ca1da9d7d829c2a20b560a30589b6e6dc9fa1821c8ea2c0604b3f486d9239c12677a847a75b47e32398b011a3c1ca75f854277b8bca75c806a76f867a0af82a20b590fe4c9911644b868e1f8853a15885961669dce7638e66766813a8288cfe1179dea75b8c124bfc09a0c34e6719983fe0fe8b5e003830d1f8c1ca75f82a22f2806a0b5910a4b490ca0af81a207380466db9b7239987e27664e6710ba0a28198d022c047e327a9dd60729d7e0a88bca01a82d6441930a46892b61f88bda2f99de27798fd21b6a0861999dea11d9dcd1f8c9ea77589de014802e0729d7e2f287e284688be7798fd23368d351a3c1ca75f82a21509dee2f29d7201a82d6441930a4ad9dbe19e82be2df8b922e68e663a19df21a3a0a677992fe3f3844a35e52ff0af867a75c9dbe1509dee2df8b922e68e663a1a0a677981ca75f82a22f2806a0b5910a4b492fe3ad89ea81260a70729d7e0a88bca01a82d6441930a4ad910a4b492fe6db9b723f48eb627789ea77580861f888be34d9fa23369d9a828c42e109608737194d11a3c1ca75f8bca3708e1e38d868d456c7fe015468f77a9de63f494d119ec2be0729d7e0a89b6e6dc9d9e19e833e0d083727639de21668c2a0ce803e03180c2456853a1508b7e3a09d7277b8a6a01a8bca0b58f7a4438cbe498880e1a391de77594d71e189ea1ed515b76781ca75f867a0d09d8e0cf859a0af83727788c2a0ce80ba75b80420a8865e14a854275c9dee01a8bca3db9d9a0b5842243f91062e893264c28bd244b91a24569de53dbc2a204983fa44d930a44182d519ec67a5359d9e19e859a0af9b6e6dc848611f9dea7739dbe8218dc27ea8dd67789df22f483b23db54ef33794ee0ff5067049906553bd1364c291060b254d77669dbe53590fe4c9912e53b812675b849e1259dea7739f9f3379f9d821d4d61ce9b6b440a0ee13254ef0729d7e0a884024198cde199a0f677a467b19e932643f94d70729d7e279854277b52a30729d7e3abc06a75c49e70a88bca0b2467b76385da14182be0729d7e0a8911644b854275c9dbe77b806a0b191064c292b64a894ee766930619f866619e9dce53589e63f39df23ab917377a90873048cde4214eaf1d8a0d241184a23dc9d6e7788c0a81649e70729d7e0a8806a0b1910a4b492fe2f29b6a82184022d78b6a33883020c18eae3ad80a23c089e61618ae645c933649460870729d7e2f282a200383062d88c0a3ad9de227a8bd2812ddd6021a119535c1ca75f8bca0a89de63f48cda85394d553bc1ca75f82a276f806a0b191064c292b62f2a04a33f8cf253b94d5812ddbe0729d7e0a89d9e01a82c6441930a46892b62f2813a109843e7798fd2535848e773873a1b754d77799dea7ea94d33338d2d4a8c1ca75f82a27679d7201a82c6441930a4689d8e19793064a89d994c1d12e44583fe0fe8b5e00383054a8c65e1aa9dce1ce86cd456c65e0729d7e0a8a0c676686aa7739dbe1ce8fd21b45083441930a46886cd419c2a20fe505f2a78a693e4cf6a76d4f5337f8cb916dcc2a0ad81ca75f82a26db9b720b582c62e98bc22f28bce0cf9de677b9dd639f87922e88d4632d8cba3d4868e16d80c20ce4d8b2f08d2d1dac2a22ed82d514bc0c60ce41cb07282da76f915a7668d8a3369de62fa8cde77a8cca2da8b56072852e0e79de20e59db61da9d9e1d08f9277386668348d7a77c8fce3fa86d277b91aa3cc8eae42093053e4c52e4569d9a3628cde1269de9362c1ca14b839e778905e2ff9dea76f8d8a4199dcd3e0cf8228f8f91417ddbe072852e0e79de20e59db60cf876a7678742417854677b8bae3cc8d8a773906677a8dd61328c5e460d14e41bd30a4a85067126852d362d15a766a0a2362505f4569d9a76a8672362c1ca0b9876a767852e0e59db61d0839e778915a76682aa0cf83fe44b905e451919a13286d23708dd63788fce77a9de63398d7915ac7121ae452f14b853e76a9d8e072833e4569d9a0aa876a14b83ca7788c0a15a9132419911a0c0857e773a05a75b912e417914676784a277a8dd6133456b76381ca14b83ca7788c0a4569d9a0cf856a181c67276f456b0aa83fe0fe8b6a003801a0c1a08e145452f4569d8e76682aa072833e76d852e1819daa15a8302446906644c915e76f867284b8b6a0ff460714b9db64569d8e76682aa072833e1819dce15b8302446906644c8d8a828a0a5362c1ca0cf915a76682aa763876a14b9db61819dce15b8302446906644c9116417929a4669d9e1cf83ee2f785468289dbe77b83fe83186d22d58cca3629de5181c76a76d9d9e534852e4569d8e76681ca0cf9dbe1519dee1819de63368fd28549085181db720ac81ca1da83ee2f786063078ce637fa10e35e94d635f906e4608ff1535cafe3ed8ba236f87961288941460c3ee307902636f84a2) (packedGroup 6 0x2d8cbd232d400b0b5843276780c676a81ca75f82a2441916283783727788c2a0028f72837833e2f58cb6389908677948e710c9d9e0729d7e0da84c6430a0dd002ddee2f28e6e002468f2f58cb5181cbd235f42d70b49dce03182d676a44330b49dce0319daa0b580c676a843277b8e6e0729d7e2f282a22399d9a1819d8e11a8b6275b812610191364c29106458800b0028515181c8e676680c676a843277b8e6e0729d7e0b49dce0a8857e14391664b4912244e868e75b847a77a8cde30486051a3c126026868e10148e70319daa10c9dee39b81ca75f82d277382a211784561189d6e7639dea15f809a304850e823830d10cc1ca75f8f922398ba62f08bb67799de238b8eae10c8cf282a8d793abcf9223982d277380c676a81ca75f9d9a1a0911e75b846a7638eae15f91364c28b593abc2d277380c676a86820729d7e3e482a20ff4b5b2d682a23ab511f0b4911e0729d7e3e488e62ed9de22f09de605984ba4c191dd447cf922398b520b49dce0319daa0729d7e0a8846211b847a7669d8e75b868215f809a049830e82284053e4c2d277380c676a81ca75f82a22d78b62763857e3e49dea118847a7669d6e1a0809a049830e446932a44c83f93e4c0c676a82d277382d60729d7e0a88b627638b5e0319daa0b49dce15f8cde766845e75b809a0c3911a4ca915e2da850d2d8c45611b99e276648e70b49dce0319daa0729d7e0a888e62d8857e1599d8e76d845611b846a7669dea75b86822ff812677884063da9136477930a77991064214b632fe82d277380c676a81ca75f82a22d89dea118846e11e9d9a7639d6e1a08c0a026812677884062f58e1644d930a44782fe0cf83463e48cb52d8cb620b49dce0319daa0729d7e0a88c12763845611a9d9a75b8682049840644d930a3abd16214342d71989dbd002c00a0b548e74a89dbe0319daa0729d7e0b49dce19882a20b590fe4c9911644b83fe2399d9a763845e15f92fe75b46070c3800e10142d30b4860676642d30b481ca75f845a11f9d9e0d09d8d181c2d20729d7e0a886064c291363ab9d9e0d09d8e126849684650870729d7e0a89171181c606441908545ce06a75c50870729d7e0a892a20b5460745880c676a81ca75f82a22d69d7206b860614542d30729d7e0a882d2763847e12684967669dea75ba10e44d930a441a0dd399c2a2441911e0b380020bf42d30b49d9a0729d7e837a0f643f9d6e4c984a245c42d30319daa1239dea304a12a8499115031c1ca75f82a20b49db60319d9e0da8e6643f9326445993e76397c67739086766848a8419d6d421d7c6773993e7638e6643f93260b49db60729d7e0319d9e0da908683da0e164fd7c67738e6643f932644b81ca75f82a211f849a125a11a76657c739991024ca914a0b49db60729d7e0319d9e0da873e13154ef33c813a10f8425430e0ee440430315b8c120c04e670b49db60729d7e0319d9e0daa0dd031c0c61169d9a39981ca75f846611ca0fe7634eaf11d99e20729d7e0a884723ab4e6703182d276d81ca75f83461199d8d239c4562399d99031d9ce03145b72ac8a69031ddce16d82d276d82be0729d7e6db9b7239990c276f873666c993e17a856e17b837a5f19d8e6799de22ae8c2a0ce80c60308a6a3d59df1430c51a43053073d89df1399d0c219781ca75f82a20cf8e6676694ee763a1264c154ef0cf8e6676690c219781ca75f82a20ea9de22ed846e53b9de9849d32643fa0dd430d0c2673c77a77c50c376f82d276d9dce1cd85b6673866676690c20cf8e6783790fe4c9911639950c30b49db616d87360729d7e64f99ce0d186664309d8d477ce2e2f48c2a0ea8cb53abe0a275b4e670b491de76d45b716d842e76645b33088e8216c8f563ca45b70b49db60729d7e16d8e6676345b70729d7e76f82a211a846675b9dce04986660fe91364c291063ab85b5846ddea75ba10f337a0a1837c1ca75f82a28374e670d18e6611ca0ff75ba0f702682a283d83062d48b5e0b2867a82860f70a8911644693264ca90fe44c82ca2d5a0a1399c1ca75f83460a89dce15b9dbe399932643fa0df4a882c5469d2d246960a3049840116dc2d276d81ca75f82a20b582c62ed834677885b67635ddb43292d24425dd73c78ab232b8f890c0c2a20d18301477c1ca75f84561169d8e773834684d4e67445912e39948e70729d7e0a888e51a3cb5e0c342d30729d7e3ab82d277981ca75f854277b8bca1a3865e0a882d6441930a468a04a76f467b82490fd0b4c67a0b448e77e788e60fe467b1a3867a0729d7e0a88cea1ad8fbe1ab9dbe7669dce1509d7277b806a2f282d643f910e4c9926244b91de7e79dea382844a0729d7e77b8bca35e8d822f98bd222f9dd67769de10b4db6e6dca0860b448cb49891dd0b4c67a112a0a233c867a0729d7e0a88456118845e7639dea75b8c1202688ca35f8ba62f98bd27759de201c834e0b48306834e0da43f60a3828805a766868e197867a1b0a0de83490fe4c9912e0729d7e))) (q (q (packedGroup 6 0x43a631f033879e22061232168a69475e122475521349e92118c6d2324cf619f2c7a19d862cbde32e527719281fa86250d775f927649b927a4c6931e435a2af2a586020368c5a8ab62272a1a2258c5c5ee3c08f418c4d3323f66257076a2558c3ca9618080da316a30b08b81ca3d2630726088f9889e2263f663034c48f398bfc1da09862fb258a2a547cd1f21d162f73b68f858bccf921d462ef3168f498bad1b21d362e73ee8fb62e851ef4c691ed34fcd5234f62e32a4822d8b7c0da59d62af8ab822d34fcd3e2e8621b3eca2198b6cf4a4c393474d2934640351634c291618b5d0de3d261533c78eda85462d33ec87023c4900d8b3c706846e11a8b2ca122839fd98b1cf1e18c8f8d8b0ceda1928f818afca863ec870684662bb17ba2b73c08f498accaa68a749f326f89f16dbdb6e4c562af28a8f498aac5fa1d45f6f1e89f6d8a9c7ea21250e7439934a4c38f4989bcaa289b62a317784c21d4625f1e8883d88bc6fa3bf85fa0768a96897a22d41dc02249890758a7ceee858629b07682298a5c70a7eb62931c7a0ed48cd27a48c52174d292158a3cfbe3b68ff18a2c4c25a2628740aa1dd89bc9ce89b4c3f2738c3d8a0d27e89fd1c61d552db4b792d989eca422998f8589dcf1a31c8f7d89ccc523d2626f3b58a0189ad1b21d462674079de5898c0ce223625f4d291b24c390d21d48f4a0e2822d896c98e7fd62573e98efe89262533b38ba1889cf424cce2264cc50871ba81da1d2908664f624f66c91b5892c7067f6624787f8f41890c5563b38ef22e8623f2c9820a09e623b2988a5e172623740b84ee1df623322a8b01871cb0e3e6a1c588bd0e64d1826288acae2403609782585562fc854d889d3364c445c71ae8456170c5c229985c57f6dfda098612b1c3a0ef3efa12944cd13283b84c5888c9be3a889f5887c6ca1d2621b3bf86ee75c621709890861d462133e4874d883cefe3ec900d882cefe3d06207146861615562033ce900a3718fd587fcc6e4c461fb3bf92a187dca86459cb0e4596083273a081464d33646461f326f87a227b516f4d2916d87ac22a87a90d1857ddea4c352374d2923628b51cb1bc91ca85761ef141858587ad34a43993467eba1e72b89d9d878c9ce2a98a016dbd31a6db61df2c789a22aa8b4d876cdd63d25b6f49b8b35472d0e61b29b6d471d1ca47160df2c386ca83761d74d5921b4b79219874cd9a24661cf3bb8ff1865c70a86561cb3c08fb21c0a1c7403a1c377b8b3586fc50617c858586eca8e3138f4986dc51a1554b2f2a0897a2cb61b31c7912d14de02e14d5d9b2758b0114dc71e1af86c214d9d9986bcc2a32e61ab7e880553fbcc723fb8fb63fc61a73c78f85868cf9a767619f2678b4d3fbcc8a3fb8ba1866ca260894fef34f8fba3fb61973e6a17385c9fad852d1b2470934a49e90e649da14a098619375f81da863d27e09890fb47290f9862c51a3c7871e172618716191774c69175860d26e85fd31a435617b3489f9585dcf1a3c58ba1841c74a3ec824a84191b185cdfd676750c3430826185bd3364cc8fdd85acfbe3fc616746c91c24d2927a4399276098a14f2b38b3575bc6f675b9db53e4cf924d152fb4c292f9849e126439601f853826143dd0f6807874d858c9ce280615f07a993d856cb0e46c92664cb874e2ce8de63f749fb27389f9855d27a49d61531868f85837e0de2cd614f7f88229047c1da64f411b04680260474f533078bd23d4614b2848b35851cec23b78ba184dc51a1ae612f3e986ca3f6612b14686bd849d34a499611b2cd9266841d34a439934645c60ff1c786bd825e096153517f472917d838dfb2837c74a82ad276807d27a47052272ac8ca23e351df47792257eacf9a7ec9d9e77bd26677ad34a4d15de73578ff5778cf1e0829dbf146861a1725db73c486f64035dab4999fb1767cf121c2900d766c4222e85d8f0cb85d575fca8a2cd5d734039d6f4d19b6f4d291b21d259e72c38eae4a893322839336678d26a2cd59cf1fd888d66cd3364cc593f1ba824a09857c7489933647a522b4c692294c1c9be29c89f64bfe0227ec52a33e68eae4039332477d3364d351738038261459cfda2cd915f807933144bc51a172511f3af8ed22e8511749e90f5441cf42437d27649e931d430c74a421d0e63e4d34a46c4eaf3e68fd90b3c0720b34e672a789fd30fc7be27f4c3b17f8a9608b4b5b3e69011239c0e214bd1164c9909110ccc3e30e8a690b5c2b630f852d0b4c4122e841cb4c780c749e90dd002c00a0b49dce10c9d9e1ce9dbd002c2d610c9d9e0b49dce0319daa0729d7e0a888e676d800a75b8b5a763849e1209dea7668cde0ff91324ca914a13184d20cf83723709faa7788eae77c4b5b15f8342131914e4c28b5a399400b10c9d9e0b49dce0319daa0729d7e0a8800a763857e0d0809a131a0ba0bf400b2399db677c8f924c280093e4c8e676d9df20b5843276781ca75f9136453906613184d2766833e0dc8dc21219de27ea8eaf30a8f72) (packedGroup 6 0x943cfa6490650b42e931d941c1ea868a5033c4a4ff47f935193ed28a46864f743e932193ce1562cd64ef1fd893d93acada23664e74a391ee8726477348a47623364e303c81f693064df02187d5936caba32986563e363c32c18a7225b87a28f059e367889f5063c27a060c1820638055935cc5a8ae63d326188aa8f45fe72619fe58b3c24a8b364d328e8a6208f64cf3c4a3b5932cc9a2e864c7056a401930caba195823d92fcbf683e6043153a04215764bb486927192dc95a83264b31bf824a7eb64af77a92163e68d9a4028a2224964ab3398d7d929c0b20f964a32bf8ff9927c79e234649b4869356405649789189f5924cd8e402648f1c1a2fd922c0861f664878c68fd5920c1de3c490ba4d6900991fc61285889fe3bc87da39a97ea0fc647b263a40d866c84e21289ea86664772b68fd5918cfbe9186397092a39591cc0aa043646f4d481de47f646b1918f8d919e2e62c064633fd8ff22c08be233b8d7d917cf9a402645b3579de68cba4572bf88fa02187dd8dcc72a8dc64533c88522275644f2b69009912dfa205864478159dea879e1e68a564432a6a29d90fca9a2d3643b04e86b990dcdaa2e864333338baa3188d324a4929d8f9cefe3e691fe42e93524ce931e8f9642f3e6a42b3bf9009909dd9e8579fc18e9c84e5f1d7c627b4203080a3a5908e3fa0729fc1907cd1a3f563e31c2a3e2767641b01d816200e810d905ca8a313884e2128a26288822627a8f39904cefe403493b80a893a22e62b717ca2b5903c7f6250640b2a7a29d901e2e63fc640305380558ffc7a28f163fb07785f208b63f73bfa1c58fccc5e8fbd24e4a763eb01f87d54cac20e4ca63e74028f3a3f58d8e3118d0e39563e34d6911609a63df2ab90362d363db2ab90222d363d7021a0fa2f98bee3fe63d336e89458f3cf9a3f563cb3a38ff98f1cb063a89fb2808e02227b59e331b99e1875e1d640463c327c8c6e8efd26a2cc5247491935907fc1fe01563bb3bfa3b73e6900d8ecca8a2cf63af03388418eacc463e263a714781b98e8cbee1f6639f87f89ed8e6c8aa24f63973ec86fe7f65b6b6da9f998e4c89a247638f2ed9f998e2cb063a88b3280889f58e1c1fe06e5fdf7f78a058e0d076494637f3d2a37b20892358ddcbda1f663730c485d182cc31e82c61cb8728f398dbce8e7f063270c483ed8afd05a42f62573a89fc1872ca2220f610b3138f4d832c89a24660c72088f49828c51a170606b0c485c1813c2e60b8a0f97f7ce6a157506301781be03890624255d831fd887d5fac07e27f40b702d8a694d2ce8e4cdcd0e3f5532b08080554c9cd22233531b3f3a3254c5c2aa8324fef4078fed4c2c44e8425307092a2554bbc24a8af52eb2c193054b9ca8687252e31c19fdd0b3cbce0b352df0a9a0a14b5c5fa5fa52d30d59d81423c2ae42352c70d9a04d4acc2aa83152ab0a8a06949ecaa67ed42ff0a982fd144c2ae144450f0ab850d145c2ae145450b0ab85090c1c2a60c1430f0a9830d100c2aa10043fb0aa83f90ffc2aa0ff44070aa84051ecc7861ec47b71e187b51eec7861ee42cb0a882c927dc9be27d49ef26f89ed0b1c2a20b1524749e924542ed27a42e51f749e91f541ad30a41a50c74c290c5426d30a426524f4ca924d418d32a41851d34ca91d1467d32a46751034ca91014a4d32a4ac520f4b7920d39cd31a39c51ff4c691fd06dd31a06d528f4c69315496d336496523f4cd923d481d336481525f4d2925d490d34a490518f4d2918d46bd1ae4b5526346b92a9478d1ae47850b349890b1427d262427518b4b49189432d2d243252574c99255416d32641652874c992c5429d3264294e734ba8e714a0d2ee39c525f4b88e71496d2e639c4b734a38b71495d2822dc52534a48b71493d2862dc4ae74978ae5492d2562b952474968ae5490d24e2b9523f4948ae528bd24228b523b4928a2d47fd23e28b50bb4918a2d41fd23a28b48a747f88a506dd0ba06d402341f802141ad06a00862c73bfa24b3ec824a892430b0a983097f0cf027f061132aea2c5399c9ce399610f01ba111805c2aa8435dd718b9dd53a2cb2280547d31e487d11f7c7921f749d72758e8906ec9da06e42f70ac82f50cec2b60ce4b4f2c78b4d281c9ce28149ff27389fd22ec79a22e47d71e487d51f6c7921f649432c88941202c79620244270ae8425251cb22251493f2c8893d252cb22252494f2c8894d14ec2be14e636b1c8a23d53bc2ba53b60670aea0657fbcaaa7fb63672ac8ca23e26363082872a09ecb2609e4fef3b68fee3e04a032a88a018d7cab23b68f863e08ff23c68c968b9635b36690118d5c7fa29a63531e88841280c9ce280634f0978ade2474a033b88a01860ca8a08ba1827e9634b2a29fb2422927d89dd01e3b6a2763fca32e8b963478578f418cdc9ce8cd634301d81098cfcbd63bda33b2e28cb5889cb0e3e68efe88963373a38a018ccc1de163632f3548eea3ff632b2c887f629a63273e6904e3f68ca23a38f898c8d192)) (q (packedGroup 6 0x87163238c8869d678cb0667866533c48585993c156015664b94887b1441d1062cd664731880e2990d09e4a9663f24d89b198ec89a24866373588ff598cc40a1ae662f3ef86bd98acd9a40541ff08181fd874c97222687ea874662729e8a8e60a62473a8a245988cd223e98fdd987ca96033a3f9891e24627b661b22e8b01985c7021c298e1980ca8698066133588451807c1da807660f3c497fd982e15e3d266072b28b35980ca7a2a5984197fcc263088a6997de5f625065fb2c189f56cad84a2a29b2997dc4a224f65f30aa82cd97bcd5e358816197acf1295be56e2cc65e70338c460fa65e30778229648da6e1c29921977dd623f49d6927cc7a227c631b8c68ead976cf9a8d1900d975cf42974d0de2cc65cf04983f9972cace2b29fd9971c7127ff65c310286c596fd17e4d7649729e8ea22c5a49596edfc296de15e8b461873c4a1864d465b381e914996bc7f6263888d96ac6f207aa1661d265a79528b351f0c7c239965a32528a3a2d3547f51f887d967d2c234c65878248401915e2862678d5e9159de595dc6263c7a58d95bd346499654f31c8f8194ce1268e5652f35788f9905e2de58e63273a88f418b3cab2328887d850c61e94e5a0766c90e967ec4e68c94023478802167dc19a25359d749591cd624ccf285057d3189a1b5346d6720a68d1951ec99236e8e5d346cd1a59c97d251e57c340b8eda1df97c23ff57d30a099f690597d25f5988e68181da8b357d30a098925f497765f78b064bba575624c282624988a67e81da84aa2c667558930a09892677c60e68258932c1989268392ee84a99dd905d9f65a28626682c71a88d59f79539685676dfb266ee446499589b2618945625c0b28d057c338b8f81539c7121af547f01fa0f951ee52e34696720a0a532539947a5f497d65dd8b0695f99ba5f0547b59c828251e9a0a6239a064c199ba676547b59c8282905988a626947a51f989626f8b063a8a3c63bf8f9a7eca1f6871926649a926e77a8c6e66c928e40289f63f58f423ce8bbe33386020878bfe67d923662088121988c62496a3ed905d6822c1a58667dd67266ec70e183851a1af85565f8c54e3f08bf23bd54e759c828253997d25f597e25dd9faa5ef54e794c96720a094e667d9a0a62399be6818f9a3a8a425539e53259c828294b8d1a66e988a626989659a8b0607792e653959bb94ca52e90599fe67e99ba3c0a56d539cb0626f96727ec926649a926e77a94e666c928e3a8a3c63bf8f9a4028eae48d8f423ce8c0e1b386022ec8812966cc6241b91a1965e1567ec625789590de7ec653359c8d1a94ba59694c659340e86269646597189968a40ea59313ba535961e57e59b653359ca532905a585963d03a489658b18f877d961d9fe67d99ba3c4a56f1c2a1c5959c4ee954c7121df64175a196927ea96698e5cb062cc4d1b59c829a34696858b3cefe84aa395842cc828b94d1b3469672953a10a5f48b060a0977695fa575842d6729598d19514d0268a3539f3268f81346d6864e795d65a0a52e3469fb249a926e31b928e47ba17e2c1969259d8ea225e89f68428222905539f59c82824e797d25f897765f78b067ec92668159dea8798f9a5ef94528b397c1514d456514a551957c532015635f0ca80554e7e35e5a096727ec9266815939d900c556157851e0b8a401954c6261c3851a9546547183a545954c6be17085568258fc60c8a1454e7d39e4e9968e9548626955c70e14686be1708fc60cba14686d639789299d98d7e54e59c61bf3a8a201539e55e6714d1b3469672955a56e53a97d6539828262381da86f99be84a99da09287063ec9fda3bf9a06409a35d86fc28262381da53994ea3c4870a8e599da3efa58286f8ff23a3a35e6819fc2909930e2b8a0568a561bf3ef876e40986be86f9a05960d17a45d911695ed352879656f34696720a0a56e5f497762c1a57a5f0a57f09287063eca11995ed7d27ec82825dd926677aa056879a12a5ef657784a97c195cc3120f9656f59ca567959a54d95ac2e60f94c9f3218c9e2e865675a09fb2499a05684aa551958c3160f8655f77aa0568799895953d6829539da9955e5565a1655b15086bd955d6827ec9266183a54d954e532923966d953ddea815a5328799669952d0de7f04d1b5a08d1a5a465471c385c714685c61df62033e68efe88065431808c523d358970a0989594fc4221b0652b49ba17e499916e077822e03385560fb85060be8589346d67294ba52a5758d1a5a1653b139877d346d6727ec926a499a05694e966a59ca5322038f9a9238d1a3a3a53d346d9b231b8b1627b89f63f68fd601b86ce3488d1a468a07e1ec653f86d966d923c24a923653b7eaa53194dc71a1df65330a0960994be52e5f48a8a67d652f29f8a725f5652b5a0a52a5a19fb249b928e176860e18d963a3148f4e8ae8ea2672652b18f968d949e0a6948d1e2444651f3298f81946cbe61f6480b2028a69945c1ea8e5651305880260675213484935987fc9ee87f8f39) (packedGroup 6 0x3f3904e71f50e3165918a61e90e271b8bb60b290fe836847a6e5846e83a9c2162ec09a0c150e362e816683d846e11290e23369c4562ed8ba112847a6ed59631129d0962ecd0e336846e11e90e161edc767549d0e1128bb61999d5e0b28cda62e518b165987a71d9d0e11286667578cda2f0918962ee69643f587b2c88c1e1828e1636f84da11b847a2de8cca32d90e271c9c226e58bc202682ca43fa0da0bf856e7168f7271f50e34389bb66e88bc2199918b0ff867a0b250e3049a0f61009c4644d8bc281b82c9165e7462bc987a6fb90e21659c164629bf213684766ff86c27008666590518b18284be114460b3078b223398dfe36f45976fb85961cc84de6ff9bf2182a76670051238338305182d1327e745976fb8b222bc8596700860a6fc84da1389bfe1b086666588d9a65b460b3638b222c984be12c84aa04d80ba06745976fb8b2662e9bf21659bfe9dc865e19c872e16b9bf5165dbee62e9bea3049bf26fb8b1e2c99bfe9dc845219786729db872e6fd856216590ce6fe9122836918a451860a1328f2e370905270758bb11998ba3049be99dcdbee33783fe824914644e91a66ff8b1e12f84529db84ca1b48dc23f3904e707676f2c787426fe9c1e3dc8e2641467633048305701c1269c750e39d1987a6fba762704844a701815e438877670750e31cc9bf26ff855e2f8a766700877e4388fea46691a682491527e784ca7058dc29c267671db9c1d701e7467049c069d19c122c78b26707829e192904a702cd624145c071129bf26ff9bfa1d0815605796466fc9bfe6fe87427038b222c78b260fc829e041855e26a8be270287da9d99c059dac136067676720996e19d8dc0e343a7626ff6573184a5719d8dbee2bc845213684de9d986c2700a762199995d9d9c47662e8bfe70567636fb8af22c986c270086666e3c6fa61958bb119847611c9bea7059b8e816a08a805587b9d18b1e2c9843e10b9bfe7049bf2102841261e98ba1cc873a1d09c026fe872e894c6160a758bb10f9c127038baa10b9bf237884122c88b1e132914e452906e833929262ea2527058e563338bfe34c8c6222fa75b20389a9894c4921219b8e6faa0eb0268c0a0c158bb7048de2132914e41b8baa6ff98ba3178f2e7078de2132914a4678b1e4108fce1b758bb2c88bfa2ff8dbe705587b0ae8b269d69bea121847e1208c2a7059c026e38cce373873a1329c1e451914a4a1919e83a8da62429c0a38fa2521b487061c0987a0c498b9894cb1e3f38fd24108f6270660eb132914a4a48b1e2d4a71283a88be3f38fd27068bd63d8904238f9c0a2319c061e48086894a0f99d6cb229d89b8e9d69c163078dbe3839c1d9d8c13a2c88b2612284927009c161ce8dce30484ca453a0ce0c1808e06760bb026a0b99d7c60e174674710da7459d6c09a3048dce82e67571c299499cdcb222c79652596a73625a8d6659767532bc8b1e2968b2628d86c6971853e08f829d9d2caf29d2674f3e38f8631ca1458e5ca728e5674b14686c59d1c2da2bc8b1e2c99606596815e593a7362c2a57e2ce964249986c21c7a05677aa1e658f672f9cb9d2d9d0c0e2426914d9cfd26244a673b02a819d9cdcb222c7965a9ccd652256964d9cbdd5e1269c459c6c1269c684c59cae72a7369c860dc9bf9164c1ea1c2a582164672b9ca9c9e0de9bf19cac36a0e19c0d9c9c0627e667232188e699c7ccde133a71b96c84019c5c09a302a0bb133a0ba0c167132d48b5e34c670f409a2f59c1c7ea258891d6c6c19a8da5b0b9c19b1a25d89726c2670b3398d759c1c97625e9af59c0caa23b589f936ccdb2200893d9bfc8aa2618d561f188f99bec86a2f6807e1f74f7f2f48be23df66f72a08b3d863ca0a289a18e2cc64bb25a8d9a9bd900a2838a222cca4ba24666f74d5935a486a1562468a0a2cc66f32a0897a95b601b01f8bda21a87d9789ccf22fa843a35f59873148c4e6615d8b2f98bee3ff5d7b25ba01975ddd7a0dc835a0e29d7575edd7a0df834e7625d7b7899d799bbc34e0b266eb2a18976975653b18da5399b9cdfe2d866e30b98eea15466df56e8c4e55c66db23c89b19b5cbea0bd66d318d84f21df653329ca5319b3c5ee8b566cb2c2a2d59b1c9822d365d39748f499b0c0f20155e270d99e258b5ca86314a2d62cd66bf3088f29983cefe98366bb57e897657a66b72a18b359accac62cc66af32aa5ad9aacb0a2cc41932c289762cc4187064818601566a726aa6a33988936394669f12a831a80b65cb07a8f022a1870a972a69b66e8b358afc05e8bf826a2b58246090809247f81ce1e2a2bd9a2d28e9a2669782483fd9a4cb0e2cc668f2a582299a2e3367f066872b68919484c89a36688da4849009482d28e4826683102845199fcf9a3d0a15e40248b722d805599eca6209e66773ca8c222234c3f2a78c3d99cca9e223666f02189fd99acfa63f663bf3189262444601b1e88b0680692068ef66673eca56d998cbee2e8665f2908a62222665b40b9de5995cf12)))) (q (q (q (packedGroup 6 0x100400b9d1859615c867e00280620b190fe836a092440914a1a2843e41f430b0258309419caf22c7906541fcaf22c784c61338732370918a759906741390523b68ff91a2c0ce12f82a2114868a41990e218283ea6588ce61828b222c784ce3708dbe2fe907e4b18dea9b69c3d658c4ce370a7362c98b2204d819e0238ce62c78dbe2fe83066dc9c3d438cb267439c4a02582fe0c185622d783fe197866674c872e1cc84c5419d06612784961319d0e1ce9d31419cb264389d0e6ee9066131865e19c86661cc9cbe74c85ae1cb468b7179c761829c6e4b19c221269c621ce84c5002c67e15c84be165a7461a284520029c767439b7e4969bba83d9c4a01d8b222c78b266589d522ed82ca43f9102824914a419865e19c866672f9d3216b872e1cc84ca3708dea9b69d45658c0b20ed811221da736751525b2c88b26666400b2c88b26182800a71b9b76496999a6ec525b1829d0283d9c4212690e274a9146199a092419400b2ed82ca43f9102824914a4969b526d8800a6d0a0f64199b4e199849a6d9400b2c799623708dea0029b7323ca63d658c4ca1ce84a26d9525b2ed82ca440914a2c88b264389962496999b04da739658cb222c788f238189b1496cbb60b2910245284ce37a9c6a6eba0f670f50e33398b2230d987a36f468b10f867e15c859643891024528b222c7868a1328dc243890fe836918a6df9d5e3788de67549d4621d89b5462cdc22c88cfe1218dbe1248bfa307907e3789bb662e9c4541fdc4262e9bb11a2c68a1cc8b26102907e438874243f925a462a0da122872e1239bba158866d41fdd0e1239ced1a2c7322c78b261ce89a641f9b6119fc59615c868a19f525b2c78b26462847e1cba25270b518b2c78b266d9907e73150e30b182ca01a8bc26f8507f08d829d269c73a1cf9cc11a2c43e41f868a1338dda3739d411a2d07e0578b222c7987a26c467f165857241f84be9d1845246290fe443a0da82488ca42790e24968bce01c867e1a2996220a999a23c89a5666dc6a73f8cde8059f9e1009bae749800e9d8849670f59631ec88be26984ce0388dda0039c6a62bccde10049a72c88b1e269987b37084cd1a2c0ce2c88a522c78a36220888a23c8e2a26c467f49680722f38d0e41f868a2039b8e19f468b1338dda61e88f22c88b261a2587b2c88b1e2c98dc237689a61a2dc6a6dc8cde80584026eb81229ce467f496880e1ed87b226f8b1261e8cde80583fe100800e04c812e9d884ce37688da48092421a2867e73b9ba21259c3161edb5271b8876658525b61e8cde71950e3462808623d8be61f6880e62b9b8e438518b0b1918a0b250e32f9808623d87da6668cde43f910a82490ca100800649690e162bc80e6e3999a337806262b867a0b15b8f2ed8dd62ffa3be0b258af20380620b1910e444909e49898ae2ed9b473759b3f2ff8c6162bd8ae666dc6e217996371a8dda13358af203840200380e161edc6673da0161009f9e6ea800e748a7621259c39496c08623da1161f689de4969b5221a9c6d496c40200681cd462cbb62f38ba6016806201a9bda23d87da438db4621a9bdd41fd14e451a06e82482c60b2800601a8b562f09be210f84026f14f372c7904218f904d15ccf3610b85963cd996243fa09215c90e2496907e83d918a6e9847a74c518b11d84726ee507f462907d496dc6211d9c75462c1261008cda112a72d438d96243fa092836918a337a016100800e9d8907f41f84721199b9141fdba611a9c353cdc5721659c8e3cd9c5661e90fe836a09241f9ca612684a2709a0f66e6507f337a0161009b9a00384969d89c253cdc572723859610f9ca22f082ca43fa0da122847e1239b9a7099ca639cc09a9d8491702c8055244c76e72b45732bc86e27ff90e210b857119bc09a0bf45734388596722843e7288bc20b290fe442a0da4698572709866e15b9c861c0857e72085428129ca919bd0ce0bf8c120269ca61249b9915cdc8a10f9ca22f082ca43f91124b0813a0ae82a22c88b2612184827299b9a6669b8e0c4857219b87061c098ad19bc9121c19b3e722866e198866a3338b261c090063688d9a522925634c8d2e2c68fd239c924915cccce2f082ca44291a643f9b3e0a88b222c99bee52698d2627900640086f63688d9a242891672b86d263192566379c9a38f8fd240e8636727a6167218f361598572496907d6fbc70a5a55b8f6e396427228662720851e1c18b2651da64d6e3cb266e39b971c08706618599b7288cce7228b222bc803e0ca83166e38662720853a39f9caa3fe8fd234b8d9a6665b8f2c9a75661950e316590e27229c56199987a43fa0da8249f9e72983fe0fe8b5e00381260c19b9a1279c2561ec2c601a9bc9438c59661e90e1658c2c60b2806a2f0844a6f8587b2c984da137918a61e90fe0b28bc2658866665bdb8e657587b337a0da824a0167e784026e8800e11aa76270c518b13884de2c88b1e1129c722f08cce0b291124b0918a34d8d2e22f8dca26c9c69462cb1e) (packedGroup 6 0xd89c9d631ce0e10d84a954bc33e7229cc20e183820d49d026d8a25270c42d30bb82b22bc81b297187320028a562c78a5a1c69d0e172877e0cb85226e9854663184360b48ffa54b904273083860e09d026d88e0e54cd25a12c42d306c82ea0bb871a743832a2958a5a1728522151877e10d8732631832e0ac800a2c795320b48ba2351904154ccb222c9804e2e5879254c8dbe06784b154cc33e2948a3638c8e26712887e044552f2bc8b1e3fe90426ec8ba254c95ca6f3866654b952254a8efe29c9fb23a8926e739928e0e18f396f3dc7a3f49c71572dd363f49d2d54ccb1e2c9953257295b25309d5256f5bb32bc8aee36b8d09631dc8a7239caa461950310d9c55461c6661139ca23f4916346192b106cd5029d18b2606c91626319c8d458c1b2540a746002833e2bc8a562c991620ad9c3e185864a08d872e73d9b6630a836e0ce9c0201080ba0bb853e1528cb62758ba21048dae12c516306c95029d18b2645898c79cb872d458c00a70d83566d9850b08d9c3d06cdc3e540a7460029bb214281b26dc91620809bc263185fa4969bce0ad832a6f787420da9cee6ff85ae0ba85569cd8f6250f5bdf002a7465409bb214281b24589b726f098c64969bce0ca82b617e82027229c8e16b847e15385567209c560ba8f6219c952e9cd5bcf0029bce94558c7002a7465409bb206c9b726f0850a4589cc6631a5164969bcf10d84ad6f0c60a3839065631c56216b849611f849a6f3996d458ca5a28d823d06cc1b22c99615142c33e2c9872e4589c8d06cc00a9d195026ec833e2c981b2142872e458dcc60d483828c2450b0028a5629691620af851e1429cc6174836a0e0832a7009b660ba9ba6151a7369be954a74d9bd627a9d21458ca5a29585ce0ca82b62c78a3615382020baa736546954e95f87922c189fe552450b0028a5a28d85ae8ef9ba61519c4e08f9bc29be850a733835270e41b3002a7465409bb22968b2628d9c8a723872e06c85ae9459ba61519caa08f9bca9be9c92142c9ea5bb41b32c99c8e1cb85622958b1e29685ce6319c8211f849a6e69c567299d32805867244d9a924588b0e3e6850a06ca1196eccb266ec9c8a7239c86727872e0d88562709849611f849a16b9b9a7159ca67209c0a6f25bb32c99ae61cb85626bc849611f849a16b9ce26f383867409cba71b9bde7029bb16f3dcc26f39b9e7169cb2702c1ae805867284085096bcdaf270b835a7365af30d483867105ae7731838674a55032bc8a562c78b2628d840a9d286c69dca7669db85465408f8a702904a1139bda6929ae663ca5ca6bc55032bc840a1b1a76e1519ba60bb82ea9dc852614a82be9d2800a0cf844e3fe814a70fa7529e395020158ba2307a775540cb1e2c99502556954a5539faa528678f2bc8aee2e18b96342805636b80f632e676f9d9a76e70f67672bc840a1b1854214fa7659e2cb8e0cc80559e1dbf26d5837e727678302c81099decc2a0ce67670028b1e9d9675f9d7a7799dfca5228d8c2a38a888232f677b2c7904a72b67732bc840a1b1800a2c7a772150853e9d9e76670f67732bc840a1b1a74a002833e2958b1e2968a3670fa76e08f8546113925a9dc8ffa3e18f8a4138e0e31ca7760ce84ad9ddc0b202a84ad9dccb1e702904a6dcdb72747676f102a74a002833e2968a369caa51630a833a02c823d9d9c64a702904a72ba75f70782360db9b899d5c37274067472bc86e27ff9b8e9d1a72e26967476e386e22958a5a9a5a72e17485ca0ad832a14781569cdc14a015672f1859c3d8d7c40e8d766db1048451702caf22c78ff27028ff90b4caf22958a5a17485ca0ad832e1489fc63fe85463ba82d211466972c9951a1c194a16e3cb266e3918a6e38b26628a6171c19a15977d136304809a833830d961e01644da06e4aa467b805867a82965178ef9c866fc834670963bf8ef9bea0da9c2d8efc3520d09bf98c2dc366d9a25330aa04b02c83397e7ccda1005d532c192ed6f0dbce0d49bc1738dd520e19ce1757c1da8c25d570e29b49753e05e8055d471dd9cad750c75e7235d33805913a46986d2199867272385ae7205d27337a585743ca56296a75d713dce60d49c4d72fcfd27285c4b72f9c4a6dd5cf76d9838a74a5cbf0e283827365c7771a9c266d5834a6fc5c6b71a83420d59b4971adb4e0db9be9719ccce34c5c5f2429fcd712c3860e29b5d70fcb1e2c9829d705dbfe722834270c5bf77118fd27135be37538fd27555bdb9779d1d6f1dbc66f69bea0dc9c416f6c35a0d09c0d6f1dbf2727834e7095bbb2bca6356edc2920425baf44e91a61b35bab3c4a5156e9ca36151a161269c9a672287367215b932c3a57d6e3cb266dfc6fa1bd86ee6275b7373a874272b5b432c78fea413599b0108ba165bdd0e729874273843370cd85cd658cb0695f586b2c9996e2c986ee1c19869631ca562968b261cb8496173518b1c2870263150e3025a76141fcf8a412468b1cb8466173467f15b90cd165d10245284cd15cc126)) (q (packedGroup 6 0x18f860e2bca5c61cc800a18286d27229caa15f86de2409c8e10e9186715457f6d5833e6fca7860d29c261d79c8a240857e72b46d318281ca06c82d21838af297187320028d6634282b20ba82ee14f843654b838a1b4835670a9c327089c4619c9bf645846d32958af227581b20b4863e183800a0cf86d27408c2a0ce8cb60109bb22e846d32958af2275860a06c82d2183800a0cf86d26f69be23cd8c2a6ec999a0ce46d329681ba18281b20b4863e1838af2971800a0cf9bce54c989e1b49d361d89d69627dd2e1d89d611b4cbba1b455332bc81b297182d21839bce1d79c611b4c73254c86d219c875e72d5533336919a46aa0924b092b21009fd219c81223709cba9e28cb554bdb626e09b526de9b5a3f486724584d0b71a845211f8d0a0db9b626d99b8269b9b79342dbfe3429c01359c1ca06c82d218f860e002833e28d844e71a92ba30a8bd20ce8cb6009a77e359a16283e52bb4ae9b760db9c0d4aec372755460b0b481b22bc87763fc457f30a8911072c1ca0b0c1b275182d1072c1ca06c82d2183800a0cf82c289492ba54b9bda15f875e182552f06c87760b452bb06c82d21dd81b20b4860e0728af29718ff26f3875e74f42c30b086df0b4875e06c42c30b081ca06c82d218e800a0cf86de0d695324ae9c0254b9c3554cc1b20b4863a002833e6ff9c3254bc2ea9e052bb0b081ca06c82d21838af2971800a0cf925a34284a612c80b2420cc360ce4d0b2bc843610f9c1a3fe9a6e70446df06c82d21838af29719c0e7409d2a1138af26f88ffa6f342c300281b20b4860e0b0877615f41cb06c82d2183800a0cf854a0729c8a7059bfe894a755072c6de0b4854a06c860e002857e07246df0b4854a06c863a183800a0cf87621b78d0a6259bc5342e252383925a12d46df0b481b21d8854a18e800a0cf8f363ba925a6259bc683584b515fc33e70783420dc9c528949d59072c2d2150854a3a381b218f863a18385da2bca5c61cc800a7209bca75080ce0cf8b2619886de311a252709857e68a97e66278efe2a581da08b81ca3d146df6fc806a7278bb6420a0a50b4caf206ca5c6002833e2c88a562968a360b486de0ac82ea3428f8a3e3854640e92ba7229c867279c820d8838e7099b5602c876e1729c8e0ce86621598c366879a263669ca54aeca5a06e8a362958f8e0cf9af271280b21db85ca0ce8c369e2840e54c4d0b1b782b206c8a5628d82d2002833e2bc8aee4ae871a54b8c2a11f849a0ce80421138d0a851876e3e1552f06c92ba1db9cae00281b263192bb1b781b22958a360b4a70e2bca5c60028a5a1df8f624ae85d254b860a2409c4e6f39cc60d49c35240dc8e72a9a6e728460b10e860a12a435f2409c866d5835e70952bb06c82d21df8f62002833e30a92ba0ce803e02e81b20b4877e40e86de2bca5c62c8855614e8b9236f9bdd69bcfd26f355032268f9a92e52bb4ae800a0cf82d206c877e40e86de0bb8c2a32e82ea0ac8a56296832a172851e6e98a5228d9502220879283e815201555032c88b1e05789b14aec00a0cf81b21b782ea02c9bb51b7c2d206c800a0cfa72a94586de30a80b20ce871a1df8f6215742d306c800a0cf82d294586de02c80766ed49133898b611b7c6de2449bf20dd9b55244c3820da9b491b7dc866fe836e6d742d311382d1134c87604442d300282d254b81b21cc84d215186de7289c825408cda19c9bae0ff46df134854629681ba00282d20bb82ea0ac86de24492ba69b9bb269e8c2a9e28c367128e56054a72169ec7920bb82ea0ac8ba23b3815e83e5a6f1e4800a0cf8b1e69b803a054833a83e8c2a3bb904273a83867565a6f0cfa78a0158cb602c9c494aec9121e486de134854629681ba0ba82b2103847e1219c3a015491300281b20ac82ee0b484d21518a5a06e86de28d89fe0ba833e2c88a522c7891202c833a0448b8a30aa78a21f8ef605489b240b9bb9244c00a0bb86de28d833e2949c4a30a8cb632f888238f9cea0e09b891b7c00a0bb89026bc833e10d925a12b8c1e32d8e0e1b7490324083520d59b5d240dc2e0e09b4d134ca36858800a06c82ee0b492ba1b88af23fe952e97189121349c0a69b876e0028af206ca5c63fe890273a5a6f2c78b2668b9a7a69b996263049032c88b1e2c985ee6b1993a6ce9b266cca4b23ec8f1209281ea2c18a7226f90ea43b923e47f890286344d30cf84d232d9af28129c49631c76e1b744d354b87321db84d11b7dcea0d49c51134dbda37086de469915213452bb2bc8ffa54ba5c61cc8b1e1df90424ae98c67169bce7239cc66b983523839c3a70d5c5b7169cbe72a5c5b71380b270e8e0e7125c4f7139bf63f483527375c3b02e9bdf10d84b14aecdc236d92ba6f79bce702dc0a3f49cde0e183526f88c2a7115c0b7399c4e0e18c2a6f85bcf2c99bce68b870a6395bdf7319ae60d48c2a70d5bcf2c99bcd4aecb267239caa7289ca63f48bba3338d2e4ae91a61b49bcf1c1870263058c70cf833a6319af27219c26) (packedGroup 6 0x6fb41cb06c800a59c41b30728aee0d787320028b1e2968b2628d81b26dc860a0b0868a0a79a1e08f851a1aa925a12b8d66142468b0b0835e06c9b721cc800a6f0850b62796390b0c2c2142800a4e942c30b0835e06c860a6dc81ca1cc8b222bc8b1e2968b2628d813a1b1829e053823e04189aa6c9868a65b849a6f08e0241f83e5142c1ca2bb835e1429b312bbcaf22bac2be0ae86c51a2cd8e0b0835e06c860a0728b222ba8b1e28d89521a28e562bb82ba04e8cf21c7847e12283ee0f99a6e01d8bea4c2890a97b8c4214289fe6cc959a542959e7ea95a52bbc1b2363835e0728af21b1a74a2bb813669b84ae24282fa141800a2c88c4216499b5310cb222c996212bbc1ca2bc86c614985060af835e06ca74a6cc8b222c980420678d8e2c88b2669b84ae24282fa54294aa164cf12164468b25482c20d781b26dc81ca1cc800a2bc8aee54b8e263248c7a3fe8eca1a286c66ec82be2e8804e00d87926d5468b1cc835e06c9b7254b8af20b08e263fe8eca31e8c92329860a0728b222958b1e2968b260ae86aa153839e17384221228ba269b890a54295a2567a5ca52a42c31cc835e06c9b724198a362958b1e4148f8a2968b260a7a4c20f3855d06cc35e1cc8b1e2968b2628d829e08f925a06c83be0e9855e13a90660b0845a6d041b301d835e07287320028af21408d0a0af852a1a28e363878e4239281b231086c2119986a58e4c432bb8a52295813a11584220588c4223e8792998468b002963a00287320d782c211981ca34295ca140435f0d786421a24d5301c9f99244c2a64b1450b296852606e435f244835e0728732002850a1408d8a3549639342caf23424d8b2bc853e342cd0a1af4d533548e427149c1e0d29b89354cd526fa9c0e0d99b49354cd526d3834e6dd4d530d2837e71049130d781ca2bc846611586c10d7cd520d79b5a6bc81ca1cc8d8a150851a19682361cc8af24ae8c2a2448ff29d749132bc8b1e41289123fe52bb4aea785362caf23625b5b0728af214f8d8b1af847e1b1435f002835e01d808271d96390d7c35e354c64a1a2435f002963a072865e1cc8af22bb8b1e35490524128fce0d79bc67058e2638f86da3fe91aa1508eee4b086c6362813a71aa6fa6d5c8fa058435f14f854a0d74d8b3709bc66fc9bc23899ca67288cce3624d53002963a7149cae0d083560d69c1e6e28f36756435f0028af23fe855a35482f5072cb261cc81ca1cb835e185868b1cc9c3d0d7cb261cc81ca1cb835e0c49b561a2847213a9b430cf87322c78a5a2c98a360a7823e0ef855e4199c526ef9c7e83d9c1d419db42419468b6d58a5a2958b261cc81ca1cb835e0c485ce2c78a366dc829e08f925a12b9bc21a2a57241fc54641f5b572c98732072872e2968a560d78312173851e0af800a04e84262e59b331cc8b1e2968b2628d829e08f80769b0435f002835e58e5b277269cfe1d09cd5687c00a82551632c2a57d1a2ca562c78a3638091610d7cb261cc81ca1cb800a1a29b720d785ae627a09e153589f9ca80820bd8bea2fc907d0d7db722c98732072872e0028a5629685ce945835e0208f360bd85462fa907d1a2cb261cc81ca0028b1e2968a361a284660a7850208f95cb01d989e38ba6d6572589f1cc800a61a9a1e3cd989d687dcea7148362756586b39081b215195cb572986a7038346710586b0d8837a6fa55cb70b9cda0d39bf9072c00a61a9b265729a1e18282c20cf87320028a5a28d9cc670f850208f8e4238d807641f9d2a0de81ca67fcbf20bd55cb6c9986a0cf87320029b3270f82366d99bd65729c020db837e7239d2a1cc85023909d3d572c00a2bc8a36020a07615282f627e9d2274d8bea27a8ffa57299fd6d4c0829b55b330029a1d6c9c00a6879ced61ac7322c78b2661a9af2190829d6bcc00a58e5ae729ca69961ac7322958b1e2968b2628d860a0a7821608f9ae66e3986a0e985d16b9c60a0028a56296963a0e983da1749d2a0ef9bd6700855e153806a39f853a2ed81a27e689a777681c5182c9a61825ac715f9f9969ee2827ec5a6f6e79ba21d09b99687cb261be86ee620599b33783fd631ce6e145589f73a9c1e0d19c5154cc24a8bf552f2c7904a329904d461ca8e75e4f372f78f35458d0526d08f893cdc3ce3cd507f2bc8a562c78a363fe907d3cdc07a0bd4d670eda251342c45a1b1468b2958a5a2c98689240cda64a192991b7c6fa1b4c6ee633460b7239cc61d09ced0b0c2c274f457f427910d0b4cb8635f41cb70087366fe41b32bc8ffa2958b1e28d904a4138e423e2400b00284e213781ca00281b211d845a11c84421129d6271f9bbe7599c1e9619be506cc1b274f800a13784e207241b300284de13881b2072c44a41941b32968a5606c800a13781ca6e385d20ad832a172851e055814a015a6960b0dcea1cd9d1d072caf27ff41b300284de1388af22c78b260a7842e11286161b090666e39d3d002c00a06c82d2072857e15282c21dd9b8a0db9c1d15fc1ca06c82d2))) (packedGroup 1 0xc432a5a5b68ad4aef0a48d191aac03a058468b0218be6845450b36d8dae2e8435f0c485cd0b0c706)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,114349),(8,5857004023020260356),(45,4439367835568378503),(49,219929),(70,26887663753),(71,19662509981209),(96,6836922119429764),(97,3735817413582200452),(99,3501489495471629444),(100,24204447887437),(108,114241),(109,7586950330472474643),(110,46738579),(114,114368),(127,6836922120737924),(128,93843),(158,25543126158),(176,25012239903),(177,39202081284),(178,39217811493),(179,20075358734882),(180,8460566881474732),(181,26757124263),(189,15691170269828),(191,20210784423430),(192,10351841726713381),(193,20217226874374),(194,10351222039006729),(195,20217230544390),(205,4439682292277390471),(206,15829951401606),(215,8668024526164630),(254,40012109322),(255,40024699947),(256,40024692234),(257,20492646372874),(265,16105367230090),(268,8142874722520726),(308,8212343651896452),(322,8531211577296034),(323,21043475934259),(324,21043474884114),(325,21043475932690),(331,151305),(333,8108099708481186),(334,16655125669522),(346,25953133738),(348,40024692239),(351,150281),(356,7395101727),(357,39355179560),(364,17694118477491),(365,4494255868357217430),(368,13081444705446),(369,9020487664234679),(385,8460567285438636),(386,15349993005121),(411,20210784423439),(413,6485614708942363),(414,3912343030603268),(415,10351223251423271),(418,62236869),(419,8742592823282856),(426,27425574532),(436,3681492457037790750),(439,7190414955151935),(474,39219120644),(492,11406618723912196),(493,11406619797654020),(494,11406619798702596),(496,55939717),(500,15696548434117),(501,14595962014340),(502,15695473642116),(503,15696547383940),(504,17209720675013),(514,1163827537165161588665478),(545,15970888681608),(548,221977),(553,7137436723535709194),(557,3736136272356904068),(558,16108059989642),(562,207685),(569,10384342939601924),(576,12709269831470158),(580,39487557129),(581,3500680253165605508),(590,4313266632893734538),(591,16383207118022),(592,14321487285390),(593,16383207117966),(594,16383207115918),(595,16383071587470),(601,16520376848465),(617,20138033423364),(629,17212950832818),(633,39222267941),(635,11970670340647492),(636,6128138514198729236),(637,11970670340647444),(638,32805857988),(639,56732356),(640,127701),(641,64072388),(651,14926294496611350),(697,15208044888101914),(698,65631907),(699,28504840256),(715,24204447889481),(723,34418831568),(726,51303996478),(728,8742248823245992),(732,7173748923172946978),(782,9859947972275208),(783,55941833),(784,8329030823449),(794,12674635349135400),(795,213845),(807,4367733621030212258),(816,17074703667368),(817,217929),(838,28499324992),(847,4566174034208326818),(852,20079527088165),(857,31320526473),(864,17349582624940),(876,16592452820682),(921,55939780),(922,27432946341),(924,20218434833935),(930,16383070510219),(939,26130208831548),(973,31317904009),(980,16455825723560),(987,3522428719603204),(991,9024343484254936),(992,17625670340792),(996,196417),(1019,8918789685604514),(1046,7009925527627107332),(1047,4439367629423348886),(1048,205858009185581936409055750),(1050,7154040715702963204),(1051,203625),(1052,204595),(1053,7298155903778819076),(1054,207637),(1056,16448426692230),(1057,2291115287920153),(1058,15240887951174664),(1059,21035958691349),(1062,203529),(1063,207625),(1065,199439),(1068,207631),(1070,15102216357055510),(1072,1173121464878773270),(1073,203541),(1074,204565),(1075,20217230544935),(1077,4263987179180569),(1079,193377),(1080,20218434833929),(1081,10106245711179832),(1085,19731230259248),(1086,221983),(1088,201509),(1089,2183901960056385592),(1093,219935),(1095,4566420599288202402),(1096,27295332978182),(1099,8668437381475990),(1100,40147903016),(1110,3627909143811658884),(1111,195425),(1112,13039334943),(1113,4406445881995324),(1115,211767),(1116,13460100299111962),(1117,215863),(1119,222007),(1120,185137),(1121,4263986241247817),(1122,6768202486939191),(1123,211771),(1124,213819),(1127,201533),(1129,204605),(1131,208751),(1137,222017),(1138,4402521210646047),(1140,201541),(1141,187205),(1143,196437),(1144,208709),(1147,215881),(1148,13268983380734000),(1149,219977),(1151,14820741380344854),(1153,213837),(1154,193357),(1155,217933),(1156,1127381070788520091213),(1157,211791),(1158,217935),(1161,9024343485289144),(1162,215893),(1164,219989),(1165,14539266403634198),(1166,15207769473322006),(1167,14680279306769434),(1168,14539541818414106),(1169,13484010655749146),(1170,14785832423035930),(1171,7083676930625537058),(1172,7281835314229838882),(1173,7011619336587609122),(1175,7444247202308596786),(1176,208745),(1181,33469329049),(1182,14659971525768),(1184,7714463179950826546),(1185,199535),(1186,7155734524663464994),(1187,215929),(1188,201581),(1189,7335878509758284834),(1192,4406171002764348),(1194,39220169237),(1196,40025486379),(1200,208749),(1204,8174062585270823),(1205,6767926818665001),(1206,217969),(1207,20492642438671),(1208,15853174286),(1209,8328099952183),(1210,15594727956),(1211,8328099952159),(1213,191337),(1214,203637),(1215,89440853),(1216,1145809835097247196164),(1217,8606190419481),(1221,2057483549464359979),(1222,241172367842290185417895586347068),(1225,3064415298216466355268),(1226,6838365632402564),(1228,195449),(1229,13386364718999644),(1233,55463963710),(1234,13386929507988572),(1255,9024343213699241),(1300,34022458043),(1310,9023791846235824),(1311,1097695851433646593772681),(1332,12815647716989540),(1333,5840788570236004868),(1337,33605121714),(1339,62223531),(1344,4405824855252557),(1356,19662107328025),(1520,8918789685345464),(1521,11583642247670340),(1524,17143949522615),(1528,2328820109902336585906),(1530,29046936197),(1566,40865391144),(1572,8882986295580325),(1573,22592434313),(1574,8495816745784462),(1579,40026002954),(1582,20217226874383),(1585,21043878585874),(1608,4547100039456008255),(1615,19662509981206),(1616,191301),(1617,187185),(1624,13041432095),(1633,4042273701683843680),(1638,40026010667),(1644,213885),(1646,92565023),(1651,8177645703238280),(1653,5858697831980762146),(1654,13041430047),(1655,34020360887),(1656,7984501533204),(1657,8605529308220),(1661,16383071587487),(1662,8176061927740040),(1663,16859401374340),(1665,195359),(1666,17418424774839),(1668,10527142423055887),(1694,3418733988048944),(1713,18224093612548),(1721,6678159584799),(1730,4547523769386721873),(1734,27832184479),(1738,4475466718661096020),(1743,6489131755068493864),(1745,6489096157701104168),(1748,31854776485),(1754,2021135474904549892),(1755,50625558616),(1759,12806291751487),(1764,16802674207),(1765,6415121815205416),(1770,15494687),(1774,17626206420653),(1793,3948284123828239),(1815,6597218146120390159),(1817,12814822948522060),(1865,52239816202),(1875,49018590735),(1879,1118157380713082270216),(1883,8392516071479),(1884,4300611033528376),(1885,6203878968185385),(1887,47270115353),(1888,8177645703238340),(1890,34426178245),(1891,8671255282410646),(1894,33618246858),(1895,51303181855),(1898,108053077),(1901,51303186999),(1903,8777839191879318),(1909,17143951617705),(1910,150293),(1912,17136700190367),(1913,17626208789197),(1914,211839),(1915,196449),(1929,16524537583269),(2011,4619862275750402633),(2022,20079519484420),(2023,40025478666),(2024,33612735627),(2025,24202299088921),(2026,8602976022047),(2027,19662106279450),(2028,92324437),(2029,14866129955976),(2030,8319469927309884),(2031,19662508932634),(2032,25854794034713),(2033,4566173758381447842),(2034,4566173758384342178),(2035,12885191691639851),(2036,12815647716460587),(2037,196383),(2038,4300610622731286),(2039,16796194279608),(2040,147225),(2041,16593123646148),(2042,34021169339),(2043,34418825929),(2044,15489718391438),(2045,16383207117454),(2046,16385488818830),(2047,33604335277),(2048,34006988461),(2049,8386962401874574),(2050,27836912270),(2051,51303185431),(2052,4042275287327608890),(2053,40026002959),(2054,31326309001),(2055,1587452352362197524),(2056,12428067177802308),(2057,13837351070856),(2058,32139754706),(2059,8847113526539938),(2060,4151347050741060770),(2061,8460704184640718),(2062,15489719176334),(2063,2183407450398945328),(2064,8883535525015716),(2065,32797448837),(2067,14595961213605),(2068,6415121025106489),(2069,211743),(2070,10351220562611727),(2071,187179),(2072,10527838493526092),(2073,27295045803),(2074,13081444705449),(2075,203557),(2076,187173),(2077,26486067365),(2078,201515),(2079,203589),(2080,64072393),(2081,17211737089229),(2082,153383),(2083,157479),(2084,199467),(2086,41221651002),(2087,31317905573),(2088,13081847623334),(2089,39217809924),(2090,181057),(2091,52105863720),(2092,8668436978553479),(2093,300148345282963164646997562500),(2094,3947665647750671),(2095,31871319250),(2096,4548088990866711756),(2097,3470171785890079993865),(2098,11759150178277958),(2099,203559),(2100,151333),(2101,4638337112912283816),(2102,199463),(2103,2255218753832252984),(2104,3418733988575288),(2105,30646816933),(2106,20217629527567),(2107,34006988471),(2108,199475),(2110,15696548432516),(2111,33603546802),(2112,157483),(2113,2291252861890591),(2114,2338043516301079040674),(2115,22280833894933),(2116,17625667169945),(2118,4299171548380698),(2119,4547982818466699436),(2120,2273154701721233337481),(2121,181023),(2122,34007774903),(2123,13378666921755195),(2124,3322579573783420494376),(2125,25550483114),(2126,33612735683),(2127,162581),(2128,17618139967145),(2129,8777776389260450),(2130,11300861594058266),(2131,47270113307),(2132,17626208514231),(2133,220001),(2134,3802285379269584780348),(2135,196473),(2136,64073941),(2137,11300861057187350),(2138,34426185915),(2139,14680489498556476),(2140,8392112094746),(2141,8777913827689634),(2142,4620287239821255245),(2143,215833),(2144,1750639122732821512),(2145,13479882648216598),(2146,8460291861991589),(2148,3419214614115353),(2149,16791649818),(2150,794378681293528072917889544),(2151,17624591610061),(2152,51303968287),(2153,9024343210291383),(2154,2309849607754297707652),(2155,8460291593556135),(2156,16930138320534),(2157,32798240951),(2158,13237654829437496),(2159,1807455655650425610219605),(2160,51430864984),(2161,8605797756990),(2162,1778637247417840434188868),(2163,34426189013),(2164,22967492581961),(2165,44994976830),(2166,3470171787613171642417),(2167,34423030473),(2168,64072345),(2169,51346173471),(2170,812775606059383663636),(2171,5590769657777778198),(2172,6128983214411520585),(2173,4406446558069308),(2174,4406377161194556),(2175,1118157804029905775172),(2176,1807455655650426018379864),(2177,32798240409),(2178,25854794051640),(2179,51302923323),(2180,26328300025904),(2181,1173121188927124502),(2182,8323796596280),(2183,11267597743453752),(2184,6129301867162806804),(2185,4406377162504248),(2186,51302136859),(2187,8323791601177),(2188,17209720676045),(2189,17418424777912),(2190,13700725567154),(2191,25549422222),(2192,4223476320134325410),(2193,1155105404916426115128),(2194,15853174294),(2195,195393),(2197,4406374609219097),(2198,16593392079502),(2199,3027142627610009571910),(2200,8177645701663753),(2201,17419647443661),(2202,28321164849200),(2203,66450133),(2204,6777679272675930153),(2205,8918789691376802),(2206,17625670316183),(2207,29764273336368),(2209,34020377289),(2210,16515776930345),(2211,34426188475),(2212,66418359),(2213,38400704026),(2214,9857679023157780),(2215,66433237),(2216,11266773109730857),(2217,5912387943879447048),(2218,11267322865541161),(2219,13248581618389529),(2220,66431641),(2221,13237652943826457),(2222,13237652943826473),(2223,267194787922115468660896888793609),(2224,17626208522393),(2225,16255827478),(2226,8395737808410),(2227,8777498014092484),(2228,100169271),(2229,2183901753897938985),(2230,2202022050059549752),(2231,13766991557129),(2232,9856648229432328),(2233,8918925657080994),(2234,28321164851248),(2235,6777679269316554793),(2236,26328300023856),(2237,9024618767167672),(2238,5912388563428479496),(2239,19662099985433),(2240,14645029713793112),(2241,8319001532142788),(2243,4265427729658390),(2244,13273114617100348),(2245,13237654554439209),(2246,23450149238844),(2247,7614145052051977),(2248,5174429134292280346),(2249,6777820216993819192),(2250,8670227180917398),(2251,34426184421),(2252,5588619561984085017),(2253,56732277),(2254,8742455384328360),(2255,4548371017212733608),(2256,22588494470),(2257,13483945434853432),(2258,3418732770896904),(2259,3085761198471216114702),(2260,3026854291336740506632),(2261,4439684908055106198),(2262,26267244338750),(2263,1792636908746920502404),(2264,48053902),(2265,8777846453801656),(2266,25146769038),(2267,25871438343705),(2268,8668024523800214),(2269,16039071025796),(2270,3811382050662549564425),(2271,1000349454956060038007893001),(2272,276136600307031751799606276),(2273,46743187),(2274,2256063800330723348),(2275,20080190573060),(2276,11757088459230222),(2277,47270111824),(2278,16383207119558),(2279,13272492107934276),(2280,16863704746628),(2281,548755403131451269744648),(2282,8777846447239273),(2283,5913549028156804164),(2284,47270109209),(2285,51304000574),(2286,51304002110),(2288,6677217972756),(2289,4406374610020932),(2290,34022742133),(2291,26130208839772),(2292,32400841358),(2293,17419637725381),(2294,34022474448),(2295,33483506384),(2296,8391166274574),(2297,298847294900342651592605469718),(2298,14595962014345),(2299,6507216178322113570),(2300,290681581417453893118873634),(2301,8606200410174),(2302,9859951067148808),(2303,2256063800330721865),(2304,2254202567124184286342),(2305,4620604463048131746),(2306,66431689),(2307,14321487286926),(2308,51303215678),(2309,13767024849417),(2310,14045661966473),(2311,6849877879489350236),(2312,4265292307640840),(2313,4300824035212825),(2314,51303215726),(2315,51304002158),(2316,1035021108688100298792),(2317,2236405927860705789090),(2318,25550480523),(2319,34418830032),(2320,66437845),(2321,108293663),(2322,8811376985331844),(2323,51302161483),(2324,33618519735),(2325,4620604256620488909),(2326,4620604254468545224),(2327,51304000622),(2328,2365749343790986000044),(2329,2337664474302238000290),(2330,9024343482937513),(2331,6903672443376266777),(2332,13764333998724),(2333,1797563678895679484238404),(2334,16589230019214),(2335,2143720930945275879593),(2336,2201632957424758297),(2337,12006477221910620),(2338,30655221957),(2339,38401752601),(2340,51333887094),(2341,4406377427791892),(2342,44993928254),(2343,11694761639451210),(2344,34021169355),(2345,4185826496017928839),(2346,8460705125734572),(2347,14539750794894862),(2348,38401764895),(2349,11759152459979334),(2350,4300271738986058),(2351,14595961211524),(2353,14113573512326),(2354,2300987370801761702562),(2355,51303971895),(2356,26757640840),(2357,13237650792410665),(2358,9024343485272729),(2359,28507738309),(2360,33464595079),(2361,3885223458281327989316),(2362,11689678548803661),(2363,16383207118025),(2364,57604880472),(2365,193311),(2366,5714582643904906274),(2367,13483735240969238),(2368,13481672848207382),(2369,4404104849288735),(2370,13272629008436246),(2371,7444350964144305690),(2372,7262022550494858),(2374,16313948932740),(2375,9024343216844969),(2376,166693),(2377,43646994948),(2378,437583886957012145032891756057),(2379,8918235503498436),(2380,38545959504),(2381,17618138394288),(2382,34410429609),(2383,33616133307),(2384,6777679135236968985),(2385,34410428087),(2386,24274246069785),(2387,9024343216869048),(2388,17618139181232),(2389,4492424285052300962),(2390,17212802430649),(2391,1792709318733757746308),(2392,6486041818108039),(2393,17624583206584),(2394,8178535827067558),(2395,2201915052223668286),(2396,15967526671012),(2397,17143548969655),(2398,56446447135),(2399,13043267103),(2400,81554975),(2402,17625656949936),(2403,8777846040658616),(2404,33483489975),(2405,112509525),(2406,5714512206441254952),(2407,14327750679119948),(2408,9023584743825038),(2409,2183830284969995801),(2410,1750497354997329439),(2411,8495405637407368),(2412,156459),(2414,8330641436185),(2415,196407),(2416,33603544237),(2417,33605121709),(2418,16265801247),(2419,40012109327),(2420,1118157381336404369464),(2421,1118157803548869435448),(2422,2256065247198608440),(2423,20562035887631),(2424,9857679029449236),(2425,6204085402391049),(2426,2201175836273441847),(2427,17418436285572),(2428,20075359522853),(2429,14321487285439),(2430,11970671011736084),(2431,8213862748890262),(2432,15421656855129),(2433,47276933720),(2434,13483945431707704),(2435,17066897763864),(2436,8918231200126116),(2437,3465321322580306975),(2438,4511848054402947210),(2439,19259873062425),(2440,6849877257783375931),(2441,7472851211039256),(2442,26266707467838),(2443,34006988466),(2444,25550480557),(2445,17626208789165),(2446,11759150178277902),(2447,8460703375923343),(2448,185097),(2449,529875341137308364835844),(2450,10315903189158404),(2451,6837678436324486),(2452,10911423485731862),(2453,8602976812087),(2454,17419645328065),(2455,15969947823752),(2457,2129118242235513915),(2458,13378666921752635),(2459,56732293),(2460,8177439543233672),(2461,1173429427743359489371272),(2462,26759216782),(2463,2256065247204388920),(2464,16242941450916),(2465,11760047558270534),(2466,14827492676496921),(2467,9859946764315668),(2468,24206058500176),(2470,6678160371231),(2471,608006791099782439897748130),(2472,4620181701090173071),(2473,620110290868098563024445583),(2474,24202298040397),(2475,8494304916230792),(2476,24202298040395),(2477,47276409436),(2478,8458288501137944),(2479,17075645567670),(2480,1792384318899919327876),(2481,17622441762509),(2482,2183901753894006825),(2483,2183901753897938473),(2484,17618139962025),(2486,16249383901860),(2487,4475465899796910688),(2488,17416811799721),(2489,8742180103769256),(2490,1118157804649053198904),(2491,20080206302757),(2492,2201916152407429694),(2493,47270109257),(2494,31328406153),(2495,16592185695949),(2496,34022468292),(2497,11758256689549838),(2498,8882986581084364),(2500,25028950543948),(2501,3947871806180879),(2502,3733948075888655),(2503,3948284123828234),(2504,14389802781321),(2505,20079519484425),(2508,7262021997601320),(2509,6837678436322436),(2510,14177456166025),(2511,185127),(2512,10736186660490244),(2515,1211226879289382419394722),(2518,15421268400201),(2520,20218434833926),(2522,27690344070),(2525,16378902418055),(2526,16036109831814),(2528,11567326368388),(2530,8139087886750852)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38846,get4 s38846 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38846 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x57681da26f91fe3e796ba75087061b896963ef9e8a956a2353e7cb0a2a18b3649b928e49a99b23a89bde3d08f3a1ea88c61808c063f58c623e78fa28fb52ef5aa8b0a79a960e4bb96957bfce8e6278d197b1da2e4bb98c179ade6a2c28a862cd926e4a3926677a960e5ae95da7a29d423a386e23d085da88d5e970b68d197a2d02e85a5c4b2639c4979ac9be2c28a862cd926a66c880e3a88e266f787aa7a09e6a3e98fda754866a95b5e6b79a97e57a0c65e2c28ea26f787aa26f9e6a78c977979aca862cd926e4a38f3a3d0926a66c860208791fe3018c624a7919e1b38ead795ca862c2896e2cc926e85f91ee75d87a286688423cc8a2686054e753982825bd54e753996f5791e73659c5e333e68a862c28b366f79d5687d926a1eb8c6e754a22278ac2421b3a13e0715e271b8a0ed768e40a764c68a2215d830e99d7b02c8111754d9b231b8b1a29e8ea227b9d525f15d7725b87a28088b31539d4e658b51073bf9105539d4e65d65d6b251894e1fd89b9758ddea8ee5d5f137877d539dd3675794e513cc60e13c82da82c854e114851e04ea64d755cb1a2a18b3626f9bde3a89d55757cb1a3f38f2e410a54695f96d5743dd0e8585d5b95196d5755d26a66c92662c6824a3e99242754c8c23f55d330b6a04295c5d0f2a79fdd539d4e65da5a7339a8a05539c2925395a270ac854d67ec96e5c4461f18799f9539d62e74394e674c59c32258941539dd0e6898fbe0768efe6709a7217ca5821c2858614194e5670cefe74fa5ca4999dea75086e23ef86c210299c174bdc3602080760fc5d0f84a9d0e0769d2e2c292ee5b55d0f84a9d0d689da266ad9baa69c5a272c292ee9729a25751ceee7f75d43342900d74fcb0a75f5d3797296b174cd84e97297f974be2c66ad5d2b25b87069995d23343a3c9743d84e6058b0a4bb5d03130966546fd2da46f5cff3a89c4573dc1da8925cef3fe9e261545ceb1b29085739e24e1d35ce32aa898a6735cdf2d29efd736c6fa4d18a1280f5cd78a296394b2d24e4b25cb78159dea72d5ccf3efa5c1430c6fa4308ae275c5cc7077a1e9730c24a1baa21572fcaca93a5cbb1c7a0014d1cefe1be875288591b22b8934572dc6fa72ce4122b8a2fd72bc6ee8bc9bb572adea22d29e95729df422d29f21728de8a2d29e8d727c6ea07695327f88c39726e05677a82662b8a411724c71e8285c8f2a585fe3d25c8b2a59d5d721c31213682da19c887695c5c834cc8fd571fc9725b8467318482da0f846671999e827b186727c046671999e761989e69199c6821999ebd276c7962748a69011c046276a619710ca7a7105c7b65b8aa671de3a28585c731499c6f07b81b971adbea0ce5c637749f5a0df9e45716c2be0ad85cd715c88e2208bda83e5c5302a80760445c4f25d895e5ce57c726f8b1248f4f4f5f1883d03bcea63a5851641c8b7103ac0ea00080ed3cfcf3e2838f4d712cdba93b5c472c48a7a31387a2710e39e3d35c3f092a50d4b1ca7a4b15c3b0628e89523c4c258e5487521948e0155c37107840a0585c271bb86ca7095c333bf86fa4a85c2f3a38ff170acdba7fd5c273bf8b123a892a1708cb1a1e8a245707ce8e706ca9a8585c171bb86f65a55c130d6a715703cf029b35c0b3bfa67d700cb1a9885bff40aa4556feca969085bf72a0a3fd6fcca969505bef07aa3e16e9ca966e9552f18d952d6fac2b69e2518b1bd91896f9cbd68355be32eda6ed6cae6026ca57c318f97c16f7ca728f15bdb2a5a2b56f5ca968fe41b727281b5497c9c649752832719281229c78e2295bcf3e69db56f2c3a66255bc7307a6e56f0ca9698942cf1c8a0ed0a8c2a20b35bbf2a689fd6edcfb21bba4116eccfbe8735baf434a17e2249dea46e9322405a1da1d45b27366a686404530b3e686fa84651971a7919646491164d39b2522dc94a251880622d42e714682e64c2505f273905d24ee0563e9993e0928a1e49041432c0814224e5ba73c085f23d15ba32c995816e7c79227f5b9b1b2a6216e3d0266e2ceda3ff5b836ea95116deca8a29f95a953cd4f65378d2253c5b771e4879a8c15b732a689f96d9c79265b5b633f28b014b1cea24b15b5f2c89a1d6d6c7921e6895225d88fa4fc5b573bfa6656d3c3be0bd5b4b2c2a6e96d0e6de56d586b75d986a4b49e2a0db9d916ccc4de94d5b270929af31c1917169bca2a0985a1f1e689d2560cfbe2c0556325495ca66d9582256896e5585583560896255759b71e4879a94b596f2a989fd627cd623ff586b75d9da278c834a79555cb1e487968b355a72aea151568c3c2827559b0929599567caba27487963c781fa29a559b94c826154bc2da13c83f1542d5461e8954952ac5fe9a3530b170832280b86bd4b1cb1692189f54aec98e760525b3bf926649b9dea4a3900a3ce8d8e3118e5141fc40a114906715186b91a6c3121c785d11a5c69a2b88695320cc829324e373078cf62e84e272a1a38936bddee8b44d8b311a571342caca2b8a19133cd0fa4d79011) (packedGroup 6 0x3489ef62c6a1ce1df9f5e13784e65f586021c1996987acfce36084de876c77e873c6e2758dd624cba3cd7bede8e7be8dd67bc618f1128d81860c6625b460f780897f617b97b5825ca966228fa65b4604b2f88be62814b932df8b9235d602317c86026545fe37f78f2e3f390417f7c7320958dc20a682197a2c95a9aa59ab1c29cc5622dc823d052c704e81613abcf9a3bf8b1a0768a9626f8ea2888a4964b1922231b922a1808d263459dea48d93124ce900a3038f3a3ab86ce468919a41b928631887ea369421b086962a622821a5399ec657d9fde17c8a9607a8f021c2a5827a0858e4a3a17e7959bda7f0822e18d8e8e0d99e8a66a5fdf17c81ea3c088be1c2a1a23e6935290991763a38ea21618506156974a69ce08269c5eff2f88ef57b1dbaa5b45e8343ba579795c5f23c0928e45d9fc21619e333a39d47141855574cdbaa6045d2b201894d622c21a6229629362cd8a3ce5c4310284b1622c21a62295f570bc40a12a595b3168b121e89c41622c21a5ab88be75597775b4952f076a2c54cdc31e01544ff0658055086c21a539988a9728a863c084fe5e18b0a25b8b3249b928e4cd926677a88be54b979a40b9d465e39d7670ba2d23ef977d54bcf025e1926e4a3933622f995a8c58f3a5dd977231184fa055952d656ce8e3a89fde5e3533717686364cd44ff2a184fe9aa896e58644ff49b928e7f08e8e6f68c4617c8f022a184fe5868c5a581588b08694e6972988a573591b1498055622c1de17c8a862c2988a6569bda7f08c463a3a08258d902e3ff8d0e1a28b3649a926e481a17e6f5a68e0338886254898e23888da27a889a646595b2c29b6d622ca862c2a5a63a38ea2820962513fc4fe18da5294cde2ee5dc52ef114816141fde560fc44f32639c29086d07e57394e641f9336086960e4bb84ee22f860e7f78e8e3ec8efe2a18b0a582961a25b8b3295b90d649b86e2581928e13c52ef22f860e7519fde3a38efe7558a862c298e64bb8b3687190d649b86e2619928e62084fe13ccf3a31184f14cdc21a8208e8e58384ee2a18b0a5828b363bf926e4a38f42180a04a58152ef2a18b0a6398f9a2cd926a66c8fd63499fe141fd4e60868a8622f92ee41f9d564cd8efe2c295e674a95dd4cdc8be1839fde3a39d467558a862c29d3e499926e77a928e3bfa57e8608f423ce86e21808c4662244f31839fde3b38ef291f82da54b8a3e0f9803200d84f20c88d473518ba141fcb0a95f96963bf8a862c2925a2cc926e4a3926a481926677a88be74ca48a2818e8e3bb8f423ce85da31193365fb9802316a1c613b86e241f53373bf8a862c2925a2cc926677a9d421b88efe2a18b0a4968b3249b928e49a8e8e3bb8f423ce85da1808c4613b907f3a399b278c815654b995a3e6933641f552f54b82da795e4a60435e3322fa41a58e83f20b8854690e816174cc8be3bc9fde28187761dc879e2f98bda2348e522b6a4914bbc21a820a40a4bb88be7558a862c28b3695f926677aa1821b895de3bf8a863a38b0a2cd926e4a38f3a3118f4295f88be755860e180988b59084ee0c4a57215185c14bbc21a8208ece3bc8e8e9028a9e6e787c22038a862c28b3649a926e66c928e3bfa57e3d08f3a4bb9ec65f98f9a3f58baa7f852ef5768efe2c28a862cd926677a88be75086021b893ae58f84fe1429c363e7e69e1b0421b3e792ee08698f662c8a862c2896e183978e22f8f2e75598d6435987213f8efe3eca56e1b8a23674c9889086cf9e4bb95ce2c28a862cd926e4a392663bf89be586a3c2795821a088a37d4bbd2ee83d88be75596a96fde57e5a552ef78c8f9e2a18b0a95f969618392ee6fd981e602902e7bf9d756fdcb0a2a18b364999dea95f8efe75086e282552ef4bb9bf68085e332a18b0a3e788be755925a2cc926e4a38efe7a09e321768f423a39e8a5ae5e3322f9d568639e3240ba565863ca862c2925a2cc926677a8efe75086e288d96b97a0cefe3899bf67a0525b25b969d3e7d25a3e761833bfa4128ee9d423ec981d84fc706883525b49688be755a0f6589611712da35e12c60f72c2a57e5b360d72569735825e2365b75d57183989f1c39f5a183870e79a525b2c28a862cd860e7558d1a13ea096835979a40ba12a358989e5df8e8e3ec9259835d26a66c926677a8b0a3a8a3ba3e68eae1b89d527d6866a5df60972c28a862cd926677a880e808a0961b8870e1dba4123e58fb298d98e5825c4fa183877e40b9635812ccaa80fc2da95c60232c28a862cd926a66c926677a8ea26f7a3ba3e68eae1ea9d5219a9fe1755dd56346871a13e860e2c29f5a1df902e4bba57e6075d5713b8b0a1838d1a755a536183876e40b9f5a95f96dd755cb0a2a18b362038ea26f79d561ea9fe349b928e49a99b24999dea3bf8f9a3ab8f423ce900a1b386022ffa5997d6c51a1ae84361535e6b14686ba153813a020816178cd8024bbcea278c4f9f3bf8f9d3e8c71241f4f9f2c28a862cd926677a926e20392ee58396aa4ea93b2)) (q (packedGroup 6 0x17c9c7e65e8b1217c8a9631387a227c8222213a3a647a8e8e4819fea34388d503bc2e671f865e0768a965bb87ee54f95363bfa29268c870a7a0a0229609cc672c928e06b858e4809fc23d28c0a27a80ee34488d51fbc7a27118e8e7fa8efe343a1ba48288d50b9cf2e370904622fa4de1fb85da18085f265d8b122e49ace550953a65c9a323488ea2758851a1b882e61534b931768dc23cb9f6e1e88cc28109e1a0b68f360889ddd1fbca965bb8b121fb9ace3488ea22e447ef73f96fd00bdc8a00b860217c8eae1fb49f32c48a9627c92225a69e2672c4eaf3ef85da22f9bb29379aca53e902a3ab82228fb9e193abc8be3ef9bb29378eae8fbc7a265ee29268c54fb65e9a424cec51a15386c60b682e24b14eaf40a8ff67778d6290647ef00b85f218085da72287ee550953a65c9a32146854e1c782e51fbdc8a22f9bb200b85da18085f23ab997606f81c25bf8efe1e88b1226f865e0768a963a88f9a27b922248b8c6e48a9cb248d920e4c4933a1b8878a1fb8f3a3f6881a59c86ce2349f5a46888a253e90696b2e29268e4eaf19799763ab96fd65dd9768fb9a3900bdc8a22f9bb22a5802e5bba4ea6b2902a3bfa16a3a38f424c3928e72c9e821b8a0ee68c64eb2c487a293a8e8e85a902a5bd64eb2a589ee31b9312882402f00b9c89932c6128fbc312724402f22f9bb25bf96ee3a8802e3e6a42668c851a59c871e98c402f2a5802d6ecca9a99b9bb1722e3ee54b85fe0768efe88b93467f8964212f8e8e59b82da722855a5a5850680851bf46f87558c7cefe430521f366a63a487921a43e9356738c25e2b8a42951fc98a1fd8aaa51f9ce1031ca963d093124c78c6e03189ee8c7822d930ca964a3a17e3d2822e31180ce73864bf8e8a4a746e87517f8c5fe2a58efe1be9fe1925c14a4ca647f0598d8e7fe603f136a03d915c4da8ef643b3a8a1f1908c4da311a03d8ffcd223f563fb48f90e98fbc1da8b196bd8f8cd627fa63cb3c085e63d063c722697c58f0de828e8c5fe4a3a17e45d9bda7f094aa30e85861638e6e06ba3a18efc31219c63a3145a08e244639f00282560a7638b146a6318dfcea23f663770b6854d68fc70a68f635f3bca1618cfd076449631717f81da2a58efe1be8f9a4039cb24d4935a4c390d24458f4230e822a3a8a2bd8c2cefe2a59cb24c38f423a3a3077bf8ff972ce05677a9cb1491cfb24919bb56a4c7061be9a918bbc5fe73a400b0a480098b3c4320ce62b72e08b8e32d5b632e68b961e69b618a0cb822e38cb1894c94e3868941893c3be00f400b0a6800988dc7a25b0408b022a4bd7dbcc4e7db61eb1f587d239a807e2f683f1876c7a20369ddd492d1fe49261cf316a0f5860dd8a1f460f73bf8fb21c1a2d9661cfbe1dd875e956a169002d5f6002977666187321c4a0978008d19808e5821c285857f8cf424c3a05677aa22a8bf5c8b0c482da19ca5720338c467225fdf21d8cc17ddc2da15759876618e8e7069f757e2cb7a2df8fc97ddd9863a388be7dd800a3ff8776743400b00297617ddd9863a388be7bfca06820a04a9225efb3bfa412314a609661c29a6615bb32a6a1628e89bbd5fac8625fa87d91ffc7fe417598700288be661976278887766ec48d72358ac62385bfb1c1870a68859870029efa1cc82560868dc23cb9bfa18d8eee902998633087767e45efb00288be78897617bddfc293da4b17b2cc4e7dd5e233bb9d0d6fed85654b9abd667dc361ae46a70928fa61a94cef33b8be62c08fc635d485f217a375610ca7a8884cef2f98cee35d47b701c8bce1ed88ca4439f994cdca4228f85ce71693355f5c0aa0424b933bf8f9a62247670ac8559002c29a002403f2fc8442839402f3bf9c21002c00a7f78b1a3f3873209588be0868d221d997d6176877618d87727b29f967ad8d822e4860e1139f4e7889e52156806a00b865e1b391a281b82c60db9bfa57d402f14e803e00b810a77d836e5ed99523c0a0955f5c7661cc82560868d220029fde3f388be7f897d61579efa7e59ef63a88f326109f8a18083c26675efb1118d815f5c7321df855e7be9f965f59ef57becfce3cb8d822fa82da35da70a2e18b627be871a83d57d73a898421809e9666747671cc82560868d22002a6027f78fce22f8f2e3a38e9e1d985da1dd86361dca33e7ac9f8a3759c091d9cf2e0028fce22f9fde3a78e8e1cc82560868d222c69fe27bda1da1d99f5e5f59d5680857d73cb88be3f38e9e3a397d57b2cea25d25e4f10b92c5787cbee021a0f93a7cb927bf400b0a689de7f7873209588be0868d227f8a1ce0029e1e7d09eca19787727ac860e69c9e4e01a86ce468a06e43182c682981d20db8e9e6fedbfa5ab5ecb1cc82560868d227f888be7f7a1ce0029f423cb875e7d786367b2a0826618cc27e25ecb150a1827b2400b3f3a04a35d8cea33b8d82273800a2c05a731529a71873dfe21cc82560868d227f78b1a22f9d0e3a3a1ea7bd97d6951a5521d99f5e808e0221c297f5808c4e680857d7) (packedGroup 6 0x6ea934e5ab8c6e18589ee3a3855e5a182da59685fa87352d307e810618aa025238dbb65b441e7079927a23897625d2975a2c68ea265d527b00296f1079c00a00b821666796f2238970e2ad9762504941a5d28b1a3bf8f9a54e8a7a3a8934e4d493564d6953631b9d524a3921a44589ee27d82420918f3a1e7806e23181c631190be4ae905a5ce81e61fc816e8d348e3002802e3cb96f222f996e2a9a1626d994fa1f08bee3a381b23b397625058b1a3bf86fa54e9c324d4935e1b2917647196d25a19c72052805623881f603d96ae80987fe49e85e607a858e69ca6be59692d21d4599f002802e20396f253e97622a38b1a1bea3ba4d38c6e90e974954fcb1a84b54fb22f92472a9a66e71e521307e861608f520f3ba8eca2e84a173a38d0e7fa483f2a38b121e889ee3cc883d284c4ea7aa4a0b29ea1fd00bc00a8e7921200b8a1257b889a53e8efe1be920e579a28657e895e36690164d5921a8328a1667095f22c4922a5779a3257c8b122578d9a3bf90164d5921a8328a0a4d4928e4d392062268f423a39fea48bcd0e236520f1be8efe57b920e57e8d9a926a1d1483d5ee2558a8e226902a91095f226f8b121e8922a5778fbe85a8e8e27b8ff648b8d0e48388cd48ac24a4914a1353e802e48a95fa28495de3ef88be3bf86fa67095f229e999e5799a424c3953e17685e617e95da574851a9b886c651f9cee3118e8e3ce553f1fd898a2aa95f229e8f423d28e8e311953e7fa5a433bf9dea726a47e405599f6679a33179a29257659c391094f9667cefe86e928e5759e8272e95d9284c24a3bf8fb26ed934e4d491ee89292e22848a26059a44257c97c62259ff25798c4e25ca25d48ad4fa00b88be8a1902a26495e690f8b4e2a386fa57c8a3a26f8b121e8999e577a16a8608e8e7d489ee48a9e821c795d9667cefe09292e24918166670521300292128e754fb00b94fa580597b2aa898a2d347ef39a87ee1f6531327b922e31b8cc64c4a1c9622cc523cf4d0734188b953fe02e2c054fb53e8b1a484802e53f95f23a8988a57e99773489535622cea229e93762aa8b1a2688efe54e934e4d495d631b928e27b8f423ce879e1798c46576887e055814a0808f9d54fd47e2f9887d53fd4fa484802e62295ee22694fe57e8d222c69c1e54d54ff1f0937e4dd8aaa2c68b1e3708efe1be8f9a54e94fe4d4935e577928e45d91c6706a35e3a38ece54f588b53e802e4848f2e262a43e41187c24df93762aa8b1a2c78dc23bf86fa3e6953a4d393524d799b24a391764719c1a8d78e8e3b3a12e577953f575814a23895da17981ea6fb858e1d49c123cf553b1bea3b954dc6fa75854ff24e932e707a12d53ecb1a484802e53e9bc257c95e61e88ea21bea3ba47789ed53ec8be6ec521300b95e13abc0ce48740c73139bd900bc02e72288be03192123ab521f2aa87f62628881484cfbe17f81da3bf86fa7f89cb68c28e8e4c390d285a8ffa7238c3a2d28c460339d913abc0c600b8eae722520b1c7a38947ac2da196515b0bb84513e7c7964564eaf17f81da3bfa22e7f88e8e8208d120b98eae0b6855a141a0225ae93aa8c54eaf5a4939a8c542e714682e5344d6563a89665238c51a080932a01587fe3c98ba2106a031031c8e272280c63ef802e17f81da2a588be3bf86fa4d19fe272d9bae8c28e8e4c3920252a8ffa86e9c8e343970a37a89ea23548e372280c600b81da22f9bb23bf9fe272d8e8e4c390d24809fea85a9c8e30e8d0e40a974e5c48b121e8883a23840ef40aa635031c02e03b81da2a588be6ec80c63bf9cb64c390d27238c3a5d596ba5c689be7a0884f20891fd031c0c67f840ef00b80ee72247ef2f9845103bc51a7f88e8e031a22e0b99665031c8be6ec8ea2500a31500bc02e72280c603b85da18085f21fb89f22134b933ef86c2800842235f484f3708aaa3cb904665d8b4e254898a2c48efe5bf96ea3488f9a48447ef03b85f200b9c8a1f087ee5a640ef031802e7228a9621380ee3bf880e0768a964f493ca5bb89be2e4928e85fa4c247f8f4a08a822e5ba87f23149062257816a4874b937a089f38a4969903bcefe3708aaa3cb90462d389525bb80ee5bf40c700b9c8a22f80c6176860217c89f23efa28653e49f318085f217689f22aa81da2a588be65d89be2c48b926929a426538ea22688caa13aa3e61f9887e8139e1e1574b93176851a22f8b9215349f32aa88be1f0a40a706a35e6e78e8e3b387ee6929a4265394fe2c689a232a9c3613a850a3958d0e75886e23e740c700b9c8a21380c68a196f50b9c61215540c75bb8b1226f8aaa0768a960b98efe0319aee69289a27a0928e85f89f247f40c72aa81da3a88f9a031a4262689a410b9c8be146967205582e52e4c0820b940c726f8a960318f421f9a50927cc7e63d2822e311a261213c02e7228a967068e8e2138efe3d0928e7a09699213c7c21fbc8be14682e71c7999d03bcb123488ea23d0988a4c4920672f402f22f9c8a6ec802e0b980ee17c9aca))) (q (q (packedGroup 6 0x5aa9fea66189be8a692363638d9a1f996a623c88ea24f62d703e8f2e1decb2a84a904295140fb0a480fa1dea59a2c295e9873c79e8735ef30b6845113fc18a13f477b07680fa6fc8976927877a7bc92656fce2c65b1477b18381da03e8a862cf926649b9cb24a386e28b59bf218784e60c485c23bf8f3a311a57215187798b5c1da03e8e8e956a5aa2c1860e157877a1879e971808efe8b5477b9569e9503ec29203e8b0e1dea59b95f95dd1deca8603e9c8a499877a7bcc2c272c477b03e860e0768a86722926e4a38f2e2ca8fce41090f218786023149bf27bc8ea23308c3e96a40fb0a480fa1dea42b97295d91dec0fa0a495de580a57e2c1832257c40fb1de80f97a5c2921cc9e9503ec1da3469e1e07680fa96a83233bb832103ec1da7ec926e4a39bf203e461f8b1964103ec202056814e2a18efe8b18f3a4f193be5908c46313805618780fa5b0477b1de9e1f0768a863bf82c23429cb278747c72b39fd91dece8e076877a346832328187c68588a4228f860e15582be1578322174876e909c8f63ff43231e4a4268b9815e0c864271e48ffa9098d720c8c32281d4d1b8b196dd1dec1da96a9fb2499a0569668d1a3e58fba1c69fb24999dea080860e3a381da155855e0af815a053815e109a42a1de84e63ff8d6a0bd642b8b1a42a36693c65b28d8e015819612c4d1b076a5aa3a38d1996ae2c65b34d1b0a487327ec9266815a59a3fe8d7234665a70cb84b5966e48e5b7629b3438dee3cca29a27a88f21a29ee9888cb0e2a189be8889bde48d806e2ec8c062048c621eca587474929d467d19e44659cb05799c995ec9ce1f88a0560ec732095821a60e655b1839d0d82dc2ee82d614322a897e93b50f31c6a141247d0f2815921a499a6b224765532c88db276654ff9bf94fd766cba280b9d996c3ceee7bf8ffd6bdcc762215a5b6bd99926c39a5a2c29c0d14cc53206e61ab29381f686a65430be8d8e12b65337f5826d94bcc4637b652b314a2b9763c71e76365178b19a89942cbe683e64f75399ad993ace8e8f264d7018a4c32f09f9992dc0ce0fb649f74f8009926c97a2cf643b3a3a43973fd30e73f931d91fe0da82b5c7746b912927fdc7627f483f25b883d91dc7ea9bd9266485a4b5665c00a66562db3639c431c79c41829e4f24705b6f3bf9dda3d28aca6db5ddb3bfa2d972dc1c6776a0a5213c5fe0768a8e3bf9cb61be9fda4c390d28bf8ad23d28c3a21390ed90ecd5e7fa64279149fca3fe641b2a191b24709cff77aa15673f63ef4409f998f9c7ae8e05cdb1308c5273663a732a90518e7c356438639397297bd8e2cf4a37590158c9c2be0ae86b98c8ceee3fe631765898298c2c7ea2558841282cefe28262ab2ca80098a1c4b289fc0ba0ce62632f98be227e5b230b6a6816c0c89a9275afb6be897a2589b216bedb0225a9af9864cb0e86461ff8b19a85874ca7a8c951bf3a891bd873cb1a91d5c232a39c21872c6ca59b61bb2a3a4d5853c3f612b61038228405823e5ca6005eab5d5971a1e8973173fe60690452f75d8a5ca5ae52f349592f13a4ceb64bd8c61145c93a2a19c8a49f91c649b928e499916e8158f0217986f207a917a7329fbe1638f4a1d4826a3a482420268c0a0d68516823830524edcfe2a19c8a49a99b2499918e8158b0e09286ea1b289396ebc1a606b9ea924ecfa684b893a64f86a2099869e3f78e9233581e20499bae14460c7681a12d82ac4161b1604f00295e97dbcbce82950f743d82617aae32264f5e272a186fa3bf81da72d8d0a787d2668539fd9786ca8672258432c598411efc7be65b5db32918b01764cb1684b5d6317f908573fc5e64725ce71b28fa67398fd9731e0aa722517b3c081ea161917a85591167315cef2b39fbd732e3ca4c3931e815a156731e14e7ef5c8b2c38b3571fd1ae4445c472c38a869755c330f58cc16f0e27e4c85baf84084016bbcf0217986f207a858e3d2875270482696b3cdba394522b130875546fc97248a4df346f8df16b2c95a8e4402f2a185e696a400b00b82960025a831c2a615699e13e6a05a4317e85e658f5a331e8999d48acb121e88c4e48a59c31909f75667ca7a2c489ed1ffc1f61ff59771e89a6554dc1069ab54fb3a3a2054cecf268d5533710d92c54c4cd6259c527b2f987d148aca8e4c441e707e862a08f400b00b800a079927a8ac974a26f8b124cd8ab648a96d24ce85e617e96ae4b496594ced74a29e89be3bf8f2e54d8f423d28e8e3119fea85a868a8a490525ab8e3207a9e8221f87e647f522b1be8efe6ed922a4b89baa4d7889622681665ab91c65cea47a4b4975a59684c28aa5337079927a00ba2b25d28b1222f970e1e894fa5b48fbe937933617685e617e96ae4ce96594cddc723efa2b25d28a7a26f8efe06c95363d08f4a86e8e8e316975a7fa965a35886424cd9cca03fa44954dd28e7a0a2925ab53373bf941e1909cca76c9fa24cd96ae07a9e8247f928e831533719081fa146823e15380824cd54fb29e9bb6) (packedGroup 6 0x1be8efe2a1926649a926e8159dea31b928e9049bb63d08f3a2b885fa09881e26168c4e5b547df45e99921f28e926618d5e1be8efe2a186168a48c4a3a38ffa157815e3e58afe403935a056a1562cf895223ea0762fd92d21f74c4b08086fa3bf8a863128b367ec8b3e2b38aca254900e66d93524d6928e4458f4209985fa05990be2038962916973650188aa894880693150bf5c292d25954c4b1be8efe08588be2a1926649a926e8159dea31b928e9049bb64058f423ce8ae23ea8fae17e8bfe09881e26168c4a5b392ea611878601b81c642f93ba495585b08599664ba984601b8bb261659676a792d2659588b17e9889664c7ca661999245e57e31858db2881851a5f859932a18efe1bea1c634686fa4999dea9049bb63e596de36cc51a83f4d1b7ec97551f2d9863a4917a346a2b28788e8e1ef8db1079c616080996e1f287922a9851a053815e153a0760ac81e536cca863bf86fa8718db25c6a49a5da4db32a18efe1bea1c6499926e77a928e6ed8f423ce85fa36c8c4e5da4db36a9a4ca6644d1b3a4a2b23a4917a661996e1e787928788bee3a38aa607e8a863bf86fa8719bf27268b362cf8ace2b28952258900e51097464d688aa36c911609981663468ece90d5c9b2a18efe871926649ba05677a9c9a4a391ee90490160598f422b88d8e1768262346823e28980ce21089625d15bf32a18efe1bea1c61ef97196c2d26677a95396bbdaee5b841e70798055545e13e54541e703c81e56bbc97a5bd5a8f18a8699696cd5e26688f9689e13e6a359ff4999dea84f59df3a38ea28789a8d45ec0fa18751230af9a25439c0f680947670af8765251c8aa2514e9303e8256145cb2a0a7402f3a485e62a181ea1bca1661d4802e1458f0213091222cd8b3e2b38dea4399fbd448cf0207a926649ba05645b928e92c826a1638f4a1b6809a30291224684e932a19cca17986f245e8e6e07aa1661d485163c099de2cd9fb22cf8ace2b09fbe43b928e45d91fe3d2858e2068bae301835a3a459df499926e815916e4a39aed661e5ca60e591b3e9989b2c39c8a4578fdd616c7b207191db43291d9611cb0627b583b0579669605cb2a1be90523fd88f223aa0862919d4a74ea5f65ac896a5a957fb5a599625aa47e327387e265b52fb1f9a3ae934461f0579671171c106809421b972969903ecb2a09587320a480fa370821a18795ea5fe85c64be57fb187829290a52fb18782924be96022c3a5994bec29218786d690a461f03e829218781da2ca87320958dc20869bf22ca87320958dc20869d564be54ff7d69e694bee5ca5a8461f03e861e677861e03e902e7798fbe7874d8b9729695187cb2a0a4873209580fa370821a18794fe3624eb732a887d362c1da9728efe3708a862ca92f64eb93b67228f9a87192fa49986e23ada0564859dea362900a13b96a63638c3e053815a738a30e25887ea58fa34e18d816612d84b20c68316108991a89054ff0a480fa18786d71c3860e93286d5187c1da8b1a5ca5a58b2a1cc8256370821a1874d1b22a98991dec3121de85c1187c1da8b18efe3708a863469c8a871926e1b8928e13b92fa96a93be4f181da2a1860e30f96c28c3861e0c485c21dea1629008a3e82c52fb2a19c8a49b928e49a8c6e4998ea23ce8f42180a221362c9ce2c888aa2618db253f4d572c8a2311b5c51a7d6854e155815a67f45c767780f90c8cb2222a898636c9fe63558d4276640fb1b580fa0a4a5ca5fe8efe2ca983a2a18f2e171832284a98466589815171c60e2ca90426168b0e871a57e1b885c660546d703e9d362ca80fa3cb86d63f390424c19d591b5c0fa1b597691dece8e1518d891b5c1da8b1a12a5b544e78218ff903ec2923cb8b2a03e84e61b58fce410a54690a46d703e82921398f2e1dea08e1c4a0028e444e72a1a2d61b584e62c39c8a499926a49b9dea66c928e4bea2023cb8b2a3f390423a39efe82089ba7de99c92dac6e29b444e78b58b2a1398b6a3bb92f52dac4e61b5a2d603e8f2e2ca9d0e7bfa0821dd86367fa89ba6c28cc27b29a59139c6d68b580fa2da8a862ca8efe3ada5ca4bd9fb25a88fbe661926649b9b4a72c928e18086e23ce963e1b08c461399d2d2dace8e8b580fa0a487322ca92f685a876e82546d78b58a863cb8b2a1b58fce722904249b928e4be8c3e7dea29a7f08b698a6ce8e28188f623b99c97dec97a738e5ca5a759cb7ca8fd27de52fb2a19c8a49b928e49a99b24999dea2c3a2023a88eb797296a91b5e2d603e87327388c3e28d86d625e97191b5ca362a18f2e2ca8b3e1b5926e4a39fc26724a373ef8eee8a78a3695e4b6b3bf969e3138f391b5c9de22f865e3a38a0623d88ee7fa90427ca9f7a1b58bba46891aa4be92c23ad8b6a34d5ce38b581da8a6897a25aa5ca5aa969e5a99fb2850a00a4998d8e059a05677a9ce18a6e2d603e82921cc8a862cf926649b928e8a69fc272c86e282599c98a6e2d603e8e8e2a18b3e49c92da49ba17e49981da2ca8efe97292f6)) (q (packedGroup 6 0x187cb3a7ec8801079c6d607882925f899fe0798d1a49d861e1be8a026899faa60e5a273e68b0e5aa974e5cd8f126fba6f2059a00a5c25a17911996567fc1e667f92765bf976a4c696b967fd2763e68b0e280861e4c28ade92e96b27ea974d079d76e0799a155f8d7e2078976e1b597e2346d27634657e31b599fe07e81e63c7863286c41e707997e167fc6d60a481e26858aba280815e59c9c72192912267f5a172c396b67eaa69a2a097521ef9715346ca023464267099826a2b8a00d346da164998d19685e4465ae59ff053815a59a8f1267f899a32895ca3e7805603d888d67fc6fa8718a8229c9709247d26624792168d359df3298f8d667dfb249999938159dea40490162b89a6d661c6fa46c91c28599dea855a60680359674998b39616e1262ce584b3e68fdd5fecfbe99657eb1f19a7d545c9625d4945330f97154c6cf121be8d9a25a90164d6a1564459cee2ce53138559c894bec6c22c0845e1188a46253525b855911675f8ace8bf47c72a281da1c28f129a68d0a1f146d71b582562ca829e514a12a28d81e249697fe6769849496ca8a07682562ca829e84a8a36078925a9a696b5496cace2b28b0669a870a3c49fd9323d2262ac9319172c14e056932a17485ca0caa55d1b5c2562ca829e1b581e23238a02496960257c9faa576525b0788c8e2808a8a49692f77228d19496d2668159dea8799839494ce9a3aa9251461c52a32048fb2fb88f936ad03a189a5652e4cfc636a8b9145ec1da09a4c8f57f976e32396b53baca8a7224e9340ea589323cb0e2a2a6992e4cb2222a898676ca399289ca8673f48cf1c7a5a614d483f17f85fa5eb421b19085c5078ca26086893a078883e0808e928ac81fa1859122233a02603d81022e48b0a95f93c6015814a59b48cf8ac8b922a18b0a2cd926a31b9206499a57e5b388ce25b96c1233c6fa77aa4123e58ada88d88cd2e4d7222c1a57e5b1416b05a8da28e048cf6679d22233483f289821a24e81e220fa2b200b97f920fc6fa2a1802e20f8b0a2cd926677a9cb26ed97e5289c21a03e893a0788e9261688d23efa3d62a18f2e2ca8a262c28b36499926a00b9dea4818c8e45e905285a8ff63ba8d0e2e496b2904897672f4b931b88b9145eca862c28b3649b928e45e8efe58f85fa3d08e8e8f8966945ec6420418caa4bd4c8f2a18b0a2cd926a481925a5aa969e1e89d76285ca162354a2700b96a1234ceee7bf9fe920fde265fc421b08680fa24e81ca0788a863cb8b2a3a4a2b25fa8b0a2cd926677a95164c49a2626f996608081fa1858c8e2be8f962bf8fba3ed883e2ada02601d80f601581364cea2e63ba8a261578bea3ff905291e88d1289c89a490824a5af48d395f9a8920fe2b25fa8b0a65986162a18b364999dea6899312545926e47b926a481a0563cb8b2a699a4de25b9d761e891863a388d6234855e3438ade0208ffe414883e26a8a264bea251289c082059813609981621b8a0b520fcf2e2ca90521e88b0a2a19d7625b8b364999dea4c4951649b91ee49a8c6e8159eea20f8f322899f66097a516383816622d4c8f8ac97ea2c2996618581fa0808a862cd926677a93125458c8e809807645e5967972a57e6854c8f6898a863cb8c8e69957eb6a199626b4531384f9519323cb0a2ca9d763a38ff241493123fe4c773238c75086ce92078985a08653bb0209335086c0fa08652f72ada65e08f52eb3ef9fea38c8ff145ec0f679150bf29085d5312e61e0fa493b03e81e231290be24e91625cc4c7731d8ba142fca8667f90bd312c2562ca80fa0a781e231292f62caa4f62a190be49a99b245e985a6a699de6a18f9a2c3a3fd45eca8642f926e4a3926a66c92064999dea45e92ea25d93ba5faa1e265b8e8e87353bb2c28a8686f4c4b0958b2a03e829e0788c4a4bdd2f66168d6a5b752f72ca92f635aca866c29c89312c0fa07882562ca829e2a190be49b928e49a99b24999dea3128f2e2ca904a2a19a9a6778b0e3e68efe4028fd63ce8d8e59c8d0e35a4c4b03e81e20958b2a0a78c4a61682562ca80fa0a781e24ee585b185871e53f53bb2a190be49a8c6e085917a4ba93ba3e597ea6f798423a887ae7549e2a87d57eb9729a394eecefe2a196727ff86e287152eb9729a4945ee5ca68d4c4b2a18c4a42fdc8a2cd8b0a6b74c4b3cb8b2a412a1e23b38e8e3bc9b662a1926649a926e77a99b24a38c4a6a695162c38f9a3f5850a3bf8d0e3ce967235acc461388e51312caa699b9c7249b928e3cb8b2a412a1e23b38e8e3bc9b6665b8a863bf8f423ce85da31191221429672138814a39780565fa81f608f480325a97351f7c9d284e47cb07685fe73042632c38fdd078d9921f28e9245e998603e87de3cb8b2a41486fa3bf8a86185a2920788e8e3fc8ffe155815e1578f962bf8d6a0af900e4d6815a23ca15644582f62cd9fb22cf92d22b39afa0998166250940e200a2e5078c6fa3bf88be2a181e22cd9fb22b2900e4d4928e3d085fa5d3965692692d25c241e3) (packedGroup 6 0x59829657c85e21d4858e16184be0be85065a0840a1b184ae33d8fc281296568a883565d3822e40da1de2a49709812c6460b68c820f960235b39f5b482968179cde725d49ecb408a28d736c5fa7365e736ff82868aa962576fc7268005d2f260894566ecf1e76f52f70ed81110a3d6aa1b9a4ce4d791c64bd96aa74b95f26ea828e58952f75aa86e61b2974a2c3973657c92f67de999e1d385e6177975259599ba5c28a8272fcdae2cd59bb12f8cae04183f20b696815cdcb0e2a2a0a674b52f75d296aa176999e470a1567229e1a2a2975219295f124ed75624e96aa1bd9cbd24ed75624e96ce1bb99b924ed74a5d58b0e1cc973624e92f55cdc6fa589a36a6c681665cd861e366896a6d2c922499493b5d2827e7b296266d2893a5d45cbf5d28b0e5aaa4ce4d6a1562ce89766ffdbfe5a05b4b3c78732370904e5d5940e50199ba5b392f607e86328449a3a2f5851a173968230aa032106a1454bdd7563e6974a57c8a8a4bd926677a901236697366c6829d66ed74a2c38f9a95f86ca5899f5a85659875d293165d48fb28098d1e5c899865d389762ce9f5a49959875039406502c61a3fb53172a1a1c26ed52bb8a48d1d3d9d1b2661a14a77a8a0e88a4f63407a28d347d74a80997222c296aa3c48d1e5d38f6257c8a8a07785e21f18b36589926645b9dea161a2d240385065b38f968084f635aaa0265c88b0a09f8f62589a0d625b802e6eaa69a5c297525b38a6e4078ca23ef8ff696b92ba040a509347d6aa5d2a0265c88b0a25d8d1e1788f65347d6aa6d297525d2a0265c889762c28d1e2a28f6757c8f6309f8b3a66e9625347e0265c889763c48b0a502a5ea2cc8f963ec8faa499926a5b39dea48190163659cbe3438d1e3719fea3fd96824c58f623d9840a79c5b4b5d2a0265c889763708f121cc8b0a3cb8a86179905297a9b4a3ec8e8e85a96cd809c15e5a05ecb1be9ec9808c7261af5fe72ab9fcb408a1517d6ddea7d6901173bc72a73b4c233fc8f823e18c228b9422b07785f208a5fbf0c89fb70a0962575bc5e275b5f7b3e4a2d17d9cefe17f9d717d6cd9a1ca9cee5cd551754583224995eeb35c9b897b2c27e5895bff057972123ec99e357902a3fd8ffe6ff8afe23e5e6b2938a327ed5e5b3b78bd23e05a1368492dd791e04a281a16223d8a9e9224ebb2f18eb978ad5f259580da5c245733368571650c8c620a87b13aec9ea53599423ae5e1f27a94d66508eb1779ca4216980c173fc87a84840c30b5833a0308a693a0c71298c45a311c84761684b6321a9cfd1d8cc120d0a0b900ac03a00a8111168c5a27568f5e30883de1d88b6238b84ae3a0843a3cd5db300e802a04247631688f5e0f78236196875a1688f5e30883de1d8a6be21d8b7e32f47631688f5e3088762396a6be2df8cb5766cdce7194f2b3729c653a0cf2a39dce763a08559756c5aa3595d575f580aa09f819d330c23a21e811921bcf7a21b8cc12f2cbca01a9f9915fc06615f80e1752c126805817642c913d74ed12a4509d370c1800e1005d2f178999d748c5e29785cff2f68cbd73bc20a0668279738cf128085ccb06b81c572ec34a0db9e5972cddc620d9f19012c04e00d816100cc04a00c81612fbcbee9225c9b2ac8aae26e571344082a1437cdea20e971115fc57e0a84b2f2a1a5d11bfca863138b2e4378f3909bc24a07a86fe09b5bf32ea8c0a20e8dde3185be72ec89121ec9b9b47491196c2c3d26bec236042467f0d4867d340cd021095af32c987dd6b7da7e6b4ddee6ed5a7f2a18b3d248d21677a892169bc6fa3e690127f5a2fd69acea27f85a672a585fe3d05a4b2ab8b4d68ecaba3e1480b02c839a045443310c8809163cf121635a373ef8ff5249c4e21428e51248c9262488a229135a274999dea6ed926e3bf81de1bda3a167fc8361ec599f1b9a21d611cea287d583b8579bcd099c6fa09957e307e8f1e5f85817802a14212784a217457e318c9c59545c24a3eca2ca2cf426777aa056099531b1c186fa6a2530b3669a95352d01e4894a372c38b39234ca362344d1b29ca5f92e4ca726114a573839be522aca9286647e32c393091efca8e93946d72c69b991a6c7e6288a492253460b13b8e91172c62694d43230929dea8158fb26bc41e707981e21b582920c885ca2c89a1e1f845cb07981e21b582920c8860a3efa2661a685ca1ef48031be8d9a66447bf1b5829207981e20c8869a89b8fbe89987be22a931a20048ab5cd99da5a948035aa86fa366999d1f8c60a2ae8fbe2ba864a3b6815e3fe85563e2855e352852a320a09d1efd6b2676974d182cfbe2ba8a4a2958f1a3c58b026879fca22b86091a6e26e4f596ee29c8b069a6969a3c788010c8cfbe5be943e1ef97422c883221a6975229c8b069a6a29260547bf1ef9266911a2925ad47bf7ec97521ef95169bd97151a6cfbe1f8432322a8fbe2ba8d5e2618b920c88ffa2fba551182d11e3fe45cb18c81fa1c79cba1a685ca140860a687480318c85cb3ef8aea1c785c9)))) (q (q (q (packedGroup 6 0x2a0a2f981cccce2f08d2e81ca725351cd5a35163af46b91418e8cbae20d94d510ac42a6d3639b23b87d577bcfb277b6393855a6b577be41277ba6b58dedc8a283a3b58dcc6e29955efb3ec9ef98d3cd9a54e4adb25a8d9a2b662eb96593597c7cc4e77657df17885e65f748fb0a1829a58288fa5a482967c762433c086f207aa2417c7df1e59a96723c086f207a95d6890dbaa8f05f1f5a3966a408a28e6ea966d72bdf1e08b59d317c81de3c086f672ba4bd23ec8fa5a4548f0a6967123ec296575a32a0a69672523902a8baa24290f968e40a81da2ca800a7f8a2c63a3a16a23e99d1890e32a523a2ea2ca899e89062eb40aa2e9523e34e8ba829a59ca32a076968e5a293468b1948e932966d8d3e32a07690228a4966e8b1968d8cac28658262eb2aba151809ceca80959df3c7862e67762e33c78ca618b8f8d8b5c1de3c09bda8de9bd576ae0fe76a62cb07aa582163626b1bda446178a269677caae40d99dd8afc3228ba625389490e18aac95e3488f9a6128d9a54e932d890e24259e62671b2a219884e2124046253834a725890c00a5a362370828f1e8dc4f4f0ad82b20f9495729d87a225587ea3d3623359e896e59d622b21d89b9888cf1a31c8f8d171ca6617159ff01999fd887c04201482122766203036a2e110cc5a616a843187ec0ce72761cf026a05a05c90b244961c33398e0a35f485f23b885d86ccbda92261ab088805e039619b29a85aa8b361673028c629cfa059856ce4614050a34a18da5319c07604d9c5211e9d5685081610c2e0da4a990a20c28c6617c80e5535c06e535423302b8232042614b185a2cd84ec8621f5810d84ac3aa86b58c706b98c5849cb1e41447db02187da820a0f9181ce2e1815e733029e716d3c07a6d351db01fa519074d1da074610b3608d7e3ee9fa110cc32a10c5cdf7379f0d6a3c1fa6a360ff1be99911f5dc7a1f5593f4d390ea3eca00e64f60d794882a1832c6fa664a26982dc5fe72b60b340ba635825c1fe29a608f1be83221b2a2e96d2cfb24044adb6d2a3952b1ca862588ac69c1921648692664d58b322b2a4112b1ca863bf8ada2b1a56d821cb064c55cc71b29cc61d3599f179999d819ca7a3a88efe97660273eda4516c3ceee281a4266c36023952a6b5678cea26785b8b7f19b897f6caba192823d7efcefa68e41f307c872609e5fbb03f823d7edcee28785f5b3a38b917ccceda3ff8ff2796a10a3e0534707685fe4d15f274a3a1d133eccfa22e5f1f85fa4a574dcab28ca45c30af82b617059ff2ec99fd298cc123379d35294e0da824a05a2d792dd291ca5228e8a62291a5fe0f6885a32e5e730c1a73e3175de33bf90152cbc5fa3168efe2cb5cd7078800970acbd235d5bff2c58ea287e5baf8198b01661ceda605c646947575773596715d4d61600296e5542d50a550574f07d80b55d2c2b60ae84ad5c8c1ee86a570b80a892e22e56ef1c89de116dccba32d8f1e16d56cf5b39fba7c78dc67c856cf7c99f323779f395aadee27908346799568307b8539595df4e3cc9f35589e5261ec55f30eca77954ed21677aa0ca2889009503cefe1bf54072a2a1c5352c71294e41cf07396ee7ed8d1e5d481ce5bb81e235252f31058055347c61e07396ee503940618fa5565aa8d1e4bc95f152ac9762ce512f3c7870e19481fa44b52f34bc974a07396ee0a087c658954034c4933d4bcc1ce0a696ed187c1ce5bb861e352c29a5d2461f1878d1f07382925bb461f5b395f207396ee8099fbe5c8926674f428f3ec824a1c19195073c61e0a381ce5aa86f6347461f18792660a38d4a1b886ee83b96cd4aecd624079b89352d2f20a381ce4ae96ce0c89986589461f4bc828e073974a2ce8b362a18a8a2a0975257c970a3c7863207e8d4a5d3861e25d98165c852f3073974a2c29bfd44eca868fd507b829874d3acca0e93c4cf74bc8eb124ec61a07e8aba153823e17382da0ba9d790a3c1ce24e974e5d58f9a5d28b0e0a3962695f96ce7d696825aa815e9119bee9a6972249981662a08b3a5c2895270aa0d50a3c1ce5d297562c3827e57c8a8a2cd927e4718cf6176828d33dd756073974a2c3827e57c8a8a2cd926677a9bce5aa8cf65d49bb68084cf75d581ce5d28b0e09f95f22a28b364999dea6f396aa082872a49f91c63c785d20c4965617d828f0a396ce1b286ee1d2428f09f95f25d581ce5d28b0e2a28b364999dea6f39f5a5aa41cf073975633d82865898b2a6ea96aa80997220029fe65d441cf33d86ca0a196261ba832246c874a1d384be434828e3e9824a0a595f207685f67f6965628381ce08980ce8ef9681073c2865898cf61ba8fa60a385620a595f254c86ca09290ea46486a269b919633781da7f68f066eb851245a907241e913a07380061004cf70a1962650096ce79c97561be8cf65d48efe54e82964d4935a57ca17e4458a960768c3a8af94a9812c9928f74cf75b39e725d58286589a0225aaa1a24d791c64d4917685f8f1207a8f9a1be940e5019bee) (packedGroup 6 0x10804e06784b640e8b8e010a56636a864e0ce47174ff895a06c93c601380424f587164e2819e2a9944a28d92664e984e2911a0fe8b693b52a9d01e00d804e97b9a351c5c1b24f193fe4f58b262568b0a2ce926677a8aa66879449084d3fe4fc8212512860b2c29501084d3fe4fc895a06c93c62ca87929c08d1e084860a40993d5182cd9a76a93a676f93890a2d43e0a2938a07989950a2c9964ff879a2749ba2512828a4df8a8a3ad93d6722926677a8f9a1c596ee4ed8882182942d3adc79a2749ba20a2937e2a2944a722926677a8aa75bb9bce4ed428b5128b261e4828a56793d64ed8f121bda1c629c8aa6073499706c93c5220cd9a3c49009187c1ca68741b318781b121fcab61e4879621f8882041a2b5187c61e0a6941e0788995267d5ae3a895c5265d38a0a0861f18781b226793d63ad87921e5800a1e98aaa4fc89960a5888287e937d3adddce4e2461f06c93d64ff861e6b7896a50b461f4ff93d626781b23ad865e1e493125128fa61b2a1f63a38ea227e861d4c4c7921e69a5a2a186ee3bf9ade4c5a1c62568b06565a40a5614eb73ad899e268941d3adc29650749fb2a789f926dcea23ad49a31e480361e580422aa89b6268931106cc1b250f4d5f3ec86ee366a211267d3d606c93fe267936a516936e56e957a2a08d5e926536f4f5899e4da946206c899e8a0936a6d0936d519d4b60029589518d3fe06c945a2a1896a6b48b3d516d57657095b62589add4dbcb962e395b64ff8dbe4148d9a7e34d5f4999dea357536b0a1899e50b81b250f938a4f593e62a38c4e51385fe83d499f4da8b1e19789d24db899e6d8544f0a5937d4dbc1b20a1943e4fc8b2a00293894dad3d606c93fe4da957a55c8a866ed935a8559e8a536955d4dad41e4da93fe4f581b250f8a826b49e894dad3f205793a51e9c7a656253130428881465cea25524fcb2a69b9d3adcfda66ca30126dc7921e58aaa2688eb5222ca7275d42134ff8b962e38dc23668dbe26c9f7d06cc1b24f58212210c2824e2421326d821250787060928a8a864a2fe81590fa499935e4ff9fca7ec8b3e222884126dd37e0a481b24f5421306c829a4f541b3084937e0a581b11e9c15e53a41b31e9821251b8fca26d81b26e04fcb1e9821209f828651b4d2b17784c21d14a2b29d91fd276cb1661249b71e994b6084829651347a74ff87a626d89da1e48a2a530a70252b9fb24999dea34a94ba357c6ee7f24d2b00d80520138042407a2d2569948528ac6ea4ff87a6276951695f896a2228b0621049db3e98b0e4e286ea092a11926dc7a6084944e09287e208487a651386ea27695151e9c65e2e58b9a26d865e2e58b9a3f282124ff87921e0a70209f936a51a8fb21bb8a722c189da8e5a5ea95b92665168f0e3c19dea8ef9fca4048ab251c8d9e518901e1ca9f521e887a6519925635792ae34a9f5d276d3fe25a9472222d3fe258895255895ca55f48431e495ae9c095c5084d3fe22289da1bb86ca3e99d6e0848f1e55b931217685f6210824a465832269ba192141932e36694ca0c485ce56d8a022908ca656aa3de3e248434c485f61768fa61b29d6e08486ee3cb87824db94b651d8a8a722a1c6679926649b927e28a8f0e3c18e8e77a91ee85f91c677590127f2874e5298d9e52e84be2108312329a4b54c4c6ee1b28fa673a874a75c94b64708a0e4c4556f274888a3f3865e2c79b61084c036014804e01082125218efa73d55072ab903686749db2e6865e2e5888a26dcfce3f2488b1978b962e689da2228fca530488b276938a1e4a7021bb93fe0a19b7a222935e49fa2d27f289b6541951255c8ab28ef55071e4a7027eca21e2cf49b71e4a7020a19b7a4ff9dce2588b3d222d3fe0a187929c086ee2229dce26d956e7ec926677aa2d27f2950655d872a40795627d589aa536c15e53649b74ff86ee25889b680348431fa8962210600f1e4a7020a19b7a2588b3e4999dea8b493b5210e2fa08b88422ec85f68fc49b70a1821600d80421ca810e26d80da18b9395773c28650749b77749dce40789b5224c1de940a2d1222d17e22491c61e4a7020a19b7a1bb865e2e680522aca3be14e888a54481de178875208b858e0d58eda15694ea0b694c9222c7929c086ee3ec93fe222a00e4d6a1567ec8b3e25a95ad803e2d27f296b1222cab21e4879640795623288b3e22292660339dea403a00e3be822e176922518bc62e88d49db4ff86ea04790fa4d789da7f2cfb28d649db047a0564998a022769b7a7f29fb22cf95b2887d56256b5fcb56f95b64ae94e9276caae2c7811e43e935e09582163ec89da8879fca51257372ab8f85276cefa1bb900d084c21600d8052013804208489da8fd94865cd94b58fdc6ca1ba824a421a192178951148ac5f648a63df3a39d911f7cb1e1f763d73ef9af166dc7a27774fcb3f29af13b8c5fe3bfa1d1267c99e66d41b306c959d2a9cee22a963c32c79a1d678ca866784aa72a989f9276cb1e2ab89d98efcf1e2c9820a27662fb)) (q (packedGroup 6 0x30600f2bf86bd406c24a3ec87064065fbb2bfa5c56ccd0326cc4cf71bb86ca33d5a3b18c8f1e68e5faf19082e203fc0fe0f85fa72f78bf23e25f8f3639c2d7adc94e03e492325a8921409c60e4098eda89e9eb57dfc6460f85f5706684b17a2c6f62a2874a7a29d6d7adc60e4098f1e85497c23b69b8e3e0877e1748ab2796a1297a2caca8295e576fb859205982fa1295e5335181b153fc71e18694fd33dcf9a7d98b0e2a299e6722a1c6499926a3c18f0e77a99b2404984a2ee8cce33d57af76d85e28bc57ab5eb97a9787c14653a5de71c19fc9775c1462c05063835906115ac2ba0af8569763dbbe23ba43d0dfddc6790837e7cd5d777ad9e520db9df575cc096302a645759cfbe1b15ce346084d5719cdfe12b5c430e78c2a89f5be714284a96e8cb522d58da56e0c7961e6893e03e55170f2a09d39ddbfa62d870263649d73ef852a3b28e762754f6b18d8f6a32f4b132c495156dec2ba1425b773ed8ec63fc4a27289a209142cdba03e85096dbcd629a05b633b6a54d6d7cf1e1745b5397f8cbd31ccc724475b432f78cb56cad65e5938d22599466f973a08a19b57b3597897659357af5eb87a25ec50e707d90e5406c93e2508d8e059a5324065b231bda5e96c2cb163e685fe3bf8ea28c4a1d16bec74e46c91c2671ddea855a3795ffc5e66f08f495f7d7a681497fd568d5a25f799c55ffc5f617797fd6bcc6427ee5ad3082872a063597f483a405655caba192a2f5653cdc671957bb371a4315e9d94e5e9a0525ee594f655994e17c997d655c5e2814995514bc0de14b90e1696cbb60df9f990b4cb760b45a333af89d5687cbde0f08cb9659cbde0f08cb5650c34a15f591f15c989396c84cd616db2a9808a7229f985160ecc0a68446837c39ec21a09e7d5fecdce85b515f4578fd55efc6e67c3574b1279e65572dd025da55c76d780f956dc7260634eb33ec86ee1d29d723ac91c156ac8628fa55a317f97de5ef55970d6a0e93cccbfe2eb83863cca131433cc1243355870bf85e2037557f01e83c66be557b23292be4a9a712318508f9618c61198c9ea07345671598662826908d55dcbb60d38c0a318557301d9b0955bce1298f556344691028e354c320d94c1557c092038554f3048e7271d8da5545ca7687c55130999265543cab604199cd540d28e85fa2ad53dc7523e4901153ac6b22c054e32098b7d537cea268c54db23e968a3489679535ce2298f4f671be8f653aec06e3ae54cb2999de5530c0666f954a71ba9515521ca866db53a72c593a52dfc0722df422b2a58229255cb12255547740da1dd51bcbbe650488b2c28889418cbce418546b10e9891268c2962684cc30f78cc12f1cbc6535480b01e8809518c4425684d071139b51051c146341545b6dd80f905acd9e05a477b1848779323e58e32348cf5d288cd515d74a84553ff0779e554e9ca7a891536f07a9ce1274c9d26d8536b2a0a4994d8cf2676353131be9a81418c0721ee43e70f982360fa4dab0cb85d12dfcbce99282a12cbc0861a288f699ca5192a9cbc67874997256973d1f7e6ba57d47a7647992e3a899291c5cb7e8ce41b31369b21067c2da81040fb03e81b2067829a2cb461f3a881cd03ed3d62a981b206780fa00287a503ecaa606c819e00282963f280fa05793f103ec0fa06c819e53d945669a94e103ec99606c819e03e861e1c587de078954d1f7d7fa1e09cd653747833efa5c503bcfbe03b461f1cc861e26547178f0899503ecaa62658fbe03e87de56d40fb2e58b8e36f80fa265819e4ff8d9a1c58f2e8499a1d03ec1b206780fa36a8b962e38dbe1e0829a56d478326587824ff4dab06c819e40c8b2f03e941d2a9c1b2078819d175cefe47f41b34e281b22a985d60a19529175d38a0a08daa2a9938a2c99a1e56f819e2cb946e2a5954e17f85d65448f0241895aa60ea1d1418cb2668795be1e48a063a3983a8f245d7067938a2c99a1e08287228da90626e78a3e14686ba12085d5418cf2e00d8b9a2e08ef6146920a93282f61564eb73a89c0936ac2864e24aa74e282824e28aa62654b2f09f93892a9d3d62a98b2606793fe6879b9e2a7944a4f98b0e44e89622cb86f64e5a4ca4ed4aa78f593d6512819e2a9913a1bd950e48294e12a9daf23e5819e3a88b0e3bf8a862cd913a87d926e1cd9f251e0cd9a1c5419f0678aa64e2419f06787824f5419f0a6819d347c15e35e47831e081b24f1920a4e947834ed81b24f1819e1e0a3c2512478306782966f3935e471935a445935285f86f207a943e4ff87828a5826a2b5824605b93624df8a0207385e229fa2ca1d4a506748822e1fa8356418419f067941d2a9c19e7734a3724899651c5dd6668744b72c29a150a2e0fe499419f0a2819e50f433b1389c41084c4fa3a4419f4fc821250b87160a093f24ff895a2c2985a4fc821250b87164ff895a06c93c64e2903a2c2819e363833a4ed8f121c29fae2b8a56640686524d6937e8559fa50cec95a95da4764f9419f13b81b24f18712) (packedGroup 6 0x3cb8dc22039ce231a4f933e492263288efa7cd838665a9cf65ed51fb0dc9e41189c29a52d94b2636990a13b82925e486267b8877e1c698b68b485ea4d3987666ca51e3fb8e8e64b8b1a99a4627189a2be1c098b5409c29a4099526092829261287063eca1724c65027636992a0a4979240990f262d870247e50275e498761809ee21db870218398b53e4c11a771838259641bb06e9806409829e3e499ea6499fe667cc72e6a09f0d649d92667adfe687c59277f998d13e4d8064098f92604992654a96da421828e17685f65a385068dd966143dc24a43d59273bf952a07685fe430581360481da5be800a87f4f9358589af58c89ae17fa21a58449af5df86ee6ed8f9226b58d31cb98a24629f0d608dd6273596c5604d822002982554ae04e57f55276aa800a6ae50270a6980606e98d2549871a4095527634962a6fe876e63c952a549981268885ea5c8996963cdbaa5ab58ef11b9e65634d62a6129aba6ea87064c6584b7359aaa54b9835601c2960a481ba5e08aba58a9a927c3a1521cb578358a97375d7933b73597254c6df0e1c69a7506ec1ba0a599265d6530b3609a027d051fb17c876d2bdc6d6681811d26bc74a58c85fe573496725989ae7ca41bb6ad91fa06e8af63dfc6fa5e04af706e86d358587065af41bb06e86d258b9f427469d1e5ca800a3df97691b4c1ba1b49ea22bd9f413dfcf9a4b8932e77a832240396da3be8aae3dfa0c14b8cb1a612484f0469dc68b295e106ec1ba77998ed06ec6d27a89f0e4c281ba58b96f67a892e25b58d0e09283223ec993e46c932e464874a1a885da0fd9ef267a88fa5f699f22139cf654f9a0e3be8e8e5cd52e35b5811a0c89dc646c874a0e0965d06ec6d27a89f0e4c2872e58b8aaa2d3997a3439ea27469d1e5bd81ba72194d906ed7565b58fb203e828e092993e14191921a883f6114814a05582b24ca81ba4ce8f9e015a03629a832a12b8efa4b8530b1cb85623739f4a128849a1239e027999e7e026857244da0ce0bf830e1308c1658596be73d95e11b4da966cd86d263b9f0d1b4df423609d161369b367c386d20469dc64c2931a5e0c6ee584531b8b297814c2c6fa8b2870660146d365e930a63c96161b4a25e1bb98d14c2da864c6889a1be9a9a2c68f9a3f7932e70f93096a5df8a70098ef6a598ed7e2db367c39de7779961e3489635779da863489a9963bd8ee1bb98dd6a5c6fa1c19a95700db367c358f363986ee63c5a9b1c186fa6a65b371cb845a11d8472119856279f9f4a7809e66977a0156c4d72e1e897156a1c6fa1c19a85202ddc6790880a7995ab70a691fb7798d0e47e99275b4976258a9c025c94af73609d1a747814a8309f8a2f48b027cd8dd637a9f4a2bd9f2947edb126ad99266cd8b1a0c891f9779dde67d062f7092a3f98bcc46e5aa62db6498d226425de75d897263489759680da025a45a8b60d97920029851680da0234899ed26dcefe3e689b554ecfb28f1934e779530b6a59a8a4c2895e54e5c037009e2f0c8932d41fc07641f4f270d59e2d36acf2636a476f1dba2bf1d7a2bd1dbdee21db9ecd8b5c70a85c62cb59180da5b8530b4c29a898afc7767c362bb9a293517e3c2fa7e3493724d84a58abc4fa40e877d8aac34279043eb0b684f60fa629739496b18a1cf021798f493fac54675946733faa6da48340ff0b684f6984813a0b6861603f85ae15340ff0b6861603f86710f9c4f60b683e503fc0fe9b0492336689216f0c6f698a57ff3c08c5213097fd622c4c217e9bc262262836f08f41898c0868e6625f2c6a2a9717c70a8b2570b3048da52a9c06e2a94af72bd970922ddb8222d5b634079b61653cbaa65357df1cc97dd532cdd27174a4f29394c96fcc3666fc59f71e599f5696c062696546f019946d217c086217610b2a5a2d505ac16e05a52fb2c892f97ccc14a84257231919f31296ca5a5c861cf049a1cd64fc70664f57bb2ff97b9891c5e617f9779223cf9e22362371389c2d887c90a5535cab72a9ca63789f35884c5268e161fb0479fd77f59de54b8c1664b859f72e08b9a67d5eb71e5879a7ad50f71ba90f50c7c20e0c785cd5fecf9a5fe9a6d822c40a82261f73d3850a126a56987cc72e6df9f0d5ebc6f65eb522b4719229661d01e661619f3c7861a3e2616f273a262830613325080f931ecd2231e441b26497410cdc41a1058ba20158f260cd61271229f0154dcab654d611b1bea2bd845c2ea15360f725ba25d83ae1769d360d706c8f1a3c58d4567dc50a1e699f603e40eb31aa64203a5a333ef8f1614a9a317a2c5e27a25a8f3c79a8d37ee3aa37e5f7b1c99ffd07cc19a07c4d2b7de8d2936bcdae7ec60ab2f68cb9829d0b205c609b82a932927de31a27d608b8a19c2d81adf0e1cf9ee137dc4c25964c7b25d8df503bcfce03b88f9148c1da43044130c484e2184a03e81a8c7a32485222e884126f9516b427916947ed32e612508b42291f9814ce8e8ea60430e2a2b9794c40a2c9827a12c84a62908a6636d9e52))) (q (q (packedGroup 6 0x70a880e7c682de7cd9e4272ca5f2055a47204380b243f9e022949e65065c4da7a89e7e0cf91324ac418b0629ea27469d1e0f9a06a065880e0f5865e102a0020e8862a7d041970629ea20f9a06a0a59d1a74783d625988fe1979d1a747840a8009ffe0e886ba3f19f421668cee18a9c2a0659f36055810e72c43e70629ea20cf865e7469d1e0f9880e65e9e1e79f845a3cb8cae7cd86ae9188d8211c9f411abcf2e79f9ea20cf865e11c9f427b2862b0cf9d1a7478cee8309f1a0b78be2189de427d387b615bc9ea78544734ac8de244d906e31a445b7479d1a0f9997a2aa83d60b681b2052a0be22e8b023ef86ae85b8e9e15643e70629d1a74781f20f5e46236094da7d0431f122848e7809f4a373831d0e8de7e34392b211491360e583ca0f1a0ce7999f362449dc50c7c48e11f82077d29e66333954d07cc33e197840a0b681561fb9e7e79081bb7c68bce0b2807243f8f6e8249e020ff84a23379f49062c33e0a5865e06281f22598aaa9329d1e74689667c384da9188d827d081ba32b9f360819f4a80d8c2e91a420737186f65ac41f39329d1a74784da918829606e8aae69281f20e883d60ee83d27999f367909dc6244911a4409a5907ce3267c384da7469d1e9188d827d094f27b881f2780893211a847a4be9e667d28fc23f1856e32096b23719f3507ce32607c92fa3f08fc63208f823e38f1a85141f323fa3260cf8afe22c892e80386c27d284563339e665538dc64619f3506ecd827d0833e5689ee20e883d60ee83d27999f367909dc6244a0d2935418b11c8476119845a7809f4a7999e7e3378e72049a10105fc3be0f083e5004c0fe004920a5a1401305f801203f9d1a0a081ba062967106ec7267c39d1a06e818b138818906ec6f666f418b1c9a32667d9f7a98c8fc214981560609e5105fc01203f817e6c681b905fc0fe004831e06e88fe095865e1c981f2066840a09e9e0279f82069738126055913644fa06e42c817e00080920269dc67998d660429f360b6876a790401303f818a00445c730680a60c143f75659e65062dd1e189829e58a818a1c79f0e8c983f618c8aba844959e8888c8a14d418b58a86260a7818a1d19f0e5cd862a195a4da171924687a9f1a1db9a5e65d9a511dbc6563298f4e936a4464cb876e562a0d667b476f195a4da1718f162978a663298f4e2aea28e71c9af287da4e23978e5226a8d0e70e92e256f805518ac62658a96ae5bc965a07a8f1217790c1189c7127c3962a951870a5ab43f71be876d062c4e25a1401303f83f67a8818a0a7864e58a80127c387466a3862a81a876d004dea2193833e03f831e1029e7e06e88fe197801278084a21259f4a7998cde6668c1274e913646ba0ce5c2a39e3768625004c21606e88fe03f865e049a5ce44d913e43190b205d800200481c6785464f5d68df65bc418b0fd831e10281ba23f865e1c4a5c61df86ba3e5859a059962a06290f21939bee3e4418b0c7920a06e865e0c788fe10287121df86ba166819606282927a881565f59dc6202849e7998356596480b70b852671a459b79f9e0212c84a6049a5ce166913644fa06e42c880a42095f20eb83967cd9dc66969e41202c08e05d43f70c784de0a783f67c3a002202846a24e87461be81fa1db86326d7493b64ba2da1129f41202c31e0fd9ffe2bf840a7c384de79f81ba23f865e7809d6a049a5ce11b913e79990b2026817e48287471be9a3d0fdc31e1029e7e06e88fe197847211d84667809f4a75a9e66049a5ce3048cde2bf809a0fd913668486c605fa0ce141830e4db85da11096a9189df2a771810626e431f7469d1e918930903fc0fe0a180fe0a0831e1ca9f0e5bc86ee5b4431f03f86260c782825bc462709f80fd172c0765f543f733790aa81e84010f9dcb27cd435f25c97250c7d5f65b48fb275b96ad06ed75a26c9f2a713972503fc1ba17280fd0c4c5e273a40ff03f829687786261d1880a0c48aae6778f1e0469dc60c7835e5b080da590435f421811e17685f643a8f8659399b23a38eda54f96650c7d5de57483e6846431303f86261d1880a0a586fa54a98225b69532076824a42190f664f8fb20a39cf643e85da17d84be46486a21418efa4d796620fd831e0d790120c48a423638b4e12b89929da484f07685fe8c7480b877829620299de213480b0a598111d1e1de0a5961620299de0469dc61d195cd202c29626b474758680da581462787c99f263445af1969ee10f9cf1e1869ee248983820d4836a20240ff0a780fe2ae962a1d19a92844a2e27c38ca26cd9ea259686327b88f1e0d49e665a185ae24e40ff5cd80fd067d99666940ff1d1829e63a992a52d94b263686ee883a21a7c3935e17685fa471987608086260c492d262383e67eb80fe71e819d3e4da5e0029a751dbdad60029ae11d1e1f267c98e9189c4be13a874617e9875172c1ba409862613b82921729ea20a687326fe876e8af8f920cf8ca69479f363a3931a63c9aaa6889aa291192222c48a026ac531b) (packedGroup 6 0x808055084c21218ade0202089ba370859b64784ef4cd9e7d084cbde02082b204d89ba26a956e0588dc223f9f4a33381ba7998c2a0e780ba7108cbe1258202084861a015a06a53141bb8e79c765c240ff7719f420049e420188bc203f9ea20dba4d64439112427926213b880e5579e021669f363789b4655d81b9166c36e9359102452859a189df2a37984cd166c0620dba4d6443909e203955e78090fe8248b2a74589522179f1a2df87b62c288c28e5926655b9f4a373a0721669e7e62b812e94392b1166c0620dba4d6443909e203955e78090fe836a39e15bc48279944ef771801203f9e427a8836e7d0a4d644388ca13b9ea20dba4d6440914a0048b2a61e89b913bdea27d09f2a51b9f1a86c9f3639890dd03fdf427908bc27718b2a13b9f2a0dda4d603f90fe444885e02192864989f367939e7e15b880e1439f4a5359e0229498ed15bdf2a2ca89ba26a8dc238888fe7f39f490ddde427719d1a747833e0df834a0dd8e467999ee226c89ba30a886e29387f629a8f5e16a87169af450f3719b3d03fdf1a7ca8b2a7718bc20a89112498850e26e880e03f857d143cdc23918e227cd9f4a20d9b3d13bde427719d1a74789521439f1a02184ee0cf837e0d2837686c8bda21988527999ee27158c2a293905e3d785aa32da2ce13886a913bcbc27718062935910e444909e498856e2f69f3620e8dde6fc8c627998bfe13b456f771a48a20380e203fc09202580fd143de422f09dc620a88c651b8b7e232834a4af9e663ca84ef11b9f4913acbea1119b4d11cce0698f446719e9e01116d4d611b9e02799834e29490fe0a844070e2906e4269b46038955e7d280965d29e010fec4927d243f762b9e7d0f9c8261ec43d701e80aa9a883ce044431f0c7897667e43b311e9e010e8c4ea592431f5ca897a5c0418b7ca9f4239888c606241f32f9a489065c83a20a9f36062e1b27c640ff780846a79940c320383da0e988627cd9e667ca8dde55d4013004829603f818a030a1de0469dc606581f27a8963a0db83820e29e427b895167cd41f30a5a1de0469dc612f84ee07c8e3a38ba43e7ca9a4a0a19f3649e883a7c6831e341837d0c7d7aa663986e4d1997107cc1960a5a1de0469dc61979f4258e81f2799846a119846e1159e027d29e7e0498cce10191424b0831e81d90667c69bbe7d3856e78a431f3709e420df8bc2391a1b234c9f2a2319f1907cc34a0d99e425189f35065c296877811a771865e138840a7a89e7e06581f20db8d0679041f3370a0ae836a09297383fa0ff9e020038b5e337830606ed74a7d2419779f9ea20a5a1de0469dc6370865e7d084524ac82b239a91368249f1a81f914651b9f2a26480fa13383560e0838a7999ee27cd8c2a2f7853e80c40c3030829a14097567a840c37469d1e07c9ea2030a0be065880e65e831e70aa0c206e9f362fa91f90c7e0be3ef8b027e888b906edd1a7478cee8309f1a2f88bea18941970309ea20a5811a77181960db83560e29e427999f362faa1ad065c9660309ea21029e7e19793960c78fbe85a9cce2ba8e7e3419fc606e8bfa06590fd0c7c2960469d1a747a0be70a8cee8309f367c68be272c9f4e6dc856e66040c37a8840a79f82961979f4268d84524ac815644da0ce0c78aaa2d39b2a0309dc65f5810a21d9e0202c83f67cd40c310284527a89d1a74783560e0838a7999ee27cd8c2a2f78cb63d7920a030431f0a5811a7719b2a0d5838a7999f3630aa18907cc40a197844a79f9f424ac913681b844279092aa78541bb79082a22fb9f19065dd1a7478b0223fa0924a1a5ce780814224c9f4a7ca8cde3768da5062c01203f818a0a6819659c80fe004818a06584ea0a1833e1979d1a74781f282f81ba0c79e7e1b08fbe3618c922f98bea51e9f1a790a5f243fa09297383fa7808122944431f13a9ea20cf81ba81a9d1a747a0be0c78bea0f28d8651e8fbe775431f0cf81ba7c39e427469d1e82f84ea0cf865e23e8fce3618c922f88be651e9f4e7c681460a88b0243f86b683c9ec239b86f614341bb7469d1e82f865e0c781ba2fa8d863faa16906ede7e79088fa3f38d862f981b90c7c48a1239e1e264a5a107cc01203f8286062819613a9ea28778dc20cf82961979f420c781f281a83a27908e6a0f183960f29f1a7719e667cd8bbe0259cb279c97ca21398850e8c65e0cf8dc213a831e7d09ea270d805a165a4c10c7df427a89e7e62492b10b7c13678041f37469d1e78788fe0c7419713a9ea2370833e197840a79f8196132914e451a06e82492b20fe83fe7d080062d5844e7e69e41065c40a13a9ea20a1865e065a32681a9ffe0e88fc27d08d5a6f9850a0c583b2801947a9da419713aa1de07c418b00480fe0a6818a0cf82961979d1a747967210284da79f9ea2065a0020b79f4211492b282491461328dce3799caa7d29f2a0e78c1e24da035065c40a0a5865e0659f420b79d1a747a0be1368fbe2c0814a22e997a07c42df7469d1e82f9e7e0cf862a33ba0c2)) (q (packedGroup 6 0x341839e719406f7718dc22fa9d1a7478e0638a9f4a7cd806e20380c27c6808a902a11d030c0662ec955e9909b4501bddc639a89aa7c69cb223f80662ec84064b39fcd011ddc67a89e420db80627469d1e01b9f2a0309f3637a883a2ed9d7279982b603988861e480861a28be62cb87fa1fda0be2e89b76361814a3e7a08239e8045039df367719f2a20e831e5c08e5e2568dba5c140c37a89e42030880e2f49f2a0db80e65ec8c86062a4aa9c281560659f1a1e4a0fa6dd9fc64fa897650941977469d1e2df857e25d8092509942e780a2e6050418b7ca836e03997b232b880e2f48c467469d1e7d29b8237694261aa972a5a2976693b8b0a10f8afe22c9e7e8308c9e9c78ff26dd800e3a381ce15f8a09039c80e0db80623708dfe32a9f4a58e843e79fa71e133800e9d040c37a89f2a790831e86c819637f9f1a7d28bce0dba72615f967643f800e10fa0920fd406f7719ea2790836e0188b2a01b9f362ed80c22039f9a2ed836e018910e444909e498955e6d19e0211c9f49030de422ed9dc67a8836e26e8e067d281f27c69cb26d197124a7406f7909ea22179f1a2f38b2a38a89ba20389520db8062343a7261ed8b7e43f910e2c1a396836a092427926a557920678088da11c88a27d298ae8e7856e79f4023004802201d80e603083be110a24e058a0767d3802a76c9f1a203821678589ea2f1806e07440c301d9f427469d1e79080c20cf818a7cd837a0d39ee279982326f280b208ea149062cb2a79080fe7ca833e2f0a01a7c68072231818a2039625062e01a7c688c601d9e4e79f8cda0c79c523708e167808d327539f4903fc33e01d9d1a74781167cd837a0d39ee279982326f280b208e81128b3885616a8a69030df422ca818a7ca80fe08480c258e84e25ec40c30629f2a203838e7c68bc2030929e44082c9084df367ca9f4201d9e4e79f8cda88c831e13d8e4e714846e0849e0103fc3da80697b27c68dc20e3880e03f418b01d9e4e79f8bc233681167cd818a20388627c6845a0a89f4a4449262143418b0459f3601d9e4e79f89ba3889f4a2ff818a714811278080b26849e65062c0767939e7e0e984f6799816268482dd045ce4688a40e70089f420048b2a7a880e6045833e0629f2a0fe9f360d683867999ee202c957d0fecde68068f367c684362ef88c679f8cda34c92ae4ada09281f85727809c5220383d71ec806e785418b0cf80767469d1e4cd9e7e0629f360d683867999ee202c820708c81122158872866418b336887606989ba26a9c5202c8dc238488fe7809e667d285728eb9709045df427a88b2a0459f2a37980764cd9e7e336818a20382067cd8e622ea859a5ec839a79942077ca9f4280683ce7c688c6593418b2ca81167ca831e398818a0f3964d045dea201d9f429c89f1a2ef933679f8116203887618a9f367808de215ca16644da092799906e45180b26d184ca55f9f4a126a069045df4226e89aa23f83d67809ace37083ce0698e1202c8205039dea20089d1a7479e42039833e0da83720d09ee27cd9e6602c8d6675685a673f80761858115069c07613440e77d09ea2790802200480e620381a67ca8de60e39f1a8068e625a29f427909ea2039880e7ca838e7c6a01a3989f3637984520fe9e0270486aa79984867fd43fb7a89f2a0e39f1a8069f36379972a25683fa2f08cce2ff89026d1438f2318b7d069c80e2f09d16254886221d9f1a7cd80720a887b6378910a4448a728e590ca4b09262499926e3188c6a4a38b5e3008c0634b9236389a1d208781a607140e77d09ea279080e67ca8de603f8e620c740ff2f08c468069f1a0a888c64448b7e41892c22a08b0634e964e0c78ca626d972d039df4279080762ca89ba26a88fe6b38dc28068e127c69f4a0a88cce43f92865c29e6602c92f5008ddc603f80e611094627cd84ee0cf83660e3803e81d9e667b89f4e7c6845614f8786019846a79f9ec27859e020aa812606ba3a2024802113bdf425189f361108082793816279f81363369e0258e8392084d83a79940e703f9dc60049ea2039838a0e09f367b88bde1529a727859f4e1f686627c640e77a89dc67d08b2a0399f3637884ee7ca8e6208488860228a9e67386ab265972913bdf427cd8baa7a88de213b880e18a9e02704991e7999e7e1219f4a6d19182133462b7d09f362ea9ea2378808204d816210d9e7e336859a799849e7d28e526d18bfe26c929a23f90a1166cc0a318926274e44ef7a89f4218aa6a626e40e77a880827719f420399f2a379821213b859a78044ef04d9f2a020816213b82da5ec44ef7ca8e5a32a964e2568dba594421339a81967c688c65c040e77a880827718b2a2179f1a019821220380e6780955e424a09215c84ed039cb2a7718212203885e7c680662ef8786020813655b81627d284363739e7e0399e660e786aa1e680fa71294cd039c2aa3338dce025a39e304911a449912a83692964a4a07a42791463c18d2e4ac80e613286ee50146ab0ac80ba710867b) (packedGroup 6 0x39802a3cd4153336a59e74e40e77d09ea20399f2a37980127908bc222f815279983420589f4a05e9e021249e7e3368d324ab92b6824a06e7e78006930417b379a0ba13399469c441630d08bc23ca92ae4ada0da81ba762000a4c1054df427a880e67ca8de67908bc200488be054849e1219e0279f8cda8188571054df427a880e67ca8de6396812f004815e5a240e77d09ea27908bc200c801222f9d1601d88ee7c680720399f3637883729308b7e41890fe4429112203a0da43292c2498994e9c48d3a34c9f4a3178b163368cd23359e7e8df84924cb933e780924248c95966109e6606a81c602c821604340e779080727d09ea22f09d16311804a79983429308b7e41890fe4448a76836a0924b09d9a7d2812e79f845258e9f9e17183de00380e67b8412f25480ce7458492780809a62e85c60bf8c1621291e648d85821239f0d012c0b20ed81a500cc04a04b803104fe00a36f412f77180fe7ca801222f88f61138d067c6882a04b888659d412f019833e0e79e6602580e2424909683691d21ec8b520c140ff23c8011012df427a8804a7ca8de600a968a3968e6200c9ea282795160cf811603f9e7e64784a2780404b7d080327719ea200488be23b9f1a2ef802a0129f36378838a72c957a67f404b7a89f420129f4a23b9f1a019a09e545833e0e79ee2799809603f9e7e33681161289e0215ca71a2949136424a0ce56141177a8a06a1df967103fc13a33f84261238d4a81a9671039ccda2ef90fe4439112836a09223292c20bf9f9e4ac87ba34d857a15d812e04c8b163e99249012c8ee7c680662ef80820ac88be76692ae4ada0da824a07e8e787b267f9e662039f3630a839e2f7a09e32e815210d898679f80fa15c9e024ac80ba7108496015851e1a04033771801200c9ea2790836e011c8be23c88f67ca9f1a20a8b7d00cdea27d09e4277180620dba4c2440914a189801222f9ea27d09e422f09dc6018836e93091124b09d9a7d29102452910e23290fe429a0928369d1625488ee7c687b220c881600a8032780809215c9e7e1219e6612398ba0bf84c67c38c1616086f228b817205e921a04a891900cde427a89dc60db963a018a4c243fa09283684921279e7e79983e2336809618d83fe0bf967212897bd00ac15e00440233f383c2687996681d880e3cb8eda7c69f4e3ae9e15004c0120088032011802a13a9e4100add1e7468046112803201d81620399f3604f81367939e7e0129f2a00a8e0a0c782d2903a03500acbb67ca9e027d28dd22428cde7f392ce41b802a0cf837a76c82367b8402b2ff954e3189e6620383a600a40e738b8bd27cc404b011844a00c80760588136780813e7939e7e2ca9d1a7478e3a04580fe062a18e26c9f367629d6a7c6846e01c9e663029562816404700c80461138f367cd8d060e69e660f1833e2fa82b27a880762ca9d1a7479336012816279f81367cc9e02370959644aa0da46b91460398e5e33984d6361a06a65f8b8a87d40e73cd9f362faa7220399f1a7d28bb27f3a16623fa759074dea27019e7d011c0320119f2a01d81d2058813604fa23259e895a25d967e91e9689074c0320119f2a7909ea201d8b2a10f814a79f81d27cd8dea0dc8bb60b78ce60dd880e0849f1a1e4868a2f983a279982b630d838e8208ba23b18d750e8c3720df438f0ad80b230d8056351a08239f9e1671ba38601a829e1cc9b690dfcbb630295764a6929e83691020c180027e642130849ea10ddc37237a91da0849f190b7df362ed9ea20dc9f2a7d28e5e0c7880e6d1929a4a7a09244098ae0019f99074c43e79f80767469d1e8069f1a0749f4a37f831e216887a0dd833e0da9bc67b88f5e0b743770c7880e8069f1a2df897608441d301d9d1a7478dda074885a21e82120cf836a0d09ee27999d5a0b7c23229a4213165a5f1074c076065833e0d0811202c9e65065e5f243fa0da8248a628059e6678083b671440477909ea201d8d0e2ca89520119f360dc82124b1816279f81220659f4a381a4aa26e8d82762880e07442132ca80467cd83722548d0e10f9e7e0659f4a381a63e26e9e02203886204981d37c6a5f21ed8b7e43f8b068e5a09249a84024818ce223641970119f362ed8372065880e2189b467c6929e440a5f1065c0467cd8dd60dc89aa47688fe7c69fce71fa5f1011ce2a88a40337469d1e011844a00c808234194622fa833e0e49f368709f4a0629f2a3749f4a79980824cd816279f8136337a21e780418b1128e3a7cc816101bc0926b180e100cc06e7cd837e0629f2a77180461129d1a747804a00c819622180862f98b2e91287fa33aa2e6361419720e83a20c7406f01b8045062de420118b2a38e8376771a18e01b9f360628be27629f4e7c69e162f2a5228e8418b1129d1a747a0be35f406f1129d1a747a0be18140472ca806e01140e7381a4a901bcd060cf8bea020844e0ac9ea27469d1e4cd804a0589e7e04d9f32780806e0398e5e3398d8636d997d039c0824cd844e0588136))))) (q (q (packedGroup 5 0x9e420459e7e8059e0211a9e660d38a61045c01222f994e4ada06e790802a799834e930806a7854033000946200c40a37b0a10e39b99d500cdf427d28002004803277183da7908bc233388be7469d1e0289e7e0459e66304812e780a01668491425aa92c23308f2a34c9f2a370813f21d81a67f7811a3d7974d04bcbc202a9c52069880e21a9f2a7c68f2a01c91d61ec411711a804a7809f2a805a05e3ca40a30f69e422f08cce22f842e58e845e1159e0279996aa30480a27ca8dca3ca890a42892ad028c3da39188767f7a15a194811900cde422f09f4a00080a279f80320188bc211a8465028cbc200a8033799834a894402b11580030289f2a04b9f36045802a00c80127a88dea22f88f63419f1a0cf839a2ec88267998c0a318929a4a7a0da474830600087b104bc196045de427a881167cd83720289f2a00a801222f8189045de42004803200a812e0459e7e7a8813e799834222f88f67c682a22df90fe440880e294914a3d49e020f784a281a84c504fcdfe3078ce60ed8f52127813d045c12e00a80320048dfe3078ce67469d1e23a94ee10f94ea1248dbe045a00a0f78f5104bc0a27ca9ea27d28dda00a8032004812e0659f3606a9e7e33788f63419f1a0cf839a2098bb21669e6506ac0a27d2812e0658e5e00a8bea00c807a0ac9f2a7a88dda6e080127469d1e10e946a0bd97220f19a0e7b881165958fe66eb88ea53a419700a80321138f3504bc0a27ca802a7a8801222f9e4204b9f360dc818b23d81535389f1904bde420289f2a7a89f4a376812e78081521d89e65054c0a27ca9ea2790812e780802a2f49f4a3768032359815207484b20da859e7b841530289b8200a88ce53b412f7a89f4a00a803200488be04b9e660d088f60549f1a79f8b7e2038195054c43e58e848a0f7811504bc0a26e0802a00c80127469d1e0ed8d6630a82b62f4807604d9c524ca885a21e85b629a8d423c88c75028c0fe00adf42028802a3989ea27cd8de204b40e70d684cd028c02a03980320049f427cd88be23b8152028417b2fc8509054cbaa7a88de222f817a799835a302815279f843606283c658e418b10d848e045417b01e9d1a74780b20e68c36044899a25fa035028df1a7d09f367a89d167d2817a799835a0a98bfe33387862ea8de25ee994e20b88124ab92b64b0a0da495906e45590ce0c18f0a3ea8c5e13286f6028a4fe904417b01e9f4202c839a044880e2ea994e4ada07e0f5416302a811100ac032) (packedGroup 4 0x93582a27719f1a0f6812321aa0a900cc02a11b800100ac0020049f4a00c802a13a9dc60489f360549e660d98bfe77188be23c88f67ca9f1a72c8dd22ec908e67f4153000803200a83923414123000946200a41172ed88be23c88f67ca9f1a01c83e500ade4200c801200a9f360459e660d388be23c88f60549f29045c0320489dc604580020e9963a0de9ee202c9571048c01222f9a5a44388ca67f88f67c6402b790811600c80020048e2e00a9e7e048833e0659e665aa834a7718502319875a12e419700c8bd20008e2e7d2801222f846a84a9e02203a01644da07e23d9f1a01c8bce1ec41237d2963a0f683aa7719e66438911a23d91020a89f1900ac00200c8e2e045802a11583da58e81225aa412f81b9f6d048c772140402b7909dc600080321179e02024801223c88f600a9f2a7c69e6620a9941045c0321128001028c3627b8853e0289e1500cdf4a7d08cce000801222f80327cd8bfe371994e4ab92b6824928681f811604b9dc60ef807a0659e7e80598ae3699e0204888fe755419710a8bf22fd9f4e7c6818b8439e1504bc1167d2801222f994e4ada07e4aba0da67f9f1a04b8912799412f0008392110a075045df4a00488be65392ae824a0da)) (q (packedGroup 3 0x7908442054833e00fa0767d39f1a1e1846e7998c0a02841530489e4222f8152771846e7998c0a11083be81d9f1a8939f4e11b9e661189e7e3199e02816911a4748189054c122790844222f846e79981967ca9bf2054929e7b891d20ee99fe81d9f19065c8be23b94c27c641530259bf220e92a6427a1aa785412311b9e660d3846e7998c0a1189e7e3369a120ec403300a800200c8122799412f000846200a41233078e167d09462790846279f8cda054833e0d29dc611e9e024b7913604b81227c6412f01c812d04fccc204f41535189e421189e7e3078e1611e9e0229490fe) (packedGroup 1 0xa33398e0a2f48c1e291894236f40477908032011801100fc0fe00cc02a00080127d080327cd8baa22f846279f82aa3368122))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,67199036),(2,16265550367),(4,67213372),(8,1211263664409383686720060),(10,67230780),(11,8328092872223),(12,67229756),(15,67215932),(17,17614213500937),(18,31327604361),(27,1803975879487656452),(34,28507736741),(40,2208663541534544960649),(48,1025688345957397175817),(49,13237654147853849),(57,20905780863527),(58,2165675696031019017),(59,34020377275),(62,105667),(69,5845688630385080357),(75,67196476),(79,2217814469087649419401),(80,8812546828638351),(81,27702433451),(88,13766481482372),(90,276160193314399659363933700),(94,8636833684343458),(95,4618594341430268476),(103,4475466171046449183),(105,16039733695110),(108,31724493481),(109,14816060118673427),(110,2021525393110224393),(115,108628),(120,31769119),(121,27563704863),(124,31863181509),(129,1050306038854765380963460),(134,27022144150),(138,19257708261908),(140,12735691428484),(152,13378667731272252),(153,55448976910),(155,19661703626254),(162,47407727135),(163,8068555807),(168,39209685029),(179,34006199967),(185,32798240425),(194,132011080019599662562564086046133252),(196,4402521210371609),(199,16520107311697),(200,108295711),(205,78678242767141770455531385930720388),(206,8495814055647886),(215,7895333312963145),(223,3947874893188645),(250,8495399856065672),(260,4348308890278253218),(262,8742315925762126),(268,2051487105161051336359),(301,6676546874911),(313,8918858815087821),(314,31856085641),(316,32400839310),(319,7296518382493316),(322,16662522611874),(325,25811300449),(328,4156230740229657),(331,2001008292719234052),(332,25146764435),(345,2256137342969365),(346,50689699),(348,40025478671),(355,10911423485725718),(358,1034930895610431950887),(360,8706577228194441),(363,2365657580194148415544),(368,25549696675),(369,39478644775),(370,22588497545),(373,14820947538775062),(386,8605126663757),(391,28486988405),(395,33468273311),(403,8459668278001713),(409,8316592448919611),(411,2044410214764047),(412,1215986120856218727958690),(414,6838365628992644),(415,10351223251427879),(421,11052161512006698),(422,13454682218886215),(425,5660923447027979295),(426,8458432923353681),(436,13219145482303),(437,13378666515169851),(447,2183901962205182025),(472,3948284122778127),(473,125091),(478,1777872952894590256737368),(480,34007774893),(489,2328765220006869123102),(495,7588327066953617988),(497,13033553433),(498,4261783720181273),(501,14045668520580),(503,8459669884412440),(504,8602970766874),(511,8670639898833543),(512,28396331237919),(527,3680858732066013753),(528,51216926),(531,8323796581913),(535,61186757),(543,8742244922525337),(544,26267244338743),(546,7984500742729),(547,1097585026463819270525060),(548,3101869151645209),(553,13940306100655626),(554,1551520861901215186039304),(557,4294759441364491396),(564,66431675),(565,22829382801988),(568,13455848296988737),(574,59070588),(583,1667891623627816517250062),(584,28396335963662),(585,1211162225437074199763618),(593,16383207119502),(597,4088545417140809),(615,4548087268424084080),(616,32405557955),(628,33881163450),(629,34020882084),(630,26130206730812),(636,17411846471734),(637,2255887534872885268),(638,32805065412),(639,14872048930948),(644,9023786999646256),(645,5989694817553128004),(649,4265293524270136),(650,7588219380578946070),(653,3876959088057870),(657,8460291593298569),(661,17693851636392),(662,8809446384152196),(664,10505161318092839),(681,4230180149168661),(689,4263985434360846),(694,7778342313486),(701,2255780947870629401),(708,23380213668425),(728,8741766837915785),(730,17618135503423),(740,23380216818244),(753,22280832846357),(776,1211263826925866166349986),(786,1324405614007776996257305),(796,2338007347317143078050),(797,4367979984651125922),(798,6633704478090762800),(800,4494115958587740834),(803,919961765460238958186510396),(816,31329710729),(828,38552525886),(829,1154671861293747291161),(830,16451657373322),(832,17273598334602),(833,62214309),(834,8465531026969),(836,8881052875811368),(838,23380216818196),(839,8882986311862477),(842,2037918284433354281),(849,4367980190405057186),(853,33609588429),(855,3981271624611376),(858,8606200398367),(866,6556816419091487),(874,15899748822678),(875,13041432119),(876,65631927),(892,1044226431068383768624),(894,890947545843248400780271664),(909,4530145099213014178),(925,7894105639665727),(928,25953133741),(932,17143546870960),(939,15489718126601),(940,3419215024387640),(941,4406376354851384),(952,13237930102653465),(954,47277457945),(969,4617537900775753737),(972,12674429056479793),(975,25854794059832),(984,34022482619),(985,22071995302431),(986,4421741429653603001),(991,25005949503),(996,4475466172925504543),(999,7085755747341444),(1000,8636414911406253),(1010,59091651),(1030,1922197485022727650838),(1054,1750639673706313776),(1055,2143431678294022500489),(1058,11581713253936136),(1071,8670293209736358),(1081,27026076295),(1089,4265293525332024),(1096,94371),(1099,17137102843545),(1102,16808985150),(1110,16248578595498),(1111,12428689686976604),(1114,157449),(1118,19662099984910),(1122,13219145481783),(1125,3825926647516031552),(1127,162599),(1135,4406376756714057),(1146,4474338967368845976),(1154,49114797),(1155,8918513877615778),(1156,29039080072),(1159,15489718126728),(1162,15242607155237401),(1163,11697510418520650),(1169,28641955993),(1172,3728498226572526126114),(1174,29493690908185),(1175,14539545317008946),(1184,15067310898341426),(1198,34022482605),(1202,6615302569379005474),(1204,27025822361),(1208,26130206726716),(1210,17418840023739),(1211,4258587777631851652),(1212,1792708966340283141252),(1220,13219151773215),(1221,8328099955259),(1230,15420574973983),(1233,8323793436185),(1240,15899345904790),(1242,47274312265),(1243,7530636319),(1257,4406377427798072),(1262,53565093),(1279,14825281289743897),(1280,51169772120),(1281,8605797743641),(1282,8918789685604002),(1283,4265295674128457),(1299,59082264),(1300,17071072407624),(1301,1125715986284700167117956),(1302,31734471363),(1304,61170341),(1305,7895344335090272),(1309,33483506377),(1311,4187377981426866377),(1313,8329040788536),(1315,59070528),(1321,6676543731231),(1322,24204447889485),(1330,12885122160547343),(1335,11971292707461705),(1337,8459658733853248),(1341,4300061277712432),(1342,25146765941),(1343,33473787575),(1344,28947159208473),(1345,33483506381),(1346,3826243866034473536),(1347,8177095811617433),(1348,47395913230),(1354,8739763477560856),(1355,16255827481),(1357,16589229740697),(1358,2038623142387924506),(1359,13378666917823035),(1367,9293627406422532),(1376,17415879103675),(1382,1750392832942423574),(1383,17140997254809),(1385,17626208497305),(1386,14596634151561),(1389,3501383942355362948),(1393,66422459),(1394,8882977021919793),(1440,8527424342798999),(1459,8390129546748476),(1467,33469329055),(1480,9024618753512098),(1491,4439367835569164935),(1492,7190827283824704),(1493,16518489395249),(1501,7894097436098073),(1504,17072548559968),(1513,4474338759325807144),(1515,8392514756633),(1516,8458290648621608),(1518,3912969837645864),(1520,17419511104190),(1521,14680278365934618),(1525,11565310743172),(1527,8738253811253817),(1528,33468270233),(1530,2328763736210821889561),(1534,1008835473269615378757858329),(1535,2183724109747220009),(1541,17625670345385),(1553,4406446553082428),(1558,17072550654041),(1562,8174891275718697),(1570,4265295665723433),(1574,4406444808253500),(1575,14044726390967),(1585,21043878585877),(1595,17624310511654),(1606,4405481256810555),(1615,55851644447),(1621,17626208529561),(1622,2183829458319077417),(1627,55937177),(1630,34418826953),(1631,4620603775853364386),(1633,34022482601),(1636,55460789279),(1639,11267605260432951),(1642,3100080424628756),(1645,4618591512634364424),(1646,17136700190358),(1648,32794563225),(1649,29536120259134),(1650,9023445001366096),(1652,8323795279897),(1655,17143555255977),(1656,8606200408596),(1661,32397673631),(1663,22279223282185),(1669,6678158274079),(1673,24274232700441),(1676,34022483643),(1677,34426181819),(1678,17625670315673),(1680,12529525097017),(1686,39219120649),(1689,13237654830219801),(1690,4406372993351193),(1691,4405614385837081),(1695,47276409424),(1698,4475466169718980632),(1714,11758256690334734),(1716,6838365634503812),(1719,8328096809531),(1723,8458018991940160),(1725,8495335842613384),(1726,4404721040783408),(1728,11694761639452237),(1730,4406372993366041),(1731,67238613),(1732,8739769926330949),(1736,2201175836273443383),(1737,6893259586958822462),(1740,8917133973089965),(1744,8742248285556901),(1746,51300039739),(1748,1173300048544921586585750),(1749,2183161437763959867),(1750,16243998638673),(1752,17419511123640),(1753,55936665),(1755,8918232677309092),(1758,16662522611883),(1760,62496963),(1762,2365749661827406060194),(1763,34022480065),(1766,166695),(1767,56732355),(1768,25166390020686),(1769,13237654558633497),(1772,30254930120),(1773,51302924859),(1776,13448554223534647),(1777,17074570515112),(1779,51303973431),(1781,19257708261896),(1782,25854790888985),(1783,8606200408644),(1784,39219121701),(1786,15896651830404),(1787,16388996622),(1789,6556813196553247),(1790,7894105623395871),(1791,8606197251132),(1794,4406377165926456),(1795,4265087366884905),(1796,7710687120911),(1797,25012240959),(1798,64078549),(1799,59091573),(1800,2256065243034980920),(1801,4406372996514363),(1803,8386962402663078),(1804,8742248277701297),(1808,16036109568655),(1809,2256065247200976952),(1810,32400839881),(1811,15420841304653),(1812,26887659145),(1814,16929735394966),(1815,7530630175),(1816,4619861871499967529),(1818,3284542999021292676),(1819,46740115),(1820,49099411),(1822,14664681468548),(1824,13273114617108572),(1826,47277458008),(1827,13237654827074073),(1828,25147043494),(1830,17143418954444),(1831,4261783715721736),(1832,7929151747026992),(1833,16248023851068),(1835,812829860432145820680),(1837,3520983056262148),(1838,9019316173556233),(1839,6678160373303),(1840,2291046163693078),(1841,2255218753832252976),(1842,18973426985476),(1843,34006197421),(1845,31758879),(1846,8330240348703),(1847,15487404637244),(1849,2255887531779847728),(1850,4402521210633753),(1851,54357663),(1853,15853174297),(1856,8878023311131185),(1859,32805066936),(1864,9857680237408788),(1866,16383071558791),(1867,16385488820878),(1868,4041780017592286744),(1869,8777841881485974),(1871,47270107673),(1872,13448552071577113),(1873,64057395),(1874,7638342180358),(1876,7516410625003919898),(1879,17618139967661),(1880,4261783857282585),(1881,34006197418),(1882,4331844943832257678),(1883,8392516070937),(1884,1034912703361620644356),(1885,4620283121892386857),(1886,13766487773828),(1888,13767695733380),(1891,34418830029),(1892,13378666919920187),(1894,12814753958238257),(1896,8917963847602824),(1898,7572183876127),(1903,34006194847),(1907,51199584),(1910,4300822433266744),(1912,51302947902),(1915,8328099953723),(1926,47277470305),(1928,34013026488),(1929,8328092859929),(1931,99907103),(1932,48294451),(1937,64084693),(1941,3428939864989262879),(1942,17625668504248),(1946,28364321416),(1952,110128671),(1954,6674529152537),(1957,4265087366877721),(1962,8881057728362565),(1965,62490254),(1969,15418152480287),(1970,34022474427),(1978,17626208508589),(1981,4265288415329817),(1982,2183724109344305193),(1983,32811363020),(1991,2202021704310750264),(1993,14821226855311928),(2005,8388131036419231),(2006,23397530905156),(2009,4300817191958553),(2011,39209683460),(2013,32797448873),(2014,33603541663),(2015,8773026004420744),(2019,6697904906755623),(2025,8777844433973413),(2029,65383065),(2030,27296888493),(2031,9024343201886839),(2034,26266027457595),(2037,19737677166111),(2038,33460399240),(2040,8330642996761),(2041,34022474423),(2056,4265293525315097),(2057,66447031),(2063,31186573993),(2064,6777677203296768521),(2066,33483506383),(2068,8777842680719977),(2073,8606197251128),(2081,8328098120251),(2082,2199312554334330378920),(2083,8598674235423),(2085,595841864647958121852769412),(2086,1182384330036077824388740),(2089,27835418547206),(2092,17419645321901),(2093,8323796328473),(2097,10106520317493819),(2098,7567881297951),(2106,1211226788970686950502562),(2109,3027142944476187890246),(2111,55460790815),(2114,3816035925010854211097),(2117,24742812293),(2118,4474834542623),(2121,8315282064964668),(2124,14320815146638),(2126,7367579016694916),(2127,51302921759),(2128,31998188233),(2131,16378901371947),(2144,9024613790093509),(2148,4404720629986329),(2151,17143959761079),(2158,25854782762537),(2162,12804940923453),(2163,3591766269508623),(2164,13237930111314488),(2166,2364718854468794602009),(2174,3981271624334873),(2176,9856648233628182),(2180,49102483),(2189,8495814459349670),(2192,8323795271193),(2193,3284190121133634078),(2200,28104034969),(2201,8606192006712),(2202,4474160561689),(2207,15829951401615),(2208,1118157802926762913840),(2209,13237652943831607),(2213,2365478987759284707382),(2214,9021864050747984),(2218,9018477314855463),(2219,8777495997935789),(2221,17074703664808),(2222,13490486537121305),(2227,2051487103507484191878),(2229,16388996634),(2232,9024342807637673),(2234,100450901),(2235,4406370307423769),(2236,4620107751539898409),(2237,5174431198833309215),(2241,17419646118604),(2242,5911824375046506504),(2245,1958963106215134772760),(2248,34022742229),(2249,49903267),(2250,59070494),(2255,5316572067735800836),(2259,14539544636464717),(2263,60141781),(2268,13142222745655),(2269,24742812329),(2271,6849877880154925628),(2274,1807414168243814549450801),(2276,57611174492),(2279,20218437193225),(2281,4638442182970540201),(2287,17140191948447),(2289,14680278366460442),(2290,13237654554444343),(2296,17418840012461),(2297,72387552951062552029847165080582),(2299,27020186634756),(2310,43115659838),(2312,24607281769),(2318,17418427922037),(2325,24607281800),(2335,39623615016),(2341,6838367111687812),(2354,49114793),(2362,13246176440648247),(2370,16315023723140),(2378,13237654151786025),(2379,12963875762264144),(2384,12117482200615),(2390,16796194276023),(2406,6554751612239384)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (packedGroup 6 0x5dc986261998762a29b9699547a71e999526ea99691e9cb0e95f994a1f197a11ddd8da5df98e221e98d5129c63e12946230789761129c4a65db84a658d84a63bf819e5b787063ec824a403935a4459baa5ae86228bf9601129c29a129880a0a682921dd81e21e9480b58c9b925d74777176860e1dd47a74c195f51ddd60e573a5ba1c08c428198e8e31681ce8588a9e58644a7183863a06784a5162c1e258444a7129858a2a29c8a4999dea5b68efe58482c2750458b606977e97297e515ac19258744a70a696d107ccefe3d1419f1e0819d074c1f20749cba3c9419f0a6819d0b5ca7a3ad41f30749d860d09d95074dda672e9e35067c282183863e1c4840a1ae81561dd8292057850613782d618d819e07c854214f84a60be81d275d87a61648f91067c19e61d42d70a0860e0b544a710284a611442d718f88c21c4840a7ff8fc21ae814a05587760a4862a1379fba15a863607c853e149845216282d666b81e261f42d72a284a60b581d271a9bea02e80428228d466f18dbe718894264889528e5926e4a3880a078976d162c7127ff840a1ae815e055863607c84de14f84529428d0e2308a8a1dd8f9619787322c3858a722926a66c8fd63f786ce468a06e81f89e67819e4a27aa10e6689cd661c458b137840a1c486ba7ff829218d853e11485262308a8a05281561418f9617684a66faa08a3639c8a499916e77aa42e16296b5230c71210286ba0a4850617688c25e6936e60048c318f87121029ffe1ae814a05582923e584de18d81f214f85266168452722926677a88c25dc9d9e5e748c31299bea8228d8e983a45d129c40a70b84a66f197d661a48bb972985d22cde1a078926e7c998b122ae2560734887078a1d25e3458b0778f12162487b3bf8a8a3e68b0e6118ea221c93a61b39c0a7118cce2318bbe96791a921ccefe3e68871162c58a7e3900921ccea2720a1d121bc1ea1c2a18686841f313781f1219d60e00296a1214d7ea6174833057983507cc40a3a0854214fa16228184522a781f120bcb2a410882d1efcc4e1ef926d20bd77e63898de6209e9644e8b6a619453b2cd926614e83229119a2914ed8e272f98bd014d5a63b699563c5855e3c6a27a1ee85567f6853a3cd80526e2482b3a38fd294b8f89202d936630993a94a987d1fec71275747ef0b6855e4d284511f6c07a15744231c4863e828a1360cb84865f484821089eb685147ab1ea8ea62e447cf3aaa41d1eec2be0ac85511edcf5684847b33c6a3551e5c132490477f15691ea15547735b797c25b6476f380915a14242e30b8855d1d6e0426f5415320381511d3ce8e1574747257a34d1c5cf7e1b4402b0eb80290dfc34e0df46b701fa139198ca4a19843bf17c83bd0fec5f60fe40230e280211abc4e26db46273b9862504bc39a04b40a30f480a107cc8f607c46ab2e799f50cdc2ba0cd46a351d8c8d1a0deb6515467b1bb8d290d9c36675c466328ca469159c73615946532f58f69060c19a03e818118acfc694f41032ad8101189c7ce28145831be8581181dcee5ba457f1be857d173dbaa69d45b725b9b21165d32e671933d160c74e15fd1b23d9a05677a8ace2b2917115ec19a5d145777ec81cd15bc60289c450f1918ede4e744d32c384d113bc0da25e8c5622a44d73b0a451134d40299a44cb017930111cc9be2c5923d040c61607e810208f43c30f081cd116c5f60368459119cc463a38955116ca92422a309115d52e6ab444b3a88b16874933299a43d76df83d5111cb160734123716891604843ab0ea985d10fd0124058f9a3ec8f1268b443b3ec86a110ac1329c743c32a683c1109c5fa3148df1101c24a5fe993d100c24a54e43fb08592d617a9a450fdd7525be43d74c483d50fcca8e7c743e77f5a48d0f8c9be28a43d746298a10f0e68a46e999d0efcf028cc43bb707978d0eccd224b843ab60f800a5e643a305991790e4cf1291b9bcd0e3e15e69943772c589f50d8d2d65e9432b70798d50c2cb168df43075c580da57f42f754a95cd0b7c9765b942d31aa97590a9c7961e6a131084c3520d69ed5081c87604641d308d989502dc39e21d807a75e40af02b80b5071ccc208ca5fd06bcf5e3de823284880fd06ac1ae41a417b0ac8179065cb26825418b07f827905fe07e2f1415341f83f104bc07a9e041234ca85cd045d65257b80da5c140ff044811a2ae974d030c98e03e8c75011dd1273c89ea6f4403f8248a6100cc32a19e402b02c8076081402320d80c1004c2ba80b8d01000c00200a80323828ce600f84ea1118bea7718d7a0089f36004836663b4013000803200f804600440233078021011c4ea77188be23d94623419f1a7cd83920ee817e2ec806667f9e667b891ce23291e20258c0a0c2403f00a800200c8e0a7469d1e790803e0cfa2f20119dc611b9e660d39f362f48a463d49bc621e8f5e29a80a301d8231011de420d298ed00fc03200a80020048046771803e04b9e7e11b9e6679088ea11e9e020289f3630281166e6a059) (packedGroup 6 0xf983224cb824a506941215888be28081ce2c584721f38b724a29072229801a04c85121a9421f06d829257d41b705481b65db812a5b7a57e2c1820f28081cd06dc09e06d8f1e2c380c21cc8a0208081ce0839d7e49a926e49c99b247ba17e4b6912204a84de1c68e920578f9a95f93c65b596c6348860a25d83b23f596ca1b38e8e469a04645484fe1a08d8e20a8c7a2ac84c613b96c1083c21e027826e080870e44b99ba84d937e08381564bc426f5f89375087c29296641b72c38152027a57e48296d9054c1525d881520a081e258d41530a0815e1e9815e02780c21cc8a862c381e2722926a49b99b24a3821e0548fa609b81b695691223a38fd634894e62a1809e0a088428828412180960506dc26e0548fa62a19c8a49a81ce06d913909bc15e07882825874153087829205781e204a8a86722926e4a3926a66c926677a8b0e3cb809e0a080c21cc98ce20b8f9a3bfa42e37084fa09ba55a3a38fda3f5a20a3ce86ce34986023118bfe468986641b82da0548c6109bca86722926677aa42e44e8efe3e6949a524926e4a3926a66c8c6e8558b0e3cb98d61dd8ea21ea99e26118fd63ce85661b38d162ff928293e421f0a481e207cc28257341b766c9d5219a830904ac15e02780c2627409f0a6828202796ba02796ae027821e2c3812a40e84866fd960d04ac12a5ac8a8a722926a66c920649b8f9a2c3873258393b24ea93b64eba57e07696961c4a63207985065a8897634883b23f58a0214981561b381ce06d919904ac292576409f0a081f20278f1264b8292615812a73d9abd04ae5c63e58129027c2820b081f2087809e40e8486129409f0878a020b081f2057809d04ac4de0cc409f1118f9a3c481de504941a58a975a5c981ce8688d2226f8a7e4d393564d6a50666c92da44587e60ec87ce3f58e9a12d96d2092840209b97c65ce8166027812a225889e4069d6a05d895236390ae37b8c064a244b71cc865e1c4a6321b38506468886e164a0ce17a85c5129cf1258a9cf65b443331c4840a98c850679542c30a081f208782c240e82925e4848674c42c307c815e0b082925e442c308781f228084460a4983661387de348a1969118ade48088d907cc2820b081f258d42c307c821e0a08a020cc8a8a0b08a8a2c381ce26f84a672f9611129d62e4e293820778a8a3e68f12057961e15a860a1c49fba98c9266588852677a923605584fe1a643330a495cd0b0c0c28dca2ad07cc7c607c41b705288d623680561eb89ea2b788a202381b641641f30cc82c2095829207c42c30878a020cc82c20738a72995433308781e6121829240e87de0cc84b660f43332c39a150c5c74e2c4421f0a0831608784a669d992a0cc853b1739ab90ccdb3a030815e6c59d0e2c68e8e3e6a4464cb8331129c2920c5821e1dc8b0e12985ee2a2853917bd7966e49819129c0c205795fe7438a8a722926a66c8e8e2c38f9a0cccfd634384de3e843170a085ee18d85ee03087ee1ec94b264b94b612986e239d84de121a5c6102a6324108fc205585261db814a015a23612c83320c5a27d129c4a68ee47b317b97621fb85ee1ec47ef17b82925e4800a20c45ef17b81e258345ef08785ee078963603087ed1d7c75e58447ef2c3815e74386533a3a02117bc29207895cd087c21e5d7828208785ee18dd8b6002815e69745ef087829203085ee18d992e1c2865118dc21e0a485ee17c86351ecc5f203087b239d86511ecc71298c850621b463758a870a81981cd17bc15e6a2421f0a0821e0a496b61dc81ce7ea9631087c2820a4985a1cc85ee07887b263098b252294823bfa1c63e68b0e72288b226f99e26f78ea2611926649a8602087856677a923666c8636497a42e3f586ce3038bbe333a4f91ecc8aa58d45ef0a485ee078977917bc2923bf985a03087b22c38b3649a926e66c928e07888864b98f9a17b84de5df977210287ed1ecc8ba5e645cf17399291dcc85264e4193348915e06441f307c9801183cfb2183475f3ec870218346534ff9e8118fe2f654c44131c6841118ee67a3a2818918dca8a722926677aa42e3bf926e4a3926a66c8c6e2c38f9a26f98463a88d1a6f7a1d219a8fd63ce821e75491fe20497b9183e412129d3fe4d4448703087f9081c51a84da0a288e8482121894907cd81e6ea9799067cab21ec40c30a0863e18d863a21e829a06784a682c902e3588ffe3ed8fba13ea32e152a6120ae850a3968e5203082061948c2a0749605067c60e06741d72c181cd067c4a621ea0b240b8d623ff815e3a38fb63ee8afe2be9bba13e863a3f3819e1769b0e8cb854a616875e98482ba6de8e5a394895231180c219489aa2af9b52309894e07581661dc9bfa09a90ee4a381f25d79ba65ab41f307c98511dcc1e21dc81ce0b0959921ec63e18d829a21e815e176962a581963258b961e3bfa6c921ec29a067815e5e0860e21e81e2202487b36296d9202d1625cb47a74ce9629129c28218d87a612996651e9c4a6067863618e860e0a687a6)) (q (packedGroup 6 0x17081d60a944ef03080fa2549b8236e829e004887e35c815110ec56617080fa05782a610e9b5a2549b823638dba55494ba76a95ad10ec15e17082a610e81d70758566571a57e546952214e9daa4998d8e13b826510ec56657185c2528949e1bb85c203094be52b949e52d8b0610e45c35718256030943e07393c6170a20e4d6a1567ec9dcd170c6ee21093d50a9c0c251995b9030c0c20a980fa812941d030c2a603085664f585c21aa9389171d2ba00445c32a286fa4968d0a4d690123639b827ad895205995122cf40c3030937d13bc1667ad42a7030937e13b828615993d613b938a0a995c64f19baa7f993b50a9c0fa13b942e1be81da0a989824fc80122e58b825128d763e68af64f1857e06c93b64e584c25eb42a70a99b828f68166363944a09a85933e68cf113bc4ee507820e15993d67ec926681585c24f1811e4e2a3be16445c315993d615f859312193b515fd20a00444ef00487922a88ab250b941e07393e64da897a49b91ee85f815e4fc9c9a22287a23a384ee7da93963dd9f7515bcf9a5eb456b73b829d159c01a004415f0578011030c27e03045571928eda15540c30a580fa2c8879265b959e030453b0758b3914dcdba6e0450371ca4c5129cede7e9855d064c4a606442071c7a135074c57e1be8749004c1d207382062808012078968d004d60a004827e575401307481ce0a0967228082062a28b2a5a385fe004966a1bd9a2699594862cd8b3e5a48ac2234a40a59b9676206889110eca866d544071c78daa14d41d310181d209f82062c1960a078a57e5a3927659b4407074827e0818a722c1840659a41d357581d2081843a59c966a121ca722c18b3649f91c649ba17e4999dea45b86f63c4848640544df25ba351111c5f629c8b062cd927e471926645b86f6077858e1d483568d241d3081843a2ca829e074844659b820629c8b062cd926677a843a59c9bb65a34447074862e10e820629c8b062cd927e471966e58e861a0828f1e716926677a96721ca9cee09e85d203e846a111a28a3fb95d65a485f68728eb1111c0fa1bb9e921d486ca17d96925f3940a7f297d9074c2062ca843a0a782062ca87226c6a32603e81d110ec9de1cc8aed064ca722c1819110ad26e4a3926a66c926677aa1bd101e69a58242075a1948e10e968e10a820625484465a184de23e8f9a1cc840658e975614085f65eb9ca21869669101d68611184de5a288fa3e6833e14ea1ca101a4ca5eb966914ed6861118206254833e137968a1be88fa3e69d6e737966a1c78406823966d081c4465a184de23e87325a282068a29756101d3a24e68a020738b1606f966a932966e8728405081d68611188fa3e6a08e5eb966e59aa4ca5a188fa3e684465eb966a823966e137968a1be963a17d94f6366967e1c7861a0814513802a1420598d8e33c9179137caae0a59036541a1de137a2e258e811a575a41613ec5f61869db9137d5d659a81da23e8f9a1789db621ba2d69118f124d682ae2b590d26ec81ce29f822e42ea2de1e281bd111e32a5a1443b10a968623e844669aa32910ad6860a595d506fcf9a29f89be1789c5e0e499aa8659bee0298c1a06f81c2091a33e62e42f33e686fa2c589be092993e82386ca18f9a6e464842a10e41d314682025bb82ce082a36a1c8904a4d895b693286ba14d963a120845e0bc807607444c717d875112dcdda69b44a73a38fd237e44872a2a65607785e27a2858e8b4875208b86da467a39d004c2020048e8e12140130808012121ca061d984731e480866b4401359c8eee3bc969200496862c39e1a49a99b284b966d004c20a8da8722146a13604d86be4d89cee03e8011111c28607382960a6960a5759672104dc1a3a39fe1100e2ba6f343b31fa89622a081da247a6f50d7c33675943333e691650c2cb0e3e685963f542c3348a4862c441530c7970e0d79759030d41e4ed938a0b081cd006c01a0548eda6e380c2113855d0b0c1d66b941f35ab9ec658a41b72be8af297fa2e5054c01a03081526cc828207c975e07c9632030801a05481b668296da5d9a57e0c8880a2c19266073936a51441f30a481b60b08a860a481e203081521c684de0069a0a07c962e3bf815e788856a075926e7a5928e581877a7dd42c357d977658a41530a082c2054960d0b0c1520b0828258c42c30b081b605480c20a0875d0b0c29207c81530a481520b081b60a68256688853a54b97f50b0c15206d829a7b141b71e08019054c1e25ad829207887c657f409f2a5856d006c29a027815200680c21c688423c7821d054c1520a09632006c1b6006976109bccae80f421f1708156052812a00c85d104cc15627f412b055a495006c1b6054809e030975e505941e08781da3e6812a5b4824a1c1871a8ab975a0c8a48e0f9a24a4cb90fa5ce8a1a4d79012363801a5c98b1a3488ae63f588963a39d6a811820213f401b06d821e054975e030809e1c6a2ae5d6812a5b487063e6a48e43e935e4048d9243a9192076a24a3c18f0e) (packedGroup 6 0x233c6ea84148cb3c485210ccca860cc48c33ef86c122bc72698b45cf2e188ae17348bb123818922cd2fe2e446373bb815e8c145c31418835105e1361058635155d35245d878113bceda7fa40bf02f80550a4db0e2809051014c292014844f2ca87cd014c052414844e0af8555113c44e01490522ae85563b6864a004855e0bb88ba13b8f8a22c8e865a081b513bcf163c685c213b8ff922eceda192855e2ae81fa86781b622ccd063fe444f0149052075c64a3b69fea113855d014c296014975a05788b222ea16a230a2925ac85e62a1827e3a381d6882990e4c78b0a8e448c322e827e64c9b0e8a49b2e67696b122ec15e22e9ac26c78b0a95f827e64c48bb09f81e258b48b36b694e66ba40538a3a2c2192805122ac61a86d47776899fb1004c776004412b04a801109bc26e004413304c8011087c21e004435f0d780111dfc77e004476f1db801119cc67200443eb0fa8011229e3e200448a384580110cec33a00443370cd80111d7c75e004489f7de8011221deea00446af1ab801121fdf7600446831a0801121ee63200441b306c8011214e456004484380f801120ddcce0044833811801120be00200444ef13b801120acd4e004444f11380110bac2ea004443710d8011110c4420044157055801110bc42e004440f1038011052c14a00442db0b6801113dc4f600444e31388011206cd6e00442ef0bb8011105c41600448138dd8011202e42200447fb0369dc91fbced670647cf159975a1e687cd1f7c2be0ac864a153479b0a587de0a196f6508942a57e8a020739eca5da962e06f87ee5ac41bf0768f9a29f85e29119c5e5eb81be43487991fbcaae3c7851a186854e129a4ca482a0e51f7d6d61f7829657e47df5bd87de5da8a0207382f20a1962d0bcc6ca42185f60bc47df0a1962e6ea9fe65ac47cf15996f65d9975a0a1829658b95fa88b9fe254b965e3a396d60b9a2425ac47b369a841207347af7968eda1708ff11e6c35608b479376f80111e0c6f6994477b67080111ddceda67045531468551140cc2a6d0403f836803d006c01a1404407006840504ac01a04a41b700681b5087c01a087435f006835d13fc01a13f463b0068639061c01a0614123006812100cc01a00c41970068195062c01a0624773006a0e919cc01a19c433700683351d7c01a826474f0068c711c6c01a65f4713006a1751c3c01a6b4418f006818d1b6c01a56d46cf0068d3d1afc01a5c846ab006920d07fc01a07f46a70068a591a6c01a5024683006892519ac01a31d46370069329187c01a38d45eb0068c81173c01a91945c3006a2e514ec01a89d4537006a03113bc01a7f140570068055136e3ba96f83bd102c40a00444536bb96f110ecaba3e242d30b49c4e10e896a5c9443b713971d067c01a067911d0a9cd6200441d72a186fa289419b984801103ec2ba0af86e21ae86fa1bb828652540c31148011013cfbe2ba40437ff801100dc01a3ff9e5a2ab8c21006c036159801a03e9b663f2829e066801a03e85666d98fca0a79b9e2908b2209e8726274403700687923bb8a05006c01a07582a6512401b03e84da006829600d804265e810e2e08b8e01380c232c8b9a0758ef61e49f9277d9f7220d93e5006c01a1cc81d6030804e41142a7030861e50f401b075801a1599559006c56600680c24659555013c43a136401b13680fa0a9801a0138566551404f13681d62e58b823479459006c8be006804e15984ed013cb820758b9635d84da03080fa1e480361e6804e487898a7fc947e6e0847a124a2b60f392ed13bc0c2555954a55091be554401b13680c203e89926e08d8e13b801a40f9556552954290b91de537401b13b80fa136899222f8b9a0308b820758ef61e48b967dc9f822319f96361801a54244ef26884db07580c203e879a159941e05784da556955655295463a8888a5509c4a0758566136955a03095565528ea205795462e68b823bd8b9635d905685e9551136d41e17a84da1aa84ee14d8d6a17344ef50785ea13680fa36e9b82254853a49a99b2170a3ce13686aa03081d615980fa36e879a7128b9a2e08ef600484e24128d0e0308b8e2e08e520a799c232f44db17a815e50785c203081d61598b9a2e08ef61e48b9635d905613695c256b84ee5638a8635a9f727e588c62cc94ba49b827e4a38ee251c44db030856607590562e0815e2e58d7617a8b9a3bd84da7e58d224fc44db1368012030856607590562e0815e2e58d7617a866a348863519ac0c2187959118ddeb27d084c21b2939606c93c5136c01217a815e2e081d62e58d762e680c23bd84da8ad939650f93f20738c523488ea27e145ef136801117ac1d651245cf3a894ad170c1d62c18b0e56c4537030943d13bc1d6030899e570443b03e82a72648535075c2a6075856657180c210e95565468efe73d8296517443b57193c60a981d6030943e84f935a445811e51342a71709389075c56657185c203081d652f94a252b949e82194b5075c43a15985c213b815e))) (q (q (packedGroup 6 0x7db41c70ad891d06fc6420b841af3b6901e3ff9b621ee87ad04cc35a16641170f781c503bc3de06b40330ad8031036ca7e0ca85e221b878a0ab81bd00ec0da045803a87782860578b2a04c80ee5cc96365c6800a0768a925dba04a67797465ae87ea0bcc2f22b58ad28b540ef00e80da87782860578b2a03b961a5c0800a661971503bc03a03b83076c381cd03bc30600e81160368132877815e03b838e1e89b127f8952e3a3a16a5b1438f00e811603681320c189be877815e277a18203b838e0a18b2a7c683e217f88661849eed0f8d6b61849eee1d08a110e3c1da2a4803a1789e820bc928e85f87ea08b8816208881e8a1841a7da40ef00ea1de05789de860830604580da04c82861cc8b2a58796321e885fe7bb861221986f67d480ee1cb430766180d90bccf1247f9e8104ce1de0a182960578b2a58082f657995ce8128aae23587ee57b95da07387ea3c481ea0f89e81036c1160a182960578b2a03696020bd93760e340db00e811604c8296877811a0a1815e58d961e5869606036a32e6c387d266d81cd04cc2f204c803a0a5a1de04681160578b2a0c19666593938e00296620e3caae14e430707686fa045803a877815e17da22e0c1917a047a2fe2b38ade2b8838e1d494f646d91ba242920685fa2025c697025b0922e68d438f00ea1de04586fa88b8306047917a17d81da2c784be0e38a92036a2026e19dba43490da83fa4463318d8e2429df28a98b42311835a3949d960a984325ae438f5c5971a3d896c10c1c5f607690ee85fa2025c585c65c642f300e829687781160578992812a43e0bc811a073838e598976e6c4a1820c19ddd0e3e22e735964d0bcc03a264a43e0a5a1de04681160a1815e58d961e58681ce581a18287641330a181325d0962288b965104cc03a04582862ab81325d196225a98f626ea96c904ce1525d141170bc813200ea1de3cb893a2aba04a0a1829604595ce5888a921fa838e0ee960d0e3c39226f820d045c2f204c803a8778f2e24e8aae812829604595ee1fa83ba576a1962b58a029418a7607341170bc813200ea1de3cb893a2aba04a0a58b1e0e3a2e204583bb3c78a0218681ce3e184663e34117046965204584f90e3c38e4fd93fa5a981be083438f2a481da1fa832a4eb8a0207387a2116963e329850e60586461dc86623b0a0be1a042f304c803a8778f2e24e8aae81282860a5815e58795ea5c786fa2a487ea0bc96a20cae1962b583910bcd5ea8b8811a59385f60369cea774871e5b1413300e8132877815e6ec41330e38f120ca81320a182960578dc22ca82f607396b60bc83ab15f96d90e3c32a1be803a877813224ea3b64d682860a5815e2ca82f644586fa00e8a92076917a8bf81662b5895642e87ea5d0432b03d813300ea1de0a182960578b2a3bf82f617f87b2587961a70880fb6ec81cd00ec0fa102803903ec2962ca84020ca800a40a828658d8b2a40d828605782f60ee8f9a0ca8b2a100800a1cc903600e82862a585fe03ea3ba7769352311a17e04c84564ff84da6f589360be80ce0fa41330ca80fa707838d03ec32a0ee84022ca800a00e82861b880fa1bd84561b08fc218a86ba0578b4a2d18156052813210485260ea866a9ce888d115c20662c43bb1008b1a0ca8efe2ca800a00e82863a88b4a0ee85fe6c2838e4e988721ce8d0e23184e272880c21529ead0eec20689189325de432b0a5803a081903640a82860ca815e2ca943650e94325db82f65ad8f9a89a81be1789c5e6fb84be07382fa0598a9a8d79c1a12b8ece14243ab13c9c4a13f8afe253432b40d80f70a1963100ec2860a5840240a90360578f7e00e96da03d815e40d902a10082963df803a0c8932e0ca86ca54f88ce0a38e8e1769d450cad02a40d976d03dc15e40d902a10082963df963200ecb2a0028efe00e83aa5df8b1a1b29c260ee92a100ecb2a00285fe00ea26658d403b17f8b2a00298e60e3a0660ca4027009803a27f8f9e03d87fe484a675104e32621e840a138852a1db84b10e3cefe0e3a3b9100c2960a1815e10081ce40a90361049912645978a17fa0661bd86de15f98a9104c15e10081ce40a90362ca8412257883e25984560ea49671be9a6a6ff86ca603495f1be895e69aa06617997f1257c3aa8909a6120fc6fa146973281985da204883d104c15e40d972d100d036057972e0a5828640a90360578b2a100991610483a9100c2960a18a9a057895e5e285fe100a26662a857e633495f0a5828640d815e2ca84120bd49572648dba968494f14986c524ec28605782965c5961a37095e64f693e228081ce06f82f25a794fe5b043fb93296990d8c3625f797a60fe982524dc20619649331bda06524bc07604349271468659247c13602e8055239c096239a39d245ca3e42f44e73ef84e5153c51a185854d10ecf1e10e491324b8cf9195c65610e490307396e21e896e5167c59e12c48fb36e9f5523dd71e258970123cd6f225d96f523ad6f225a96e9167c59e12b48d7407a2e1) (packedGroup 6 0x2c195e60e495e9097c566145825a57695f60979fe657f425f3cb815e0bd425b15995e209695fe179825e05b95ce6ea936e17095dd097c25a57f856657886f697295ce1e495de77b8b0a05795e9096d37610c95fa09695f609795ce1e495de8b4935a8558a0215d425f6eaa446577926607983e257a425b0a195ce6ea9eca5774103040816f0a195f5048c2920734103007960273ba36257b816625a8ada24881ce499a26e69f95fd009c0aa015401f007825a0408b0e048a57e35a80265b6825e5a5412358386f6995913a29c820e58c402705787321be8d6a1f8824209180265ad8a020739fb276a926609996a25ad8a020739fb249b91ee49a8c6e29ca1c63c38f062888efa1928aba1658b0e048816e5a7888a814838d05bc16636393aa3e680168d9a25a3a396a63f589ee367816e349a3e5009cd6a0579c721cc81ca2c39faa9a69a160738a6e2548a028788ece50d80260a0c15613c41233f38b2a41381225ac9766097dfaa08341231658b0e3e68d220f889763f592666858e8e77a96b68ed864a7ef41030a0857e28081ce7ec926a31b86320978596048883204082ea3a39d925b08316064c15e5b141230a0857e0978a0207381fa7f680ce18c8f1e08097e204885060b9815e3e69fb24999dea4048d8e49c92da49b91ee4638a728718a222ae82f20ce96125b1819212b840e01590e613796c1064d6c63e68b2a12f84e216096d611981910cec6ca731869612fa14d0bcd21605984fe09996226b2961d0b9c0b213c412307e9fda08086323c7814a0484283097913a07e8b0e58c943695f86165b6854e101a205097c57e3df425b0078b2a1cc829d007c01e09f95da1bda65644e8a7208395fd007c01e096827e57f425b2c3857e4c5827e577401f5bb8f1e2c38f9a005827e57793721b286ee3ac8a0218699e61659afa0738e9a3aa826229c9fb2871926649b8a223c39dea47b90123338dce493928a57e929e4ad86a23cc95e60e38d31005c2e60a080161e1801e50e8a020738b0629c9fb29a6a57e49a93b24f08c6e7d6a205007c28207882e5005c2e64de833a4fe825e059801674f93ee8f4a00a50a936a4f840174de833a0078016097817642d91ae05982820b987c64ec8b2a2db8b661e189c21e3926649a832248193c28a494462c38f9a48f825a6648d8e3698dc207993ee1199325097c2820b987c64ec9366270878a09782f23bf943a0ec926609983224f484224f043b30b98a8a7ec9c8a073a26e51142f30768a8a42e92364d692664028aca75f425f0a081da0b98a8a270878a0bc926675f9fb27228ace0739446097a26e43b85d650e433b0a082e610683224f083b205987c64ec850e3638d9a0ce9429106c2e62a292661068b3e25893e1143c2820b987c64ec81da2a289c21e2878e485a0fe48d891a4f48efe25a943a96494290ecc2e60a08a8a270878a1e383b24f8841a48582f224a441b0b9926674f9fb24fb839330f81cd0bcc1da815923640191790a0c2e6270878a4e182824fe85664f4850e511852a4f082f24de8a8a3ba839249993b2485a36a0599aca106452b14a82f24de452b15993d214394461b286ee3e682e64e18a8a7a29f6683793b250e85f618b9391143c5664f482824fe82e64d989c21e282f24de8a8a143943a14a93c21bb8fb222493b215c869a50a457325a857114ac7924e1450f15993d20b982f24de938614393c214a81ce7ec9a260b393b114ac50e23493c1143c5664f482e64c58b0a106c15e4fb42f309f93850a0d3860bc82824f442f323f938614394460bc841a09f9379106c2e62a289c21e29cee4ec8f1222485e2077923a4f0917e10642f31bb86f60bc450f23f93860b989c21e2827e4de8a8a14383921bb82f1143c2e609f937a2a2a65673b93b10b9d41a143941a0b9943a2ab85664f493661e182561669446408a26e0a5937a14a93fa65ea6c64f8a1827f986be7b29b7e1cb939204687f914ad41a15993d20a5937a14a942a173a1fa4f045cf50682e650e859a7b29445166d41a15993d20b9943a0a5937a17393c20578a0207380da16645cf159941a4f482964de86fa3e682e650e89c21e3863e2c5820d166d4fe4ec45731e2878e366a1d6246452b506856600e93d10b9c5664f4852a4de82e6511941a1ec850d14ac29650642e7506852a15993d20b993b23c085e6270878a0778a96224923a4f0917e1e0850689088ae4e142e750682e614ac2964de42e750685664f482e6143c2864e142e73bf9fe288b8e8e73d93920b993c1101cbf210144fb15c8092829913d13cc14a01544db3bb9e45119c9520b49ff6054445b5ec9659032ca3a29080c9115c6f61d491b24709dea855a60676d443340782a63ff8ff63b48ebe3ee874e1a0441b87b88ad051d58205188c1104c5f688044033488cce34992ca36943eb3c49bc10f8cb0a52a42f34f093864ec9b1a4fe41eb07a82f10e3ca8283d432b2de85cd0a4e4420a442e317888c900dd02200d42b72c588710abc072)) (q (packedGroup 6 0x65418307f818d051c4c202941230ac82ba03040a704881ce28096fa0e480a5048c05a5bc8a722c181225a6a69a585827e01696f229c8b06048969a9a6961672f96be3c49fb24999dea02983165bfa65691786e236381564f381468848181051d3ce18e818a5ba841e06184e212c41230168146048829d051c05a5bc8b0615f833a5af405b051805a09396fd016c146089a04a5bd8aae016969a0a181e9016c2520738146089a04a5bd815e5b98d222c68f9a0a196160a5805a3a38fd64cb832253f96bd094ca0205142275ba820e2ab815e5b989be08996fe061828640d8296585a1de04096e229f87ea94183ba5a642270a5831507ac29604096163e6a1961c29bee2b5816607a851280e96e21f98a9294141eb585a1962b78ace911932e48090d20a581020768f9a5b98d223f58e8e85888de0738a7e1e789ea2408eae089418706196f636688fe5bf8f9a5bc88ea2c38b3a28da4ba1829266059890e5b9921677a88826c9969a1b881ea88f9615061d6f605181860a182960949615061ca0207388fe0a18185094c1020f9857e5af41eb5bf96f22c3a57e07996bd061d69a58596fe8658ade2b58ace3e69bee91196ea36682960408a7e92089060b7920234888d9051c29602941234f380c708081561c3405b03196be01696fe2c589be3e680a618681024f396161b4a57e5bc815a40d82025bda48e18f83e643e88965ba935e4048832363814a13f9d2a01540c722a80a5016c0a6016820d029c0a607a80a604882ea5bc96fa05796e60518b0a5a688d24b996bd029c1865bf8f9a04096fa3bf961602981da5bd80c64118b2a0fd9fee4c196e25afa30e59183fa17c870a0fc41875bf96fa0408a960a196f2061904a44e9c8a499926a49b9dea66c928e90b8d8e0bc81ce0b3969a7f09bda3a38c4679182510b3c1021b896f22c393ce08282020b38e8e281808606342cf3e68a963bf82cd0bcd6fe5be8a96722926e4a3926677aa42e363926a66c8b0e3e68efe3a882cf3f58f3a3438c46094c4e239441235be83920168121051d6fa0e496fa02982ea18196f25b98b0a9ad926a481926677a921601681ce273820a2c988fe094872205142535bc895a2268b0a5afa20e1b8827a059a7065b89b02399424f89b829607ac05a073415b2aba1a5031cf2e06190520168305029cf2e0ba829d016c3165be8efe040805a585829e73d82ea5af96f627c8efe73d8a7e17c99aa4db9c5e91181ea07080a64c390d294a9fc20319bd6038916a631405b0c596fa0408a7e26f82865bc8b067ec926649b928e85f82f2016969a72fa0226f6a10a6f596be3a38c465b880ce7fa92ea768405b0c596fa0a196f27ec926a31b810229f8b064999dea0bc815a5b987aa4858efe4f393ca005820a0b382025af8fb2883900a1b8827a15a870e05996ea0169aca3688d9e8f187f209382521a1a3823a5925d056d6f204093ce0f0969a080815a1c343c372fa02290e96bd0bcc1020c596fa0a196f22c196f641482f25af82ce85a86525a643b35be839309f829658581e25bc433b5bca57e09f96150c5c3165af833a0a196166ea9fe65a6433b0c596be0ce96f60bcd6f22c1829e0408a7e72f969a0bca3610ced6f22c183165af810229f93ce72f869a5a643177b28fbe227829d0bcc1662b6856a5ba41875bd81860bc82df05796e5061d6f25bf96f606181ce2c38a8610a9fb1061d6f2061827e0789615061c3163a396f65bc96fe2c38a864f381020ce969a503829e5b88b36082a36a30f87c2499853205981860b7a4ae5ba433b2c38f0217c86fe71196e230f82dd0c5c33a073a1e20c5433b5bd96f25bf8b0e2a1842a2cc96f65bc815e0b743170c581022a596f65bf96f28208a0611496e21e787be9a443173cb90565bf8ea2073a0827918452672a29a26e431303388510bcd6fe2c68d2222f8f2e5af8fa637082f20a196f223c90560f8926a66c8fd63a38ea2073a0827bf89ba67242f7592896e596410b9dd81090bcd61673596f9053c4fe22d4033056814e00c42eb0a1815e2ca803a0fd42e704085f6178963d099c10207781da583425f09782663c7861a0874267040825e0a187321979b7e09986ca0b9960e00e824a846879a12d9cdd0b9c6ca1cc85e27b3831200e879a19e864658142675ae9baa58d425f040825e17882660b991ca5db42e7040825e099811e43b917617881de1b985621cc8f0216185067bd8e8e1df4267178828658d96321b28f0211283c1097c10209796ba5ada2ee0a1960d097c28609796361b287321bb803a4119f0d097c10200e825e1b2976e5da9c9e1f280ce2149d01097c25e758976d097c11e43a99b28bb97661b5816f057972d040c10215995e1040c15e040960200795f60a195ce1be82f600e95fa57a8d222c68f9a05b91b24cb86d63f595de3a394fe576a2a2574825b191887d05bc32291195de53f95d9040d37615995e209695da8a495de1bb825e05b81028d89cee57e816657b843257f9dee2b18b0a) (packedGroup 6 0x99dc201d9e9a2179f1278480660888095008c0767a6802a7b6873e7c0802677080620129f2e0fb849677f80227c488ee4ee83f500ac02677080767a6804a363802a0f283960b79e628e7a0da45180e500ac952729806215996461768952012965a00a81022a28b3e49a927e66c91c61d286ee590900215282627fa966500ac0621599646176827e0749605009c56601282da0099e6202380aa01d9e9a01f9e76337804a01e8d8e05881a620388627cb82de7c48bb204c402701282b201d807e023802602a807a7a680627419d0a0e6812e75e802a2ad81ee2159eda8b38a6a12585ba7c086ba199873e657408f01d807e79d804a01e9e9a0189dfe049a542798839a75e80b620388627cb9f122ec9b46749929901fc436012406301880771108049018c06277f804a01d9eda0239dc2024801610d9e7614f9e120aa81268059ebe017807d023c04a020833e363808e10d8109023c04a10d80767b6823a0cf804a02082327a680623639d067429e760239f2e0d69e6202c859e8b3408f01d9eda784823a0cf804a02082321529f3e0189dfe7419d0a2f7811603ba0162d89b5244d9f12203817d01dc04a0209e9a018833e3639d0674283860e083527cb9dc2798843604b8d6675e84b22ad81fa21685be29a4063012806201d9dc101fc1aa44d407701d84427a64077020833e0e283567cb9e6202ea77a08081c5018c04a0cf84427a680627cb843601540630cf807a5f5838601c4057012844201e97d60ac802607b80aa0448ab67419d0a2168a6a0128d8e0809c6e7d09c4216c84a9012de3e0128062015807677080aa0cf9d0674281a67cb834e0de818679840770db834a028407308d9ed9015c04a0188072030805677080aa1229f0201d9e623049e9a78f815e1ad9f122f382a243f9112836926219f9eda08d831620388766d19f2d015c0760159e6101dc04a01c8482030405701c9e9a0189e3e015a39d01cde3e01c9dc2018804a11a9e624388057015911901cc04a02a806201c9f2e0f681a501cde3e2ed804a0b290fe11a845e798803e79d40630129e3e3639f220189dc202a807202380760f4810e7849f2e5b3806a2ed8bfe8e391124988c622038826044807e7c440770128062770807204e83ae0129f220189dc201c9e9a376813e78f9f2e01d823691c880e0df413f0f7813b08d85c9023de3e0239e9a03083420e4408f0cf9e3e0439f2e0d3808d043de3e784806a7419d0a1019f122f38076714811603b880e7d08e421a39f3e9498bc501cc04a78f9eda01c836a0d180a37a6808f11a9e6101cdeda78f9e1201a808e01c804a1209e6278f90fe83680a1023de3e784806a02390fe01c40a30c0a125023e092836804a79d80c211a8a6279840730b19e3d018c0727a6804a78f846a79880621179e75018c34a018803e43f82c501cc4be0309e3e0db9f22376804a12083b9012de3e77f80a27a6804a770836e01c9f222428dda133914e451a06e4a19ba29c94057440805501cddfe028804a7709e3e2549e9a0db8062015910e440909e452955e133880e3709ca605789b9015da5a0a89f2e2179f11012c0a27a69e3e01c804a02380b279883429d8911a44082a27c4885e6f89f2d012c07201280760289e9a78f83c27cb813e043812201d9e9a78f8372030813a01581a20859e1201aa38e01a89a5061c02a7b6407301280a20309e9a0489dfe78f8d8e395815e370813a806807202c876279840737c48bce01c807601581a2061821672d9e11061c0760438caa8d0404b01d80a27a69dfe363804a7c8890a376973e7fd894a25181522018296043404b0289e9a78f8952012833e0ab83b602c9f2e2ed815e1ad9f120a891124989b4620381850abc04a0cf9dfe78f9e62026a762446910225482a27c488ee218818772989b9012c0a27a69dfe78f804a798809a0d0a76244691020a89f12218a262046404b01d80a27a69e3e0129d7a7cb813f20388622ed83726d19f124a780728fb40a377f9e3e7419d0a1039dc201d842e79da01644da06e83380a27c881860ab813e798804a760802a7cb88627b68bb67c4837a35442af0cf83a60fe413f7419d0a39c83460d39eda04f9f2d061ce4a7d040a31039dc210b9e7677fa01645091ae5329f2e44da0ce81b807678f9f420289d8221a82ad028ddfe3639d067429e6212e8e720d19eda0288cc206185a284842af0ab9f11103ddfe0249f42103842e0579e7675288fe2429f2239289b1103c09210b9e76752890a729440721a81867d043fb39c9e61063deda3dc818d0fddc0679d43f323f8dbd039de9a0399f2d025c356025852d0ebc3ae79843c338f9f410eede6291fa39d0e4c482798433b8ac81cd0c5c0aa24b42f70bd964d02bc1f602b823d0c1d6365b79baa5ae42f304984f9009c07604d80250bac52601542df7a69f2e3759f390b3dfb25d842533778dea7a6424f0178365089c63210e41eb12488b9065ccae8e9418f0e78501061ce423dc9c3102fe38606280be)))) (q (q (q (packedGroup 6 0x13b9a32157882a3418bea0174093640a69a695408f5c3808e0789619023c08e02296c1023d70e4c58b0a021c15e5c0407315f970e01c8086280808a5a78f121bd8092023a655024d9061f19831023d40629c9829022c7268c9872621e8526055814a060408709f8a020739fb2499a05677a969e01edbce879990501cc0723d8971501cc0723cb879201e4073022971a01c8f2e01e8726138840a23e407b15997165c3808e0a7807a64188a601e99062a18e8e021931e8559fb28ac98f5021e3ca021408f5c5808b078970d021e292629407f191881101ddbce17881de155407301c807663e807b44e86ee1bd98ca15f98a501dc56601c8f2e3f3904a09f807601e86ee1bd9aa215f9a5101ed82e17f8a968eea0664d4935e6bf928e471a20a1d2a2663a38fd2791a0127d7407744e827e01f80761b886ee1bd807a3a3a1622818a42021827a04d808a686951e0808181022e32688486d901fcea244e807b2a18b0e0cc8736441407760a956a5598efe3ba8cf65019a266a786e2693840a84d407301c970601d85fe0a198f600e82d636698fd01cc07201dc2960a1978501cc5fe2a58a9a5c1803a0a198fe366a336702406f1788455019d71a5c3a6565a7405f17a8712195405b0af8559014c5fa8d1403f159803d012e2aa7a8400f0d885ad001c00e015873200f80660019f3a017848e11d80c279d849a79884a277f86e2014800e0129f4240c8296016810201b82da598406f17f8a963bf9de21489352873928e3028f49019c0527d080631599045017df02014800e0179f42411828620b8715017c29a0034053014800e0a6805e7c087168c9865e0168b2a1f3804a0019f3a102887a0109e763a19ca6018847a11b9dfe79886f619b40630019f3a03082527cb8bde187405f014800e0a68aae01280067ce9d06742805e1cb85623c78476128849a123812277f9e6279d809a049812a0bf8a6a446912630ca07a42c92de05d8cca0fc405f01280067ce9d06742865e80a84a2126848e77f9e6279da5ce026812644d913e83390b262e81762fe83f1014c286003404b0038b2a0019f3a159804a1f381467a684767c080520a18715014c0067ce800e2ca804a01487ce15981467a6847a77f846e798809a1189e7604984767c08296040805617d9eda197a5ce44d913e7d0a0ce42c8f7205c9f2e1bc8c0a0c3405300385660a5810201585f67b6804a0cf80067ce80525d984c27a6847611889360a19f025b686ea58c405300380560128b2a01487cd015c56602940531308006109404b159800e00fc03a016400f159800d00ac102007802709f9635008cf9a626400f0019f3a00982560039e9a11d847a11b84627c09dfe7989e76026812605c90ae42aa0ce81e92de9738b5e1c0830d003c02609f800e0cf9f42008815e0019f3a00a9f2e295803e77083560db8382798818e78f403f7cf811a8069f1227e81ce27a9e1100ac3720e2835a00a40230019f3a3878e0e7a69f2e0e2835a0dc802200addc2798812e78f40270039f420019f3a0a780263878e0e7a680227cb40270a7800e7d080067ce80a641380521309e9a11d84627c088c21c5400f0579f420019f3a00380267c88e1a00a96465969606593965e0a283e100ac0067ce9f420099f22386800e0a7904e0049051009c00e0a7815e7d08952009815211682d2065950d009c00e0a7815e7d080067ce8e0e7cb802605587d671e9f120738902209961a76a970d009c0067ce9f423839f2e370829e085880e009802a59687a604180ea770402b20382169cc810677080ea0789622256961d009c29e0859536029965a58181e200796624079665003c27e0579f420019f3a7419d0a04081560529e120039dfe0099f2238689ba244904e414880e2c0a26e3f881ce7cf81c227a9f1256a808a83e9dc278f8ba601b402777f80067ce9d06742a02a05281567d080260489e9a07f818a00a8dc23839f2e704849a798402b254904e41481520b4819e1fda4a2250402738785ee116400f0019f3a003847a7a6400f0019f3a7d0815e00a9f2274180a609d9f0209c873e7b6803e0038e0e7cb400f7419f4205782720019f3a742814200a9f2209d9f02029873e7b6803e78484be0039dc201781220528156094883a009904a3d68f7602f84923a1876d009c0067ce8fe27cf8bae0d9802500fd05205482d23d69d3500ace1a98f400f17283c600340271279e61008c38a0e18072770400f12480c1001c0227c88062012844210d9e9a79d8dda0019c0677f4007012844210d80227c880820188d8e0019dc20038e560b697d60578296116400f01283ce015400701284427a6843679d8cde0089f223768082018a71e1338006003914e451909a824803e03883fe798883a12581c67cb86661479c41008c5660099dc201d9e9a018802a7b68022591873e7c09e1201782220259e621259dfe02480de424847e824a01679d402315980a601d804a363802201982dd008c04a00880670e79e6200a9eda) (packedGroup 6 0x62296b101ac04a015963e01a960600b82e202a965901ac27e012963e01586f66908f2e040809696e9ece1c99641012c05601282960a1810201a884e581406b015804a2ca805262287cd000c09a000404b01480563cb809a01a810217f8a96030804a12f8efe8a040c301a81022a5805617f8052596965e0208efe889871e83b9d028a0406b0148f2e0268056185827e01a9ee2045a29217e80ea0734053015803e014857e030861609f912201aa2b201c81ce00d80ea17e8c5a6568f3e4c3815e77a9bb65b140eb5969642658960501acf2e01a80e9030c05215f84e200f80563cb810217f80c202d8082012c0867b89d1a7a89f4e1529e4201283720db9e667cd9dc616985aa0cb8bd632f8cc284840c301484e200f80fa03180ed020c5fe886964101ac5fa17f9666596810235a827e5814053015806a3bf9a42014843604240530a9800613880fa3f38dc203080820bb815e017a0fa0738a7a0148eca05e85461528a7a26f8f427829ed27ae9ede79b930e2788bbe7f492ae824999a7e786761a48795014c0063f384e23708ffa7a79e7a7c58fb63368bbe1428d2e7d192ae4b0a092455999a13380526ed410b0578f2e138806a03e8efe00f80561ab810a04080966999e224c3931e0739dea8559fb2238410b0a980061ab8fce1388dc209f810a0239e0e78e9f0e7c28bc24aa86724448db64b094d27c140fb0ac82ba066406b00f8f2e01a80b67d340f758d802e5d8406b0159a42138803e3cb80f6025854a150821602d9ea27909e167b0806a73290ca44282c61da804a0db9f367998d6677140f700f8f2e03ac0b67b840e30a181ce0a5810200f806258b80e217f82b6348815e587409302480ea0a1961103ac296040806217fa265024c29604087b2018c09203d80920a5810200f844e03a86fa04e96da03e9742102813e5ad85e289a83ea0189c5e12f935a0be91160e884ad018c13a5b680fa5d080920a5810203a803e113840a20091b21be8b1e178a2a24db966214188361b1976e0188afa036a0360738b7606c9d8e9c240fb04e96da024829604080ea00f813e5ad85e24db850620d976e01880da65e815e03e413f0ea813b03a86fa024829604081da00f844e50d811e6ea993e0c883e643e96b631b99b243497424d782026d28d8e057972e1b5976e91081ce04e898a00d8b121048e8e01e966104ec156053409302496da050810204f96325d780ea00799620ce976d024c142040975e03a9c7202481fa185854e14688a20bb801e5dba0260d7409304e814204f96325d780ea5ad801e9a6976e29c8091050c13e08580ed04fd75e50d81462a281425b6813a72f813d050c1421e4976d050c0ea05086ca02296d9050c142051c27e04041435d7943603a9e8a04fc0c65ad413b5d78b0a05b413725a8922499a3b1003c566003413315983b104ac5661c541271598361048c56624941171598291043c5661df410b15983d5041c56619340ef159829d03ac5665be40e71599699038c56658540df15996fd02fc56659140b71599049029c566413409b1599051025c566196408f159872d021c566072407b0b68612157407315982020a0829e18590e5017e40a3bba48a281403b13084c500dc05e025803600e970e2a2808601c8a0208593de5b081ce1bb8b0672f969e1a6971a029a0dd00dc07a025808600d9eca5c68a0202f805e07380da00c969d01ec036022809900dd6c2159809602d80be0a186ee01780863cb8a0201e971a7f980364088eda221872e176a1820929cf67d49f622838f062a9a01d01ec086280805e025811e43a99b20239cea01e86ca17685f60a38506037881266240df37389da07340b7159970e01782160a7815e0c7a3b24999dea8b480b65a740a717d80dd017c09602980e20408296017970e5b094a60578151029c086025803a5c38a0201c80e2029a31660240a7038809600e808601c8a025c38aba1f7853a02940e3040827e58640df159829e592862e5a740bf0a1961902ac296040408f02180aa00c808d02ec0ba146861a1ac84d61d7833502ec41666e40ab159808e02a80ba0a7808a02340bb02e809602380860a19eca02f990615b98a502fc0ba025a26a5a740bb023810202ac0960a5805d00cc61a724803253f408f02380aa02dc08602ccf1e18680a102ad6c202382865c3827e02180aa5fb8a028b4a2ea60a40ab02596c23ec97ae5a740a31ca821d023c086280808e0289619029c01e6a999626c140a307382965c399625b0408f58696c2025a08e1be80860c891b21d485da023970e5c680373b687ba00d408f1598515021c0960218286023408702180a20a595e5028c096023c08e5c5408758680865c5952e5b04087022809a2ca961a5c5800a021409b1598096017829d025c5665b8407b923870616440673b6864600d405f5c3805e0258a727ec92668159dea09f807a15f98a61be8065025c1ce0579245017c05e024c8d2073405f013808e5c38b0629c827e8a480921928eda)) (q (packedGroup 6 0x15802a2ab861a86788321ee815a2d2806e46c90d2014808200d8cae31f809200e9641024c20214680ba14d4083008804600a805602a841200c807a590405318682ee3268c961548052590406f080a05683f880245e8d8e05988b600c96c900ac022011800200a812a02a8a020738a7e0098b163a3805600f844e02086ca84b9ce601b83764a8932e4cf93421308a2277a91f647196062d6874a09b8dda37582222128035020c02a064802a0009612008804604a80263e68a020738b163a3805602a803e1138d223f5932e4cfa0561d1a0fe48c917a5b28d8e2c481667fe803501be0c6047404700080ee0858056009801e009802228081ce00080ee49d805658a96d21b280463a39e2e764404707e9fda02186322ae8f1e0899a3a1f6a6fa1de80461ed80fd00ac032008c06200080220408296001806200880560788029008c00208580ee15f80560248025000c05605180260008f9a6f380765eb9352141928e008806b073804b085856228080628db810d008c5e207786f66f3935245d858e0bea17e12f8f125018a7e819822e01880ce0d5828659682da7df40030a1808a00080e600996ae0088a020739fb249b91ee4999dea09f810229f8b163cb93aa00596961b2991a1348bba3a38e9a01296b2705843e3ac907a8718cce17685f63be8a223c3a3668fc928a00d92b60e39d99012c0e67ec926a66c86d600bc15e5a84023000802e0a1827e040802601896ae786927e47180e617f875612f926e4a3926677a8a8602d8efe008a42e7238d0e3788d8e311a29500bc00203980261b2808a5a54003009827e0a1810201580b201880b617f80021b2857e4ef80c5000c0021849ee1009c06a5ae804a018802600b80de01b81ce020976200f828658da26a19195c9020c02601a96ba037804a018802e1118646599406f0128a02018406b0128062186802d014c41200d404b01297620a19636735815e5cc404b0098a963cb802e17680de2ca80b601296ba1bd806e5218a2612f87766898c463a381ce8ec895237a9e463989769012c0de0099e2658d8f2e085802e184804a0738b064c596de048872221e404b00b861259980de0099e2658d8a963cb85da01294862898c5a3a3a08200d404b0098216080802e184944203786e21bba23e5b782061c38122120891699b402700b80de0408296009806209f80f618596b9009c1020a5976200b863200996b900bc02e0408296014402f012806a5da802e01880de17f82865d880821bd96ba8d8816604d8579020c02e012806a0a197625da8062037a41a52180821d48dea6b796dd01ac02e0128062037803e13880b601485fe7a39ee21ce9ee61ca87265ae860e5b740535d8802e095802a037402f58d804a018802e00f862100bd6360128062037976a736966600b96de0148102890a4ca5ae4053037829603d857e5ae402f012806254b802e040404b01280525b7809658d8322499809e040806a0a582ce073409f03796de58d832246c90d247983061bb81da73d8a0e2888a0202785f6599885209b8842033803631188460579ea9027c75208b8312572409703780525b786ee01280965aea2d24d6a15628081ce7ec82865d840973c7820a18b82861caa36217495ca029846a7a940530128052599809600c96b9025d76a03786f6177a2a246ca44658d80831c982860299ee5014c0325ae8a0207380525d88b0629ca69a0229635014c2960408a7e014a4460a19635014c1de03785e21bd944246c90d21d4822e12f80ce0b68156204814a95882e9012c04a5ae8f1e028803e5d88a02073804a5ae963665880325b7404b00f9762037804a5998026111820d009c10201a80520738a729a68025012c33e012406b7ed8101014cace2b2a2d6009404b3c480de1bd803e5d88dc228081ce26f8b0629c9fb29a6926649b963645b9dea85f827e76d90160408fae17881de01b9d2208b858e47f81c223987ea06e402f0a5827e012400705787a5000c002001802e3a380ee014a1e207380828819fea0a98069020c05604a80ea17e874a83891b258a83225b4406b29e8f2e03b8132690806a5d6965a5ff96ad01ac1e269e9606130962d014ce8e03ba1e20738ea2012c62258d402f0a5810200f8b2a00180561f3802e5818efe027922a4c8402f01582962138101003d6067be9611001c286015827e040802e18080063cb804a025800e7b380b61e49c15012c0023a38766031402f09f810202f938e0a1965a0008e8e0209e8a58f820a00b8a0614c847100be292344400709f81021c98056020872a3bf80563cb827e04986e204080023a380062ca803e1f384c247c809d001c72a02587ba04982567b8809a02d84e27a182a60018ffa3ee8fb6157827677e802e797847e04b9e6e0bc9dad00bc2120d5866a0469dad000cf2e014802e0a5800100bc06a012805201580c2015804a6908f2e025810200b806a014988a03e86f67b340fb1c9a5ba5b5402f01a80560128052030988a58b802e1f340c3) (packedGroup 6 0x188002002a29220d96ae141936e1778012596400f1e480ed001c15e00182960408002002805617f8a962ca803e1f382863ef8efe00380428a488361b882662198506161916e45d930e4d4a389003c0020028fbe4d199d236c960d001c0060228009001c00603b800e0788a863cb8132000800a3ef804e8ac81ce7ec926e4a3801608692d21a9960e93a81bd005cf2e04c80028ac81ce7ec926e4a381e22a1960617e80163a3a209005c1e258180028ac81ce2c1800a013a16a7faa206341868a583855e2759c0e08d962e38c9af61b3400f0788f2e03b8132002800200da2b200381ce5819fb217e8c5a49b928e86e8f3e53e960d003c0020028fbe01380868ac86420739fb2499926a4859206003961e00681f603c9e6a08f8b0235584e60ca889658886aa9c1832605980c9003c96e22287a2285400b002801601886460008eda21f400b0058056000801e2a1800a00881ce902815e18d800e00d96c63e596962c285b5008c00a0078056009810278996124ef8486008402709f8589002c0561bba20e4d6a15600780027ec800a13681cd002c0160b680561bba20e4d6a156007800a0009fb26b7931607389522c2a2b2045a40a8a78eee057805e8c880ee01684f60668a3a23d86262bf814a07a893d007cefe005800a01580023f396d21bba20e4d4928e85f801e0409cf617f9a66723a0b658a8bae311802a00989be28789c6272a68e1328c3900ac2da12f94163cb80020a9881a20a809a1c680c60c68c4a5ab402700296d201586ee00781023bf9cf658aa20e4d4928e7239a662eb8e8e2a5917685f94163cb80023ff809a37080c65ab822a6f583be2248822093401f002827e00140170078026073827e0408016018800a015800200a96d2590a40a00d90d62c2819100ac5fe2a580023ec86ee8839dda4d4802a6b7a40a057803654082f500ac0025968c5a9028035009c0160188a7a007800a015827e04080261bba20e82d93524d6928e85fa1567ec9416596875a03196ad009c0160188056007827e040800a4ef96d21dd80230319695007c016018800a007961207896d1007c12a0058062002a20e4d6a15600781ce7ec8005007c00a03ba2b2000401700280160078a020738022009961267696d1009dbaa36b9629008c00a583969665896ad007c00209f8102005800a015801e5ab96d23ec97ae1718105007c016015800209f82e60408a020739c167ec927e4718752171848658f84c25ac40170058f1e0028056000808618681ae1ee80b200781fa2ae822612981b6484855e057807220c8ffa04484ea014401f00280ed005ceda000400f0008eee01e400b0038b2a007801600880620028191008dfe600040170a5810207680028b18015007c296040800e07680562ca803e1f3800200780620089baa4eb80660b9963e1309cc1008c0562ca803e1f38296040800e007806200096964efa26a1308066590401f076a2c68909695003c2960408b2a00f87ce01580020a1812a4e096123ec800e5838266178a2d25eb935212f84c2045a17e45d9606073858e01982da29f82fa0189dda979822d003c00200380177f98061003c2860a581022ca803e1f380562a585fe04a96120038fb22029dd9000c0220158002009804658380160188d6a00e4017012802201193aa000960e00782160998056009801600b96ae3ba926649aa05631b802a864826a090940683f8f0e3c18a0200c81ce3a38d1a0c288b207081e62ef816a10096a100ac022011800200a960d00bc0220118002583801e085826601580262ca803e1f3802a3e68a0200c81ce3a38b1600ba05683f880209a8d8e5a981667fe9d2e00d82c25a8402f0098b1601180224cb8fd6348802d012c0220008046583801e08580560099696047a0564998eea5ab808e0974047007805600080263e686f66f38f1201d97ae4d49406141928e011962a00f804a1f380e2130807e581404700780560099bce4d4928e01d8506036806900cc01e085800200c9c1a03b401f0158026007802204082965ab80260159bce4d38c6e0118062505800258a806e71c815e5c9828228081ce192829693890e659680361778b1278c936d01bc1020a5802200081f2015801e009405302b90e626e81527259cfa1d09cd1011c0020a5800500cc2160738022015802a00c804601485da21f82e5014c0560099a6a01880224ea801605796a23488052096963d014cf9a29f81da2c584c272b8752885a0ca03480d646d82420918d92365907666c92523f540470738056036802500cc05600980da0858022000803100ec15e21940335ac803e03b402b1be8055008c056000802601180aa00a80321978fa61b2812a008811e421824a43a85da4649d461a74023000802a008807a581402300a8022186804600f844e0008032197812a009805620c815a2d282021b293823e980aa17d84c253d8d5e363814e5884033008800200e8032584403b008800200e803204a403b008804602a81da00f844e))) (packedGroup 1 0x56000800a0048b2a003800601880020758009004c00601880020029eca000800a1e4962a03b8006)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s13040 : Store4 := (N (N (N (N (L 9733 11757088458443790 215971 47759414) (L 20079518696452 38427 214359 15349182394404) (L 8527424342803602 33481412297 26220194846 31972696072) (L 17071675 126583 16520374444110 17071675)) (N (L 18616839 109267 198949 49216) (L 14103629349 47270115408 201065 21798960) (L 5588619561848556566 28628523 22573764643 13493734508600) (L 21998972989488 34559356649 49176 21998972989488)) (N (L 11415071251 60999 207153 62972000) (L 31317118629 30724709 215971 58499132) (L 16257413657 29679183 99936 16257413657) (L 101959 66451179 47737886 101959)) (N (L 15482395 25473621 205117 29981968392) (L 15183667753 118375 26220194851 34422242926) (L 5660817894048289818 32408983784 26894700608 5660817894048289818) (L 5912387943877872648 51302161470 44073000 5912387943877872648))) (N (N (L 4650039322884967428 16385086166214 198933 48791610) (L 10347921624810502 128735 211297 34418280484) (L 64320165 33481411273 27700010014 20996116) (L 8471211551 60983 17070935568468 8471211551)) (N (L 43855495 15727897109 207141 52467784) (L 7661178377 58981 203117 32002333744) (L 25683650215 62248619 51211318 25683650215) (L 101059 9024343486091448 13768341875736 101059)) (N (L 8139287 114393 202035 12806267106358) (L 31186834084 30722629 201607 32807643196) (L 48590505 63299279 65111672 48590505) (L 52792967 129661 38942 52792967)) (N (L 19662099983374 25473609 219457 31197024264) (L 40831582257 29150759 26220194840 22024308744) (L 33604335282 125557 33337176128 33604335282) (L 31191305412 67500272 28498241576 31191305412))) (N (N (L 26080781446 15187877449 217369 48807994) (L 48059047 25475661 218465 15972892725286) (L 64057508 32407655081 33337176094 31703736340) (L 50165431 16271600233 15384 50165431)) (N (L 9808654857 6128983214411523092 202023 54041676) (L 14105727525 6381115388755739682 199029 29978818616) (L 8668024526163094 121453 83520 8668024526163094) (L 11428729413 9024343214502072 24984450072 11428729413)) (N (L 14433815 114375 219447 17344989535308) (L 61699755 64344805 210303 16247776925758) (L 33334586536 15195755057 26220199990 33334586536) (L 14114132551 34560404205 62971934 14114132551)) (N (L 26147 56994505 211273 58488846) (L 10774259140674578 61197991 51150872 20996104) (L 42429610554 13097123769017444 26894712904 42429610554) (L 20748875 199555 33866971176 20748875))) (N (N (L 9710085 15192072781 213279 52465728) (L 60649127 114383 200035 29978816560) (L 8470687271 8741766846058664 13425306530856 12666416427044) (L 8740696625 13237654830239800 48788504 8740696625)) (N (L 10611334667 32805070020 203051 54050894) (L 7663276553 120515 209269 16385214307384) (L 7664849433 17349582640356 54101582 7664849433) (L 5840189336398889988 63091 33855422488 5840189336398889988)) (N (L 9857679021583380 102039 219451 58482696) (L 62750379 62245541 219519 16797534316612) (L 8202774059 32409246441 26220216374 8202774059) (L 14114132489 34426185964 24444431390 14114132489)) (N (L 91811 63069 210255 58488852) (L 49112723 6489413298765219880 26216517662 25522371592) (L 42445340733 66450165 32263430220 42445340733) (L 14919441935 204035 26891292726 14919441935)))) (N (N (N (L 5639 29850703046 222127 32260022326) (L 60117669 63003 210267 29973575716) (L 48588453 33481412265 51150878 32779575304) (L 8740695583 62071 17070130262094 8740695583)) (N (L 10231303 124627 199973 62971968) (L 7663276583 47270113360 202089 58499120) (L 25684176563 29152811 26216546344 16792278835256) (L 99907 34559349465 65073176 99907)) (N (L 11415071237 36375 208177 65073248) (L 31321313959 27576901 217465 31197024316) (L 16255308313 29152847 62971971 16255308313) (L 20746823 66451131 48788510 20746823)) (N (L 19657937923086 23374409 208189 21798920) (L 40818991656 29151847 26221245475 34423815796) (L 25684698795 30729779 51157056 25684698795) (L 31325523653 34560406257 26887622696 31325523653))) (N (N (L 75399 10892384841 206101 26892341306) (L 10351222039006754 128715 213345 29974093862) (L 48325796 33481411241 28505319454 24717062164) (L 16545335 65400551 32263430240 16545335)) (N (L 52252295 15725791765 208165 27701320776) (L 14103629321 54887 209261 32807643184) (L 6697699689188502 62772907 48842298 6697699689188502) (L 102083 9024343486083256 24447577112 102083)) (N (L 14430743 111303 210231 17341768319030) (L 20486199985162 30722597 211325 67223100) (L 65368759 16524813913294 66123811 65368759) (L 54365831 16807942717 54041630 54365831)) (N (L 18979 31769177 220481 67223048) (L 20905770115624 31247911 24979719704 22032697352) (L 33604335274 16808995443 26894702664 33604335274) (L 31195239110 67498224 44089384 31195239110))) (N (N (L 5509637 15192072783 218393 32261070906) (L 44387975 32817757 220075 34418281510) (L 93751 33481396905 33874049054 31972696084) (L 50164918 16271600185 44060696 50164918)) (N (L 9293627404848132 16796599297220 207143 55617612) (L 7661177353 124645 200053 15349992946744) (L 94777 12815647716463716 34368 94777) (L 13576213061 128635 14181197181976 13576213061)) (N (L 48049811 126687 198969 33855422540) (L 31455794850 61196965 211867 16385215880254) (L 95803 15195742769 13770115551286 95803) (L 14112034313 17626208790764 65073182 14112034313)) (N (L 84643 65385173 214345 29980392462) (L 10774259677545490 119401 51167256 23911752712) (L 21732014455354 13097123365570644 17069324955720 21732014455354) (L 14651005509 199939 12804388058152 14651005509))) (N (N (L 18106885 15192072777 215327 38976) (L 8104935117636742 24202299093072 207203 58488880) (L 8470160935 120427 26216529960 21002288) (L 8740172337 13237654830231608 32792 8740172337)) (N (L 10611334663 61017 198961 55623764) (L 14107828777 8530729332999330 203659 34418290744) (L 16255315481 32274502884 49187 16255315481) (L 28506688194 63083 44060702 28506688194)) (N (L 9857679021583368 126615 198973 29978816520) (L 62750375 64342725 221567 34418296900) (L 8202769947 34557255405 26221248570 8202769947) (L 5912387943877872708 51303214190 24981304350 5912387943877872708)) (N (L 20071465632772 47643 216399 21798932) (L 63796915 6489131342348980264 83486 26327681032) (L 97855 65399525 33337176140 97855) (L 14918915599 206083 47749174 14918915599)))) (N (N (N (L 9735 32002121418 200969 33333768246) (L 30645766818 12182188888462362 212315 15349987703844) (L 64320179 33483510501 26894700574 67149832) (L 17071671 31780407 28505325652 17071671)) (N (L 10235399 108179 202021 65073216) (L 6587436553 52837 209257 31197024304) (L 24878343847 28087851 47737891 34408013880) (L 35395 34559349433 66123800 35395)) (N (L 18977855382532 60951 197939 66123872) (L 31321313957 30726757 219513 31733897276) (L 10981929802813464 29150799 63014512 10981929802813464) (L 27038279 65922747 32798 27038279)) (N (L 19662099985430 31765077 209815 55353352) (L 20905770115624 27577927 51133464 20978696) (L 33737762475 64874163 28505319488 33737762475) (L 31329718981 34560143600 44079144 31329718981))) (N (N (L 99975 13040393805 211225 27697650746) (L 10351220159693830 33612735690 215393 15349182918694) (L 64057522 33483510473 51167262 21002260) (L 16545311 65400503 33337176160 16545311)) (N (L 26618702983 6128983214411523140 197927 52478024) (L 7663276581 58983 205711 67223088) (L 8668436978558118 61707947 51213370 8668436978558118) (L 104131 8777846451450040 14592978742296 104131)) (N (L 8138259 126681 213303 17342305189946) (L 20492646372898 26511909 212349 29980401726) (L 33468804777 123505 66123843 33468804777) (L 102985 13378667733366844 55617566 102985)) (N (L 20003 25473561 222127 58482702) (L 91699 27037223 24982090776 22301133832) (L 33603544234 16808995429 14183106911304 33603544234) (L 31195239108 34560143600 32256352296 31195239108))) (N (N (L 9703941 13040392777 220441 33334816826) (L 60641959 24422989 221537 15349989276714) (L 8470687283 8742248285587624 44123688 32779575316) (L 8740698681 16271069753 12529507520536 8740698681)) (N (L 11279883 29046973636 197931 49228) (L 14107824677 117443 205173 29978828856) (L 8739122713 34020383467 99904 8739122713) (L 13578312261 64123 14593515615256 13578312261)) (N (L 48049799 114327 210235 29973563400) (L 50157223 64346853 213375 34418293822) (L 8471737907 15195230769 26220206134 8471737907) (L 14114132549 34426189044 66123806 14114132549)) (N (L 85667 65385161 216393 67223054) (L 49114803 16270021193 32263430168 24717062152) (L 21732014455354 66448115 27700010060 21732014455354) (L 5984586550283113540 201607 17339889270824 5984586550283113540))) (N (N (L 3936775 43603 218399 54041664) (L 86569 24202299093072 209251 29980392496) (L 5588619561984091158 29153899 13770111881256 26327681072) (L 21998972991544 13237654827085880 38936 21998972991544)) (N (L 13380115 45591 201009 33341632596) (L 14105727497 117349 211321 29980392508) (L 8739115545 33885115620 83552 8739115545) (L 30654171842 63035 12804386476062 30654171842)) (N (L 8140307 8670640303869078 199997 58488840) (L 62477478 64342693 51136030 67223120) (L 16524801579 34557255401 13770116599866 16524801579) (L 5911824443228325896 51303214142 24471694376 5911824443228325896)) (N (L 20079519484450 42523 212309 15346766466084) (L 63792787 33483510503 99870 31165816840) (L 8740697655 65399509 33874049100 8740697655) (L 14918913551 207763 27696602166 14918913551)))) (N (N (N (L 9739 32002121414 206089 33870641206) (L 85543 114379 207763 15972892200996) (L 64317093 32407669417 51157022 22301133844) (L 17071647 61043 16521179750484 17071647)) (N (L 18632199 109141 204069 66123840) (L 14105727527 54885 199021 31733897264) (L 25684176551 62773995 47744566 34409586750) (L 36419 33481405113 12806265531416 36419)) (N (L 77335 12041175985327126 199987 33887942776) (L 31186834086 28625445 199555 32002333756) (L 10985779033828392 63299307 65095288 10985779033828392) (L 54366919 65918651 52465694 54366919)) (N (L 19662099985422 23374361 211265 58499080) (L 40831574568 27577895 99864 20981768) (L 25550480554 8813030826419378 51167296 25550480554) (L 15971962424516 67500280 27692932136 15971962424516))) (N (N (L 99987 13040393801 214297 28502960186) (L 5299825683971458054 25475669 217441 29974100006) (L 64054436 33483510441 32263430174 31165816852) (L 16543263 127609 17349571573872 16543263)) (N (L 9804452357 6128138514200037396 200999 33338486856) (L 6587435529 58987 218023 29977245746) (L 8668436978558102 8812479994762410 32803 8668436978558102) (L 100933 9024343482937528 13768878748696 100933)) (N (L 8138247 111255 214327 17344184227912) (L 20492642436106 62247653 213919 15972899016766) (L 65368745 15195757105 13425310200886 65368745) (L 9816541705 13378667731269692 49182 9816541705)) (N (L 22051 31765017 206149 29978816526) (L 10774259678340642 62771943 26221245464 22838006792) (L 16794286651 16808995413 14595423774792 16794286651) (L 104011 197891 33330098216 104011))) (N (N (L 18092549 15187876425 210207 33871689786) (L 48057991 32815701 197987 34418283562) (L 7664854567 8460291869348008 51204136 67149844) (L 8740698673 13237654830239832 47737880 8740698673)) (N (L 19682827 32805858002 199979 65073228) (L 14103628297 124651 207221 15972897443896) (L 16257413687 34020383461 52528712 16257413687) (L 11428727301 32831035 28476217368 11428727301)) (N (L 7656974857 126663 212283 29974088712) (L 62740135 62245573 215423 28371361860) (L 8471737899 15194169905 14182432414774 8471737899) (L 14112033289 34022746348 12806265531422 14112033289)) (N (L 87715 47699 212301 58482708) (L 48064147 16267907625 33337176088 21002248) (L 42445339194 34022484693 28505319500 42445339194) (L 11687544482993220 203659 47743030 11687544482993220))) (N (N (L 10228231 42515 220447 55617600) (L 6587436581 47270115416 199017 29981968432) (L 5588619561984085014 28628555 26216536104 17617735679032) (L 21998972991536 13237654558650424 55617560 21998972991536)) (N (L 28232461459 42519 203057 33878505556) (L 24874667685 28627557 214393 29981968444) (L 16257413673 122479 49219 16257413673) (L 30657317570 66451187 22565376030 30657317570)) (N (L 8140299 111193 203069 29980392456) (L 62487718 60132005 26216517667 34421718636) (L 5660817894048293914 34557254377 26221254714 5660817894048293914) (L 5912387942937561096 51303210046 25008567336 5912387942937561096)) (N (L 10280713976038404 63051 210263 29973569572) (L 32664022707 32407670441 24470383646 31703736328) (L 8740697631 66448085 27700019278 8740697631) (L 11759150178276422 209815 28501911606 11759150178276422)))))
set_option maxRecDepth 524288 in
private def p13040 : Prog := (q (q (q (packedGroup 6 0x1918e0218d855e153858a002818237e817e37a8de20cd81fa37c82ae3ae867238287921e882e638188c61ca86e21ff897107ec00a04a8dde003864606d8e01003c58a002818237e81fa1718e0237b800e08a8df1083c752126876107ecdee162800a0608dfa05f8dea04e8de20cd81fa0838e06160872a0038df208a8e021a881ca17c887e25d894508ac1b6002400f04a8dde3aa800d07ec12a3778de60ac800f1628106378800a05f8dea0cd818237e812a37780de04e819a21a87e221d88b607282e61a686a21aa87923808dfe1938671002c00a0818de6376858a04e812a377800a0628dfa173800e21b87ea2178e86372400f376858a002818a37e85ce04a8dde04e800e077c2b237b400f037819a065855e001800e0468e9e079400b04a8dda37780de162813a37a800a07e8de608b811621787ea21b888e37b82b2077855e06641fb37a8de208a800a04a8dda377858a04e8dee0838e0607e8dfe19087961f9822507ec58a06385a607e864e1ac867507ec00a1628dea04a8dda377813a3788e0219181fa1d18227037885a21a811a001819d07ec22a378400b37b855604a8dde037878a3788dea0cd81fa162818e1698dda1748e0217585da1568556152812a37780de04e8cc621a886e1f887ea229885e0a3828a04484de001804a123800a2408de6200820e26b8dce38185923aa82ba1ef41fb039858a06385a637685d238085c21558dea04a8dde0378de208b8de60838dee3818336089801e07e85761938dfe1e587de067886a1f9c7e222d82f11f7c12a15b8ddd089c12a152855637780de08987e221a878b067856f01a8dc9089cdea162818e1698dda08b8de637b820e381822622d893e15b4593378833604a8dde037819a21a87e222d893e25882e60b2858a04e864e253882a1b9456f3788336162813a03982e20bc82a61e5820237f856e20a400b04a8dda37780de162813a155855a173819e37e886e21c818a1fa87ee37a885e224822e00281110b2c79637f42331f7801104acde21648dea04a822b0cd8ded04ac12a37c8ec6036812a37c859237a858a04e8de206c8dca0ba885a1f8887622d81ca1a687e6394412b1648dea162813a22287e2216812a3a28dd904ac12a08a858a0b2858a0608dfa08c8de10b2c122301422b162818237e812a041859237a8de208a8de60838dee38182ca37f86aa311423306b86a2380412b22287e221682321a682f616281061648dea04e8de203981a60a98e8a0728dda21e887e060812604881ae04a87ea1fb8dfa1b088ba251878a08a8de60838dee38182e616088291e2ca52008857607c878908cc59237a858a04e86521958e021b0818237680da08c85d2045488b21d88891f9c58a04180e619481a619c82a61e487e5222c58a04e81c637847e70b98ded1e2c78a0b441df036822e07742eb3a2804637c82ea0464747263887607145931d186561644747162817e37680da0628dfa3788e021a882120818dee3818de616086c6164865237f86c21e58a861d1459316482a603981a516fc7e6004459316f8592162817e37680da0848e0637386c601e81e5164c58a04e817e376818a37e85ce22387ea217837f036859204642eb1748edd0b2ccca19480e606982a6162813a33382ea1f8885a222837e37982ca07c82c637c8e8a3768126008835a1464e8b036823204485930118dc90dfc0e21b18ece07742eb378833633286520df8df616480e606982a6162813a22d893e0ba882b1e48672382869a1ad86be3808dfa1ca8e890dfc3520df867a1bf88293b3c22a08b8df23b1c1aa37649672598992250494f11384563b58df520ac3520df8e9a205480702d880620a458b3b18e063b38dea16286c616f458b3b38dea16285bf0818de5162c94e3b18e0637b8dfe1e5858a3738de2038807a3b687e222281e60ac82aa3778df23b085a616f8dfa37d86aa0d287463b7c1b2380496f1b9808a1fe896d3b6cec63818dee2538dfe1e5858a37389621b9844e1158df60d485be0df494f03985b2042492f224897621c474718e85c61998562253898e24b4743178813618a805201587461d084b93b5c3520df4ed306d8df13b3cde237b8336039810a1698dfa05d8bc13b2c99221e4ec716e8ec30398109255c7fe2554ebf26388593aec6b638248631fb886124ec5621ff89393adc6420664eb3216898e21d4eaf264886d3aac2ae37b48170d485be0de47fb1fe88153a9c0e616981093a8c98e21a4e9f2178992223400b00281e13a6c4e211b4e9703985be0424e9325d88493a3c58e00c8101196c65a0694e8b17185f13a1c0de011811939dc9a620b4b2b09f826e0a08b291e3c03e17381190f2c53239d43c70f283c612e43db1e3878a15d43d30f684960f44e832458e7f26788f939ec48a1ee4e770e3840d39cc7861eb4e6f20b89a62064e6b1ee8e6720e892626c4e6313782761cd4e5f0c18e55396c4c2147853d395c0a20324e533808dfe1a78de114dc4da14d40ff03580fd) (q (packedGroup 6 0xc82ba2ee871a1d68b762c980921368bc20c3839a10d854624489a620b89a207780ca2ef85061e183221ef87ae19f859e06f85e218b42bb2f0830a0ae8b75169c77a03082e6156c5222f244bf17e85a61df87a912ecbd62f08032152820e17985c22ef85562f8876a15685262ee84ba1c6891224687562698982124849612f84e613a882e26888e62c98bd22f18b760c380921ee87be034848219f840e2f383f20ed83622f245c315280321de83022dd82ba0308bba06b871a269875624484e63968bd1169c60a15d866a1e087a5157c76a1578e55168c22e024892a0328593236883d162c982227456f2468567260881d152cbc22dd854a0c38bd60aec0320ae828a26889b22698926244883a12e84f6395455f3998289156c0321da85260aa82b212e45571e187a9154c8ce23489a6249882e24880ca153c4f614f42bb00c850613c8e560ae84b9089c30a08982a9014c052268454b0a58bb90aec2ba20b43730dc80c912ece5a14f8bd212f849b110846d114c0a207743c711084650dfc926248437339b80b10d2c09207742eb1db82de1e641d307a82d100cc03207442bb269891100cc2ba2ef86d21be8bd200c8bc10b9c53e24482cb26981af20b89a2065403314b83020b7803206b899a11d899e245853e2f542bb07486fa2f48b760b286f60ae8bba07a8a2a042c10a08542cb2dd86fa2f486f20a58be22ee82bb2f582b71da8e5a0a282b324482af26989a1097c1ea0a5825d0aac7120c287b90a3c912396428b1c4831e1ee4237068857508bc4da14f422b1ee822726881fb26988ce0ce41f72678999077c2fe03080c9074c6f22f841cb10e84c21188e8239641af1da80321ee899a26789a9065ce7a032413707a825d045c92620e41132488926262410320b805326988cd00cc76a1e6400b0a084de02d400726289262094003000803237c8de20cb8ded000cdca378803237c8006379800a37580d60008dda08d813e01181c63ac8111000c10237a8e0a014897600040530408dea3828052378800a375887221f819a07181d2377813a058869a06b8dfa39485e21d2859e18a40030148de20018de60028dd6035884a22481360588dfa17880021d2813604e85a218a86be0458dfd040cde20028dd605681c607e8135000ce0616586c6000405300c8df20018052379400300081e5014c2aa37b4003000810100cc0320148ddd00cc0320028dd606a8de204f8dd9014c0320028dd6035805225d8872378813e37681b606541170028dd603581c9014c0522128115072ce8e37341170028dd6035811604040532248006379800a37580d61548dce01e81de07940330028dd6035803237681aa06d8dde3808dca014887225d884a04d40330728dde002803237541cb06c8e02174837e0728859001c00a37580d60018dea378815a07d8842263885a0898dda08a8dde0ba8dc908ac226376800637a800a3758de2056803300c8dc9089c22637c81f6210898e21a800a37580d606a81b60658ddd089c1f6211899221e800637a800a3758de20568332071420319481a507ececa21141f70018dea0028dd6378815a04d41cb263884204d41973808dca014c64601441370028dd6035813500cc0460358196046854a15580fa00c8051065c0d6216885e2638992210886e03e854e014413704580f5015c95a230405301a819d012c4ea189875900ccea221040173af8841001c0f20028dd60358cca3338de2001813a04f81623768dfa09285e204d80160158052012820208285661b28dce38184ba00c8596040874e2148632243839a0f188de37d834a1158371012cde20028dd6001813e376813a09280f20588dfa1788136372801a03582a607d820a3738e0600c85960128dde04081a2210884a15d898e25d859e21a88be08a8dfd012c0d601a819621c89762128101001c0060128de2001824a03c8cca33381ae06a8e0237c8dee072869a39486a237e8e0a16781861d0419b01a81f9012cdde37b804a210898e21a856e06641cb012832e2118eca072419b0028dd6035819e07e86460ab8ed23804007001898e210804b0028dd6012820a38141170028dd600c8dcd012c0d616580f9001cdda09981da03c800a37580d6216886a0828dce37b8e0608b828a377819a0ae82ae0ad828e0018792382804a38085d21918225012ceba1f2874a3728dfa1738e85001c00a37580d600c80f6213895a25a859633180060678556157864a045811a1b886e6012870a114823a142889a2678909001c00a37585960358006046855a17386e637e859e253428f0028dd60358dfe19087890a2c00a37580d637b803203d884a25d895216581a619586520b28dfe3808e5218e866508bc00a37580d63788dce00c80f6212897622f8dda0a9819a08b8ddd066c86a216819a0658556001811908bc2a60b18df20cb82e108ac2a60028dd60358eb637782c637c8dee0cb87960b941fb035819504ac4e212e400f1638665002cdee04a8dde003864237f85b2) (packedGroup 6 0x841371f18135072c51e0724157055878d035c0d63a340e303881e1067c0e2079411b0368119037c0de06740fb03580f9118c43a118445b10e845903dc0d603d4473264847116fc99216f465b26488b9184c99221144672608465158c98225f446b2678469142c99e23b446f269846d12fc9a622a44b7232894912bc90e20342332638231123c936158447324c856111bc906142446b2428509119c90212340131fc8011112c706111c77a03084b5047c0da04744131c28e61103c4461b3407f112807d102c44211c440711084690ddc3520dd437b0d483790adc53210141a703b81a509cc532102425b14c840d083c532104420303b8201074c0ee196410b10c8c45001c1d2001810a2cd41371bc84be083410b310813630c825a396891a260881e24489a600c8062136878a02d82722fb810a119425b30f81af139846d04dc4ea04d861a06b875e12b83d506bc61a13a87c619d8c4231385262e2843a136853e245899e23e891226984ea024825a2fb871a0f4875a0d786d2116413713a8c4206b86762988a6a04d8c4e13a86f21d5820e1ea8716184874504dce5a24489a62e281360ad8c120428bed06bc4ea19d81ae2e244871a087bd06bcc42396891226980921218c4e04d8c120968bee1bc81ad042ca6207a8109096c7120c78259121c7921f444030d883b9074cc420018486074840219dcc3e11bc44211b4403313829619d8bed031c0c614084011aac38e0f546770ad8b8911bc6fa11b44b313680b615b8535121cb3613a8c321398c3e099829600c80622fb80960a1c4da0ef8e59074c1d21398c3e2cd80320a18c32018826613682962fb8e5a02583bf20189290a1c4ea074cb360a5864a2fb8c3e3968912269871207440073108b3600c8c4a0ef80063138526121867614982861368a6229a853e1d8892230f8926110898a1df846e1cf820a17983d612c839201f802119dc4e21d88c3d001cc4a2cd803219d800630c467731086aa3128b361928c3e396891226986751aacc421aa8c490efc3be1e08b3600c8c3231280071c180061e2c0922e246ab13886aa30f47831388c3e3128c422cd80321e08762313478331286ab39689122698b3619dc706074cb8a02481360968c120bd831e0748bed0efc0322cd8c4a31083be1aa8c4e149876230f84421df844200c8286136853e248891a2498982262881e1cd873e12285e602d816e11a8c363a58e320f5841a19d476310e85261368e5a2458922267892623e898a1d846ab1aa83be3128706310851e00c8b360a184da14f8922249898a1ce85e6310851e2cd84da14f891226988fe10e8b3631084da2e2809212383820f5477f1b4846d1d8c2861b7845a1cf835e17983d11aac64a30f446730481362e243bf00c8b363128c4230c85ee11983be30f446730c8c4a2cd80321198e59121cc3208b8467248891a2498982262881e1aa43bf11080621378286121848a12080b62088826257892623a898a0ef873e0d786d211946ab137828601885ee1aa448711084de0a185ee001873a121898625788ea0ef835e11a4007137828601885ee02d80061ce475302480c91d3c41e0f0405301483410cfc8ce0cf47471e0877e15d474326088e51aac6aa02d46f71058c691b8c77a0c587121ee42e70b9847b11e847618246cb1c28739117c43a11746ab12287390f0c3860f046770e38c3919cc82e269897a1ce455b139855919ac3620ed443310c8c35146c30e1c1827e02484de1468259199c01224387f5192c6fe126463702480b118cc31e395462f0c881d118ac9a623c459f1e186f21ea455b11086ee11b451b26988ce25e881a0d0873a05e80b5040c2fe024833a04081dd12dc31a18243df0f7851900cc0322f78bd62f084d61c184b62ef877a0c087ba26889a615644b712d8bd62f0859e0c38b75167c0322f78706135859e0ae81d22f844b70bd80322f78bd6135859e1c182ba2f884b62ef877a1ee89a226989123968bd211086fe11c8e96088824608744b70c8859d0aec5261da82b9096c82e26880ca14187b9042c10a08685ba085425709584b6096460b39a80c9074c78607441371de8135180c2de0ce45fb1c1877a1ee45e31108e99175c99e22b45c32698895157c0b21578819169c2ae25e445326988fe12341fb0c181fa114459f2ee8b762f083062f5859e269882e2688e5614182a9167c0322f784d6156c912156853d155c5560c9455f269882e2688e56152c5060a241fb20b82de07e44bb23688d50f6c95e23d42d70c7855d0aec7ba08dc2b214f403300c8bd506bc1ea08641370c680c206b40331528bc20ae8bba1c6803212784e62c98bd23968912269882e2dd80920778bbe0c8813500cc2ba2ee871a2f084ba152803228a8a2e1d68b760c38b2613682362f887d21da852618285fa0b980c22ef81ff0f681fd08dcb261368bc22dd830e1698bbe15280320ae8bba1c6875a1678bc6180861228a8a2e1e181ff0c882d20b581fe08d459f12e87c62f6854a))) (q (packedGroup 6 0x7bc1860c984aa1298146048826207b80f212881a615c8725051c14600c42033518d820cd8d69051c1860c986da051825205c8ea608541731918ec216c85ba05c418706186aa04e8cbe34e86fa0578ea63424187059831600c829e3398d3a36a87d61a6818634a81ce01a88761528ea236980de1ad8642368418708081a619581be06186c10c5c3160a485d1059c32a059457b15e859a1658ed636c472701680211c8ccde338833633646ab0c383022e1468f0508031197cdaa0cb8d950f9c0c21d4417b1f3861e1f4417314484a612487ae1aa416734e8d660cd8d79058c162334815e34341630588179054c5320f98ca2329841e32741470518d3232c8152345415b197815a33f816632c415b05c815a32a465f34c8d020578cb5051c65e051814a32d465f346817232b450f144850e1a3865d1aec5de1ae858d1c5c4a212a812e016416f33f8cb205b8d491bbc7ce35646db1b68d950c5c6ee0c586ee2ec831a32440d73a480d505ec17a32a46fb32f817a367413f1be813e0528ca91beccae0578cf916dcd0634d813e347433316d8d95050c1420cc8cfa0588d210ccc14e04f8d0d050ccfe352814234541c71c481c50cac33234d832a34c46ef0c3830a0c08bad1b6cd760cd8d591acc7a21f446973638d520cd8d71174c6960c0831a2df43170c783162ed403f00f85d11aac75a1f3458f14487d21f586f21eb40fb36381b235e40173628ce216386aa00580f90ccc32e0cc8d611aac04617446971aa8be5193c04604645df177853219386b21a546cf2188119174c5d204646cb19688791aac30e2de4677144867512bc4c212b467707a82d9191c64635b8d320588d01090c0a20c7849a09046471918d4a05a8cfd191c15a05d8d0d152c646073854a03744e701185ce0738eb204643c713986ee0f146171348545169c6161d644232c58ae21088afd044c1121ce453714885390d3c0a21c284d60c785a6022c53614f4043009875203484fa02f80ba00e8466022834e010463313780b112dc0fe17d84b621545f31c482b917ac6220f44373024837116fc4f214f45b736f879637141130448539169c4f613c8609152ceae21e44eb0c180a215483390f3c4ea18683cd14dc43e24444af1478539075c412075897a1418e7618c449b228858a045843326b8431123c0c20c6877a0b941c702881c511cc37e14f42e30e182e10bcc51e130842a0d882f1118c12601643db0f6891d0c4c41a0b840570c480c239540130158011071c0c2071445f26b8096119443f39d82ae10cc54a18c43a71da87061ed428b0c88e4d075c28a1698411029c0a607540070c780060a2438f1c187b909dc2761b242b70e382b50e0c4e2192435f1c182b9078c5f211c8941042c0aa078400726c811603440030008c4230d842a30c800604286221068c3a0e08c4a2cd84da0f4835e1aa84e230f83a6313838e0ad85160ffced616b85b61eb43af1b487ad0e9c51e1b78e5a0e2ce82116410b310810a000438331083820e28c390e7c4ea18986a90e2c002001838a311861e0e78c3210a8c350e7c4ea1aa438b10c80010e0c0021068c350bcc45e39f891614e42331c1876a1ee41d707b807d071c77a0c48609047c38210240c7199848d019c122063404308c8811000c00207180662cd8b8a0248c420318c4a13780060e780ae09d83a624480421bf87ce38b404333d8c4a04e8e2a12687261ca84e21148e1e38b8c32010838a075879238682220bc818222f8e0e218811d075cc4a04e8a662978c4e1f686da1b5869a1af86ba3848e2238981d618e893a221439f07180662cd8b8a0248c420318c4a13780060e9839e1bf87ce392439f2468742385844e1268e4610284e20d78c320e784821c883b5071cb362e2809231080c631284de09983ae02d81c602c43af2cd8c4a13785662468545071c0660718c32099844e2cd8b8a0248c420318c4a13780060a48bee1c2839e0e9c4de151439f244891a158873a009813a17a83a6114843e350808a07587fa22041c73108b360318c4a13784e21268c361b4852214e891a15881c50b8c3e20ff41c70018b360a484122fb40672cd8b8a0248c420318c4a137800604e8c3e000843a147853a24489162468e7e158856607182e2117846202c802e1b7872611480420e78066202865a0bc8e190b8cc3e1478b36137800602b82e21b4845a0d784ae30c83ae1cf44af0f485e61cf42e330f8e461158e420e68221071cb360318c4a1378c4230f851e14e891a15985622448e7610e80022e28092001826602c82922fb870a114804207183a61ce41c72cd8026024800604e8a6629781e601980be20284ae032865a22083120b881c638d425707a82550e6c1063b540c70008c422e281ae2cd84da0018c3e1478536244891639d862a39f80c630c8c360d8845e11680ae1b4829e39083832058221031cb36024800604e8a66297839a13a86261aa83d60f48c3a0e0835e031845e01c8076079c026020806616f8809078c0a6) (q (packedGroup 6 0x38c52616840df1b9896617d406b01a84d6090892a12e891a15889121708e761c2826e0c180a208e8042397823e1ce834203486d602e8046173814e0678e9e046406b07e84d6090891607d891212f8e7614980c20bf82de1db82ea04981de0b080ce0af879e1b5863e026806a03780e109dc4160b8417f135830e1c1809205f802a244854e182425714b82e907ec26e07e423b1c280a208e88a20df81160954043010897a2628e760df82571538e5d090c52614f40df24b80dd055c70a09b8306028823e1ce834205580d108cc4d609b84e9084c4ca14a845907bc32204881bd058c6d205841d71b4872d060c42e19a41530c38231036c292048816d01ec46a20c40431c2826e1cd402f2d0800209082a6010830e1c18092300800b07b828215885661628152104802e002823a08f86c601e80d9010c04218b8241010c002095830e01082120a98c961c2828202484de075817a093849a060897a20686c601e823e054800a036c19e3a780d9095c0020a0871e09682120c887ce095829238f421308480430008a76010425b0c38001095c51a2fa8a4201040b31998865010c28202484de1c1830e1da87ba05e89ae26c897a20681161cd800a02c86de010417b39d82ae05e42530a08185093c49a0c78239091c1aa308412b0e48129075cb720758c95090cc2206a8b41084c1aa326420b1e881b706d85aa16b8409081c41a14d42030c7818107cc67e06f419b178819907bc83610c41cf076821906dc5e20de840906cc69209c41ab0248449069c31a17e401700583d1068c42a0d8838a14e419b2058409047c6fe047419700a87b9064c56e08b418f19883ad062c09211141870b7810105fce760ab817d060c096157417f0c3817b0e385061d4417339d82ae03385060e3416f0c88255059c39a064405b04b839201641631cc84761cf415f0708031056c9fe2808021055c14e13940070288005054c4de09d41471da82a9050c77a0c0838d03fc2be22c85d604589aa03f413f0968396008412b1108129049ce761db81de030847e11b410f0d48405041c4da1338b0903fc0c203ec31a06540f712280c9039c61e06340d700d807f01f841a10a8ad901fcaea1078ad500dc3520d583cd00bc28218c402b13c8506168401716b8ed5003c002005800e1b680320568ea605c401700381661b6820200586961ae81b606340170038166005802a06a818d00ac14614482da07c81da03c800e19d802a04f802100ac67e14c872206e83f20438aae28487120904017005800e1b6814614c851205e86be187860e17f87ae1ba802e0b6867614380f200a402f00386da05e851200586be1eb86ea17f860e1878166051853212984aa03b82c6085818209881a200ac5761c883f22ab8b062bf834e284401700381661b6814614484a612481ee1f5858e169875a181862617786961c88202005802a03b82c6194840e15d402b00386da07b849212987d61d6858e17781ba0608221005c5320fc84222c084362b6400f051800e04e82a6049801600b8d5a3358d1236e8cea00a80f621086123a8887a06681ce34b86a606c8dc100bc00e051801604f807e049829212884920398106084818a00885560f585720d4867a36d8dba0cc815236f4017003829e12487ce1e4864a03580160818212062839a3578cf23648d8632e8d7e1b1807a115858200b896d005c0d6124800e0a787ce19287d61a6813a34180161ad86be1e8866e3638d8615e8d823b585c635f83aa00d84b5005c0d60518d06003829e1f381260bd813a14487ae08281420b68d1e00580f9035c492003829e1f3864a1e487d605182a6144815e03f87ae35382120bb8cfe33b80d622f40ff1a6813a1ad86be1e8866e3518d523528d563b585c61608d3e0ea85f624f89423af86120558cfe00d80fd055c17e3458cb2036c0da055415f003829e1f387921f5869a051813a0a981ce1b282ed04fc4a212a846101fc4aa07c807d049c146003829e14484a212482d203c820a07c815e1f587ce1eb86b61af866e06f83d60de8126008816e058832e3678d9a04f8a6d058c4a212483d614c8d863388d820588d8d05bc4a212483d614c8d523518cda35281630fc813e2b6415f14487aa19786ed003c032003818605781a605b874a356415f069800e061815e344874a058415f057816e1d28cd5069c00e051814207a82a105bc16205b41431448141061c1461448206050c2d206a82d904fc3b20ea8cc1003c032061800e00c8146144874a05082063b082d20b685b206c86c2163400f00c81460a982521f587ce1e481a616d82ee231895604f800d069c2060848329003c69a0508cfe1ae86be3548d4e18e800d061cd26356814a33541470618326051824e0a482460a583161c580a606982521f3832a0848335069c0ee0698572008433706e86ba1a3432b14487ae087866e3b04317061832605182920a587d609382533568d26335814a00c41ef1ac858d051c6da07b81860c9814604881ba1ae818d) (packedGroup 6 0x40c27a02d806229b40ff02484da15a8ac22b18522081891a1d081ee28d8ec201883c212c817605a8dd1038c0362af8aba2ad85221348206244891a0ab8742159868a1a1808a2a789de0c384d2271869a0d18092065870e045806207f8a31035c03603f80e22b58ac214880d615040e305980e103fc03603f401f00d807e29c867e00780ff2838166282401f00d801e2b5867e01f80e32b18616035c0f6244401f00d807e29c81ae19f80361a680d6038862a244820612b84d200740e319f869a09d80ce00740d72b08aca09d83da12b40ab078858615f83e9006ca7202a80fe00680e213583021c1817e06982ba106851e2be83822bb401b00680aa2c680fe27b80d62c48e5a2448e760d28a2103fc0aa0068a7203f8ae62b884d605089b20df82062b540ff03880fe29c852202a801a040848e2884103134818e08140ff29c80e202a801a107817e2bd40e30068b1a00b8a19035c4e204340ab0068ad228180422b3406713081a1007cb0e00d8add006c01a281801a2788ace0c680c213680e21d48e76164891226d8a7205b8e5a15180d6007401b019801a279406700689ca0bf815229c842603589e9007c3522c383c62c7401b29c801a0c082de1db81021c6801e099827a01980c203f80fa05e80e207689961a08a4604882622c581ae127861e2c281921d64067007827a09981020c08a1a27c84da09089120ab816e0198a1d007c3020b7876e061833a08a8a1a234847602a401b0418a260c0877a0418a721c783520d1801e00683c626e8a161338a1a396891224682ae1d085661ef87ba1b8816e39e868a1a1870e0568a1e00d8a0a045806227c81ff0a68065045c386107811602d83ba161827a078410729c82fe0d2859226d810605bc77a12141070d28e7624481ae0418a8239685460358b0d040c01e0068102056816e28641030b782fe0308102038826a2ac41931b48255037c99605e869e0374117134874d002c70a0c180a20718009004cc8a06480022d2811600c827a0044117045819332380422ea41170458c2e0008b4a2ea834a39d81ae2448e5a31f411704580da30341173228baa01a8b49033c0f60a34027028849a05c40132ea8c8a1368a9a2a580920c3811600a819202680b60ce81ae0098c7e396851e02089120b9848e03380be0bb803a00441fb036803107dc1f610786f507dcc5a1068c5103dc30e03d41df26a88321de8e7a07741130c380fa0b7833d03bc27e17b870604440eb03a80ee06e41c3135835d06fc47611c41b71c6825d05bc52613680ca05b41370a58135069c4d608d8141067c26a089415305480fa244416f09a816d066c7120934113135811105fc17e063c2b2050417f135854505ec30e1da87be399875105cc71208f416f0be8601055c30e0334153030877a11e8545033c2ae39d80cd04cc52615040fb03082ae39d877a03e411f0c3868203d40f310f80f1034c30e0b240cf03380d21418e7903dce760ab87be1f0850603d41170c388ce23485520ab837e16f8e7903cc91215040df1da879d02ac37e09040671878065026c81a1598e762468099027c37e045809b08b84f61d4406b13680920c78712022802a06f40470c8813207f40430108046000806a13580f2047852214f89120ab830e02687660e3409b000804601a804203c84d6047852214f89120ab80de0c38152135852214f891639f850a24482ae05f8706123838e1f081721dc877602a89d627684fe19f809e02683ca2d9841a055836e0da816301c868a0314157084818e0fa40df1358002011806a01080f2047852214f89120ab80de1d9825a0e340df047830e135852214f89120ab81522458e7e142817e123838e2d784fe10a83620fa8662037415305f81a5047c152147817e1238b6103cc0a60e0864a1bf811e125849e066840a087835203c824a1c9404301180020c384d60108156148853e24482ae05e81422d3404701a862e011415305f8b6d011c4d60008042055852214f891a1588916142806a1e1800e05383fe07e815205b83d2179816217a8045058c5e61c78ea60a88b2a0588221054c522054416f05f8b51055c17e2d5415310a83620fb8dae0f7414f06d86fe0828e7101ac06a2d2817e000406b00084d601a8241037c4d605f81a60eb81f501ac9120ab8151015c02204b816d011c71e1c187d60674043010826e13580a20c185520d0823201a870a070804614f854613d86ae19c8e5d011c70a02889122468e76170856201580d208f873a0bb804617386ce22f4043135804209b830608e86c602885520d0806a1c2815614f8e5a15184f613b8e5e20d856216284661ce823e0e88582172814e0374157244891a39d85c2158815507ec17e2d641f71478459069c1a62da41bf13d860904cc13206f41d7196885d06dc6fe06d87b1067c1d61ea41930dc863613d8191059c386185891218a8311032c472234403f052803d02ac2ae39d830e0e38506032405b02a8059049c0f203b82cd046c62205985e9)))) (q (q (packedGroup 5 0xd088ce10f802718b8c01001c0022e78b4229d8a7e009813a0148c02001800a01a81ae321405300b8025013c1ae01a40272e780022d0803209e8186308802603c8c01009c51a321827a1da8092009843e014881a05281ae02d84ce01a40071da84ce10e826a00980ca08082d6001804e176808202180be02c864d00bcb9e2d0800200b80120158c8609480f2308405700b801206b806a14b80022d08b9e04e80da30880c203e81120b780de1da830e14b843a03080aa04482de01e817a175806e034402f0008b422e78a7a2a0802e31c8056321813632080f201f8c21015c0da091402f2e7805600b8c85015cb422e7800229e8a8206b81360e7806a3208056316830e30883e606280fa1de859212088e226d87be31a837610b80d60d886a238e40f32d0832203680322e7800229e8a821468c8604281b5015c2960298a7a2a08055026c032057827a0d0403f13685f2025826a02681721b8834202d82ee075803d01acc762e680f22ff806a2cf40f303d801218b80f103dc0022cf84da090891203c804231e80f619f829607a8047085821a16e804503ccc1e03c848d01ec07a0f940ff1b4821903cc5221478c6503ac4da02483be08b40e30228c09035c4c6060404701d8045034c77a0b0406f01b8549032c7121178145031c12e029802101ec0c201e40270c7802502ec07604f40ab0c681dd01fc34a399807d014c30a014409b09a8099028c5160b4409b0c284da0ce819e13c80c9014c2aa09a805101fc31a05b40770d5835a083801901cc1f631c8c6210a8c55018c0620a140671de83020ce822a06f88d1017c522019404703a804500dc0a2066401f1368635006c01e27e802e006401f27e8042006ca822a48a7200689fa0078af22b18682109835204780ce2448aee04c83c62be401f0068a8a29c89fa106852215089120478001006c9fa29c801a2a4803601f801e03580e201c805e2b08ac62a8838613480a20c78712081891239d845213e8e55017ca9200d807e1a68a7201780762b58aa614880f101dc03601f8616244843e274405f0c386861a28346136809201a802a027809a1518aaa2708aa626c8912245891a0f885220e1819605580d214287421c3807602e8116018805d01cc0361a689ce03f81ee01c405f02a805e0ed8366058407302484da0d1868a1a1830e00a8546027809a244891624689b205580d21428742065807601c83fa0fd84f602e870e0408a3e28e89be02a811601780c60d983b5) (q (packedGroup 4 0x586c100bc27a130851e14f892a12e8912170830a02581720d0814a0a1400b001851e002802e1238b2200d8006000851e12384c214f89120ab81422e9829a04880020c08006130851e14f89120ab877a1ef867e12381422e980e62e886822e581ba074827100dc006000851e12384c214f89120ab81422e989f627e830224a84ba00c827a01983420b7815e00481362e8402f001800a0008b862cc8a5a2958092029802e00c8026305805a008402f001804230a8296130851e14f891200080ce19f812206e81d20398c260478272306401b033867e0f2400b00b800a07a80a60c8805a04980a20ad801a008402f00181ea00b8b220118b960c88036028843606c8ba1011c006107803700080061478322036803203b80262e9808e06d402f07a8006010802e2d18b3a0a580fe017402f001800202481fa009c27a018400b07a80060008b8e01080ce317867e0a58045001cb9e0008006004802e00d8c220368006004802e3088b42300800a009403700b8c222d0803214680270098c8500bc30e2d08a7a2a081aa03e81c632188ce3008136320809a071802e30040272d086f216787c632080520a7803609a802500dc62e30081ce00d40530c38032057827a) (packedGroup 3 0x5c30e0c28b81002c006130851e00280162cb808a2c84017001800200584c2147853e24a84ba246856624482ae170830a1c4803e1f04017005813a0028006130851e14f891a1d089120ab8e760008a4e2928b82010830e05580e206587522fd8702120850202f829e007802602b801a2fc842a100401b00184c2147853e2448002113801a0468bfa0478c05009c00607282f21b4804a2fc401f130851e14f891a1598916142801e03a803a079842a0d883ed005c00a00184c2147853e24a84ba000844e00c827a00b8b82010830e03380e2024834219f80260578bf2301861a))) (q (packedGroup 2 0x48526123800e002806a01081ae30a401b003800a01a8006156804230a848e1488c6d003c00a01a8006010800e06b8b45003c00a01a814e002806a000830e001802a02789b21ef867e06587021368042004852601d801a2a380e21f380a60038022042812a02e80720a2401b002804d) (q (packedGroup 1 0x13681ae2e9801e004824207089120bd80160ab83a603181f1007c00e002806a06b8ba600080060538b8606985222e4401b2c8800f001801a) (packedGroup 0 0x2806a001800e27e89f6000801a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13040 : (runProg 5 (evenMask 217) (s13040,get4 s13040 0) p13040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h16 h22 h63 h64 h70 h78 h80 h87 h90 h94 h127
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 30 0 [31,28,62] (by decide)
  have Xab:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xac:=zu 27 0 [31,11,59] (by decide)
  have Xad:=zs 34 (by decide)
  have Xae:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xaf:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xag:=zu 30 0 [28,26,14] (by decide)
  have Xah:=zu 26 1 [24,30,18] (by decide)
  have Xaj:=zu 27 1 [26,25,19] (by decide)
  have Xal:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xam:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xan:=zu 30 1 [28,26,22] (by decide)
  have Xao:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xap:=zu 33 0 [35,37,41] (by decide)
  have Xaq:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xar:=zu 35 0 [34,39,51] (by decide)
  have Xas:=zl 29 0 [28,31,25,21,13] (by decide)
  have Xau:=zu 31 0 [30,27,23] (by decide)
  have Xav:=zu 27 0 [26,19,11] (by decide)
  have Xaw:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xax:=zu 28 0 [29,24,20] (by decide)
  have Xay:=zu 35 0 [39,51,3] (by decide)
  have Xaz:=zl 29 0 [31,25,21,13,61] (by decide)
  have XaA:=zu 38 0 [39,54,6] (by decide)
  have XaB:=zu 30 0 [31,26,14] (by decide)
  have XaC:=zs 32 (by decide)
  have XaD:=zu 27 0 [19,11,59] (by decide)
  have XaF:=zu 28 1 [30,24,20] (by decide)
  have XaG:=zu 35 1 [34,33,51] (by decide)
  have XaH:=zu 30 0 [28,26,62] (by decide)
  have XaI:=zl 26 1 [27,24,30,18,10] (by decide)
  have XaK:=zu 27 1 [26,25,59] (by decide)
  have XaM:=zl 28 1 [29,30,20,12,60] (by decide)
  have XaN:=zl 35 1 [34,39,43,51,3] (by decide)
  have XaO:=zl 30 1 [31,28,26,14,62] (by decide)
  have XaP:=zs 27 (by decide)
  have XaQ:=zs 28 (by decide)
  have XaR:=zu 35 0 [34,51,3] (by decide)
  have XaS:=zl 29 0 [28,31,25,21,61] (by decide)
  have XaT:=zu 37 0 [39,33,53] (by decide)
  have XaU:=zu 31 0 [29,27,23] (by decide)
  have XaV:=zu 27 0 [26,11,59] (by decide)
  have XaW:=zl 33 1 [32,35,37,41,1] (by decide)
  have XaX:=zu 28 0 [29,20,12] (by decide)
  have XaY:=zl 35 0 [34,33,39,43,51] (by decide)
  have XaZ:=zs 30 (by decide)
  have Xba:=zu 38 0 [36,54,6] (by decide)
  have Xbb:=zu 30 0 [31,26,62] (by decide)
  have Xbd:=zl 27 0 [26,25,31,19,11] (by decide)
  have Xbe:=zu 28 1 [24,20,60] (by decide)
  have Xbf:=zu 35 1 [33,43,51] (by decide)
  have Xbg:=zu 30 0 [28,14,62] (by decide)
  have Xbh:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xbj:=zu 27 1 [26,19,59] (by decide)
  have Xbk:=zs 35 (by decide)
  have Xbl:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xbm:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xbn:=zu 31 0 [30,29,27] (by decide)
  have Xbo:=zu 27 0 [26,31,11] (by decide)
  have Xbp:=zu 33 0 [37,41,49] (by decide)
  have Xbq:=zu 28 0 [29,30,24] (by decide)
  have Xbr:=zu 35 0 [33,39,51] (by decide)
  have Xbs:=zl 29 0 [28,31,25,13,61] (by decide)
  have Xbt:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xbu:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xbv:=zu 27 0 [31,19,11] (by decide)
  have Xbw:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xbx:=zu 28 0 [29,20,60] (by decide)
  have Xby:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xbz:=zu 30 0 [31,28,26] (by decide)
  have XbA:=zu 38 0 [34,54,6] (by decide)
  have XbB:=zu 30 0 [31,14,62] (by decide)
  have XbD:=zl 27 0 [26,25,31,19,59] (by decide)
  have XbF:=zl 28 1 [29,30,24,20,12] (by decide)
  have XbG:=zl 35 1 [34,33,39,43,51] (by decide)
  have XbH:=zu 30 0 [26,14,62] (by decide)
  have XbI:=zl 26 1 [27,24,30,10,58] (by decide)
  have XbJ:=zs 33 (by decide)
  have XbK:=zu 27 1 [25,19,59] (by decide)
  have XbL:=zu 35 0 [34,33,3] (by decide)
  have XbM:=zu 29 0 [28,31,61] (by decide)
  have XbN:=zs 36 (by decide)
  have XbO:=zu 31 0 [30,29,23] (by decide)
  have XbP:=zu 27 0 [26,31,59] (by decide)
  have XbQ:=zu 33 0 [37,41,1] (by decide)
  have XbR:=zu 28 0 [29,30,20] (by decide)
  have XbS:=zu 35 0 [33,51,3] (by decide)
  have XbT:=zl 29 0 [28,25,21,13,61] (by decide)
  have XbU:=zl 37 0 [36,39,33,45,5] (by decide)
  have XbV:=zl 31 0 [30,29,23,15,63] (by decide)
  have XbW:=zu 27 0 [31,19,59] (by decide)
  have XbX:=zl 33 1 [32,37,41,49,1] (by decide)
  have XbY:=zl 28 0 [29,30,24,12,60] (by decide)
  have XbZ:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xca:=zu 30 0 [31,28,14] (by decide)
  have Xcb:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xcd:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xce:=zc 8 (by decide)
  have Xcf:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xch:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xci:=zu 51 1 [50,59,35] (by decide)
  have Xcj:=zs 58 (by decide)
  have Xcl:=zu 19 0 [18,17,51] (by decide)
  have Xcm:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xcn:=zl 26 0 [24,30,18,10,58] (by decide)
  have Xcp:=zu 59 1 [58,63,51] (by decide)
  have Xcq:=zu 9 0 [8,11,41] (by decide)
  have Xcs:=zu 19 1 [18,17,51] (by decide)
  have Xcu:=zu 54 0 [55,62,38] (by decide)
  have Xcx:=zu 23 0 [19,31,55] (by decide)
  have Xcy:=zs 50 (by decide)
  have Xcz:=zl 55 1 [54,53,51,39,23] (by decide)
  have XcA:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XcB:=zl 38 1 [36,34,46,54,6] (by decide)
  have XcC:=zl 18 0 [19,16,22,26,2] (by decide)
  have XcE:=zu 25 1 [27,17,57] (by decide)
  have XcF:=zu 51 1 [49,59,35] (by decide)
  have XcI:=zu 41 0 [45,57,9] (by decide)
  have XcJ:=zu 19 0 [18,27,3] (by decide)
  have XcM:=zl 59 1 [58,57,63,51,27] (by decide)
  have XcP:=zl 19 1 [17,23,27,3,51] (by decide)
  have XcR:=zc 1 (by decide)
  have XcS:=zu 54 1 [55,38,22] (by decide)
  have XcT:=zl 14 0 [15,10,6,30,46] (by decide)
  have XcV:=zl 23 0 [22,21,31,7,55] (by decide)
  have XcX:=zs 57 (by decide)
  have XcY:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XcZ:=zu 39 0 [38,35,55] (by decide)
  have Xda:=zu 18 1 [19,22,26] (by decide)
  have Xdc:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xdd:=zu 51 1 [55,35,19] (by decide)
  have Xde:=zu 3 0 [11,19,35] (by decide)
  have Xdf:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xdg:=zu 19 0 [17,23,51] (by decide)
  have Xdh:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xdi:=zs 53 (by decide)
  have Xdj:=zl 59 1 [57,63,51,43,27] (by decide)
  have Xdm:=zu 20 1 [22,28,52] (by decide)
  have Xdo:=zu 55 0 [54,51,23] (by decide)
  have Xdr:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xdt:=zl 57 0 [56,59,61,49,25] (by decide)
  have Xdu:=zc 0 (by decide)
  have Xdw:=zu 39 0 [37,47,55] (by decide)
  have Xdx:=zu 18 1 [22,26,50] (by decide)
  have Xdz:=zu 26 0 [27,30,18] (by decide)
  have XdA:=zl 51 1 [50,49,59,35,19] (by decide)
  have XdB:=zl 59 0 [58,57,63,51,27] (by decide)
  have XdC:=zu 6 0 [4,14,38] (by decide)
  have XdD:=zl 41 1 [40,45,33,57,9] (by decide)
  have XdE:=zu 19 0 [23,27,3] (by decide)
  have XdG:=zl 53 1 [52,55,49,61,21] (by decide)
  have XdH:=zl 11 0 [10,9,15,27,43] (by decide)
  have XdJ:=zu 22 1 [20,30,54] (by decide)
  have XdL:=zu 55 1 [54,53,51] (by decide)
  have XdO:=zu 24 1 [25,28,8] (by decide)
  have XdP:=zl 51 0 [50,49,55,59,19] (by decide)
  have XdQ:=zu 57 1 [59,61,25] (by decide)
  have XdS:=zl 38 1 [39,36,34,46,6] (by decide)
  have XdT:=zc 11 (by decide)
  have XdU:=zu 17 1 [19,25,49] (by decide)
  have XdW:=zu 25 1 [24,27,17] (by decide)
  have XdX:=zu 51 1 [50,59,19] (by decide)
  have Xeb:=zu 19 0 [18,23,27] (by decide)
  have Xec:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xed:=zu 26 1 [27,24,30] (by decide)
  have Xef:=zu 59 1 [63,51,43] (by decide)
  have Xeg:=zu 9 0 [11,1,41] (by decide)
  have Xei:=zu 19 1 [18,27,51] (by decide)
  have Xek:=zu 54 0 [52,62,38] (by decide)
  have Xel:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xen:=zl 23 0 [22,21,19,31,7] (by decide)
  have Xer:=zu 39 0 [38,37,35] (by decide)
  have Xes:=zl 18 0 [19,16,22,26,50] (by decide)
  have Xeu:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xev:=zu 51 1 [49,59,19] (by decide)
  have Xey:=zu 41 0 [33,57,9] (by decide)
  have Xez:=zu 19 0 [18,3,51] (by decide)
  have XeC:=zl 59 1 [58,57,63,43,27] (by decide)
  have XeF:=zl 20 0 [21,22,16,28,4] (by decide)
  have XeH:=zl 54 1 [55,52,50,62,38] (by decide)
  have XeL:=zu 57 0 [56,59,61] (by decide)
  have XeN:=zu 39 0 [38,47,55] (by decide)
  have XeO:=zu 18 1 [19,22,2] (by decide)
  have XeQ:=zs 26 (by decide)
  have XeR:=zu 51 1 [59,35,19] (by decide)
  have XeS:=zl 3 0 [2,1,7,19,35] (by decide)
  have XeT:=zl 41 1 [40,43,45,33,57] (by decide)
  have XeU:=zu 19 0 [17,27,3] (by decide)
  have XeW:=zl 53 0 [52,55,49,61,21] (by decide)
  have XeX:=zs 60 (by decide)
  have Xfa:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xfc:=zu 55 0 [54,39,23] (by decide)
  have Xff:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xfg:=zs 51 (by decide)
  have Xfh:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xfj:=zu 39 0 [35,47,55] (by decide)
  have Xfk:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xfl:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xfm:=zu 26 0 [24,30,18] (by decide)
  have Xfn:=zs 52 (by decide)
  have Xfo:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xfp:=zu 6 0 [2,14,38] (by decide)
  have Xfr:=zu 19 0 [23,27,51] (by decide)
  have Xfs:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xft:=zc 2 (by decide)
  have Xfu:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xfv:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xfx:=zu 22 1 [18,30,54] (by decide)
  have Xfz:=zu 55 1 [54,53,63] (by decide)
  have XfA:=zl 17 0 [16,19,21,25,1] (by decide)
  have XfC:=zu 24 1 [25,28,56] (by decide)
  have XfD:=zl 51 0 [50,49,55,35,19] (by decide)
  have XfE:=zu 57 1 [59,49,25] (by decide)
  have XfG:=zl 38 1 [39,36,46,54,6] (by decide)
  have XfH:=zl 17 1 [16,19,21,1,49] (by decide)
  have XfI:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XfJ:=zu 25 1 [24,27,57] (by decide)
  have XfK:=zu 51 1 [49,55,59] (by decide)
  have XfO:=zu 19 0 [18,23,3] (by decide)
  have XfQ:=zu 26 1 [27,24,18] (by decide)
  have XfS:=zu 59 1 [63,51,27] (by decide)
  have XfT:=zl 9 0 [8,13,1,25,41] (by decide)
  have XfV:=zu 19 1 [17,27,51] (by decide)
  have XfX:=zu 54 0 [50,62,38] (by decide)
  have XfY:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xga:=zc 5 (by decide)
  have Xgb:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xgf:=zu 39 0 [38,37,47] (by decide)
  have Xgg:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xgh:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xgi:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xgj:=zu 51 1 [55,59,35] (by decide)
  have Xgl:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xgm:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xgn:=zu 19 0 [17,23,27] (by decide)
  have Xgq:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xgt:=zl 20 0 [21,22,16,28,52] (by decide)
  have Xgv:=zs 55 (by decide)
  have Xgy:=zs 24 (by decide)
  have XgA:=zu 57 0 [59,61,49] (by decide)
  have XgC:=zu 39 0 [37,35,47] (by decide)
  have XgD:=zu 18 1 [19,22,50] (by decide)
  have XgF:=zu 26 0 [27,24,30] (by decide)
  have XgG:=zl 51 1 [50,49,55,59,19] (by decide)
  have XgH:=zu 59 0 [57,51,27] (by decide)
  have XgJ:=zl 41 1 [40,43,45,33,9] (by decide)
  have XgK:=zu 19 0 [17,27,51] (by decide)
  have XgM:=zu 53 1 [52,55,61] (by decide)
  have XgP:=zu 22 1 [20,18,30] (by decide)
  have XgR:=zu 55 0 [53,51,23] (by decide)
  have XgU:=zu 24 1 [25,26,28] (by decide)
  have XgV:=zu 51 0 [55,59,35] (by decide)
  have XgW:=zu 57 1 [56,61,25] (by decide)
  have XgZ:=zs 19 (by decide)
  have Xha:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xhb:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xhd:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xhg:=zu 19 0 [23,3,51] (by decide)
  have Xhh:=zs 49 (by decide)
  have Xhi:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xhk:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xhl:=zl 22 1 [23,20,18,6,54] (by decide)
  have Xhn:=zu 55 1 [54,51,63] (by decide)
  have Xho:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xhq:=zu 24 1 [25,8,56] (by decide)
  have Xhr:=zu 51 1 [50,55,59] (by decide)
  have Xhs:=zu 57 1 [59,41,25] (by decide)
  have Xht:=zc 4 (by decide)
  have Xhv:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xhw:=zs 18 (by decide)
  have Xhy:=zu 25 1 [24,17,57] (by decide)
  have Xhz:=zu 51 1 [49,55,19] (by decide)
  have XhC:=zs 41 (by decide)
  have XhD:=zu 19 0 [18,23,51] (by decide)
  have XhF:=zu 26 1 [27,30,18] (by decide)
  have XhH:=zu 59 1 [51,43,27] (by decide)
  have XhI:=zs 10 (by decide)
  have XhJ:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XhK:=zl 19 1 [18,23,27,3,51] (by decide)
  have XhM:=zu 54 1 [55,52,22] (by decide)
  have XhN:=zl 14 0 [15,12,6,30,46] (by decide)
  have XhP:=zl 23 0 [22,21,19,7,55] (by decide)
  have XhR:=zl 56 1 [57,58,60,40,24] (by decide)
  have XhT:=zu 39 0 [38,35,47] (by decide)
  have XhU:=zl 18 0 [19,16,26,2,50] (by decide)
  have XhW:=zl 25 1 [24,29,17,9,57] (by decide)
  have XhX:=zu 51 1 [55,59,19] (by decide)
  have XhY:=zs 59 (by decide)
  have XhZ:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xia:=zu 19 0 [17,23,3] (by decide)
  have Xic:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xid:=zl 59 1 [58,63,51,43,27] (by decide)
  have Xig:=zl 20 0 [21,22,16,4,52] (by decide)
  have Xii:=zu 55 0 [54,53,23] (by decide)
  have Xil:=zl 24 0 [25,26,28,16,56] (by decide)
  have Xin:=zu 57 0 [59,61,41] (by decide)
  have Xip:=zu 39 0 [37,35,55] (by decide)
  have Xiq:=zu 18 1 [22,26,2] (by decide)
  have Xis:=zu 26 0 [27,24,18] (by decide)
  have Xit:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xiu:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xiw:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xix:=zu 19 0 [17,3,51] (by decide)
  have Xiz:=zu 53 1 [55,49,61] (by decide)
  have XiA:=zu 11 0 [9,3,27] (by decide)
  have XiC:=zu 22 1 [20,18,54] (by decide)
  have XiE:=zu 55 0 [51,39,23] (by decide)
  have XiH:=zu 24 1 [25,26,8] (by decide)
  have XiI:=zu 51 0 [59,35,19] (by decide)
  have XiJ:=zu 57 1 [59,61,41] (by decide)
  have XiM:=zu 19 0 [18,17,23] (by decide)
  have XiN:=zl 47 0 [46,45,43,63,15] (by decide)
  have XiO:=zl 26 0 [27,30,18,10,58] (by decide)
  have XiQ:=zl 59 0 [57,63,51,43,27] (by decide)
  have XiR:=zl 8 1 [9,10,12,24,40] (by decide)
  have XiT:=zu 19 1 [18,17,27] (by decide)
  have XiV:=zs 54 (by decide)
  have XiX:=zs 43 (by decide)
  have XiY:=zl 22 1 [23,18,30,6,54] (by decide)
  have Xja:=zu 55 1 [53,51,63] (by decide)
  have Xjb:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xjd:=zu 24 1 [26,28,56] (by decide)
  have Xje:=zu 51 1 [50,55,19] (by decide)
  have Xjf:=zu 57 1 [61,41,25] (by decide)
  have Xjg:=zc 6 (by decide)
  have Xjh:=zc 3 (by decide)
  have Xjl:=zu 3 1 [1,11,35] (by decide)
  have Xjm:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xjn:=zu 38 0 [39,36,34] (by decide)
  have Xjp:=zu 21 1 [23,17,5] (by decide)
  have Xjq:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xjs:=zu 53 1 [52,55,37] (by decide)
  have Xjt:=zu 27 1 [25,19,11] (by decide)
  have Xju:=zu 55 1 [51,63,23] (by decide)
  have Xjv:=zu 47 1 [43,39,15] (by decide)
  have Xjx:=zu 22 1 [20,18,6] (by decide)
  have Xjy:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xjz:=zu 6 1 [4,14,22] (by decide)
  have XjA:=zu 26 0 [30,18,10] (by decide)
  have XjB:=zu 39 1 [38,37,47] (by decide)
  have XjC:=zl 53 1 [52,55,61,37,21] (by decide)
  have XjD:=zu 15 1 [14,13,31] (by decide)
  have XjE:=zu 28 0 [30,24,20] (by decide)
  have XjF:=zu 37 0 [36,33,53] (by decide)
  have XjG:=zl 51 1 [50,55,59,35,19] (by decide)
  have XjI:=zs 17 (by decide)
  have XjJ:=zu 57 1 [56,59,25] (by decide)
  have XjK:=zu 19 1 [17,23,51] (by decide)
  have XjL:=zu 33 1 [35,41,1] (by decide)
  have XjM:=zu 20 1 [21,22,52] (by decide)
  have XjN:=zu 35 0 [34,33,51] (by decide)
  have XjO:=zl 3 1 [2,1,7,19,35] (by decide)
  have XjP:=zu 53 0 [52,55,37] (by decide)
  have XjQ:=zl 10 1 [11,8,14,2,26] (by decide)
  have XjR:=zu 55 1 [54,51,39] (by decide)
  have XjS:=zu 30 1 [31,28,22] (by decide)
  have XjT:=zl 21 1 [20,23,17,29,53] (by decide)
  have XjU:=zu 51 0 [55,59,19] (by decide)
  have XjV:=zu 5 1 [4,21,37] (by decide)
  have XjW:=zl 25 1 [24,27,29,17,57] (by decide)
  have XjX:=zs 39 (by decide)
  have XjZ:=zu 27 1 [31,11,59] (by decide)
  have Xka:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xkb:=zu 59 1 [58,57,51] (by decide)
  have Xkc:=zu 22 1 [20,6,54] (by decide)
  have Xkd:=zu 6 1 [2,14,38] (by decide)
  have Xke:=zu 39 1 [38,47,55] (by decide)
  have Xkf:=zu 54 0 [55,52,62] (by decide)
  have Xkg:=zu 15 1 [13,11,31] (by decide)
  have Xkh:=zu 28 0 [24,20,60] (by decide)
  have Xkj:=zu 19 1 [18,17,23] (by decide)
  have Xkk:=zu 3 0 [2,11,19] (by decide)
  have Xkm:=zl 9 0 [11,13,1,25,41] (by decide)
  have Xkn:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xkp:=zu 55 0 [54,51,39] (by decide)
  have Xkq:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xks:=zu 57 1 [59,61,49] (by decide)
  have Xkt:=zu 19 1 [23,27,3] (by decide)
  have Xku:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xkw:=zs 4 (by decide)
  have Xkx:=zu 24 1 [25,26,56] (by decide)
  have Xky:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xkz:=zu 53 0 [55,61,37] (by decide)
  have XkA:=zu 27 1 [26,31,11] (by decide)
  have XkB:=zu 55 1 [54,39,23] (by decide)
  have XkC:=zu 18 1 [19,26,50] (by decide)
  have XkD:=zu 30 1 [28,26,14] (by decide)
  have XkF:=zu 22 1 [23,20,54] (by decide)
  have XkG:=zu 35 1 [33,39,3] (by decide)
  have XkH:=zl 5 1 [4,7,1,21,37] (by decide)
  have XkI:=zu 53 1 [55,61,21] (by decide)
  have XkJ:=zl 55 1 [53,51,63,39,23] (by decide)
  have XkK:=zu 19 0 [18,27,51] (by decide)
  have XkL:=zu 31 1 [30,27,63] (by decide)
  have XkM:=zu 59 1 [57,63,51] (by decide)
  have XkN:=zu 22 1 [30,6,54] (by decide)
  have XkP:=zs 8 (by decide)
  have XkQ:=zu 26 1 [27,30,58] (by decide)
  have XkR:=zu 39 1 [35,47,55] (by decide)
  have XkS:=zu 19 1 [18,23,27] (by decide)
  have XkT:=zu 23 1 [22,21,55] (by decide)
  have XkU:=zl 37 0 [39,33,45,53,5] (by decide)
  have XkV:=zu 41 0 [45,33,9] (by decide)
  have XkW:=zu 17 1 [19,25,1] (by decide)
  have XkX:=zl 19 1 [18,17,23,27,3] (by decide)
  have XkZ:=zu 21 1 [20,23,53] (by decide)
  have Xla:=zu 35 0 [33,43,3] (by decide)
  have Xlc:=zu 24 1 [26,28,8] (by decide)
  have Xld:=zu 38 1 [39,36,6] (by decide)
  have Xle:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xlf:=zu 11 1 [10,3,27] (by decide)
  have Xlg:=zu 27 1 [26,11,59] (by decide)
  have Xli:=zu 55 1 [53,63,39] (by decide)
  have Xlj:=zu 18 1 [22,2,50] (by decide)
  have Xlk:=zs 31 (by decide)
  have Xll:=zu 22 1 [23,30,6] (by decide)
  have Xlm:=zu 35 1 [39,43,3] (by decide)
  have Xln:=zl 6 0 [7,4,2,14,22] (by decide)
  have Xlo:=zu 26 0 [27,30,10] (by decide)
  have Xlp:=zu 53 1 [61,37,21] (by decide)
  have Xlq:=zu 14 1 [15,10,6] (by decide)
  have Xlr:=zl 56 0 [57,58,60,40,24] (by decide)
  have Xls:=zu 31 1 [27,23,15] (by decide)
  have Xlu:=zl 22 1 [23,20,30,6,54] (by decide)
  have Xlw:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xly:=zu 26 1 [24,30,58] (by decide)
  have Xlz:=zl 39 1 [38,37,47,55,7] (by decide)
  have XlA:=zu 54 1 [55,50,38] (by decide)
  have XlB:=zu 28 1 [30,20,60] (by decide)
  have XlC:=zl 57 0 [56,59,49,41,25] (by decide)
  have XlD:=zl 33 0 [32,35,37,49,1] (by decide)
  have XlE:=zu 3 1 [2,11,19] (by decide)
  have XlF:=zu 23 1 [21,19,31] (by decide)
  have XlG:=zu 37 1 [39,53,5] (by decide)
  have XlI:=zl 55 0 [54,53,51,63,23] (by decide)
  have XlJ:=zu 17 1 [25,1,49] (by decide)
  have XlK:=zu 57 1 [49,41,25] (by decide)
  have XlN:=zl 20 0 [22,16,28,4,52] (by decide)
  have XlO:=zu 3 1 [11,19,35] (by decide)
  have XlP:=zu 38 0 [39,34,6] (by decide)
  have XlR:=zu 55 1 [54,53,39] (by decide)
  have XlT:=zu 21 1 [23,17,53] (by decide)
  have XlV:=zu 53 1 [52,55,21] (by decide)
  have XlX:=zu 55 1 [51,39,23] (by decide)
  have XlY:=zu 19 0 [18,17,27] (by decide)
  have XlZ:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xma:=zu 47 1 [43,63,15] (by decide)
  have Xmb:=zl 59 0 [58,57,51,43,27] (by decide)
  have Xmd:=zu 51 1 [50,35,19] (by decide)
  have Xme:=zu 6 1 [4,14,38] (by decide)
  have Xmf:=zu 39 1 [38,37,55] (by decide)
  have Xmg:=zu 15 1 [14,13,47] (by decide)
  have Xmh:=zu 28 0 [30,24,12] (by decide)
  have Xmk:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xml:=zl 9 0 [8,11,13,1,25] (by decide)
  have Xmn:=zu 55 0 [54,53,51] (by decide)
  have Xmp:=zu 57 1 [56,61,41] (by decide)
  have Xmq:=zu 19 1 [17,27,3] (by decide)
  have Xmr:=zu 33 1 [37,41,49] (by decide)
  have Xmt:=zu 20 1 [21,28,4] (by decide)
  have Xmu:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xmv:=zu 53 0 [52,61,37] (by decide)
  have Xmw:=zs 11 (by decide)
  have Xmx:=zu 27 1 [26,25,11] (by decide)
  have Xmz:=zu 55 1 [54,51,23] (by decide)
  have XmA:=zu 30 1 [31,28,14] (by decide)
  have XmC:=zu 22 1 [23,20,18] (by decide)
  have XmD:=zu 35 1 [34,39,3] (by decide)
  have XmE:=zu 51 0 [55,35,19] (by decide)
  have XmF:=zu 5 1 [1,13,21] (by decide)
  have XmG:=zu 53 1 [55,49,37] (by decide)
  have XmH:=zs 14 (by decide)
  have XmI:=zu 27 1 [19,11,59] (by decide)
  have XmJ:=zl 31 0 [29,27,23,15,63] (by decide)
  have XmK:=zu 22 1 [18,30,6] (by decide)
  have XmL:=zu 6 1 [2,22,38] (by decide)
  have XmM:=zu 39 1 [37,35,47] (by decide)
  have XmN:=zu 54 0 [55,50,62] (by decide)
  have XmO:=zu 15 1 [13,11,47] (by decide)
  have XmP:=zl 28 0 [29,30,24,20,12] (by decide)
  have XmQ:=zu 57 0 [56,59,41] (by decide)
  have XmR:=zu 3 0 [1,11,19] (by decide)
  have XmS:=zl 23 0 [22,19,31,7,55] (by decide)
  have XmT:=zl 37 0 [36,39,33,53,5] (by decide)
  have XmU:=zl 26 1 [24,30,18,10,58] (by decide)
  have XmV:=zu 19 1 [23,27,51] (by decide)
  have XmY:=zl 38 0 [39,34,46,54,6] (by decide)
  have XmZ:=zu 53 0 [49,61,37] (by decide)
  have Xna:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xnb:=zu 27 1 [26,31,59] (by decide)
  have Xnc:=zu 18 1 [19,2,50] (by decide)
  have Xnd:=zu 30 1 [28,22,14] (by decide)
  have Xng:=zu 22 1 [23,18,30] (by decide)
  have Xnh:=zl 51 0 [50,49,59,35,19] (by decide)
  have Xni:=zs 6 (by decide)
  have Xnj:=zu 53 1 [55,37,21] (by decide)
  have Xnk:=zs 56 (by decide)
  have Xnl:=zu 31 1 [30,23,15] (by decide)
  have Xnn:=zu 59 1 [57,63,27] (by decide)
  have Xno:=zl 22 1 [23,20,18,30,6] (by decide)
  have Xnp:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xnr:=zu 26 1 [27,18,10] (by decide)
  have Xns:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xnt:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xnu:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xnw:=zu 57 0 [59,49,41] (by decide)
  have Xnx:=zu 19 1 [18,23,3] (by decide)
  have Xny:=zu 33 0 [35,41,49] (by decide)
  have Xnz:=zl 3 0 [2,1,11,19,35] (by decide)
  have XnA:=zu 23 1 [22,19,31] (by decide)
  have XnB:=zu 37 1 [36,33,5] (by decide)
  have XnC:=zu 55 0 [53,39,23] (by decide)
  have XnD:=zu 57 1 [61,49,41] (by decide)
  have XnE:=zl 19 1 [18,17,23,27,51] (by decide)
  have XnG:=zu 21 1 [20,17,5] (by decide)
  have XnJ:=zu 38 1 [39,54,6] (by decide)
  have XnK:=zl 53 0 [52,49,61,37,21] (by decide)
  have XnL:=zu 11 1 [15,3,27] (by decide)
  have XnM:=zu 27 1 [25,31,19] (by decide)
  have XnN:=zu 55 1 [53,63,23] (by decide)
  have XnO:=zu 18 1 [26,2,50] (by decide)
  have XnP:=zu 59 0 [51,43,27] (by decide)
  have XnR:=zu 22 1 [23,30,54] (by decide)
  have XnS:=zu 35 1 [39,51,3] (by decide)
  have XnT:=zu 51 1 [50,55,35] (by decide)
  have XnU:=zl 6 0 [7,4,2,22,38] (by decide)
  have XnV:=zu 26 0 [27,18,10] (by decide)
  have XnW:=zl 53 1 [52,55,49,61,37] (by decide)
  have XnX:=zu 14 1 [15,6,30] (by decide)
  have XnY:=zu 28 0 [29,24,12] (by decide)
  have Xoa:=zu 31 1 [27,15,63] (by decide)
  have Xoc:=zu 59 1 [63,43,27] (by decide)
  have Xof:=zl 8 0 [9,10,12,24,40] (by decide)
  have Xog:=zu 26 1 [24,18,10] (by decide)
  have Xoh:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xoi:=zu 54 1 [55,50,22] (by decide)
  have Xok:=zu 19 1 [18,3,51] (by decide)
  have Xom:=zu 3 1 [2,11,35] (by decide)
  have Xon:=zu 23 1 [21,19,55] (by decide)
  have Xoo:=zu 37 1 [33,53,5] (by decide)
  have Xor:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xot:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xou:=zs 20 (by decide)
  have Xov:=zu 20 1 [21,22,28] (by decide)
  have Xow:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xox:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xoy:=zl 24 0 [25,26,28,16,8] (by decide)
  have XoB:=zu 55 1 [54,53,23] (by decide)
  have XoE:=zu 21 1 [23,5,53] (by decide)
  have XoF:=zu 51 0 [49,59,35] (by decide)
  have XoG:=zu 5 1 [4,13,21] (by decide)
  have XoH:=zu 53 1 [52,61,37] (by decide)
  have XoI:=zu 27 1 [25,11,59] (by decide)
  have XoK:=zu 55 1 [63,39,23] (by decide)
  have XoL:=zu 19 0 [18,17,3] (by decide)
  have XoM:=zu 47 1 [39,63,15] (by decide)
  have XoO:=zu 22 1 [20,30,6] (by decide)
  have XoP:=zl 35 1 [34,33,43,51,3] (by decide)
  have XoQ:=zu 6 1 [4,22,38] (by decide)
  have XoR:=zl 26 0 [27,24,18,10,58] (by decide)
  have XoS:=zu 39 1 [38,35,47] (by decide)
  have XoT:=zl 53 1 [55,49,61,37,21] (by decide)
  have XoU:=zu 15 1 [14,11,31] (by decide)
  have XoV:=zu 28 0 [30,20,60] (by decide)
  have XoX:=zu 37 0 [33,45,53] (by decide)
  have XoY:=zl 9 0 [8,11,1,25,41] (by decide)
  have XoZ:=zu 55 0 [54,53,39] (by decide)
  have Xpa:=zu 33 1 [37,41,1] (by decide)
  have Xpb:=zu 20 1 [21,28,52] (by decide)
  have Xpc:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xpd:=zu 53 0 [55,49,61] (by decide)
  have Xpe:=zu 11 0 [10,9,3] (by decide)
  have Xpg:=zu 55 1 [54,63,39] (by decide)
  have Xph:=zu 30 1 [31,26,22] (by decide)
  have Xpj:=zs 1 (by decide)
  have Xpk:=zu 22 1 [23,20,30] (by decide)
  have Xpl:=zu 35 1 [34,51,3] (by decide)
  have Xpm:=zu 5 1 [1,13,37] (by decide)
  have Xpn:=zu 53 1 [55,49,21] (by decide)
  have Xpo:=zu 14 0 [12,6,30] (by decide)
  have Xpp:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xpq:=zu 31 1 [30,27,23] (by decide)
  have Xpr:=zu 59 1 [58,63,27] (by decide)
  have Xps:=zu 6 1 [14,22,38] (by decide)
  have Xpt:=zu 39 1 [37,35,55] (by decide)
  have Xpu:=zu 15 1 [13,31,47] (by decide)
  have Xpv:=zl 28 0 [29,30,24,20,60] (by decide)
  have Xpx:=zu 57 0 [56,61,41] (by decide)
  have Xpy:=zu 19 1 [18,17,3] (by decide)
  have XpA:=zu 23 1 [22,21,19] (by decide)
  have XpB:=zl 37 0 [36,39,45,53,5] (by decide)
  have XpC:=zu 17 1 [19,21,25] (by decide)
  have XpD:=zu 19 1 [23,3,51] (by decide)
  have XpG:=zu 21 1 [20,23,17] (by decide)
  have XpH:=zu 35 0 [33,39,3] (by decide)
  have XpJ:=zl 38 0 [36,34,46,54,6] (by decide)
  have XpK:=zl 53 0 [52,55,49,61,37] (by decide)
  have XpL:=zu 27 1 [26,19,11] (by decide)
  have XpM:=zu 55 1 [53,51,39] (by decide)
  have XpN:=zu 30 1 [26,22,14] (by decide)
  have XpO:=zs 47 (by decide)
  have XpP:=zl 58 1 [59,56,62,50,26] (by decide)
  have XpQ:=zu 22 1 [23,18,6] (by decide)
  have XpR:=zu 35 1 [33,51,3] (by decide)
  have XpS:=zl 51 0 [50,55,59,35,19] (by decide)
  have XpT:=zu 53 1 [49,61,37] (by decide)
  have XpU:=zu 28 0 [29,30,12] (by decide)
  have XpW:=zu 31 1 [30,23,63] (by decide)
  have XpX:=zu 59 1 [57,51,27] (by decide)
  have XpZ:=zl 22 1 [23,20,18,30,54] (by decide)
  have Xqc:=zu 26 1 [27,18,58] (by decide)
  have Xqd:=zl 39 1 [38,37,35,47,7] (by decide)
  have Xqe:=zu 54 1 [55,52,38] (by decide)
  have Xqg:=zu 57 0 [61,49,41] (by decide)
  have Xqh:=zu 19 1 [18,23,51] (by decide)
  have Xqi:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xqj:=zu 23 1 [22,19,55] (by decide)
  have Xqk:=zu 37 1 [36,53,5] (by decide)
  have Xqm:=zu 17 1 [21,25,1] (by decide)
  have Xqo:=zu 57 1 [61,49,25] (by decide)
  have Xqp:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xqr:=zu 21 1 [20,17,53] (by decide)
  have Xqu:=zu 38 1 [36,54,6] (by decide)
  have Xqv:=zl 53 0 [55,49,61,37,21] (by decide)
  have Xqw:=zu 11 1 [3,27,43] (by decide)
  have Xqx:=zu 27 1 [25,31,11] (by decide)
  have Xqy:=zu 55 1 [53,39,23] (by decide)
  have XqA:=zu 22 1 [23,6,54] (by decide)
  have XqB:=zu 35 1 [43,51,3] (by decide)
  have XqC:=zl 6 0 [7,2,14,22,38] (by decide)
  have XqD:=zu 26 0 [27,18,58] (by decide)
  have XqE:=zl 14 1 [12,10,6,30,46] (by decide)
  have XqG:=zu 31 1 [23,15,63] (by decide)
  have XqJ:=zl 22 1 [20,18,30,6,54] (by decide)
  have XqK:=zl 36 1 [37,38,32,52,4] (by decide)
  have XqL:=zu 26 1 [24,18,58] (by decide)
  have XqM:=zl 39 1 [37,35,47,55,7] (by decide)
  have XqO:=zl 57 0 [59,61,49,41,25] (by decide)
  have XqP:=zu 19 1 [17,23,27] (by decide)
  have XqQ:=zl 33 0 [32,37,41,49,1] (by decide)
  have XqR:=zu 3 1 [2,19,35] (by decide)
  have XqS:=zu 23 1 [21,31,55] (by decide)
  have XqT:=zl 37 1 [36,39,33,45,53] (by decide)
  have XqW:=zl 55 0 [53,51,63,39,23] (by decide)
  have XqZ:=zu 20 1 [21,22,4] (by decide)
  have Xrb:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xrc:=zu 38 0 [36,34,6] (by decide)
  have Xrd:=zu 27 1 [26,25,31] (by decide)
  have Xre:=zl 18 0 [16,22,26,2,50] (by decide)
  have Xrf:=zu 30 1 [31,28,26] (by decide)
  have Xri:=zu 21 1 [17,5,53] (by decide)
  have Xrj:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xrk:=zu 5 1 [4,13,37] (by decide)
  have Xrl:=zu 53 1 [52,61,21] (by decide)
  have Xrn:=zu 27 1 [31,19,59] (by decide)
  have Xrp:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xrq:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xrr:=zs 2 (by decide)
  have Xrs:=zu 51 1 [49,55,35] (by decide)
  have Xrt:=zu 6 1 [2,14,22] (by decide)
  have Xru:=zu 39 1 [38,35,55] (by decide)
  have Xrv:=zu 15 1 [14,11,47] (by decide)
  have Xrw:=zu 28 0 [24,20,12] (by decide)
  have Xry:=zu 19 0 [27,3,51] (by decide)
  have XrB:=zs 3 (by decide)
  have XrC:=zu 57 1 [56,41,25] (by decide)
  have XrD:=zu 19 1 [17,3,51] (by decide)
  have XrE:=zu 33 1 [41,49,1] (by decide)
  have XrG:=zu 20 1 [22,28,4] (by decide)
  have XrH:=zu 35 0 [34,39,3] (by decide)
  have XrI:=zl 3 1 [1,7,11,19,35] (by decide)
  have XrJ:=zu 53 0 [55,49,37] (by decide)
  have XrK:=zu 11 0 [10,9,27] (by decide)
  have XrL:=zu 27 1 [26,31,19] (by decide)
  have XrM:=zu 55 1 [54,63,23] (by decide)
  have XrN:=zu 18 1 [19,26,2] (by decide)
  have XrP:=zu 22 1 [23,20,6] (by decide)
  have XrQ:=zu 35 1 [33,39,51] (by decide)
  have XrR:=zu 5 1 [13,21,37] (by decide)
  have XrS:=zu 39 0 [38,37,55] (by decide)
  have XrT:=zu 53 1 [55,61,37] (by decide)
  have XrU:=zl 55 1 [54,51,63,39,23] (by decide)
  have XrV:=zu 31 1 [30,27,15] (by decide)
  have XrW:=zu 59 1 [58,51,27] (by decide)
  have XrY:=zu 22 1 [18,6,54] (by decide)
  have Xsa:=zu 51 1 [49,35,19] (by decide)
  have Xsb:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xsc:=zu 39 1 [37,47,55] (by decide)
  have Xsd:=zl 15 1 [14,11,7,31,47] (by decide)
  have Xsf:=zl 3 0 [2,1,7,11,19] (by decide)
  have Xsg:=zu 23 1 [22,21,31] (by decide)
  have Xsh:=zl 37 0 [36,33,45,53,5] (by decide)
  have Xsi:=zu 27 0 [26,31,19] (by decide)
  have Xsj:=zu 55 0 [53,51,39] (by decide)
  have Xsk:=zu 17 1 [19,21,49] (by decide)
  have Xsl:=zu 19 1 [27,3,51] (by decide)
  have Xsm:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xso:=zu 21 1 [20,23,5] (by decide)
  have Xsp:=zu 35 0 [33,43,51] (by decide)
  have Xss:=zu 38 1 [39,36,54] (by decide)
  have Xst:=zu 55 1 [53,51,23] (by decide)
  have Xsv:=zu 22 1 [23,18,54] (by decide)
  have Xsw:=zu 35 1 [39,43,51] (by decide)
  have Xsx:=zl 51 0 [49,55,59,35,19] (by decide)
  have Xsy:=zu 53 1 [49,61,21] (by decide)
  have Xsz:=zl 14 0 [12,10,6,30,46] (by decide)
  have XsA:=zu 28 0 [29,30,60] (by decide)
  have XsB:=zu 31 1 [30,15,63] (by decide)
  have XsF:=zl 39 1 [38,37,35,55,7] (by decide)
  have XsG:=zu 28 1 [30,24,60] (by decide)
  have XsI:=zu 19 1 [18,27,3] (by decide)
  have XsJ:=zl 3 0 [1,7,11,19,35] (by decide)
  have XsK:=zu 23 1 [22,31,55] (by decide)
  have XsL:=zu 37 1 [39,33,5] (by decide)
  have XsO:=zu 27 0 [26,19,59] (by decide)
  have XsP:=zl 55 0 [54,53,51,63,39] (by decide)
  have XsQ:=zu 17 1 [21,25,49] (by decide)
  have XsS:=zu 21 1 [20,5,53] (by decide)
  have XsV:=zl 38 1 [39,36,34,46,54] (by decide)
  have XsW:=zl 11 1 [10,9,3,27,43] (by decide)
  have XsX:=zu 27 1 [25,31,59] (by decide)
  have XsY:=zu 55 1 [51,63,39] (by decide)
  have Xta:=zl 6 0 [4,2,14,22,38] (by decide)
  have Xtb:=zu 39 1 [38,37,35] (by decide)
  have Xtc:=zu 15 1 [14,13,11] (by decide)
  have Xte:=zl 31 1 [30,29,27,23,63] (by decide)
  have Xtf:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xth:=zs 23 (by decide)
  have Xti:=zs 37 (by decide)
  have Xtj:=zu 26 1 [30,18,58] (by decide)
  have Xtk:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xtl:=zu 57 1 [56,59,61] (by decide)
  have Xtm:=zu 19 1 [17,23,3] (by decide)
  have Xtn:=zu 33 1 [35,37,41] (by decide)
  have Xtp:=zu 3 1 [1,11,19] (by decide)
  have Xtq:=zu 23 1 [19,31,55] (by decide)
  have Xtr:=zs 38 (by decide)
  have Xtt:=zp true [21,26,47] [] 0 0 (by decide)
  have Xtu:=zb 42 2 (by decide)
  have Xtv:=zp false [17,27] [46] 0 1 (by decide)
  have Xtw:=zp true [14,26] [32] 0 1 (by decide)
  have Xtx:=zp false [3,39,54] [] 0 0 (by decide)
  have Xty:=zb 17 0 (by decide)
  have Xtz:=zb 51 1 (by decide)
  have XtA:=zp false [27,33,39] [] 0 0 (by decide)
  have XtB:=zp true [11,21,47] [] 0 0 (by decide)
  have XtC:=zp true [21,47,55] [] 0 0 (by decide)
  have XtD:=zp false [29,39] [46] 0 1 (by decide)
  have XtE:=zp true [21,47] [32] 0 1 (by decide)
  have XtG:=zb 29 3 (by decide)
  have XtH:=zp false [54,63] [46] 0 1 (by decide)
  have XtI:=zp true [31,35] [32] 0 1 (by decide)
  have XtJ:=zl 62 0 [63,58,54,46,30] (by decide)
  have XtK:=zp true [19,21,31] [] 0 0 (by decide)
  have XtL:=zb 9 0 (by decide)
  have XtM:=zp true [21,28,31] [] 0 0 (by decide)
  have XtN:=zb 47 0 (by decide)
  have XtO:=zp false [17,63] [46] 0 1 (by decide)
  have XtP:=zp true [14,38] [32] 0 1 (by decide)
  have XtQ:=zb 17 4 (by decide)
  have XtR:=zb 53 2 (by decide)
  have XtS:=zp false [23,54] [46] 0 1 (by decide)
  have XtT:=zp true [21,26] [32] 0 1 (by decide)
  have XtU:=zp true [11,26,35] [] 0 0 (by decide)
  have XtV:=zb 24 2 (by decide)
  have XtW:=zp true [26,28,31] [] 0 0 (by decide)
  have XtX:=zs 61 (by decide)
  have XtY:=zb 31 4 (by decide)
  have XtZ:=zp false [3,51] [46] 0 1 (by decide)
  have Xua:=zp true [11,26] [32] 0 1 (by decide)
  have Xub:=zp false [3,17,23] [] 0 0 (by decide)
  have Xuc:=zp true [31,59] [32] 0 1 (by decide)
  have Xud:=zl 63 1 [62,61,55,47,31] (by decide)
  have Xue:=zb 11 3 (by decide)
  have Xuf:=zp true [21,28,47] [] 0 0 (by decide)
  have Xug:=zb 47 4 (by decide)
  have Xuh:=zp false [18,51] [46] 0 1 (by decide)
  have Xui:=zp true [14,59] [32] 0 1 (by decide)
  have Xuj:=zp true [11,14,21] [] 0 0 (by decide)
  have Xuk:=zb 18 2 (by decide)
  have Xul:=zb 57 0 (by decide)
  have Xum:=zp false [27,29] [46] 0 1 (by decide)
  have Xun:=zp true [11,28,37] [] 0 0 (by decide)
  have Xuo:=zb 26 4 (by decide)
  have Xup:=zb 62 0 (by decide)
  have Xuq:=zp false [30,53] [46] 0 1 (by decide)
  have Xur:=zp true [26,31] [32] 0 1 (by decide)
  have Xus:=zu 61 1 [63,57,53] (by decide)
  have Xut:=zp true [14,21,55] [] 0 0 (by decide)
  have Xuu:=zb 35 0 (by decide)
  have Xuv:=zp false [6,29] [46] 0 1 (by decide)
  have Xuw:=zp true [11,31] [32] 0 1 (by decide)
  have Xux:=zp false [3,23,39] [] 0 0 (by decide)
  have Xuy:=zp true [35,47] [32] 0 1 (by decide)
  have Xuz:=zp true [19,21,61] [] 0 0 (by decide)
  have XuA:=zb 14 1 (by decide)
  have XuB:=zb 48 1 (by decide)
  have XuC:=zp false [23,27] [46] 0 1 (by decide)
  have XuD:=zp true [11,21,28] [] 0 0 (by decide)
  have XuE:=zb 20 2 (by decide)
  have XuF:=zb 57 5 (by decide)
  have XuG:=zp false [27,54] [46] 0 1 (by decide)
  have XuI:=zp true [11,47,61] [] 0 0 (by decide)
  have XuJ:=zb 28 4 (by decide)
  have XuK:=zp false [3,23] [46] 0 1 (by decide)
  have XuL:=zb 62 4 (by decide)
  have XuM:=zp true [26,47] [32] 0 1 (by decide)
  have XuN:=zl 61 1 [63,57,53,45,29] (by decide)
  have XuO:=zp true [14,26,31] [] 0 0 (by decide)
  have XuP:=zb 38 0 (by decide)
  have XuQ:=zp true [14,19] [32] 0 1 (by decide)
  have XuR:=zp false [3,30,39] [] 0 0 (by decide)
  have XuS:=zp true [37,55] [32] 0 1 (by decide)
  have XuT:=zp true [21,26,55] [] 0 0 (by decide)
  have XuU:=zb 44 0 (by decide)
  have XuV:=zp false [17,29] [46] 0 1 (by decide)
  have XuW:=zp true [14,31] [32] 0 1 (by decide)
  have XuX:=zp false [3,39,57] [] 0 0 (by decide)
  have XuY:=zp true [38,59] [32] 0 1 (by decide)
  have XuZ:=zb 17 1 (by decide)
  have Xva:=zp true [21,31,55] [] 0 0 (by decide)
  have Xvb:=zb 51 2 (by decide)
  have Xvc:=zp false [23,39] [46] 0 1 (by decide)
  have Xvd:=zp true [19,47] [32] 0 1 (by decide)
  have Xve:=zp true [11,21,59] [] 0 0 (by decide)
  have Xvf:=zb 23 5 (by decide)
  have Xvg:=zp true [21,47,59] [] 0 0 (by decide)
  have Xvh:=zp false [29,51] [46] 0 1 (by decide)
  have Xvi:=zp true [21,55] [32] 0 0 (by decide)
  have Xvk:=zp true [14,21,28] [] 0 0 (by decide)
  have Xvl:=zb 29 5 (by decide)
  have Xvm:=zp false [3,39] [40] 0 0 (by decide)
  have Xvn:=zp false [57,63] [46] 0 1 (by decide)
  have Xvo:=zp true [31,37] [32] 0 1 (by decide)
  have Xvp:=zu 63 1 [61,59,55] (by decide)
  have Xvq:=zb 9 4 (by decide)
  have Xvr:=zb 47 1 (by decide)
  have Xvs:=zp false [18,23] [46] 0 1 (by decide)
  have Xvt:=zp true [14,41] [32] 0 1 (by decide)
  have Xvu:=zp true [47,55] [32] 0 1 (by decide)
  have Xvv:=zb 17 5 (by decide)
  have Xvw:=zb 53 5 (by decide)
  have Xvx:=zp false [23,57] [46] 0 1 (by decide)
  have Xvy:=zp true [11,26,37] [] 0 0 (by decide)
  have Xvz:=zb 26 0 (by decide)
  have XvA:=zp true [26,47,61] [] 0 0 (by decide)
  have XvB:=zb 61 0 (by decide)
  have XvC:=zp false [29,63] [46] 0 1 (by decide)
  have XvD:=zu 61 0 [57,53,29] (by decide)
  have XvE:=zb 31 5 (by decide)
  have XvF:=zp false [3,63] [46] 0 1 (by decide)
  have XvG:=zp false [3,17,39] [] 0 0 (by decide)
  have XvH:=zp true [35,37] [32] 0 1 (by decide)
  have XvI:=zl 63 1 [62,59,55,47,31] (by decide)
  have XvJ:=zb 11 4 (by decide)
  have XvK:=zp true [21,28,55] [] 0 0 (by decide)
  have XvL:=zc 10 (by decide)
  have XvM:=zp false [18,63] [46] 0 1 (by decide)
  have XvN:=zp true [14,61] [32] 0 1 (by decide)
  have XvO:=zb 18 4 (by decide)
  have XvP:=zb 57 1 (by decide)
  have XvQ:=zp false [27,30] [46] 0 1 (by decide)
  have XvR:=zu 33 0 [35,37,49] (by decide)
  have XvS:=zb 27 0 (by decide)
  have XvT:=zp true [37,47,61] [] 0 0 (by decide)
  have XvU:=zp false [30,54] [46] 0 1 (by decide)
  have XvV:=zp true [26,35] [32] 0 1 (by decide)
  have XvW:=zl 61 1 [60,63,57,53,45] (by decide)
  have XvX:=zp true [14,21,59] [] 0 0 (by decide)
  have XvY:=zb 35 2 (by decide)
  have XvZ:=zp false [6,30] [46] 0 1 (by decide)
  have Xwa:=zp true [11,47] [32] 0 1 (by decide)
  have Xwb:=zp false [3,24,39] [] 0 0 (by decide)
  have Xwc:=zp true [35,59] [32] 0 1 (by decide)
  have Xwd:=zb 0 1 (by decide)
  have Xwe:=zp true [19,28,31] [] 0 0 (by decide)
  have Xwf:=zb 14 2 (by decide)
  have Xwg:=zb 48 4 (by decide)
  have Xwh:=zp false [23,29] [46] 0 1 (by decide)
  have Xwi:=zp true [19,31] [32] 0 1 (by decide)
  have Xwj:=zp false [23,29,39] [] 0 0 (by decide)
  have Xwk:=zp true [11,21,31] [] 0 0 (by decide)
  have Xwl:=zb 23 0 (by decide)
  have Xwm:=zp true [21,41,47] [] 0 0 (by decide)
  have Xwn:=zp false [27,63] [46] 0 1 (by decide)
  have Xwp:=zb 29 0 (by decide)
  have Xwq:=zp false [3,27] [46] 0 1 (by decide)
  have Xwr:=zb 62 5 (by decide)
  have Xws:=zp true [28,31] [32] 0 1 (by decide)
  have Xwt:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xwu:=zp true [14,28,31] [] 0 0 (by decide)
  have Xwv:=zb 38 3 (by decide)
  have Xww:=zp false [3,33,39] [] 0 0 (by decide)
  have Xwx:=zp true [37,59] [32] 0 1 (by decide)
  have Xwy:=zb 0 4 (by decide)
  have Xwz:=zb 3 1 (by decide)
  have XwA:=zp true [21,26,59] [] 0 0 (by decide)
  have XwB:=zb 44 1 (by decide)
  have XwC:=zp false [17,30] [46] 0 1 (by decide)
  have XwD:=zp true [14,35] [32] 0 1 (by decide)
  have XwE:=zp false [3,39,63] [] 0 0 (by decide)
  have XwF:=zp true [41,47] [32] 0 1 (by decide)
  have XwG:=zb 17 2 (by decide)
  have XwH:=zp true [21,31,59] [] 0 0 (by decide)
  have XwI:=zb 51 5 (by decide)
  have XwJ:=zp false [23,51] [46] 0 1 (by decide)
  have XwK:=zp true [11,21,61] [] 0 0 (by decide)
  have XwL:=zb 24 0 (by decide)
  have XwM:=zp true [21,47,61] [] 0 0 (by decide)
  have XwN:=zb 59 4 (by decide)
  have XwO:=zp false [29,53] [46] 0 1 (by decide)
  have XwP:=zp true [21,55] [32] 0 1 (by decide)
  have XwS:=zp false [3,39] [40] 1 0 (by decide)
  have XwT:=zp true [11,14] [32] 0 1 (by decide)
  have XwU:=zp false [3,6,39] [] 0 0 (by decide)
  have XwV:=zp true [31,41] [32] 0 1 (by decide)
  have XwW:=zl 63 1 [62,61,59,55,31] (by decide)
  have XwX:=zb 11 0 (by decide)
  have XwY:=zb 47 2 (by decide)
  have XwZ:=zp false [18,27] [46] 0 1 (by decide)
  have Xxa:=zp true [14,47] [32] 0 1 (by decide)
  have Xxb:=zp true [47,59] [32] 0 1 (by decide)
  have Xxc:=zb 18 0 (by decide)
  have Xxd:=zp false [23,63] [46] 0 1 (by decide)
  have Xxe:=zb 26 1 (by decide)
  have Xxf:=zp true [28,47,61] [] 0 0 (by decide)
  have Xxg:=zb 61 1 (by decide)
  have Xxh:=zp false [30,39] [46] 0 1 (by decide)
  have Xxi:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xxj:=zp true [14,21,41] [] 0 0 (by decide)
  have Xxk:=zp false [6,23] [46] 0 1 (by decide)
  have Xxl:=zp false [3,18,39] [] 0 0 (by decide)
  have Xxm:=zp true [35,38] [32] 0 1 (by decide)
  have Xxn:=zl 63 1 [61,59,55,47,31] (by decide)
  have Xxo:=zp true [19,21,55] [] 0 0 (by decide)
  have Xxp:=zb 11 5 (by decide)
  have Xxq:=zb 47 5 (by decide)
  have Xxr:=zp false [20,30] [46] 0 1 (by decide)
  have Xxs:=zp true [11,19,26] [] 0 0 (by decide)
  have Xxt:=zb 20 0 (by decide)
  have Xxu:=zp true [21,37,47] [] 0 0 (by decide)
  have Xxv:=zb 57 3 (by decide)
  have Xxw:=zp false [27,39] [46] 0 1 (by decide)
  have Xxx:=zp true [21,31] [32] 0 1 (by decide)
  have Xxz:=zb 28 0 (by decide)
  have XxA:=zp false [3,17] [46] 0 1 (by decide)
  have XxB:=zb 62 1 (by decide)
  have XxC:=zp false [30,63] [46] 0 1 (by decide)
  have XxD:=zl 61 1 [60,63,57,45,29] (by decide)
  have XxE:=zp true [14,21,61] [] 0 0 (by decide)
  have XxF:=zb 35 3 (by decide)
  have XxG:=zp false [6,63] [46] 0 1 (by decide)
  have XxH:=zp true [11,55] [32] 0 1 (by decide)
  have XxI:=zp false [3,27,39] [] 0 0 (by decide)
  have XxJ:=zp true [37,38] [32] 0 1 (by decide)
  have XxK:=zp true [19,47,61] [] 0 0 (by decide)
  have XxL:=zb 14 4 (by decide)
  have XxM:=zb 48 5 (by decide)
  have XxN:=zp false [23,30] [46] 0 1 (by decide)
  have XxO:=zb 23 1 (by decide)
  have XxP:=zp true [21,41,59] [] 0 0 (by decide)
  have XxQ:=zb 59 0 (by decide)
  have XxR:=zp false [29,30] [46] 0 1 (by decide)
  have XxS:=zp true [21,47] [16] 1 0 (by decide)
  have XxU:=zp true [14,19,28] [] 0 0 (by decide)
  have XxV:=zb 29 1 (by decide)
  have XxW:=zp false [3,29] [46] 0 1 (by decide)
  have XxX:=zp true [14] [16,32] 0 1 (by decide)
  have XxY:=zl 62 0 [63,60,58,46,30] (by decide)
  have XxZ:=zb 41 1 (by decide)
  have Xya:=zp false [17,18] [46] 0 1 (by decide)
  have Xyb:=zp false [3,39,51] [] 0 0 (by decide)
  have Xyc:=zp true [37,61] [32] 0 1 (by decide)
  have Xyd:=zp true [21,26,38] [] 0 0 (by decide)
  have Xye:=zb 3 4 (by decide)
  have Xyf:=zp true [21,26,61] [] 0 0 (by decide)
  have Xyg:=zp false [17,51] [46] 0 1 (by decide)
  have Xyh:=zp true [41,55] [32] 0 1 (by decide)
  have Xyi:=zb 17 3 (by decide)
  have Xyj:=zb 53 0 (by decide)
  have Xyk:=zp false [23,53] [46] 0 1 (by decide)
  have Xyl:=zp false [30,39,63] [] 0 0 (by decide)
  have Xym:=zp true [11,26,28] [] 0 0 (by decide)
  have Xyn:=zb 24 1 (by decide)
  have Xyo:=zp false [29,54] [46] 0 1 (by decide)
  have Xyq:=zp true [14,21,35] [] 0 0 (by decide)
  have Xyr:=zb 31 0 (by decide)
  have Xys:=zp false [3,39] [46] 0 1 (by decide)
  have Xyt:=zp true [11,21] [32] 0 1 (by decide)
  have Xyu:=zp false [3,9,39] [] 0 0 (by decide)
  have Xyv:=zp true [31,47] [32] 0 1 (by decide)
  have Xyw:=zl 63 1 [62,61,59,47,31] (by decide)
  have Xyx:=zb 11 2 (by decide)
  have Xyy:=zp true [21,28,41] [] 0 0 (by decide)
  have Xyz:=zb 47 3 (by decide)
  have XyA:=zp false [18,29] [46] 0 1 (by decide)
  have XyB:=zp true [14,55] [32] 0 1 (by decide)
  have XyC:=zp true [55,61] [32] 0 1 (by decide)
  have XyD:=zb 18 1 (by decide)
  have XyE:=zc 9 (by decide)
  have XyF:=zp true [11,28,35] [] 0 0 (by decide)
  have XyG:=zb 26 2 (by decide)
  have XyH:=zp true [35,37,61] [] 0 0 (by decide)
  have XyI:=zc 7 (by decide)
  have XyJ:=zp false [30,51] [46] 0 1 (by decide)
  have XyK:=zl 61 0 [60,63,53,45,29] (by decide)
  have XyL:=zp true [14,21,47] [] 0 0 (by decide)
  have XyM:=zb 33 4 (by decide)
  have XyN:=zp false [6,27] [46] 0 1 (by decide)
  have XyO:=zp false [3,20,39] [] 0 0 (by decide)
  have XyP:=zp true [35,41] [32] 0 1 (by decide)
  have XyQ:=zb 0 0 (by decide)
  have XyR:=zb 14 0 (by decide)
  have XyS:=zb 48 0 (by decide)
  have XyT:=zp false [20,63] [46] 0 1 (by decide)
  have XyU:=zp true [11,21,26] [] 0 0 (by decide)
  have XyV:=zb 20 1 (by decide)
  have XyW:=zb 57 4 (by decide)
  have XyX:=zp false [27,51] [46] 0 1 (by decide)
  have XyY:=zp true [21,35] [32] 0 1 (by decide)
  have Xza:=zb 28 1 (by decide)
  have Xzb:=zp false [3,18] [46] 0 1 (by decide)
  have Xzc:=zb 62 2 (by decide)
  have Xzd:=zp true [26,38] [32] 0 1 (by decide)
  have Xze:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xzf:=zp true [14,26,28] [] 0 0 (by decide)
  have Xzg:=zb 37 1 (by decide)
  have Xzh:=zp false [9,23] [46] 0 1 (by decide)
  have Xzi:=zp false [3,29,39] [] 0 0 (by decide)
  have Xzj:=zp true [37,41] [32] 0 1 (by decide)
  have Xzk:=zp true [21,26,31] [] 0 0 (by decide)
  have Xzl:=zb 14 5 (by decide)
  have Xzm:=zb 51 0 (by decide)
  have Xzn:=zp false [23,33] [46] 0 1 (by decide)
  have Xzo:=zp false [27,30,63] [] 0 0 (by decide)
  have Xzp:=zp true [11,21,41] [] 0 0 (by decide)
  have Xzq:=zb 23 2 (by decide)
  have Xzr:=zp true [21,41,61] [] 0 0 (by decide)
  have Xzs:=zb 59 2 (by decide)
  have Xzt:=zp false [29,33] [46] 0 1 (by decide)
  have Xzv:=zp true [14,19,31] [] 0 0 (by decide)
  have Xzw:=zb 29 2 (by decide)
  have Xzx:=zp false [3,30] [46] 0 1 (by decide)
  have Xzy:=zp false [53,63] [46] 0 1 (by decide)
  have Xzz:=zl 62 0 [63,60,54,46,30] (by decide)
  have XzA:=zb 42 0 (by decide)
  have XzB:=zp false [17,23] [46] 0 1 (by decide)
  have XzC:=zp true [14,26] [16] 1 0 (by decide)
  have XzD:=zp false [3,39,53] [] 0 0 (by decide)
  have XzE:=zp true [38,47] [32] 0 1 (by decide)
  have XzF:=zp true [21,26,41] [] 0 0 (by decide)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u6 := (R u70 (zs 5 (by decide)) 70)
  have u14 := (R u78 (zs 13 (by decide)) 78)
  have u77 := (R u80 (R u78 (R u70 (zu 13 1 [12,15,5] (by decide)) 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 (zu 13 1 [15,9,5] (by decide)) 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 (zu 13 1 [15,5,45] (by decide)) 70) 78) 80)
  have u23 := (R u87 (zs 22 (by decide)) 87)
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xai:=bk65.2.1.2.2.1.1
  have Xak:=bk107.1.1.2.2.1.1
  have Xat:=bk45.1.1.2.2.1
  have XaE:=bk43.1.1.2.1.2.2
  have XaJ:=bk65.2.1.2.2.1.2
  have XaL:=bk107.1.1.2.2.2.1
  have Xbc:=bk1.2.1.2.2.1.1
  have Xbi:=bk65.2.1.2.2.2.1
  have XbC:=bk1.2.1.2.2.1.2
  have XbE:=bk107.1.1.2.1.2.2
  have Xcc:=bk1.1.1.1.2.2.1
  have Xcg:=bk45.1.2.1.2.1
  have Xck:=bk107.1.2.1.1.2.1
  have Xco:=bk49.2.1.2.2.2.2
  have Xcr:=bk43.1.2.1.2.2.2
  have Xct:=bk49.1.2.2.1.1
  have Xcv:=bk45.1.1.1.2.2.1
  have Xcw:=bk43.2.1.2.1.2.2
  have XcD:=bk109.2.1.1.2.2.2
  have XcG:=bk43.2.2.2.2.2.1
  have XcH:=bk65.2.1.1.1.2.1
  have XcK:=bk49.1.1.1.2.2.1
  have XcL:=bk113.2.2.1.1.1
  have XcN:=bk43.1.1.1.1.1
  have XcO:=bk107.1.2.2.2.2.2
  have XcQ:=bk49.1.2.2.2.2.2
  have XcU:=bk43.2.1.2.2.2.1
  have XcW:=bk49.2.1.1.1.2.1
  have Xdb:=bk45.2.2.1.1.1
  have Xdk:=bk43.1.1.1.2.2.1
  have Xdl:=bk107.2.1.1.1.2.2
  have Xdn:=bk113.1.2.2.1.2.1
  have Xdp:=bk1.2.1.1.1.1
  have Xdq:=bk107.2.1.2.1.2.1
  have Xds:=bk113.2.1.2.1.1
  have Xdv:=bk1.1.2.2.1.2.2
  have Xdy:=bk107.2.2.1.1.2.2
  have XdF:=bk113.1.1.2.2.2.2
  have XdI:=bk107.1.2.1.2.2.1
  have XdK:=bk113.1.2.2.1.2.2
  have XdM:=bk65.2.1.1.1.1
  have XdN:=bk45.2.1.1.1.1
  have XdR:=bk1.1.1.2.1.2.1
  have XdV:=bk45.2.1.1.2.2.2
  have XdY:=bk43.2.2.2.2.1.2
  have XdZ:=bk1.2.1.1.2.1.2
  have Xea:=bk107.1.2.1.2.1.1
  have Xee:=bk49.2.2.1.2.1
  have Xeh:=bk43.1.2.1.2.2.1
  have Xej:=bk49.1.2.1.2.2.1
  have Xem:=bk43.2.1.2.1.2.1
  have Xeo:=bk49.2.1.2.1.2.1
  have Xep:=bk49.2.2.2.1.1
  have Xeq:=bk65.1.1.2.1.2.2
  have Xet:=bk109.1.2.1.2.1
  have Xew:=bk107.2.2.2.1.2.2
  have Xex:=bk65.2.1.1.1.2.2
  have XeA:=bk49.1.1.2.1.2.1
  have XeB:=bk113.2.2.1.2.2.1
  have XeD:=bk43.1.1.1.1.2.2
  have XeE:=bk107.1.2.2.2.1.2
  have XeG:=bk49.1.2.2.2.2.1
  have XeI:=bk1.1.2.2.2.1.2
  have XeJ:=bk43.2.1.2.2.2.2
  have XeK:=bk49.2.1.1.2.2.1
  have XeM:=bk1.1.2.1.2.2.1
  have XeP:=bk45.2.2.1.1.2.2
  have XeV:=bk113.1.1.1.2.2.2
  have XeY:=bk107.1.1.2.1.2.1
  have XeZ:=bk107.2.1.1.2.1.1
  have Xfb:=bk113.1.2.1.2.2.1
  have Xfd:=bk65.1.2.2.2.1.2
  have Xfe:=bk107.2.1.2.2.1.1
  have Xfi:=bk1.1.2.1.1.2.1
  have Xfq:=bk43.2.1.1.1.1
  have Xfw:=bk107.2.1.1.2.1.2
  have Xfy:=bk113.2.1.1.1.1
  have XfB:=bk45.1.2.2.1.2.2
  have XfF:=bk1.1.1.2.1.2.2
  have XfL:=bk43.2.2.2.1.2.1
  have XfM:=bk1.2.1.1.1.2.1
  have XfN:=bk107.1.2.1.2.1.2
  have XfP:=bk49.1.1.1.1.2.2
  have XfR:=bk49.2.1.2.2.1
  have XfU:=bk43.2.1.1.2.1.2
  have XfW:=bk49.1.2.2.2.1
  have XfZ:=bk43.2.1.2.2.1.1
  have Xgc:=bk49.2.1.2.1.1
  have Xgd:=bk113.2.2.2.2.1.2
  have Xge:=bk65.1.1.2.1.1
  have Xgk:=bk107.2.2.2.1.2.1
  have Xgo:=bk49.1.1.2.1.2.2
  have Xgp:=bk113.2.1.2.2.2.1
  have Xgr:=bk43.1.1.2.1.1
  have Xgs:=bk107.2.1.1.1.1
  have Xgu:=bk49.1.2.1.1.2.2
  have Xgw:=bk1.1.2.2.2.2.1
  have Xgx:=bk43.2.1.2.2.1.2
  have Xgz:=bk49.2.1.1.1.1
  have XgB:=bk1.1.2.1.1.2.2
  have XgE:=bk45.2.1.2.2.1
  have XgI:=bk1.2.2.1.2.2.2
  have XgL:=bk113.1.1.1.1.2.2
  have XgN:=bk107.1.1.1.2.2.2
  have XgO:=bk107.2.1.1.1.2.1
  have XgQ:=bk113.1.2.2.2.2.1
  have XgS:=bk65.1.2.2.2.2.1
  have XgT:=bk107.2.1.1.2.2.2
  have XgX:=bk1.2.1.2.1.2.2
  have XgY:=bk43.1.2.1.1.2.1
  have Xhc:=bk49.2.2.1.1.2.2
  have Xhe:=bk1.2.2.2.2.1.2
  have Xhf:=bk43.1.2.2.2.1.1
  have Xhj:=bk45.1.1.2.1.1
  have Xhm:=bk113.1.2.2.2.2.2
  have Xhp:=bk45.1.2.1.2.2.2
  have Xhu:=bk1.1.1.2.2.2.1
  have Xhx:=bk109.2.1.1.2.1
  have XhA:=bk43.2.2.2.1.1
  have XhB:=bk1.2.1.1.1.2.2
  have XhE:=bk49.1.1.1.2.1
  have XhG:=bk113.2.2.1.2.1
  have XhL:=bk49.1.2.2.1.2.1
  have XhO:=bk43.2.1.2.1.1
  have XhQ:=bk49.2.1.1.2.2.2
  have XhS:=bk65.1.2.1.1.1
  have XhV:=bk45.2.2.1.1.2.1
  have Xib:=bk49.1.1.2.2.2.2
  have Xie:=bk43.1.1.1.2.1.2
  have Xif:=bk107.1.2.2.2.1.1
  have Xih:=bk113.1.2.2.1.1
  have Xij:=bk1.1.2.2.2.2.2
  have Xik:=bk43.2.2.1.1.1
  have Xim:=bk113.2.1.2.1.2.2
  have Xio:=bk1.1.2.1.2.1.1
  have Xir:=bk45.2.1.2.2.2.1
  have Xiv:=bk1.2.2.1.1.1
  have Xiy:=bk113.1.2.1.1.1
  have XiB:=bk107.1.2.1.2.2.2
  have XiD:=bk113.1.2.2.2.1
  have XiF:=bk65.1.2.2.2.2.2
  have XiG:=bk45.1.2.2.2.2.1
  have XiK:=bk1.2.1.2.1.1
  have XiL:=bk43.1.2.1.2.1.2
  have XiP:=bk49.2.2.1.1.1
  have XiS:=bk43.1.2.2.1.1
  have XiU:=bk49.1.2.1.2.2.2
  have XiW:=bk45.1.1.1.2.2.2
  have XiZ:=bk113.1.2.1.2.1
  have Xjc:=bk45.1.2.1.2.2.1
  have Xji:=bk1.1.1.1.1.2.1
  have Xjj:=bk107.1.1.2.2.2.2
  have Xjk:=bk49.2.1.2.1.2.2
  have Xjo:=bk113.2.1.2.2.2.2
  have Xjr:=bk65.2.2.2.1.1
  have Xjw:=bk65.1.2.1.2.2.2
  have XjH:=bk43.1.2.1.1.2.2
  have XjY:=bk45.1.1.2.1.2.1
  have Xki:=bk43.2.1.1.2.2.1
  have Xkl:=bk49.2.2.1.1.2.1
  have Xko:=bk107.1.2.1.1.2.2
  have Xkr:=bk45.1.2.2.1.2.1
  have Xkv:=bk113.2.1.2.2.1
  have XkE:=bk107.2.2.1.2.2.2
  have XkO:=bk45.1.1.2.2.2.1
  have XkY:=bk65.1.1.1.1.1
  have Xlb:=bk113.2.1.1.2.1
  have Xlh:=bk107.1.2.2.2.2.1
  have Xlt:=bk65.2.1.2.1.1
  have Xlv:=bk109.1.1.2.2.2.2
  have Xlx:=bk1.2.2.2.2.1.1
  have XlH:=bk107.1.1.1.1.1
  have XlL:=bk43.1.1.2.2.2.1
  have XlM:=bk1.1.1.1.2.1
  have XlQ:=bk107.1.1.1.2.1.2
  have XlS:=bk65.1.1.2.2.2.1
  have XlU:=bk65.2.2.1.1.1
  have XlW:=bk107.1.2.2.1.2.1
  have Xmc:=bk65.1.2.2.1.1
  have Xmi:=bk113.2.2.2.2.2.2
  have Xmj:=bk113.1.1.2.1.2.2
  have Xmm:=bk43.1.2.1.2.1.1
  have Xmo:=bk45.1.2.2.2.1
  have Xms:=bk1.1.1.2.1.1
  have Xmy:=bk43.1.2.2.1.2.1
  have XmB:=bk107.2.2.2.2.1.1
  have XmW:=bk65.1.1.1.1.2.1
  have XmX:=bk113.2.1.2.1.2.1
  have Xne:=bk107.2.2.1.1.2.1
  have Xnf:=bk107.2.2.1.2.2.1
  have Xnm:=bk49.1.1.2.1.1
  have Xnq:=bk1.2.2.2.2.2.1
  have Xnv:=bk107.2.1.2.1.1
  have XnF:=bk65.1.1.1.1.2.2
  have XnH:=bk113.2.1.1.1.2.2
  have XnI:=bk65.2.2.1.2.1.2
  have XnQ:=bk65.1.2.1.2.1.2
  have XnZ:=bk113.2.2.2.1.2.2
  have Xob:=bk113.1.1.1.2.1
  have Xod:=bk65.2.1.2.1.2.1
  have Xoe:=bk109.1.1.2.2.2.1
  have Xoj:=bk107.2.1.1.2.2.1
  have Xol:=bk49.1.2.1.2.1
  have Xop:=bk113.2.2.2.1.1
  have Xoq:=bk107.1.1.1.1.2.1
  have Xos:=bk109.1.2.1.2.2.2
  have Xoz:=bk107.1.1.1.2.2.1
  have XoA:=bk43.1.2.2.2.1.2
  have XoC:=bk43.2.2.1.2.2.2
  have XoD:=bk65.1.1.2.2.1.1
  have XoJ:=bk107.1.2.2.1.2.2
  have XoN:=bk65.1.2.1.1.2.1
  have XoW:=bk113.1.1.2.2.1
  have Xpf:=bk43.1.2.2.1.2.2
  have Xpi:=bk45.2.1.2.1.2.1
  have Xpw:=bk107.2.1.2.1.2.2
  have Xpz:=bk113.1.2.1.1.2.2
  have XpE:=bk113.1.2.1.2.2.2
  have XpF:=bk65.1.1.1.2.1
  have XpI:=bk1.2.2.2.1.1
  have XpV:=bk49.2.2.2.1.2.2
  have XpY:=bk65.2.1.2.1.2.2
  have Xqa:=bk109.1.1.2.1.1
  have Xqb:=bk1.2.2.2.2.2.2
  have Xqf:=bk107.2.1.2.2.2.1
  have Xql:=bk113.2.2.1.1.2.2
  have Xqn:=bk109.2.1.1.2.2.1
  have Xqq:=bk65.1.1.2.1.2.1
  have Xqs:=bk113.2.1.1.2.2.2
  have Xqt:=bk65.2.2.1.1.2.2
  have Xqz:=bk65.1.2.1.1.2.2
  have XqF:=bk113.2.2.2.2.1.1
  have XqH:=bk113.1.1.1.2.2.1
  have XqI:=bk65.2.1.1.2.1.2
  have XqN:=bk107.2.2.1.1.1
  have XqU:=bk113.2.2.1.2.2.2
  have XqV:=bk107.1.1.1.1.2.2
  have XqX:=bk109.1.2.2.1.1
  have XqY:=bk107.1.1.2.2.1.2
  have Xra:=bk49.2.1.1.1.2.2
  have Xrg:=bk43.2.2.2.2.2.2
  have Xrh:=bk65.1.1.2.2.1.2
  have Xrm:=bk45.1.1.2.1.2.2
  have Xro:=bk107.1.2.2.1.1
  have Xrx:=bk43.2.1.1.2.2.2
  have Xrz:=bk1.2.1.2.2.2.1
  have XrA:=bk113.1.1.2.1.2.1
  have XrF:=bk1.1.1.2.2.1.2
  have XrO:=bk107.2.2.1.2.1.2
  have XrX:=bk1.2.1.1.2.2.1
  have XrZ:=bk45.1.1.2.2.2.2
  have Xse:=bk113.1.1.1.1.1
  have Xsn:=bk65.1.1.1.2.2.1
  have Xsq:=bk113.2.1.1.2.2.1
  have Xsr:=bk1.2.1.2.2.2.2
  have Xsu:=bk1.1.2.2.2.1.1
  have XsC:=bk49.1.1.2.2.2.1
  have XsD:=bk65.2.1.1.2.2.2
  have XsE:=bk109.1.1.2.2.1
  have XsH:=bk107.2.1.2.2.2.2
  have XsM:=bk113.2.2.1.1.2.1
  have XsN:=bk107.1.1.1.2.1.1
  have XsR:=bk43.1.1.2.2.1.1
  have XsT:=bk113.2.1.1.1.2.1
  have XsU:=bk65.2.2.1.2.1.1
  have XsZ:=bk65.1.2.1.2.1.1
  have Xtd:=bk113.2.2.2.1.2.1
  have Xtg:=bk65.2.1.1.2.2.1
  have Xto:=bk49.1.2.2.1.2.2
  have Xts:=bk107.1.1.2.1.1
  by_cases h72 : (∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
    have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
    have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
    have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
    have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
    have u71 := (R u80 (R u72 (R u70 (zu 7 1 [6,5,15] (by decide)) 70) 72) 80)
    have u68 := (R u80 (R u72 (R u70 (zu 7 1 [5,3,15] (by decide)) 70) 72) 80)
    have u88 := (R u80 (R u72 (R u70 (zu 7 1 [5,15,23] (by decide)) 70) 72) 80)
    have u104 := (R u80 (R u72 (R u70 (zu 7 1 [5,15,39] (by decide)) 70) 72) 80)
    have u79 := (R u80 (R u78 (R u72 (zu 15 1 [14,13,7] (by decide)) 72) 78) 80)
    have u76 := (R u80 (R u78 (R u72 (zu 15 1 [13,11,7] (by decide)) 72) 78) 80)
    have u96 := (R u80 (R u78 (R u72 (zu 15 1 [13,7,31] (by decide)) 72) 78) 80)
    have u112 := (R u80 (R u78 (R u72 (zu 15 1 [13,7,47] (by decide)) 72) 78) 80)
    have good : Claims4 f s13040 := ⟨⟨⟨⟨⟨Xcc,(R Xcd u47 47),Xce,(R (R (R Xtt u22 22) u86 86) u112 112)⟩,⟨(R (R Xcf u22 22) u26 26),Xcg,Xtu,Xtv⟩,⟨Xch,Xci,(R Xtw u79 79),(R (R Xtx u68 68) u104 104)⟩,⟨(R u63 Xaa 63),Xcj,(zp true [38,55] [32] 0 1 (by decide)),(R u63 Xaa 63)⟩⟩,⟨⟨bk1.2.1.2.1.2.1,(R u109 Xck 109),Xty,(R (R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u86 86) u96 96) u112 112)⟩,⟨Xcl,(R (R (R Xcm u16 16) u47 47) u64 64),Xtz,(R (R (zp false [23,39] [40] 0 0 (by decide)) u88 88) u104 104)⟩,⟨Xcn,Xco,(R (zp true [19,47] [16] 0 0 (by decide)) u112 112),(R XtA u104 104)⟩,⟨(R (R Xab u16 16) u64 64),Xcp,(R (R (R (R XtB u22 22) u76 76) u86 86) u112 112),(R (R Xab u16 16) u64 64)⟩⟩,⟨⟨Xcq,Xcr,(zb 23 4 (by decide)),(R (R (R XtC u22 22) u86 86) u112 112)⟩,⟨Xcs,Xct,Xce,(R (R XtD u94 94) u104 104)⟩,⟨Xac,(R u63 Xcu 63),(R (R (R XtE u22 22) u86 86) u112 112),Xac⟩,⟨Xad,bk109.2.2.2.1.1,(R (R (R (zp true [14,21,26] [] 0 0 (by decide)) u22 22) u79 79) u86 86),Xad⟩⟩,⟨⟨Xcv,Xcw,XtG,(R (zp false [3,33] [46] 0 1 (by decide)) u68 68)⟩,⟨Xcx,Xcy,(zp true [26] [16,32] 0 1 (by decide)),(R XtH u64 64)⟩,⟨Xae,(R (R Xcz u88 88) u104 104),(R XtI u96 96),Xae⟩,⟨Xaf,(R (R u63 (R XtJ u47 47) 63) u64 64),(R (R (R XtK u22 22) u86 86) u96 96),Xaf⟩⟩⟩,⟨⟨⟨(R u1 XcA 1),(R XcB u71 71),XtL,(R (R (R XtM u22 22) u86 86) u96 96)⟩,⟨(R XcC u23 23),XcD,XtN,(R XtO u64 64)⟩,⟨(R u90 XcE 90),XcF,(R XtP u79 79),(R (R (R (zp false [9,23,39] [] 0 0 (by decide)) u74 74) u88 88) u104 104)⟩,⟨Xag,(R u63 XcG 63),(zp true [41,59] [32] 0 1 (by decide)),Xag⟩⟩,⟨⟨XcH,XcI,XtQ,(R (R (R (zp true [21,35,37] [] 0 0 (by decide)) u22 22) u86 86) u102 102)⟩,⟨XcJ,XcK,XtR,(R XtS u88 88)⟩,⟨Xah,XcL,(R (R XtT u22 22) u86 86),Xah⟩,⟨(R u113 Xai 113),XcM,(R XtU u76 76),(R u113 Xai 113)⟩⟩,⟨⟨XcN,XcO,XtV,(R XtW u96 96)⟩,⟨(R (R XcP u68 68) u88 88),XcQ,XcR,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94)⟩,⟨(R u90 Xaj 90),(R u87 XcS 87),(R (R (zp true [21,59] [32] 0 1 (by decide)) u22 22) u86 86),(R u90 Xaj 90)⟩,⟨Xak,XtX,(R (R (R (R (zp true [14,21,37] [] 0 0 (by decide)) u22 22) u79 79) u86 86) u102 102),Xak⟩⟩,⟨⟨(R (R XcT u16 16) u47 47),XcU,XtY,(R XtZ u68 68)⟩,⟨(R (R (R XcV u8 8) u22 22) u23 23),XcW,(R Xua u76 76),(R (R Xub u68 68) u88 88)⟩,⟨(R (R Xal u77 77) u94 94),XcX,(R Xuc u96 96),(R (R Xal u77 77) u94 94)⟩,⟨(R (R Xam u68 68) u104 104),(R (R (R Xud u96 96) u112 112) u127 127),(R (R (zp true [19,21,41] [] 0 0 (by decide)) u22 22) u86 86),(R (R Xam u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R u65 XcY 65) u66 66) u69 69),XcZ,Xue,(R (R (R Xuf u22 22) u86 86) u112 112)⟩,⟨(R u87 Xda 87),Xdb,Xug,Xuh⟩,⟨(R (R u90 (R Xdc u74 74) 90) u94 94),Xdd,(R Xui u79 79),(R (R (zp false [9,39,53] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨(R u87 Xan 87),(zu 59 0 [58,57,51] (by decide)),(R (R (R (R Xuj u22 22) u76 76) u79 79) u86 86),(R u87 Xan 87)⟩⟩,⟨⟨Xde,Xdf,Xuk,(R (R (R (zp true [21,37,38] [] 0 0 (by decide)) u22 22) u86 86) u102 102)⟩,⟨Xdg,(R u49 Xdh 49),Xul,(R Xum u94 94)⟩,⟨Xao,Xdi,(R (R (R (zp true [21,31] [16] 1 0 (by decide)) u22 22) u86 86) u96 96),Xao⟩,⟨Xap,Xdj,(R (R Xun u76 76) u102 102),Xap⟩⟩,⟨⟨Xdk,Xdl,Xuo,(R (zp true [37,38,61] [] 0 0 (by decide)) u102 102)⟩,⟨(R u87 Xdm 87),Xdn,Xup,Xuq⟩,⟨(R (R Xaq u76 76) u96 96),Xdo,(R Xur u96 96),(R (R Xaq u76 76) u96 96)⟩,⟨Xar,Xus,(R (R (R Xut u22 22) u79 79) u86 86),Xar⟩⟩,⟨⟨(R u49 Xdp 49),Xdq,Xuu,(R (R Xuv u71 71) u94 94)⟩,⟨(R Xdr u26 26),Xds,(R (R Xuw u76 76) u96 96),(R (R (R Xux u68 68) u88 88) u104 104)⟩,⟨(R (R (R Xas u14 14) u22 22) u26 26),(R Xdt u26 26),(R Xuy u112 112),(R (R (R Xas u14 14) u22 22) u26 26)⟩,⟨Xat,Xdu,(R (R Xuz u22 22) u86 86),Xat⟩⟩⟩,⟨⟨⟨Xdv,Xdw,XuA,(R (R (R (zp true [21,31,35] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨(R u87 Xdx 87),(R u109 Xdy 109),XuB,(R XuC u88 88)⟩,⟨Xdz,XdA,(zp true [19,28] [32] 0 1 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u104 104)⟩,⟨Xau,(R XdB u64 64),(R (R (R XuD u22 22) u76 76) u86 86),Xau⟩⟩,⟨⟨XdC,(R (R XdD u74 74) u110 110),XuE,(R (R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u86 86) u112 112)⟩,⟨XdE,XdF,XuF,XuG⟩,⟨Xav,(R XdG u86 86),(R (R (zp true [21,38] [32] 0 1 (by decide)) u22 22) u86 86),Xav⟩,⟨Xaw,(R u63 bk45.2.2.2.2.2.2 63),(R (R XuI u76 76) u112 112),Xaw⟩⟩,⟨⟨(R XdH u16 16),XdI,XuJ,(R (R XuK u68 68) u88 88)⟩,⟨(R u87 XdJ 87),XdK,XuL,(zp false [33,57] [46] 0 1 (by decide))⟩,⟨Xax,XdL,(R XuM u112 112),Xax⟩,⟨Xay,(R (R XuN u94 94) u110 110),(R (R XuO u79 79) u96 96),Xay⟩⟩,⟨⟨(R u113 XdM 113),XdN,XuP,(R (R (zp false [9,29] [46] 0 1 (by decide)) u74 74) u94 94)⟩,⟨(R u90 XdO 90),XdP,(R XuQ u79 79),(R (R XuR u68 68) u104 104)⟩,⟨(R (R (R Xaz u14 14) u22 22) u26 26),(R u90 XdQ 90),(R XuS u102 102),(R (R (R Xaz u14 14) u22 22) u26 26)⟩,⟨XaA,(zb 0 3 (by decide)),(R (R (zp true [21,26,35] [] 0 0 (by decide)) u22 22) u86 86),XaA⟩⟩⟩⟩,⟨⟨⟨⟨XdR,(R (R XdS u71 71) u104 104),XdT,(R (R XuT u22 22) u86 86)⟩,⟨(R u90 XdU 90),XdV,XuU,(R XuV u94 94)⟩,⟨(R u90 XdW 90),XdX,(R (R XuW u79 79) u96 96),(R (R XuX u68 68) u104 104)⟩,⟨XaB,(R u63 XdY 63),XuY,XaB⟩⟩,⟨⟨XdZ,(R u109 Xea 109),XuZ,(R (R (R Xva u22 22) u86 86) u96 96)⟩,⟨Xeb,(R (R (R Xec u16 16) u47 47) u64 64),Xvb,(R (R Xvc u88 88) u104 104)⟩,⟨Xed,Xee,(R Xvd u112 112),(R (zp false [27,39,57] [] 0 0 (by decide)) u104 104)⟩,⟨XaC,Xef,(R (R (R Xve u22 22) u76 76) u86 86),XaC⟩⟩,⟨⟨Xeg,Xeh,Xvf,(R (R (R Xvg u22 22) u86 86) u112 112)⟩,⟨Xei,Xej,(zb 59 3 (by decide)),(R Xvh u94 94)⟩,⟨XaD,(R u63 Xek 63),(R (R Xvi u22 22) u86 86),XaD⟩,⟨XaE,bk109.2.2.1.2.2.2,(R (R (R Xvk u22 22) u79 79) u86 86),XaE⟩⟩,⟨⟨(R (R Xel u16 16) u47 47),Xem,Xvl,(R (R Xvm u68 68) u104 104)⟩,⟨(R (R (R Xen u8 8) u22 22) u23 23),Xeo,(zp true [28] [16,32] 0 1 (by decide)),(R Xvn u64 64)⟩,⟨XaF,Xep,(R (R Xvo u96 96) u102 102),XaF⟩,⟨XaG,Xvp,(R (R (zp true [19,21,35] [] 0 0 (by decide)) u22 22) u86 86),XaG⟩⟩⟩,⟨⟨⟨Xeq,Xer,Xvq,(R (R (zp true [21,28,35] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R Xes u23 23),Xet,Xvr,(R Xvs u88 88)⟩,⟨(R (R u90 (R Xeu u74 74) 90) u94 94),Xev,(R Xvt u79 79),(R (R (zp false [9,27,39] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨(R u63 XaH 63),Xew,(R Xvu u112 112),(R u63 XaH 63)⟩⟩,⟨⟨Xex,Xey,Xvv,(R (R (zp true [21,35,38] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨Xez,XeA,Xvw,(R Xvx u88 88)⟩,⟨XaI,XeB,(R (R (zp true [21,28] [16] 1 0 (by decide)) u22 22) u86 86),XaI⟩,⟨(R u113 XaJ 113),XeC,(R (R Xvy u76 76) u102 102),(R u113 XaJ 113)⟩⟩,⟨⟨XeD,XeE,Xvz,(R XvA u112 112)⟩,⟨(R (R XeF u22 22) u23 23),XeG,XvB,(R (R XvC u64 64) u94 94)⟩,⟨(R u90 XaK 90),(R XeH u127 127),(R (R (zp true [21,61] [16] 0 0 (by decide)) u22 22) u86 86),(R u90 XaK 90)⟩,⟨XaL,XvD,(R (R (R (zp true [14,21,38] [] 0 0 (by decide)) u22 22) u79 79) u86 86),XaL⟩⟩,⟨⟨(R u49 XeI 49),XeJ,XvE,(R (R XvF u64 64) u68 68)⟩,⟨(R (R (zl 23 0 [21,19,31,7,55] (by decide)) u8 8) u22 22),XeK,(R (zp true [11,28] [16] 0 0 (by decide)) u76 76),(R (R XvG u68 68) u104 104)⟩,⟨(R (R XaM u77 77) u94 94),XeL,(R XvH u102 102),(R (R XaM u77 77) u94 94)⟩,⟨(R (R XaN u68 68) u104 104),(R (R (R XvI u96 96) u112 112) u127 127),(R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u86 86) u112 112),(R (R XaN u68 68) u104 104)⟩⟩⟩,⟨⟨⟨XeM,XeN,XvJ,(R (R XvK u22 22) u86 86)⟩,⟨(R u87 XeO 87),XeP,XvL,(R XvM u64 64)⟩,⟨XeQ,XeR,(R XvN u79 79),(R (R (zp false [9,39,54] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨(R (R (R XaO u79 79) u96 96) u127 127),(zu 59 0 [58,57,27] (by decide)),(R (R (R (zp true [11,19,21] [] 0 0 (by decide)) u22 22) u76 76) u86 86),(R (R (R XaO u79 79) u96 96) u127 127)⟩⟩,⟨⟨(R XeS u8 8),(R XeT u110 110),XvO,(R (R (R (zp true [21,37,41] [] 0 0 (by decide)) u22 22) u86 86) u102 102)⟩,⟨XeU,XeV,XvP,XvQ⟩,⟨XaP,(R XeW u22 22),(R (R (R (zp true [21,31] [32] 0 0 (by decide)) u22 22) u86 86) u96 96),XaP⟩,⟨XvR,XeX,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),XvR⟩⟩,⟨⟨XeY,XeZ,XvS,(R (R XvT u102 102) u112 112)⟩,⟨(R (R Xfa u69 69) u86 86),Xfb,Xjg,XvU⟩,⟨XaQ,Xfc,XvV,XaQ⟩,⟨XaR,(R XvW u110 110),(R (R (R XvX u22 22) u79 79) u86 86),XaR⟩⟩,⟨⟨(R u113 Xfd 113),Xfe,XvY,(R XvZ u71 71)⟩,⟨(R Xff u26 26),Xfg,(R (R Xwa u76 76) u112 112),(R (R Xwb u68 68) u104 104)⟩,⟨(R (R XaS u22 22) u26 26),(R Xfh u26 26),Xwc,(R (R XaS u22 22) u26 26)⟩,⟨XaT,Xwd,(R Xwe u96 96),XaT⟩⟩⟩,⟨⟨⟨Xfi,Xfj,Xwf,(R (R (R (R (zp true [21,31,37] [] 0 0 (by decide)) u22 22) u86 86) u96 96) u102 102)⟩,⟨Xfk,(R (R Xfl u47 47) u64 64),Xwg,(R (R Xwh u88 88) u94 94)⟩,⟨Xfm,Xfn,(R Xwi u96 96),(R (R (R Xwj u88 88) u94 94) u104 104)⟩,⟨XaU,(R Xfo u64 64),(R (R (R (R Xwk u22 22) u76 76) u86 86) u96 96),XaU⟩⟩,⟨⟨Xfp,Xfq,Xwl,(R (R (R Xwm u22 22) u86 86) u112 112)⟩,⟨Xfr,(R u113 Xfs 113),Xft,(R Xwn u64 64)⟩,⟨XaV,(R (R Xfu u86 86) u102 102),(R (R (R (zp true [21,47] [16] 0 0 (by decide)) u22 22) u86 86) u112 112),XaV⟩,⟨(R (R XaW u66 66) u102 102),(R u63 bk45.2.2.2.2.2.1 63),(R (R (R (zp true [14,19,21] [] 0 0 (by decide)) u22 22) u79 79) u86 86),(R (R XaW u66 66) u102 102)⟩⟩,⟨⟨(R Xfv u16 16),Xfw,Xwp,(R Xwq u68 68)⟩,⟨(R u87 Xfx 87),Xfy,Xwr,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64)⟩,⟨XaX,Xfz,(R Xws u96 96),XaX⟩,⟨XaY,(R (R u63 (R Xwt u47 47) 63) u64 64),(R (R Xwu u79 79) u96 96),XaY⟩⟩,⟨⟨(R (R XfA u22 22) u26 26),XfB,Xwv,(R (R (zp false [9,39] [40] 0 0 (by decide)) u74 74) u104 104)⟩,⟨(R u90 XfC 90),XfD,(R (R (R (zp true [14,21] [16] 1 0 (by decide)) u22 22) u79 79) u86 86),(R (R Xww u68 68) u104 104)⟩,⟨XaZ,(R u90 XfE 90),(R Xwx u102 102),XaZ⟩,⟨Xba,Xwy,(R (R (R (zp true [21,26,37] [] 0 0 (by decide)) u22 22) u86 86) u102 102),Xba⟩⟩⟩⟩,⟨⟨⟨⟨XfF,(R (R XfG u71 71) u104 104),Xwz,(R (R XwA u22 22) u86 86)⟩,⟨(R (R XfH u66 66) u86 86),(R (R u45 XfI 45) u47 47),XwB,XwC⟩,⟨(R u90 XfJ 90),XfK,(R XwD u79 79),(R (R (R XwE u64 64) u68 68) u104 104)⟩,⟨(R u63 Xbb 63),XfL,(R XwF u112 112),(R u63 Xbb 63)⟩⟩,⟨⟨XfM,(R u109 XfN 109),XwG,(R (R (R XwH u22 22) u86 86) u96 96)⟩,⟨XfO,XfP,XwI,(R XwJ u88 88)⟩,⟨XfQ,XfR,(R (R (zp true [21,26] [16] 0 0 (by decide)) u22 22) u86 86),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u104 104)⟩,⟨(R u49 Xbc 49),XfS,(R (R (R XwK u22 22) u76 76) u86 86),(R u49 Xbc 49)⟩⟩,⟨⟨(R (R XfT u14 14) u26 26),XfU,XwL,(R (R (R XwM u22 22) u86 86) u112 112)⟩,⟨XfV,XfW,XwN,(R XwO u94 94)⟩,⟨(R Xbd u26 26),(R u63 XfX 63),(R (R XwP u22 22) u86 86),(R Xbd u26 26)⟩,⟨bk43.1.1.2.2.1.2,bk109.2.2.1.2.2.1,(R (R (R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u79 79) u86 86) u96 96),bk43.1.1.2.2.1.2⟩⟩,⟨⟨(R (R XfY u16 16) u47 47),XfZ,Xga,(R (R XwS u68 68) u104 104)⟩,⟨(R (R Xgb u22 22) u23 23),Xgc,(R (R XwT u76 76) u79 79),(R (R (R XwU u68 68) u71 71) u104 104)⟩,⟨Xbe,Xgd,(R XwV u96 96),Xbe⟩,⟨Xbf,(R (R XwW u96 96) u127 127),(R (R (R (zp true [19,21,37] [] 0 0 (by decide)) u22 22) u86 86) u102 102),Xbf⟩⟩⟩,⟨⟨⟨Xge,Xgf,XwX,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R Xgg u23 23),(R (R u109 (R Xgh u77 77) 109) u110 110),XwY,XwZ⟩,⟨(R (R u90 (R Xgi u74 74) 90) u94 94),Xgj,(R (R Xxa u79 79) u112 112),(R (R (R (zp false [9,29,39] [] 0 0 (by decide)) u74 74) u94 94) u104 104)⟩,⟨(R u63 Xbg 63),Xgk,(R Xxb u112 112),(R u63 Xbg 63)⟩⟩,⟨⟨(R (R Xgl u68 68) u71 71),Xgm,Xxc,(R (R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u86 86) u112 112)⟩,⟨Xgn,Xgo,Xjh,(R (R Xxd u64 64) u88 88)⟩,⟨Xbh,Xgp,(R (R (zp true [21,28] [32] 0 1 (by decide)) u22 22) u86 86),Xbh⟩,⟨(R u113 Xbi 113),Xgq,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u113 Xbi 113)⟩⟩,⟨⟨Xgr,Xgs,Xxe,(R Xxf u112 112)⟩,⟨(R (R Xgt u22 22) u23 23),Xgu,Xxg,(R Xxh u104 104)⟩,⟨Xbj,Xgv,(R (R (zp true [21,61] [32] 0 0 (by decide)) u22 22) u86 86),Xbj⟩,⟨Xbk,(R Xxi u64 64),(R (R (R Xxj u22 22) u79 79) u86 86),Xbk⟩⟩,⟨⟨(R u49 Xgw 49),Xgx,XdT,(R (R Xxk u71 71) u88 88)⟩,⟨Xgy,Xgz,(R (zp true [11,28] [32] 0 0 (by decide)) u76 76),(R (R Xxl u68 68) u104 104)⟩,⟨(R (R Xbl u77 77) u94 94),XgA,Xxm,(R (R Xbl u77 77) u94 94)⟩,⟨(R (R Xbm u68 68) u104 104),(R (R Xxn u96 96) u112 112),(R (R Xxo u22 22) u86 86),(R (R Xbm u68 68) u104 104)⟩⟩⟩,⟨⟨⟨XgB,XgC,Xxp,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R u87 XgD 87),XgE,Xxq,Xxr⟩,⟨XgF,XgG,(R (R (zp true [19,21] [16] 1 0 (by decide)) u22 22) u86 86),(R (R (zp false [9,39,57] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨Xbn,XgH,(R Xxs u76 76),Xbn⟩⟩,⟨⟨XgI,(R (R XgJ u74 74) u110 110),Xxt,(R (R (R (R Xxu u22 22) u86 86) u102 102) u112 112)⟩,⟨XgK,XgL,Xxv,(R Xxw u104 104)⟩,⟨Xbo,XgM,(R (R (R Xxx u22 22) u86 86) u96 96),Xbo⟩,⟨Xbp,(R u63 bk45.2.2.2.2.1.1 63),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Xbp⟩⟩,⟨⟨XgN,XgO,Xxz,(R XxA u68 68)⟩,⟨(R u87 XgP 87),XgQ,XxB,(R XxC u64 64)⟩,⟨Xbq,XgR,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Xbq⟩,⟨Xbr,(R (R XxD u94 94) u110 110),(R (R (R XxE u22 22) u79 79) u86 86),Xbr⟩⟩,⟨⟨(R u113 XgS 113),XgT,XxF,(R (R XxG u64 64) u71 71)⟩,⟨(R u90 XgU 90),XgV,(R XxH u76 76),(R (R XxI u68 68) u104 104)⟩,⟨(R (R Xbs u14 14) u26 26),(R u90 XgW 90),(R XxJ u102 102),(R (R Xbs u14 14) u26 26)⟩,⟨Xbt,XcR,(R XxK u112 112),Xbt⟩⟩⟩,⟨⟨⟨XgX,(R u45 XgY 45),XxL,(R (R (R (zp true [21,31,38] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨XgZ,(R (R Xha u16 16) u47 47),XxM,(R XxN u88 88)⟩,⟨Xhb,Xhc,(zp true [19,35] [32] 0 1 (by decide)),(R (R (zp false [23,33,39] [] 0 0 (by decide)) u88 88) u104 104)⟩,⟨(R (R Xbu u16 16) u64 64),(R Xhd u64 64),(R (R (R (R (zp true [11,21,37] [] 0 0 (by decide)) u22 22) u76 76) u86 86) u102 102),(R (R Xbu u16 16) u64 64)⟩⟩,⟨⟨Xhe,Xhf,XxO,(R (R XxP u22 22) u86 86)⟩,⟨Xhg,Xhh,XxQ,(R XxR u94 94)⟩,⟨Xbv,(R (R Xhi u86 86) u102 102),(R (R (R XxS u22 22) u86 86) u112 112),Xbv⟩,⟨(R (R Xbw u66 66) u102 102),(R u63 bk45.2.2.2.2.1.2 63),(R XxU u79 79),(R (R Xbw u66 66) u102 102)⟩⟩,⟨⟨Xhj,(R u107 Xhk 107),XxV,(R (R XxW u68 68) u94 94)⟩,⟨(R (R u87 (R Xhl u71 71) 87) u88 88),Xhm,(R XxX u79 79),(R (R (zp false [39,63] [46] 0 1 (by decide)) u64 64) u104 104)⟩,⟨Xbx,Xhn,(zp true [28,35] [32] 0 1 (by decide)),Xbx⟩,⟨Xby,(R (R u63 (R XxY u47 47) 63) u64 64),(R (R (zp true [19,21,26] [] 0 0 (by decide)) u22 22) u86 86),Xby⟩⟩,⟨⟨(R (R Xho u22 22) u26 26),Xhp,XxZ,Xya⟩,⟨(R u90 Xhq 90),Xhr,(R (R (R (zp true [14,21] [32] 0 1 (by decide)) u22 22) u79 79) u86 86),(R (R Xyb u68 68) u104 104)⟩,⟨Xbz,(R u90 Xhs 90),(R Xyc u102 102),Xbz⟩,⟨XbA,Xht,(R (R Xyd u22 22) u86 86),XbA⟩⟩⟩⟩,⟨⟨⟨⟨Xhu,(R (R Xhv u71 71) u104 104),Xye,(R (R Xyf u22 22) u86 86)⟩,⟨Xhw,Xhx,Xht,Xyg⟩,⟨(R u90 Xhy 90),Xhz,(R (R (zp true [14,37] [32] 0 1 (by decide)) u79 79) u102 102),(R (R (zp false [9,18,39] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨(R u63 XbB 63),(R u63 XhA 63),Xyh,(R u63 XbB 63)⟩⟩,⟨⟨XhB,XhC,Xyi,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨XhD,XhE,Xyj,(R Xyk u88 88)⟩,⟨XhF,XhG,(R (R (zp true [21,26] [32] 0 0 (by decide)) u22 22) u86 86),(R (R Xyl u64 64) u104 104)⟩,⟨(R u49 XbC 49),XhH,(R Xym u76 76),(R u49 XbC 49)⟩⟩,⟨⟨XhI,(R (R u43 XhJ 43) u47 47),Xyn,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R (R XhK u68 68) u88 88),XhL,Xdu,(R Xyo u94 94)⟩,⟨(R XbD u26 26),(R u87 XhM 87),(R (R (zp true [21,59] [16] 1 0 (by decide)) u22 22) u86 86),(R XbD u26 26)⟩,⟨XbE,bk109.2.2.1.2.1,(R (R (R Xyq u22 22) u79 79) u86 86),XbE⟩⟩,⟨⟨(R (R XhN u16 16) u47 47),XhO,Xyr,(R (R Xys u68 68) u104 104)⟩,⟨(R (R (R XhP u8 8) u22 22) u23 23),XhQ,(R (R (R Xyt u22 22) u76 76) u86 86),(R (R (R Xyu u68 68) u74 74) u104 104)⟩,⟨(R (R XbF u77 77) u94 94),XhR,(R (R Xyv u96 96) u112 112),(R (R XbF u77 77) u94 94)⟩,⟨(R XbG u104 104),(R (R (R Xyw u96 96) u112 112) u127 127),(R (R (zp true [19,21,38] [] 0 0 (by decide)) u22 22) u86 86),(R XbG u104 104)⟩⟩⟩,⟨⟨⟨XhS,XhT,Xyx,(R (R Xyy u22 22) u86 86)⟩,⟨XhU,XhV,Xyz,(R XyA u94 94)⟩,⟨(R (R u90 (R XhW u74 74) 90) u94 94),XhX,(R XyB u79 79),(R (R (zp false [9,39,51] [] 0 0 (by decide)) u74 74) u104 104)⟩,⟨(R u63 XbH 63),XhY,XyC,(R u63 XbH 63)⟩⟩,⟨⟨(zu 3 0 [1,11,35] (by decide)),XhZ,XyD,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨Xia,Xib,XyE,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94)⟩,⟨XbI,Xic,(R (R (R (zp true [21,31] [16] 0 0 (by decide)) u22 22) u86 86) u96 96),XbI⟩,⟨XbJ,Xid,(R XyF u76 76),XbJ⟩⟩,⟨⟨Xie,Xif,XyG,(R XyH u102 102)⟩,⟨(R (R Xig u22 22) u23 23),Xih,XyI,XyJ⟩,⟨(R u90 XbK 90),Xii,(zp true [26,28] [32] 0 1 (by decide)),(R u90 XbK 90)⟩,⟨XbL,(R XyK u64 64),(R (R (R (R XyL u22 22) u79 79) u86 86) u112 112),XbL⟩⟩,⟨⟨(R u49 Xij 49),Xik,XyM,(R XyN u71 71)⟩,⟨(R Xil u26 26),Xim,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(R (R XyO u68 68) u104 104)⟩,⟨XbM,Xin,XyP,XbM⟩,⟨XbN,XyQ,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u86 86),XbN⟩⟩⟩,⟨⟨⟨Xio,Xip,XyR,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R u87 Xiq 87),Xir,XyS,(R XyT u64 64)⟩,⟨Xis,Xit,(R (R (zp true [19,21] [32] 0 1 (by decide)) u22 22) u86 86),(R (R (R (zp false [9,39,63] [] 0 0 (by decide)) u64 64) u74 74) u104 104)⟩,⟨XbO,(R Xiu u64 64),(R (R (R XyU u22 22) u76 76) u86 86),XbO⟩⟩,⟨⟨Xiv,(R (R Xiw u74 74) u110 110),XyV,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u22 22) u86 86) u102 102)⟩,⟨Xix,Xiy,XyW,XyX⟩,⟨XbP,Xiz,(R (R XyY u22 22) u86 86),XbP⟩,⟨XbQ,bk45.2.2.2.1.1,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u76 76) u102 102),XbQ⟩⟩,⟨⟨XiA,XiB,Xza,(R Xzb u68 68)⟩,⟨(R u87 XiC 87),XiD,Xzc,(R (zp false [33,39] [40] 1 0 (by decide)) u104 104)⟩,⟨XbR,XiE,Xzd,XbR⟩,⟨XbS,(R (R Xze u94 94) u110 110),(R Xzf u79 79),XbS⟩⟩,⟨⟨(R u113 XiF 113),XiG,Xzg,(R (R Xzh u74 74) u88 88)⟩,⟨(R u90 XiH 90),XiI,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(R (R (R Xzi u68 68) u94 94) u104 104)⟩,⟨(R (R (R XbT u14 14) u22 22) u26 26),XiJ,(R Xzj u102 102),(R (R (R XbT u14 14) u22 22) u26 26)⟩,⟨(R XbU u6 6),Xft,(R (R (R Xzk u22 22) u86 86) u96 96),(R XbU u6 6)⟩⟩⟩,⟨⟨⟨XiK,(R u45 XiL 45),Xzl,(R (R (R (zp true [21,31,41] [] 0 0 (by decide)) u22 22) u86 86) u96 96)⟩,⟨XiM,(R (R (R XiN u16 16) u47 47) u64 64),Xzm,(R Xzn u88 88)⟩,⟨XiO,XiP,(R (zp true [19,37] [32] 0 1 (by decide)) u102 102),(R Xzo u64 64)⟩,⟨(R (R XbV u16 16) u64 64),(R XiQ u64 64),(R (R (R Xzp u22 22) u76 76) u86 86),(R (R XbV u16 16) u64 64)⟩⟩,⟨⟨(R (R XiR u74 74) u77 77),XiS,Xzq,(R (R Xzr u22 22) u86 86)⟩,⟨XiT,XiU,Xzs,(R Xzt u94 94)⟩,⟨XbW,XiV,(R (R (R (zp true [21,47] [32] 0 0 (by decide)) u22 22) u86 86) u112 112),XbW⟩,⟨(R (R XbX u66 66) u102 102),bk109.2.2.2.1.2.1,(R (R Xzv u79 79) u96 96),(R (R XbX u66 66) u102 102)⟩⟩,⟨⟨XiW,XiX,Xzw,(R Xzx u68 68)⟩,⟨(R (R u87 (R XiY u71 71) 87) u88 88),XiZ,(zp true [19] [16,32] 0 1 (by decide)),(R Xzy u64 64)⟩,⟨XbY,Xja,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),XbY⟩,⟨XbZ,(R (R u63 (R Xzz u47 47) 63) u64 64),(R (R (zp true [19,21,28] [] 0 0 (by decide)) u22 22) u86 86),XbZ⟩⟩,⟨⟨(R Xjb u22 22),Xjc,XzA,(R XzB u88 88)⟩,⟨Xjd,Xje,(R XzC u79 79),(R (R XzD u68 68) u104 104)⟩,⟨Xca,(R u90 Xjf 90),(R XzE u112 112),Xca⟩,⟨(R Xcb u47 47),Xga,(R (R XzF u22 22) u86 86),(R Xcb u47 47)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p13040 ok13040)
  · have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s38846 := ⟨⟨⟨⟨⟨⟨Xji,(R u63 (zu 62 0 [60,54,30] (by decide)) 63),Xji,Xji⟩,⟨(R (R Xig u22 22) u23 23),(R (R (zp true [7,41] [16] 0 0 (by decide)) u8 8) u72 72),(R (R Xig u22 22) u23 23),(R (R Xig u22 22) u23 23)⟩,⟨Xjj,(zp true [11,26,61] [] 0 0 (by decide)),Xjj,Xjj⟩,⟨Xjk,XwC,Xjk,Xjk⟩⟩,⟨⟨Xjl,XuZ,Xjl,Xjl⟩,⟨(R Xjm u72 72),Xur,(R Xjm u72 72),(R Xjm u72 72)⟩,⟨Xjn,(zp true [14,35,59] [] 0 0 (by decide)),Xjn,Xjn⟩,⟨Xjo,(R Xvh u94 94),Xjo,Xjo⟩⟩,⟨⟨XeY,(zb 37 0 (by decide)),XeY,XeY⟩,⟨XaD,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),XaD,XaD⟩,⟨(R (R Xiw u74 74) u110 110),(R XtC u22 22),(R (R Xiw u74 74) u110 110),(R (R Xiw u74 74) u110 110)⟩,⟨Xfz,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xfz,Xfz⟩⟩,⟨⟨(R Xes u23 23),XyW,(R Xes u23 23),(R Xes u23 23)⟩,⟨(R u63 XaH 63),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R u63 XaH 63),(R u63 XaH 63)⟩,⟨(R (R u109 (R Xgh u77 77) 109) u110 110),(zp true [35,41,55] [] 0 0 (by decide)),(R (R u109 (R Xgh u77 77) 109) u110 110),(R (R u109 (R Xgh u77 77) 109) u110 110)⟩,⟨XfL,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),XfL,XfL⟩⟩⟩,⟨⟨⟨Xge,(R (zl 63 1 [62,61,59,55,47] (by decide)) u127 127),Xge,Xge⟩,⟨(R u70 Xjp 70),(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),(R u70 Xjp 70),(R u70 Xjp 70)⟩,⟨Xby,(zp true [11,41,47] [] 0 0 (by decide)),Xby,Xby⟩,⟨Xjq,Xuh,Xjq,Xjq⟩⟩,⟨⟨Xjr,(zb 20 5 (by decide)),Xjr,Xjr⟩,⟨(R u90 XfJ 90),XtI,(R u90 XfJ 90),(R u90 XfJ 90)⟩,⟨XdS,(R Xxo u22 22),XdS,XdS⟩,⟨Xjs,(zp false [39,53] [46] 0 1 (by decide)),Xjs,Xjs⟩⟩,⟨⟨Xhj,(zb 42 3 (by decide)),Xhj,Xhj⟩,⟨(R u90 Xjt 90),(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xjt 90),(R u90 Xjt 90)⟩,⟨Xif,(zp true [26,31,55] [] 0 0 (by decide)),Xif,Xif⟩,⟨Xju,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xju,Xju⟩⟩,⟨⟨XiM,(zb 61 5 (by decide)),XiM,XiM⟩,⟨XaU,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),XaU,XaU⟩,⟨(R u80 Xjv 80),(zp false [3,6] [46] 0 1 (by decide)),(R u80 Xjv 80),(R u80 Xjv 80)⟩,⟨(R Xfo u64 64),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R Xfo u64 64),(R Xfo u64 64)⟩⟩⟩,⟨⟨⟨(R u70 Xjw 70),Xga,(R u70 Xjw 70),(R u70 Xjw 70)⟩,⟨(R u87 Xjx 87),(zp true [14,26] [16] 0 0 (by decide)),(R u87 Xjx 87),(R u87 Xjx 87)⟩,⟨Xjy,(R Xvk u22 22),Xjy,Xjy⟩,⟨XdX,(zp false [23,24] [46] 0 1 (by decide)),XdX,XdX⟩⟩,⟨⟨(R u87 Xjz 87),XvS,(R u87 Xjz 87),(R u87 Xjz 87)⟩,⟨XjA,XxJ,XjA,XjA⟩,⟨XjB,(zp true [19,35,41] [] 0 0 (by decide)),XjB,XjB⟩,⟨XjC,(zp false [3,17,51] [] 0 0 (by decide)),XjC,XjC⟩⟩,⟨⟨(R u80 (R u78 XjD 78) 80),XyS,(R u80 (R u78 XjD 78) 80),(R u80 (R u78 XjD 78) 80)⟩,⟨XjE,(R (R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XjE,XjE⟩,⟨XcU,(zp true [28,31,35] [] 0 0 (by decide)),XcU,XcU⟩,⟨Xgd,(zp false [20,30,53] [] 0 0 (by decide)),Xgd,Xgd⟩⟩,⟨⟨XdE,(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),XdE,XdE⟩,⟨XaC,(zp true [11,14,31] [] 0 0 (by decide)),XaC,XaC⟩,⟨XgL,(zp false [3,57] [46] 0 1 (by decide)),XgL,XgL⟩,⟨XcM,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),XcM,XcM⟩⟩⟩,⟨⟨⟨XcH,(zb 9 1 (by decide)),XcH,XcH⟩,⟨Xcx,XvN,Xcx,Xcx⟩,⟨XjF,(zp true [14,26,61] [] 0 0 (by decide)),XjF,XjF⟩,⟨XjG,(R Xum u94 94),XjG,XjG⟩⟩,⟨⟨Xeg,XtY,Xeg,Xeg⟩,⟨XaI,(zp true [55,59] [32] 0 1 (by decide)),XaI,XaI⟩,⟨(R u45 XjH 45),(R XuT u22 22),(R u45 XjH 45),(R u45 XjH 45)⟩,⟨Xgv,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Xgv,Xgv⟩⟩,⟨⟨XjI,Xvw,XjI,XjI⟩,⟨(R (R XaM u77 77) u94 94),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R XaM u77 77) u94 94),(R (R XaM u77 77) u94 94)⟩,⟨XiG,(zp true [28,55,59] [] 0 0 (by decide)),XiG,XiG⟩,⟨(R u90 XjJ 90),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 XjJ 90),(R u90 XjJ 90)⟩⟩,⟨⟨XjK,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),XjK,XjK⟩,⟨XjL,(R XuD u22 22),XjL,XjL⟩,⟨XhL,(R (zp false [9,18] [46] 0 1 (by decide)) u74 74),XhL,XhL⟩,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨⟨XfF,(R (R u63 (R Xzz u47 47) 63) u64 64),XfF,XfF⟩,⟨(R u87 XjM 87),(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),(R u87 XjM 87),(R u87 XjM 87)⟩,⟨XjN,(zp true [11,28,47] [] 0 0 (by decide)),XjN,XjN⟩,⟨XcW,(zp false [17,53] [46] 0 1 (by decide)),XcW,XcW⟩⟩,⟨⟨(R XjO u72 72),Xvv,(R XjO u72 72),(R XjO u72 72)⟩,⟨(R Xdr u26 26),XuM,(R Xdr u26 26),(R Xdr u26 26)⟩,⟨Xba,(zp true [14,37,59] [] 0 0 (by decide)),Xba,Xba⟩,⟨XjP,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),XjP,XjP⟩⟩,⟨⟨XjQ,(zb 37 4 (by decide)),XjQ,XjQ⟩,⟨(R u90 Xaj 90),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xaj 90),(R u90 Xaj 90)⟩,⟨Xhf,(R (zp true [21,55,61] [] 0 0 (by decide)) u22 22),Xhf,Xhf⟩,⟨XjR,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u74 74) u94 94),XjR,XjR⟩⟩,⟨⟨(R u87 Xda 87),(zb 59 1 (by decide)),(R u87 Xda 87),(R u87 Xda 87)⟩,⟨(R u87 XjS 87),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),(R u87 XjS 87),(R u87 XjS 87)⟩,⟨XgE,(zp true [37,47,55] [] 0 0 (by decide)),XgE,XgE⟩,⟨(R u63 XcG 63),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u63 XcG 63),(R u63 XcG 63)⟩⟩⟩,⟨⟨⟨XhS,(R XvI u127 127),XhS,XhS⟩,⟨(R XjT u94 94),(R (zp true [11,21] [16] 1 0 (by decide)) u22 22),(R XjT u94 94),(R XjT u94 94)⟩,⟨XaG,(zp true [11,47,59] [] 0 0 (by decide)),XaG,XaG⟩,⟨XjU,(R XvM u64 64),XjU,XjU⟩⟩,⟨⟨(R u70 XjV 70),(zb 23 3 (by decide)),(R u70 XjV 70),(R u70 XjV 70)⟩,⟨(R (R u90 XjW 90) u94 94),(zp true [31,55] [32] 0 1 (by decide)),(R (R u90 XjW 90) u94 94),(R (R u90 XjW 90) u94 94)⟩,⟨XjX,(zp true [19,26,47] [] 0 0 (by decide)),XjX,XjX⟩,⟨Xiz,(zp false [51,54] [46] 0 1 (by decide)),Xiz,Xiz⟩⟩,⟨⟨XjY,XwB,XjY,XjY⟩,⟨XjZ,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),XjZ,XjZ⟩,⟨Xdl,(zp true [26,35,47] [] 0 0 (by decide)),Xdl,Xdl⟩,⟨Xka,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Xka,Xka⟩⟩,⟨⟨Xeb,Xzc,Xeb,Xeb⟩,⟨(R (R Xab u16 16) u64 64),(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xab u16 16) u64 64),(R (R Xab u16 16) u64 64)⟩,⟨XfP,(zp false [3,20] [46] 0 1 (by decide)),XfP,XfP⟩,⟨Xkb,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Xkb,Xkb⟩⟩⟩,⟨⟨⟨XgX,(zb 3 0 (by decide)),XgX,XgX⟩,⟨(R u87 Xkc 87),(zp true [14,28] [16] 0 0 (by decide)),(R u87 Xkc 87),(R u87 Xkc 87)⟩,⟨Xbm,(R Xut u22 22),Xbm,Xbm⟩,⟨Xhz,Xzn,Xhz,Xhz⟩⟩,⟨⟨Xkd,Xza,Xkd,Xkd⟩,⟨Xcn,Xwx,Xcn,Xcn⟩,⟨Xke,(zp true [19,35,61] [] 0 0 (by decide)),Xke,Xke⟩,⟨(R u63 Xkf 63),(zp false [3,18,51] [] 0 0 (by decide)),(R u63 Xkf 63),(R u63 Xkf 63)⟩⟩,⟨⟨(R u80 (R u78 Xkg 78) 80),Xwg,(R u80 (R u78 Xkg 78) 80),(R u80 (R u78 Xkg 78) 80)⟩,⟨Xkh,(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xkh,Xkh⟩,⟨Xki,(zp true [28,31,47] [] 0 0 (by decide)),Xki,Xki⟩,⟨XeL,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),XeL,XeL⟩⟩,⟨⟨Xkj,(R (R (zp true [7,19] [32] 0 0 (by decide)) u8 8) u72 72),Xkj,Xkj⟩,⟨(R u113 Xai 113),(zp true [11,14,47] [] 0 0 (by decide)),(R u113 Xai 113),(R u113 Xai 113)⟩,⟨Xiy,(zp false [6,18] [46] 0 1 (by decide)),Xiy,Xiy⟩,⟨Xdj,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Xdj,Xdj⟩⟩⟩,⟨⟨⟨Xkk,XwX,Xkk,Xkk⟩,⟨(R (R (R XcV u8 8) u22 22) u23 23),(R XtT u22 22),(R (R (R XcV u8 8) u22 22) u23 23),(R (R (R XcV u8 8) u22 22) u23 23)⟩,⟨(R XbU u6 6),(zp true [14,28,38] [] 0 0 (by decide)),(R XbU u6 6),(R XbU u6 6)⟩,⟨Xkl,(zp false [27,39] [40] 1 0 (by decide)),Xkl,Xkl⟩⟩,⟨⟨(R (R Xkm u14 14) u26 26),(zb 33 1 (by decide)),(R (R Xkm u14 14) u26 26),(R (R Xkm u14 14) u26 26)⟩,⟨Xkn,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),Xkn,Xkn⟩,⟨(R u109 Xko 109),(R (zp true [21,28,37] [] 0 0 (by decide)) u22 22),(R u109 Xko 109),(R u109 Xko 109)⟩,⟨Xkp,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Xkp,Xkp⟩⟩,⟨⟨(R Xkq u26 26),Xjh,(R Xkq u26 26),(R Xkq u26 26)⟩,⟨(R (R XaS u22 22) u26 26),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R XaS u22 22) u26 26),(R (R XaS u22 22) u26 26)⟩,⟨Xkr,(zp true [31,37,41] [] 0 0 (by decide)),Xkr,Xkr⟩,⟨Xks,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Xks,Xks⟩⟩,⟨⟨Xkt,(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),Xkt,Xkt⟩,⟨Xku,(R Xzp u22 22),Xku,Xku⟩,⟨Xih,(R (R (zp false [9,29] [40] 1 0 (by decide)) u74 74) u94 94),Xih,Xih⟩,XvD⟩⟩⟩,⟨⟨⟨⟨(R u1 XcA 1),(zu 63 1 [61,59,47] (by decide)),(R u1 XcA 1),(R u1 XcA 1)⟩,⟨(R u87 Xdm 87),(R (R (zp true [7,55] [16] 0 0 (by decide)) u8 8) u72 72),(R u87 Xdm 87),(R u87 Xdm 87)⟩,⟨XaR,(zp true [11,31,37] [] 0 0 (by decide)),XaR,XaR⟩,⟨Xkv,(zp false [18,20] [46] 0 1 (by decide)),Xkv,Xkv⟩⟩,⟨⟨Xkw,(zb 18 3 (by decide)),Xkw,Xkw⟩,⟨(R u90 Xkx 90),(zp true [28,41] [32] 0 1 (by decide)),(R u90 Xkx 90),(R u90 Xkx 90)⟩,⟨(R Xky u47 47),(zp true [14,41,61] [] 0 0 (by decide)),(R Xky u47 47),(R Xky u47 47)⟩,⟨Xkz,(zp false [30,33] [46] 0 1 (by decide)),Xkz,Xkz⟩⟩,⟨⟨XiA,(zb 41 0 (by decide)),XiA,XiA⟩,⟨XkA,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),XkA,XkA⟩,⟨Xcr,(zp true [26,28,47] [] 0 0 (by decide)),Xcr,Xcr⟩,⟨XkB,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u64 64) u74 74),XkB,XkB⟩⟩,⟨⟨XkC,(zb 59 5 (by decide)),XkC,XkC⟩,⟨XkD,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),XkD,XkD⟩,⟨(R u109 Xdy 109),(zp true [38,41,55] [] 0 0 (by decide)),(R u109 Xdy 109),(R u109 Xdy 109)⟩,⟨XkE,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),XkE,XkE⟩⟩⟩,⟨⟨⟨XgB,Xwd,XgB,XgB⟩,⟨(R u87 XkF 87),(zp true [11,35] [32] 0 1 (by decide)),(R u87 XkF 87),(R u87 XkF 87)⟩,⟨XkG,(zp true [14,19,26] [] 0 0 (by decide)),XkG,XkG⟩,⟨XfD,Xxr,XfD,XfD⟩⟩,⟨⟨(R (R u70 XkH 70) u72 72),XtV,(R (R u70 XkH 70) u72 72),(R (R u70 XkH 70) u72 72)⟩,⟨XeQ,Xxm,XeQ,XeQ⟩,⟨XhT,(zp true [19,28,38] [] 0 0 (by decide)),XhT,XhT⟩,⟨XkI,(R Xzy u64 64),XkI,XkI⟩⟩,⟨⟨(R (R XfY u16 16) u47 47),Xht,(R (R XfY u16 16) u47 47),(R (R XfY u16 16) u47 47)⟩,⟨Xbq,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72),Xbq,Xbq⟩,⟨XdI,(zp true [26,37,61] [] 0 0 (by decide)),XdI,XdI⟩,⟨XkJ,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),XkJ,XkJ⟩⟩,⟨⟨XkK,(R (R (zp true [7] [16,32] 0 1 (by decide)) u8 8) u72 72),XkK,XkK⟩,⟨XkL,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),XkL,XkL⟩,⟨Xgo,(R XxW u94 94),Xgo,Xgo⟩,⟨XkM,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),XkM,XkM⟩⟩⟩,⟨⟨⟨XfM,(zb 3 5 (by decide)),XfM,XfM⟩,⟨(R u87 XkN 87),XuW,(R u87 XkN 87),(R u87 XkN 87)⟩,⟨XkO,XuO,XkO,XkO⟩,⟨Xgj,Xyk,Xgj,Xgj⟩⟩,⟨⟨XkP,Xzw,XkP,XkP⟩,⟨XkQ,XuY,XkQ,XkQ⟩,⟨XkR,(zp true [19,41,59] [] 0 0 (by decide)),XkR,XkR⟩,⟨(R u63 XfX 63),(zp false [3,23,51] [] 0 0 (by decide)),(R u63 XfX 63),(R u63 XfX 63)⟩⟩,⟨⟨(R u49 XeI 49),Xvb,(R u49 XeI 49),(R u49 XeI 49)⟩,⟨Xae,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Xae,Xae⟩,⟨Xfe,(zp true [28,35,47] [] 0 0 (by decide)),Xfe,Xfe⟩,⟨Xin,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xin,Xin⟩⟩,⟨⟨XkS,(R (R (R (zp true [7,21] [32] 0 0 (by decide)) u8 8) u22 22) u72 72),XkS,XkS⟩,⟨Xap,(zp true [11,19,28] [] 0 0 (by decide)),Xap,Xap⟩,⟨(R u113 Xfs 113),(R Xuv u94 94),(R u113 Xfs 113),(R u113 Xfs 113)⟩,bk45.2.2.2.1.2.1⟩⟩,⟨⟨⟨(R XeS u8 8),Xxp,(R XeS u8 8),(R XeS u8 8)⟩,⟨(R u87 XkT 87),(R (zp true [21,41] [32] 0 1 (by decide)) u22 22),(R u87 XkT 87),(R u87 XkT 87)⟩,⟨(R XkU u6 6),(zp true [14,28,59] [] 0 0 (by decide)),(R XkU u6 6),(R XkU u6 6)⟩,⟨XfR,XuG,XfR,XfR⟩⟩,⟨⟨Xgr,(zb 33 5 (by decide)),Xgr,Xgr⟩,⟨Xbo,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Xbo,Xbo⟩,⟨XkV,(R Xva u22 22),XkV,XkV⟩,⟨XgR,Xyb,XgR,XgR⟩⟩,⟨⟨(R u90 XkW 90),(zb 56 0 (by decide)),(R u90 XkW 90),(R u90 XkW 90)⟩,⟨XaZ,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),XaZ,XaZ⟩,⟨XdV,(zp true [31,47,59] [] 0 0 (by decide)),XdV,XdV⟩,⟨(R u90 Xhs 90),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 Xhs 90),(R u90 Xhs 90)⟩⟩,⟨⟨XkX,(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),XkX,XkX⟩,⟨XbX,(R XwK u22 22),XbX,XbX⟩,⟨XgQ,(R (zp false [9,53] [46] 0 1 (by decide)) u74 74),XgQ,XgQ⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩⟩,⟨⟨⟨⟨XkY,(zu 63 1 [61,47,31] (by decide)),XkY,XkY⟩,⟨XkZ,(R (R (zp true [7,59] [16] 0 0 (by decide)) u8 8) u72 72),XkZ,XkZ⟩,⟨Xla,(zp true [11,35,61] [] 0 0 (by decide)),Xla,Xla⟩,⟨Xlb,(R XyA u94 94),Xlb,Xlb⟩⟩,⟨⟨Xiv,XyV,Xiv,Xiv⟩,⟨Xlc,(zp true [28,61] [32] 0 1 (by decide)),Xlc,Xlc⟩,⟨Xld,(zp true [14,55,59] [] 0 0 (by decide)),Xld,Xld⟩,⟨(R Xle u22 22),XvU,(R Xle u22 22),(R Xle u22 22)⟩⟩,⟨⟨Xlf,(zb 41 4 (by decide)),Xlf,Xlf⟩,⟨Xlg,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),Xlg,Xlg⟩,⟨Xlh,(zp true [26,31,35] [] 0 0 (by decide)),Xlh,Xlh⟩,⟨Xli,(zp false [17,23,51] [] 0 0 (by decide)),Xli,Xli⟩⟩,⟨⟨(R u87 Xlj 87),Xxg,(R u87 Xlj 87),(R u87 Xlj 87)⟩,⟨Xlk,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),Xlk,Xlk⟩,⟨(R (R Xha u16 16) u47 47),(zp true [41,59,61] [] 0 0 (by decide)),(R (R Xha u16 16) u47 47),(R (R Xha u16 16) u47 47)⟩,⟨XgH,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),XgH,XgH⟩⟩⟩,⟨⟨⟨Xfi,Xjh,Xfi,Xfi⟩,⟨(R u87 Xll 87),XxH,(R u87 Xll 87),(R u87 Xll 87)⟩,⟨Xlm,(zp true [14,19,41] [] 0 0 (by decide)),Xlm,Xlm⟩,⟨Xhr,(zp false [20,53] [46] 0 1 (by decide)),Xhr,Xhr⟩⟩,⟨⟨(R (R Xln u8 8) u23 23),Xxe,(R (R Xln u8 8) u23 23),(R (R Xln u8 8) u23 23)⟩,⟨Xlo,Xuy,Xlo,Xlo⟩,⟨Xip,(zp true [19,31,35] [] 0 0 (by decide)),Xip,Xip⟩,⟨Xlp,(R Xyu u74 74),Xlp,Xlp⟩⟩,⟨⟨(R u80 Xlq 80),Xyz,(R u80 Xlq 80),(R u80 Xlq 80)⟩,⟨Xax,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xax,Xax⟩,⟨Xcw,(zp true [26,47,55] [] 0 0 (by decide)),Xcw,Xcw⟩,⟨Xlr,(zp false [20,27,51] [] 0 0 (by decide)),Xlr,Xlr⟩⟩,⟨⟨Xdg,(R (R (zp true [7,11] [16] 0 0 (by decide)) u8 8) u72 72),Xdg,Xdg⟩,⟨(R u80 Xls 80),(zp true [11,14,19] [] 0 0 (by decide)),(R u80 Xls 80),(R u80 Xls 80)⟩,⟨(R u49 Xdh 49),Xys,(R u49 Xdh 49),(R u49 Xdh 49)⟩,⟨XfS,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),XfS,XfS⟩⟩⟩,⟨⟨⟨Xlt,(zb 6 4 (by decide)),Xlt,Xlt⟩,⟨(R u87 Xlu 87),(zp true [14,47] [16] 1 0 (by decide)),(R u87 Xlu 87),(R u87 Xlu 87)⟩,⟨Xlv,(zp true [14,26,41] [] 0 0 (by decide)),Xlv,Xlv⟩,⟨Xlw,(zp false [24,27] [46] 0 1 (by decide)),Xlw,Xlw⟩⟩,⟨⟨Xlx,Xyr,Xlx,Xlx⟩,⟨Xly,(zp true [41,61] [32] 0 1 (by decide)),Xly,Xly⟩,⟨(R Xlz u72 72),(R Xzk u22 22),(R Xlz u72 72),(R Xlz u72 72)⟩,⟨XlA,(zp false [3,27,33] [] 0 0 (by decide)),XlA,XlA⟩⟩,⟨⟨(R u113 Xfd 113),(zb 53 1 (by decide)),(R u113 Xfd 113),(R u113 Xfd 113)⟩,⟨XlB,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),XlB,XlB⟩,⟨XgT,(zp true [28,41,47] [] 0 0 (by decide)),XgT,XgT⟩,⟨(R XlC u26 26),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),(R XlC u26 26),(R XlC u26 26)⟩⟩,⟨⟨Xei,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),Xei,Xei⟩,⟨XlD,(zp true [11,19,41] [] 0 0 (by decide)),XlD,XlD⟩,⟨Xej,(zp false [6,51] [46] 0 1 (by decide)),Xej,Xej⟩,(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨⟨XlE,(zb 14 3 (by decide)),XlE,XlE⟩,⟨XlF,(R XwP u22 22),XlF,XlF⟩,⟨(R u70 XlG 70),(zp true [14,31,61] [] 0 0 (by decide)),(R u70 XlG 70),(R u70 XlG 70)⟩,⟨XcL,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),XcL,XcL⟩⟩,⟨⟨XlH,XxF,XlH,XlH⟩,⟨XaV,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),XaV,XaV⟩,⟨XhZ,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),XhZ,XhZ⟩,⟨(R XlI u64 64),(R XwE u64 64),(R XlI u64 64),(R XlI u64 64)⟩⟩,⟨⟨(R u90 XlJ 90),Xul,(R u90 XlJ 90),(R u90 XlJ 90)⟩,⟨XaB,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),XaB,XaB⟩,⟨XcD,(zp true [31,59,61] [] 0 0 (by decide)),XcD,XcD⟩,⟨(R u90 XlK 90),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),(R u90 XlK 90),(R u90 XlK 90)⟩⟩,⟨⟨XcP,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),XcP,XcP⟩,⟨XlL,Xvy,XlL,XlL⟩,⟨Xhm,XzB,Xhm,Xhm⟩,(R (R XxD u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨XlM,(R u63 (zu 62 0 [58,54,30] (by decide)) 63),XlM,XlM⟩,⟨(R XlN u23 23),(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),(R XlN u23 23),(R XlN u23 23)⟩,⟨XaL,(zp true [11,28,31] [] 0 0 (by decide)),XaL,XaL⟩,⟨Xgc,(zp false [17,33] [46] 0 1 (by decide)),Xgc,Xgc⟩⟩,⟨⟨XlO,XwG,XlO,XlO⟩,⟨Xgy,XvV,Xgy,Xgy⟩,⟨XlP,(zp true [14,35,61] [] 0 0 (by decide)),XlP,XlP⟩,⟨Xgp,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Xgp,Xgp⟩⟩,⟨⟨XlQ,Xzg,XlQ,XlQ⟩,⟨(R Xbd u26 26),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R Xbd u26 26),(R Xbd u26 26)⟩,⟨(R (R XdD u74 74) u110 110),(R Xvg u22 22),(R (R XdD u74 74) u110 110),(R (R XdD u74 74) u110 110)⟩,⟨XlR,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u74 74),XlR,XlR⟩⟩,⟨⟨(R Xgg u23 23),XuF,(R Xgg u23 23),(R Xgg u23 23)⟩,⟨(R u63 Xbg 63),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R u63 Xbg 63),(R u63 Xbg 63)⟩,⟨XhV,(zp true [35,41,61] [] 0 0 (by decide)),XhV,XhV⟩,⟨(R u63 XhA 63),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u63 XhA 63),(R u63 XhA 63)⟩⟩⟩,⟨⟨⟨XlS,(R XwW u127 127),XlS,XlS⟩,⟨XlT,(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72),XlT,XlT⟩,⟨XbZ,(zp true [11,41,55] [] 0 0 (by decide)),XbZ,XbZ⟩,⟨Xfg,(zp false [18,53] [46] 0 1 (by decide)),Xfg,Xfg⟩⟩,⟨⟨XlU,Xwl,XlU,XlU⟩,⟨(R u90 Xhy 90),Xvo,(R u90 Xhy 90),(R u90 Xhy 90)⟩,⟨XfG,(R Xuz u22 22),XfG,XfG⟩,⟨XlV,(zp false [39,54] [46] 0 1 (by decide)),XlV,XlV⟩⟩,⟨⟨XiW,(zb 42 4 (by decide)),XiW,XiW⟩,⟨(R u90 XbK 90),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XbK 90),(R u90 XbK 90)⟩,⟨XlW,(zp true [26,31,59] [] 0 0 (by decide)),XlW,XlW⟩,⟨XlX,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),XlX,XlX⟩⟩,⟨⟨XlY,Xup,XlY,XlY⟩,⟨(R XlZ u64 64),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),(R XlZ u64 64),(R XlZ u64 64)⟩,⟨(R u80 Xma 80),(R (zp false [3,9] [46] 0 1 (by decide)) u74 74),(R u80 Xma 80),(R u80 Xma 80)⟩,⟨Xmb,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Xmb,Xmb⟩⟩⟩,⟨⟨⟨(R u70 Xmc 70),Xce,(R u70 Xmc 70),(R u70 Xmc 70)⟩,⟨(R u87 XiC 87),XzC,(R u87 XiC 87),(R u87 XiC 87)⟩,⟨Xam,(R Xyq u22 22),Xam,Xam⟩,⟨Xmd,XuC,Xmd,Xmd⟩⟩,⟨⟨Xme,(zb 27 1 (by decide)),Xme,Xme⟩,⟨Xhb,Xzj,Xhb,Xhb⟩,⟨Xmf,(zp true [19,35,47] [] 0 0 (by decide)),Xmf,Xmf⟩,⟨Xhi,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Xhi,Xhi⟩⟩,⟨⟨(R u80 (R u78 Xmg 78) 80),XuB,(R u80 (R u78 Xmg 78) 80),(R u80 (R u78 Xmg 78) 80)⟩,⟨Xmh,(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xmh,Xmh⟩,⟨XeJ,(zp true [28,31,37] [] 0 0 (by decide)),XeJ,XeJ⟩,⟨Xmi,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Xmi,Xmi⟩⟩,⟨⟨Xfr,(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),Xfr,Xfr⟩,⟨(R u49 Xbc 49),(zp true [11,14,35] [] 0 0 (by decide)),(R u49 Xbc 49),(R u49 Xbc 49)⟩,⟨Xmj,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Xmj,Xmj⟩,⟨XeC,(zp false [51,53,57] [] 0 0 (by decide)),XeC,XeC⟩⟩⟩,⟨⟨⟨Xex,(zb 9 2 (by decide)),Xex,Xex⟩,⟨(R (R (R Xen u8 8) u22 22) u23 23),Xwi,(R (R (R Xen u8 8) u22 22) u23 23),(R (R (R Xen u8 8) u22 22) u23 23)⟩,⟨XaT,Xwu,XaT,XaT⟩,⟨Xmk,XvQ,Xmk,Xmk⟩⟩,⟨⟨(R (R Xml u14 14) u26 26),XvE,(R (R Xml u14 14) u26 26),(R (R Xml u14 14) u26 26)⟩,⟨Xbh,XyC,Xbh,Xbh⟩,⟨(R u45 Xmm 45),(R XwA u22 22),(R u45 Xmm 45),(R u45 Xmm 45)⟩,⟨Xmn,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xmn,Xmn⟩⟩,⟨⟨(R (R XfA u22 22) u26 26),(zb 54 0 (by decide)),(R (R XfA u22 22) u26 26),(R (R XfA u22 22) u26 26)⟩,⟨(R (R Xbl u77 77) u94 94),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xbl u77 77) u94 94),(R (R Xbl u77 77) u94 94)⟩,⟨Xmo,(zp true [28,59,61] [] 0 0 (by decide)),Xmo,Xmo⟩,⟨Xmp,(zp false [24,30,53] [] 0 0 (by decide)),Xmp,Xmp⟩⟩,⟨⟨Xmq,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),Xmq,Xmq⟩,⟨Xmr,(R Xwk u22 22),Xmr,Xmr⟩,⟨XcQ,(R (zp false [9,20] [46] 0 1 (by decide)) u74 74),XcQ,XcQ⟩,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨⟨Xms,(R (R u63 (R XtJ u47 47) 63) u64 64),Xms,Xms⟩,⟨Xmt,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),Xmt,Xmt⟩,⟨XbL,(zp true [11,28,55] [] 0 0 (by decide)),XbL,XbL⟩,⟨XeK,(zp false [17,54] [46] 0 1 (by decide)),XeK,XeK⟩⟩,⟨⟨Xmu,Xxc,Xmu,Xmu⟩,⟨(R Xff u26 26),(zp true [28,31] [16] 1 0 (by decide)),(R Xff u26 26),(R Xff u26 26)⟩,⟨XbA,(zp true [14,37,61] [] 0 0 (by decide)),XbA,XbA⟩,⟨Xmv,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),Xmv,Xmv⟩⟩,⟨⟨Xmw,XuP,Xmw,Xmw⟩,⟨(R u90 Xmx 90),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xmx 90),(R u90 Xmx 90)⟩,⟨Xmy,XtW,Xmy,Xmy⟩,⟨Xmz,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u74 74) u94 94),Xmz,Xmz⟩⟩,⟨⟨(R u87 XeO 87),Xzs,(R u87 XeO 87),(R u87 XeO 87)⟩,⟨XmA,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),XmA,XmA⟩,⟨Xir,(zp true [37,47,59] [] 0 0 (by decide)),Xir,Xir⟩,⟨XmB,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),XmB,XmB⟩⟩⟩,⟨⟨⟨(R u65 XcY 65),Xxn,(R u65 XcY 65),(R u65 XcY 65)⟩,⟨(R u87 XmC 87),(R Xyt u22 22),(R u87 XmC 87),(R u87 XmC 87)⟩,⟨XmD,XuI,XmD,XmD⟩,⟨XmE,(zp false [20,23] [46] 0 1 (by decide)),XmE,XmE⟩⟩,⟨⟨(R u78 (R u70 XmF 70) 78),Xvf,(R u78 (R u70 XmF 70) 78),(R u78 (R u70 XmF 70) 78)⟩,⟨(R (R u90 (R Xgi u74 74) 90) u94 94),Xuc,(R (R u90 (R Xgi u74 74) 90) u94 94),(R (R u90 (R Xgi u74 74) 90) u94 94)⟩,⟨Xer,(zp true [19,26,59] [] 0 0 (by decide)),Xer,Xer⟩,⟨XmG,(zp false [51,57] [46] 0 1 (by decide)),XmG,XmG⟩⟩,⟨⟨XmH,(zb 44 2 (by decide)),XmH,XmH⟩,⟨XmI,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),XmI,XmI⟩,⟨XeZ,(zp true [26,35,59] [] 0 0 (by decide)),XeZ,XeZ⟩,⟨Xcz,(zp false [18,23,51] [] 0 0 (by decide)),Xcz,Xcz⟩⟩,⟨⟨XfO,(zb 62 3 (by decide)),XfO,XfO⟩,⟨(R (R XmJ u16 16) u64 64),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R XmJ u16 16) u64 64),(R (R XmJ u16 16) u64 64)⟩,⟨XhE,XuK,XhE,XhE⟩,⟨Xcp,(R Xyl u64 64),Xcp,Xcp⟩⟩⟩,⟨⟨⟨XiK,Xwz,XiK,XiK⟩,⟨(R u87 XmK 87),(zp true [14,28] [16] 1 0 (by decide)),(R u87 XmK 87),(R u87 XmK 87)⟩,⟨XbN,(R XvX u22 22),XbN,XbN⟩,⟨XcF,(zp false [23,39] [40] 1 0 (by decide)),XcF,XcF⟩⟩,⟨⟨(R u87 XmL 87),XuJ,(R u87 XmL 87),(R u87 XmL 87)⟩,⟨Xed,Xyc,Xed,Xed⟩,⟨XmM,(zp true [19,37,47] [] 0 0 (by decide)),XmM,XmM⟩,⟨(R u63 XmN 63),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R u63 XmN 63),(R u63 XmN 63)⟩⟩,⟨⟨(R u80 (R u78 XmO 78) 80),XxM,(R u80 (R u78 XmO 78) 80),(R u80 (R u78 XmO 78) 80)⟩,⟨XmP,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),XmP,XmP⟩,⟨Xik,(zp true [28,31,55] [] 0 0 (by decide)),Xik,Xik⟩,⟨XmQ,(R Xwj u94 94),XmQ,XmQ⟩⟩,⟨⟨XiT,(R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72),XiT,XiT⟩,⟨(R u113 XaJ 113),(zp true [11,14,59] [] 0 0 (by decide)),(R u113 XaJ 113),(R u113 XaJ 113)⟩,⟨XdF,(zp false [6,20] [46] 0 1 (by decide)),XdF,XdF⟩,⟨XeX,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),XeX,XeX⟩⟩⟩,⟨⟨⟨XmR,Xyx,XmR,XmR⟩,⟨(R (R XmS u8 8) u23 23),(R Xxx u22 22),(R (R XmS u8 8) u23 23),(R (R XmS u8 8) u23 23)⟩,⟨(R XmT u6 6),(zp true [14,28,41] [] 0 0 (by decide)),(R XmT u6 6),(R XmT u6 6)⟩,⟨XiP,Xxw,XiP,XiP⟩⟩,⟨⟨XhI,(zb 33 2 (by decide)),XhI,XhI⟩,⟨XmU,(R (R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XmU,XmU⟩,⟨(R u109 Xea 109),(R Xyy u22 22),(R u109 Xea 109),(R u109 Xea 109)⟩,⟨Xdo,Xww,Xdo,Xdo⟩⟩,⟨⟨(R (R Xcf u22 22) u26 26),(zb 54 5 (by decide)),(R (R Xcf u22 22) u26 26),(R (R Xcf u22 22) u26 26)⟩,⟨(R (R Xbs u14 14) u26 26),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xbs u14 14) u26 26),(R (R Xbs u14 14) u26 26)⟩,⟨Xhp,(zp true [31,37,47] [] 0 0 (by decide)),Xhp,Xhp⟩,⟨XiJ,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),XiJ,XiJ⟩⟩,⟨⟨XmV,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),XmV,XmV⟩,⟨XaW,(R XtB u22 22),XaW,XaW⟩,⟨Xdn,(R (zp false [9,30] [46] 0 1 (by decide)) u74 74),Xdn,Xdn⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨XmW,(zu 63 1 [61,59,31] (by decide)),XmW,XmW⟩,⟨Xfa,(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72),Xfa,Xfa⟩,⟨Xbr,(zp true [11,31,59] [] 0 0 (by decide)),Xbr,Xbr⟩,⟨XmX,Xvs,XmX,XmX⟩⟩,⟨⟨XgI,XvO,XgI,XgI⟩,⟨(R u90 XdO 90),(zp true [28,47] [16] 1 0 (by decide)),(R u90 XdO 90),(R u90 XdO 90)⟩,⟨(R XmY u47 47),(zp true [14,47,55] [] 0 0 (by decide)),(R XmY u47 47),(R XmY u47 47)⟩,⟨XmZ,Xxh,XmZ,XmZ⟩⟩,⟨⟨(R Xna u16 16),XxZ,(R Xna u16 16),(R Xna u16 16)⟩,⟨Xnb,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Xnb,Xnb⟩,⟨Xeh,(zp true [26,28,55] [] 0 0 (by decide)),Xeh,Xeh⟩,⟨Xja,(zp false [17,18,23] [] 0 0 (by decide)),Xja,Xja⟩⟩,⟨⟨Xnc,Xdu,Xnc,Xnc⟩,⟨(R u87 Xnd 87),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),(R u87 Xnd 87),(R u87 Xnd 87)⟩,⟨(R u109 Xne 109),(zp true [38,59,61] [] 0 0 (by decide)),(R u109 Xne 109),(R u109 Xne 109)⟩,⟨Xnf,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Xnf,Xnf⟩⟩⟩,⟨⟨⟨Xio,XcR,Xio,Xio⟩,⟨(R u87 Xng 87),(zp true [11,37] [32] 0 1 (by decide)),(R u87 Xng 87),(R u87 Xng 87)⟩,⟨Xbf,XxU,Xbf,Xbf⟩,⟨Xnh,(zp false [20,33] [46] 0 1 (by decide)),Xnh,Xnh⟩⟩,⟨⟨Xni,(zb 24 3 (by decide)),Xni,Xni⟩,⟨XgF,(zp true [35,41] [16] 0 0 (by decide)),XgF,XgF⟩,⟨XcZ,(zp true [19,28,41] [] 0 0 (by decide)),XcZ,XcZ⟩,⟨Xnj,(R XtH u64 64),Xnj,Xnj⟩⟩,⟨⟨(R (R XhN u16 16) u47 47),XtN,(R (R XhN u16 16) u47 47),(R (R XhN u16 16) u47 47)⟩,⟨XbR,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72),XbR,XbR⟩,⟨Xfw,(zp true [26,41,47] [] 0 0 (by decide)),Xfw,Xfw⟩,⟨Xnk,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xnk,Xnk⟩⟩,⟨⟨Xez,(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),Xez,Xez⟩,⟨(R u80 Xnl 80),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u72 72),(R u80 Xnl 80),(R u80 Xnl 80)⟩,⟨Xnm,Xzx,Xnm,Xnm⟩,⟨Xnn,(zp false [33,39,51] [] 0 0 (by decide)),Xnn,Xnn⟩⟩⟩,⟨⟨⟨XhB,(zb 6 0 (by decide)),XhB,XhB⟩,⟨(R u87 Xno 87),XwD,(R u87 Xno 87),(R u87 Xno 87)⟩,⟨Xnp,(zp true [14,26,35] [] 0 0 (by decide)),Xnp,Xnp⟩,⟨XhX,XtS,XhX,XhX⟩⟩,⟨⟨Xnq,XtG,Xnq,Xnq⟩,⟨Xnr,(zp true [38,61] [32] 0 1 (by decide)),Xnr,Xnr⟩,⟨Xns,(zp true [19,47,59] [] 0 0 (by decide)),Xns,Xns⟩,⟨(R Xnt u23 23),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R Xnt u23 23),(R Xnt u23 23)⟩⟩,⟨⟨(R u49 Xgw 49),(zb 51 4 (by decide)),(R u49 Xgw 49),(R u49 Xgw 49)⟩,⟨Xnu,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Xnu,Xnu⟩,⟨Xnv,(zp true [28,35,61] [] 0 0 (by decide)),Xnv,Xnv⟩,⟨Xnw,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Xnw,Xnw⟩⟩,⟨⟨Xnx,(R (R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22) u72 72),Xnx,Xnx⟩,⟨Xny,(zp true [11,19,31] [] 0 0 (by decide)),Xny,Xny⟩,⟨Xhh,XvZ,Xhh,Xhh⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨Xnz,XyR,Xnz,Xnz⟩,⟨(R u87 XnA 87),(R XxS u22 22),(R u87 XnA 87),(R u87 XnA 87)⟩,⟨(R u70 XnB 70),(zp true [14,28,61] [] 0 0 (by decide)),(R u70 XnB 70),(R u70 XnB 70)⟩,⟨XhG,(zp false [27,57] [46] 0 1 (by decide)),XhG,XhG⟩⟩,⟨⟨Xie,Xuu,Xie,Xie⟩,⟨XbP,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),XbP,XbP⟩,⟨XcI,(R XwH u22 22),XcI,XcI⟩,⟨XnC,XzD,XnC,XnC⟩⟩,⟨⟨(R u90 XdU 90),(zb 56 1 (by decide)),(R u90 XdU 90),(R u90 XdU 90)⟩,⟨Xbz,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Xbz,Xbz⟩,⟨(R (R u45 XfI 45) u47 47),(zp true [31,47,61] [] 0 0 (by decide)),(R (R u45 XfI 45) u47 47),(R (R u45 XfI 45) u47 47)⟩,⟨XnD,(R Xzo u64 64),XnD,XnD⟩⟩,⟨⟨XnE,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),XnE,XnE⟩,⟨Xad,Xym,Xad,Xad⟩,⟨XiD,(R (R (zp false [9,63] [46] 0 1 (by decide)) u64 64) u74 74),XiD,XiD⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩⟩,⟨⟨⟨⟨XnF,(zu 63 1 [59,55,47] (by decide)),XnF,XnF⟩,⟨(R u70 XnG 70),(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),(R u70 XnG 70),(R u70 XnG 70)⟩,⟨XbS,(zp true [11,37,47] [] 0 0 (by decide)),XbS,XbS⟩,⟨XnH,(zp false [18,30] [46] 0 1 (by decide)),XnH,XnH⟩⟩,⟨⟨(R u70 XnI 70),XuE,(R u70 XnI 70),(R u70 XnI 70)⟩,⟨Xjd,(zp true [31,35] [16] 0 0 (by decide)),Xjd,Xjd⟩,⟨XnJ,(zp true [14,55,61] [] 0 0 (by decide)),XnJ,XnJ⟩,⟨(R XnK u22 22),(zp false [30,57] [46] 0 1 (by decide)),(R XnK u22 22),(R XnK u22 22)⟩⟩,⟨⟨(R u80 XnL 80),XzA,(R u80 XnL 80),(R u80 XnL 80)⟩,⟨(R u90 XnM 90),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XnM 90),(R u90 XnM 90)⟩,⟨XcO,(zp true [26,31,37] [] 0 0 (by decide)),XcO,XcO⟩,⟨XnN,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),XnN,XnN⟩⟩,⟨⟨XnO,XyI,XnO,XnO⟩,⟨Xbn,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Xbn,Xbn⟩,⟨(R (R (R XiN u16 16) u47 47) u64 64),(zp true [47,55,61] [] 0 0 (by decide)),(R (R (R XiN u16 16) u47 47) u64 64),(R (R (R XiN u16 16) u47 47) u64 64)⟩,⟨XnP,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),XnP,XnP⟩⟩⟩,⟨⟨⟨(R u70 XnQ 70),Xwy,(R u70 XnQ 70),(R u70 XnQ 70)⟩,⟨(R u87 XnR 87),XuQ,(R u87 XnR 87),(R u87 XnR 87)⟩,⟨XnS,(zp true [14,19,47] [] 0 0 (by decide)),XnS,XnS⟩,⟨XnT,(zp false [20,54] [46] 0 1 (by decide)),XnT,XnT⟩⟩,⟨⟨(R (R XnU u8 8) u23 23),XyG,(R (R XnU u8 8) u23 23),(R (R XnU u8 8) u23 23)⟩,⟨XnV,(zp true [35,55] [32] 0 1 (by decide)),XnV,XnV⟩,⟨Xdw,(zp true [19,31,41] [] 0 0 (by decide)),Xdw,Xdw⟩,⟨XnW,(zp false [3,17,18] [] 0 0 (by decide)),XnW,XnW⟩⟩,⟨⟨(R u80 XnX 80),Xug,(R u80 XnX 80),(R u80 XnX 80)⟩,⟨XnY,(R (R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XnY,XnY⟩,⟨Xem,(zp true [26,47,59] [] 0 0 (by decide)),Xem,Xem⟩,⟨XnZ,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),XnZ,XnZ⟩⟩,⟨⟨XeU,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),XeU,XeU⟩,⟨(R u80 Xoa 80),(R Xuj u22 22),(R u80 Xoa 80),(R u80 Xoa 80)⟩,⟨Xob,XtZ,Xob,Xob⟩,⟨Xoc,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Xoc,Xoc⟩⟩⟩,⟨⟨⟨Xod,(zb 6 5 (by decide)),Xod,Xod⟩,⟨(R u87 XiY 87),Xxa,(R u87 XiY 87),(R u87 XiY 87)⟩,⟨Xoe,(zp true [14,26,47] [] 0 0 (by decide)),Xoe,Xoe⟩,⟨XgG,(zp false [24,30] [46] 0 1 (by decide)),XgG,XgG⟩⟩,⟨⟨Xof,(zb 31 1 (by decide)),Xof,Xof⟩,⟨Xog,Xvu,Xog,Xog⟩,⟨(R Xoh u72 72),(R Xyd u22 22),(R Xoh u72 72),(R Xoh u72 72)⟩,⟨(R u87 Xoi 87),XxI,(R u87 Xoi 87),(R u87 Xoi 87)⟩⟩,⟨⟨(R u113 XgS 113),XtR,(R u113 XgS 113),(R u113 XgS 113)⟩,⟨Xbe,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),Xbe,Xbe⟩,⟨Xoj,(zp true [28,47,55] [] 0 0 (by decide)),Xoj,Xoj⟩,⟨(R Xfh u26 26),(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),(R Xfh u26 26),(R Xfh u26 26)⟩⟩,⟨⟨Xok,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),Xok,Xok⟩,⟨Xaw,(zp true [11,19,47] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨Xol,(zp false [6,53] [46] 0 1 (by decide)),Xol,Xol⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨Xom,XxL,Xom,Xom⟩,⟨Xon,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),Xon,Xon⟩,⟨(R u70 Xoo 70),(zp true [14,35,41] [] 0 0 (by decide)),(R u70 Xoo 70),(R u70 Xoo 70)⟩,⟨Xop,(R Xzt u94 94),Xop,Xop⟩⟩,⟨⟨Xoq,(zb 35 4 (by decide)),Xoq,Xoq⟩,⟨Xbv,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Xbv,Xbv⟩,⟨Xdf,(R Xwm u22 22),Xdf,Xdf⟩,⟨(R Xor u64 64),(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),(R Xor u64 64),(R Xor u64 64)⟩⟩,⟨⟨XfH,XvP,XfH,XfH⟩,⟨(R u63 Xbb 63),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),(R u63 Xbb 63),(R u63 Xbb 63)⟩,⟨Xos,XyH,Xos,Xos⟩,⟨Xot,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Xot,Xot⟩⟩,⟨⟨Xou,(R (R (zp true [7,38] [16] 0 0 (by decide)) u8 8) u72 72),Xou,Xou⟩,⟨XbE,(zp true [11,26,47] [] 0 0 (by decide)),XbE,XbE⟩,⟨XiZ,(zp false [17,24] [46] 0 1 (by decide)),XiZ,XiZ⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xcc,(R (R u63 (R Xwt u47 47) 63) u64 64),Xcc,Xcc⟩,⟨(R u87 Xov 87),(R (R (zp true [7,41] [32] 0 0 (by decide)) u8 8) u72 72),(R u87 Xov 87),(R u87 Xov 87)⟩,⟨Xow,XyF,Xow,Xow⟩,⟨XhQ,(zp false [17,39] [46] 0 1 (by decide)),XhQ,XhQ⟩⟩,⟨⟨(R Xox u72 72),Xyi,(R Xox u72 72),(R Xox u72 72)⟩,⟨(R Xoy u26 26),Xzd,(R Xoy u26 26),(R Xoy u26 26)⟩,⟨XaA,(zp true [14,37,47] [] 0 0 (by decide)),XaA,XaA⟩,⟨Xic,(R XwO u94 94),Xic,Xic⟩⟩,⟨⟨Xoz,(zb 37 2 (by decide)),Xoz,Xoz⟩,⟨(R XbD u26 26),(R (R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R XbD u26 26),(R XbD u26 26)⟩,⟨XoA,(R XwM u22 22),XoA,XoA⟩,⟨XoB,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u74 74) u94 94),XoB,XoB⟩⟩,⟨⟨XhU,Xft,XhU,XhU⟩,⟨(R u63 XbH 63),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),(R u63 XbH 63),(R u63 XbH 63)⟩,⟨Xdb,(zp true [35,47,61] [] 0 0 (by decide)),Xdb,Xdb⟩,⟨XoC,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),XoC,XoC⟩⟩⟩,⟨⟨⟨XoD,(R Xyw u127 127),XoD,XoD⟩,⟨(R u70 XoE 70),(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 XoE 70),(R u70 XoE 70)⟩,⟨Xaf,(zp true [11,41,59] [] 0 0 (by decide)),Xaf,Xaf⟩,⟨XoF,(zp false [18,54] [46] 0 1 (by decide)),XoF,XoF⟩⟩,⟨⟨(R u78 (R u70 XoG 70) 78),XxO,(R u78 (R u70 XoG 70) 78),(R u78 (R u70 XoG 70) 78)⟩,⟨(R u90 XcE 90),XwV,(R u90 XcE 90),(R u90 XcE 90)⟩,⟨Xhv,(zp true [19,26,28] [] 0 0 (by decide)),Xhv,Xhv⟩,⟨XoH,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),XoH,XoH⟩⟩,⟨⟨Xcv,(zb 42 5 (by decide)),Xcv,Xcv⟩,⟨(R u90 XoI 90),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XoI 90),(R u90 XoI 90)⟩,⟨XoJ,(zp true [26,31,61] [] 0 0 (by decide)),XoJ,XoJ⟩,⟨XoK,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),XoK,XoK⟩⟩,⟨⟨XoL,Xjg,XoL,XoL⟩,⟨(R (R Xbu u16 16) u64 64),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xbu u16 16) u64 64),(R (R Xbu u16 16) u64 64)⟩,⟨(R u80 XoM 80),XxA,(R u80 XoM 80),(R u80 XoM 80)⟩,⟨(R Xhd u64 64),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),(R Xhd u64 64),(R Xhd u64 64)⟩⟩⟩,⟨⟨⟨XoN,XdT,XoN,XoN⟩,⟨(R u87 XoO 87),(zp true [14,26] [32] 0 0 (by decide)),(R u87 XoO 87),(R u87 XoO 87)⟩,⟨XoP,(R Xxj u22 22),XoP,XoP⟩,⟨XfK,(R Xwh u94 94),XfK,XfK⟩⟩,⟨⟨(R u87 XoQ 87),(zb 27 3 (by decide)),(R u87 XoQ 87),(R u87 XoQ 87)⟩,⟨XoR,(zp true [37,47] [32] 0 1 (by decide)),XoR,XoR⟩,⟨XoS,(zp true [19,35,55] [] 0 0 (by decide)),XoS,XoS⟩,⟨XoT,(zp false [3,18,23] [] 0 0 (by decide)),XoT,XoT⟩⟩,⟨⟨(R u80 XoU 80),(zb 48 2 (by decide)),(R u80 XoU 80),(R u80 XoU 80)⟩,⟨XoV,(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XoV,XoV⟩,⟨Xgx,(zp true [28,31,38] [] 0 0 (by decide)),Xgx,Xgx⟩,⟨XhR,(zp false [23,27,39] [] 0 0 (by decide)),XhR,XhR⟩⟩,⟨⟨Xhg,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),Xhg,Xhg⟩,⟨(R u49 XbC 49),(zp true [11,14,37] [] 0 0 (by decide)),(R u49 XbC 49),(R u49 XbC 49)⟩,⟨XoW,(R XvF u64 64),XoW,XoW⟩,⟨Xgq,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Xgq,Xgq⟩⟩⟩,⟨⟨⟨Xgl,(zb 9 3 (by decide)),Xgl,Xgl⟩,⟨(R (R Xgb u22 22) u23 23),Xvd,(R (R Xgb u22 22) u23 23),(R (R Xgb u22 22) u23 23)⟩,⟨XoX,(zp true [14,28,35] [] 0 0 (by decide)),XoX,XoX⟩,⟨Xfn,(zp false [27,33] [40] 1 0 (by decide)),Xfn,Xfn⟩⟩,⟨⟨(R XoY u26 26),XdT,(R XoY u26 26),(R XoY u26 26)⟩,⟨XbI,(zp true [59,61] [32] 0 1 (by decide)),XbI,XbI⟩,⟨(R u45 XiL 45),(R Xyf u22 22),(R u45 XiL 45),(R u45 XiL 45)⟩,⟨XoZ,(zp false [3,30,33] [] 0 0 (by decide)),XoZ,XoZ⟩⟩,⟨⟨(R (R Xho u22 22) u26 26),(zb 54 1 (by decide)),(R (R Xho u22 22) u26 26),(R (R Xho u22 22) u26 26)⟩,⟨XbM,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),XbM,XbM⟩,⟨XdN,(zp true [31,35,55] [] 0 0 (by decide)),XdN,XdN⟩,⟨(R u90 XgW 90),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R u90 XgW 90),(R u90 XgW 90)⟩⟩,⟨⟨XfV,(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),XfV,XfV⟩,⟨Xpa,(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),Xpa,Xpa⟩,⟨XeG,(R Xzh u74 74),XeG,XeG⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127)⟩⟩⟩,⟨⟨⟨⟨Xhu,(R u63 (R (zl 62 0 [60,58,54,46,30] (by decide)) u47 47) 63),Xhu,Xhu⟩,⟨Xpb,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),Xpb,Xpb⟩,⟨Xar,(zp true [11,28,59] [] 0 0 (by decide)),Xar,Xar⟩,⟨Xgz,(zp false [17,57] [46] 0 1 (by decide)),Xgz,Xgz⟩⟩,⟨⟨(R Xpc u72 72),XyD,(R Xpc u72 72),(R Xpc u72 72)⟩,⟨(R u90 XgU 90),Xws,(R u90 XgU 90),(R u90 XgU 90)⟩,⟨(R Xcb u47 47),(zp true [14,38,41] [] 0 0 (by decide)),(R Xcb u47 47),(R Xcb u47 47)⟩,⟨Xpd,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Xpd,Xpd⟩⟩,⟨⟨Xpe,Xwv,Xpe,Xpe⟩,⟨(R u90 XaK 90),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XaK 90),(R u90 XaK 90)⟩,⟨Xpf,(zp true [26,28,35] [] 0 0 (by decide)),Xpf,Xpf⟩,⟨Xpg,(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u74 74),Xpg,Xpg⟩⟩,⟨⟨(R u87 XgD 87),Xce,(R u87 XgD 87),(R u87 XgD 87)⟩,⟨(R u87 Xph 87),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),(R u87 Xph 87),(R u87 Xph 87)⟩,⟨Xpi,XvT,Xpi,Xpi⟩,⟨Xew,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Xew,Xew⟩⟩⟩,⟨⟨⟨Xpj,XyQ,Xpj,Xpj⟩,⟨(R u87 Xpk 87),Xua,(R u87 Xpk 87),(R u87 Xpk 87)⟩,⟨Xpl,(zp true [11,55,61] [] 0 0 (by decide)),Xpl,Xpl⟩,⟨XiI,(zp false [20,27] [46] 0 1 (by decide)),XiI,XiI⟩⟩,⟨⟨(R u78 (R u70 Xpm 70) 78),XwL,(R u78 (R u70 Xpm 70) 78),(R u78 (R u70 Xpm 70) 78)⟩,⟨(R (R u90 (R XhW u74 74) 90) u94 94),(zp true [31,61] [32] 0 1 (by decide)),(R (R u90 (R XhW u74 74) 90) u94 94),(R (R u90 (R XhW u74 74) 90) u94 94)⟩,⟨Xgf,(zp true [19,26,61] [] 0 0 (by decide)),Xgf,Xgf⟩,⟨Xpn,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Xpn,Xpn⟩⟩,⟨⟨Xpo,(zb 44 4 (by decide)),Xpo,Xpo⟩,⟨Xaq,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),Xaq,Xaq⟩,⟨XgO,(zp true [26,35,61] [] 0 0 (by decide)),XgO,XgO⟩,⟨Xpp,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Xpp,Xpp⟩⟩,⟨⟨XhD,XuL,XhD,XhD⟩,⟨Xpq,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),Xpq,Xpq⟩,⟨XcK,(zp false [3,24] [46] 0 1 (by decide)),XcK,XcK⟩,⟨Xpr,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Xpr,Xpr⟩⟩⟩,⟨⟨⟨XdZ,(zb 3 2 (by decide)),XdZ,XdZ⟩,⟨(R u87 Xfx 87),(zp true [14,28] [32] 0 0 (by decide)),(R u87 Xfx 87),(R u87 Xfx 87)⟩,⟨Xat,(R XxE u22 22),Xat,Xat⟩,⟨Xev,Xvc,Xev,Xev⟩⟩,⟨⟨(R u87 Xps 87),Xwp,(R u87 Xps 87),(R u87 Xps 87)⟩,⟨XfQ,(zp true [38,41] [32] 0 1 (by decide)),XfQ,XfQ⟩,⟨Xpt,(zp true [19,38,61] [] 0 0 (by decide)),Xpt,Xpt⟩,⟨(R u63 Xcu 63),XyO,(R u63 Xcu 63),(R u63 Xcu 63)⟩⟩,⟨⟨(R u80 (R u78 Xpu 78) 80),Xzm,(R u80 (R u78 Xpu 78) 80),(R u80 (R u78 Xpu 78) 80)⟩,⟨Xpv,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Xpv,Xpv⟩,⟨Xpw,(zp true [28,31,61] [] 0 0 (by decide)),Xpw,Xpw⟩,⟨Xpx,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Xpx,Xpx⟩⟩,⟨⟨Xpy,(R (R (R (zp true [7,21] [16] 0 0 (by decide)) u8 8) u22 22) u72 72),Xpy,Xpy⟩,⟨(R u113 Xbi 113),(zp true [11,14,61] [] 0 0 (by decide)),(R u113 Xbi 113),(R u113 Xbi 113)⟩,⟨Xpz,Xxk,Xpz,Xpz⟩,(R u63 bk45.2.2.2.2.1.1 63)⟩⟩,⟨⟨⟨Xde,Xue,Xde,Xde⟩,⟨(R u87 XpA 87),(R XyY u22 22),(R u87 XpA 87),(R u87 XpA 87)⟩,⟨(R XpB u6 6),(zp true [14,28,47] [] 0 0 (by decide)),(R XpB u6 6),(R XpB u6 6)⟩,⟨Xco,XyX,Xco,Xco⟩⟩,⟨⟨XcN,(zb 33 3 (by decide)),XcN,XcN⟩,⟨XaP,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),XaP,XaP⟩,⟨(R u109 XfN 109),(R Xuf u22 22),(R u109 XfN 109),(R u109 XfN 109)⟩,⟨Xfc,(zp false [3,33,57] [] 0 0 (by decide)),Xfc,Xfc⟩⟩,⟨⟨(R u90 XpC 90),(zb 55 3 (by decide)),(R u90 XpC 90),(R u90 XpC 90)⟩,⟨(R (R (R XbT u14 14) u22 22) u26 26),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R XbT u14 14) u22 22) u26 26),(R (R (R XbT u14 14) u22 22) u26 26)⟩,⟨Xjc,(zp true [31,37,55] [] 0 0 (by decide)),Xjc,Xjc⟩,⟨(R u90 XdQ 90),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u90 XdQ 90),(R u90 XdQ 90)⟩⟩,⟨⟨XpD,(R (R (zp true [7,35] [16] 0 0 (by decide)) u8 8) u72 72),XpD,XpD⟩,⟨Xbw,(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),Xbw,Xbw⟩,⟨XpE,(R (zp false [9,33] [46] 0 1 (by decide)) u74 74),XpE,XpE⟩,(R Xxi u64 64)⟩⟩⟩,⟨⟨⟨⟨XpF,(zu 63 1 [61,55,47] (by decide)),XpF,XpF⟩,⟨XpG,(R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72),XpG,XpG⟩,⟨XpH,(zp true [11,35,41] [] 0 0 (by decide)),XpH,XpH⟩,⟨Xds,(zp false [18,24] [46] 0 1 (by decide)),Xds,Xds⟩⟩,⟨⟨XpI,(zb 18 5 (by decide)),XpI,XpI⟩,⟨(R u90 XfC 90),(zp true [28,47] [32] 0 1 (by decide)),(R u90 XfC 90),(R u90 XfC 90)⟩,⟨(R XpJ u47 47),(zp true [14,47,59] [] 0 0 (by decide)),(R XpJ u47 47),(R XpJ u47 47)⟩,⟨XpK,XyJ,XpK,XpK⟩⟩,⟨⟨(R XdH u16 16),(zb 41 2 (by decide)),(R XdH u16 16),(R XdH u16 16)⟩,⟨XpL,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),XpL,XpL⟩,⟨XfU,(zp true [26,28,59] [] 0 0 (by decide)),XfU,XfU⟩,⟨XpM,(zp false [17,18,51] [] 0 0 (by decide)),XpM,XpM⟩⟩,⟨⟨(R u87 Xiq 87),XcR,(R u87 Xiq 87),(R u87 Xiq 87)⟩,⟨(R u87 XpN 87),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),(R u87 XpN 87),(R u87 XpN 87)⟩,⟨XpO,(zp true [41,47,59] [] 0 0 (by decide)),XpO,XpO⟩,⟨(R XpP u127 127),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),(R XpP u127 127),(R XpP u127 127)⟩⟩⟩,⟨⟨⟨Xdv,(zb 0 2 (by decide)),Xdv,Xdv⟩,⟨(R u87 XpQ 87),(zp true [11,41] [32] 0 1 (by decide)),(R u87 XpQ 87),(R u87 XpQ 87)⟩,⟨XpR,Xzv,XpR,XpR⟩,⟨XpS,(zp false [20,39] [46] 0 1 (by decide)),XpS,XpS⟩⟩,⟨⟨XdC,(zb 24 4 (by decide)),XdC,XdC⟩,⟨Xis,(zp true [35,41] [32] 0 0 (by decide)),Xis,Xis⟩,⟨XeN,(zp true [19,28,47] [] 0 0 (by decide)),XeN,XeN⟩,⟨XpT,(R Xvn u64 64),XpT,XpT⟩⟩,⟨⟨(R (R XcT u16 16) u47 47),Xvr,(R (R XcT u16 16) u47 47),(R (R XcT u16 16) u47 47)⟩,⟨XpU,(R (R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XpU,XpU⟩,⟨(R u107 Xhk 107),(zp true [26,41,59] [] 0 0 (by decide)),(R u107 Xhk 107),(R u107 Xhk 107)⟩,⟨XpV,(zp false [20,24,53] [] 0 0 (by decide)),XpV,XpV⟩⟩,⟨⟨Xgn,(zp true [11] [16,32] 0 1 (by decide)),Xgn,Xgn⟩,⟨XpW,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72),XpW,XpW⟩,⟨Xib,Xvm,Xib,Xib⟩,⟨XpX,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),XpX,XpX⟩⟩⟩,⟨⟨⟨XpY,(zb 6 1 (by decide)),XpY,XpY⟩,⟨(R u87 XpZ 87),XtP,(R u87 XpZ 87),(R u87 XpZ 87)⟩,⟨Xqa,(zp true [14,26,37] [] 0 0 (by decide)),Xqa,Xqa⟩,⟨Xdd,Xvx,Xdd,Xdd⟩⟩,⟨⟨Xqb,Xvl,Xqb,Xqb⟩,⟨Xqc,XwF,Xqc,Xqc⟩,⟨(R Xqd u72 72),XxK,(R Xqd u72 72),(R Xqd u72 72)⟩,⟨Xqe,Xwb,Xqe,Xqe⟩⟩,⟨⟨(R u49 Xij 49),XwI,(R u49 Xij 49),(R u49 Xij 49)⟩,⟨XaF,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),XaF,XaF⟩,⟨Xqf,(zp true [28,37,47] [] 0 0 (by decide)),Xqf,Xqf⟩,⟨Xqg,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Xqg,Xqg⟩⟩,⟨⟨Xqh,(R (R (zp true [7,26] [16] 0 0 (by decide)) u8 8) u72 72),Xqh,Xqh⟩,⟨Xbp,(zp true [11,19,35] [] 0 0 (by decide)),Xbp,Xbp⟩,⟨XiU,(zp false [6,33] [46] 0 1 (by decide)),XiU,XiU⟩,(R u63 bk45.2.2.2.2.2.2 63)⟩⟩,⟨⟨⟨(R Xqi u8 8),XuA,(R Xqi u8 8),(R Xqi u8 8)⟩,⟨(R u87 Xqj 87),(R XtE u22 22),(R u87 Xqj 87),(R u87 Xqj 87)⟩,⟨(R u70 Xqk 70),(zp true [14,31,47] [] 0 0 (by decide)),(R u70 Xqk 70),(R u70 Xqk 70)⟩,⟨Xql,(R Xwn u64 64),Xql,Xql⟩⟩,⟨⟨Xdk,(zb 35 1 (by decide)),Xdk,Xdk⟩,⟨Xav,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Xav,Xav⟩,⟨Xey,(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),Xey,Xey⟩,⟨XiE,Xtx,XiE,XiE⟩⟩,⟨⟨(R u90 Xqm 90),(zb 56 2 (by decide)),(R u90 Xqm 90),(R u90 Xqm 90)⟩,⟨Xca,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Xca,Xca⟩,⟨Xqn,(zp true [31,55,59] [] 0 0 (by decide)),Xqn,Xqn⟩,⟨(R u90 Xqo 90),XtA,(R u90 Xqo 90),(R u90 Xqo 90)⟩⟩,⟨⟨Xqp,(R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72),Xqp,Xqp⟩,⟨XaE,(zp true [11,26,31] [] 0 0 (by decide)),XaE,XaE⟩,⟨XdK,Xya,XdK,XdK⟩,Xus⟩⟩⟩,⟨⟨⟨⟨Xqq,(zu 63 1 [59,55,31] (by decide)),Xqq,Xqq⟩,⟨Xqr,(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72),Xqr,Xqr⟩,⟨Xay,(zp true [11,37,55] [] 0 0 (by decide)),Xay,Xay⟩,⟨Xqs,(zp false [18,33] [46] 0 1 (by decide)),Xqs,Xqs⟩⟩,⟨⟨(R u70 Xqt 70),(zb 20 3 (by decide)),(R u70 Xqt 70),(R u70 Xqt 70)⟩,⟨Xch,(zp true [31,35] [16] 1 0 (by decide)),Xch,Xch⟩,⟨Xqu,(zp true [14,59,61] [] 0 0 (by decide)),Xqu,Xqu⟩,⟨(R Xqv u22 22),(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),(R Xqv u22 22),(R Xqv u22 22)⟩⟩,⟨⟨Xqw,(zb 42 1 (by decide)),Xqw,Xqw⟩,⟨(R u90 Xqx 90),(R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u90 Xqx 90),(R u90 Xqx 90)⟩,⟨XeE,(zp true [26,31,41] [] 0 0 (by decide)),XeE,XeE⟩,⟨Xqy,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Xqy,Xqy⟩⟩,⟨⟨Xfk,(zb 61 2 (by decide)),Xfk,Xfk⟩,⟨XbO,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),XbO,XbO⟩,⟨(R (R (R Xcm u16 16) u47 47) u64 64),(zp true [47,59,61] [] 0 0 (by decide)),(R (R (R Xcm u16 16) u47 47) u64 64),(R (R (R Xcm u16 16) u47 47) u64 64)⟩,⟨(R Xiu u64 64),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R Xiu u64 64),(R Xiu u64 64)⟩⟩⟩,⟨⟨⟨Xqz,Xht,Xqz,Xqz⟩,⟨(R u87 XqA 87),(R (zp true [14,21] [16] 0 0 (by decide)) u22 22),(R u87 XqA 87),(R u87 XqA 87)⟩,⟨XqB,(zp true [14,19,55] [] 0 0 (by decide)),XqB,XqB⟩,⟨Xje,(zp false [20,57] [46] 0 1 (by decide)),Xje,Xje⟩⟩,⟨⟨(R (R XqC u8 8) u23 23),Xuo,(R (R XqC u8 8) u23 23),(R (R XqC u8 8) u23 23)⟩,⟨XqD,Xwc,XqD,XqD⟩,⟨Xfj,(zp true [19,31,55] [] 0 0 (by decide)),Xfj,Xfj⟩,⟨XdG,Xub,XdG,XdG⟩⟩,⟨⟨(R XqE u77 77),XvL,(R XqE u77 77),(R XqE u77 77)⟩,⟨XaX,(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XaX,XaX⟩,⟨XfZ,XvA,XfZ,XfZ⟩,⟨XqF,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),XqF,XqF⟩⟩,⟨⟨XgK,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),XgK,XgK⟩,⟨(R u80 XqG 80),(zp true [11,14,26] [] 0 0 (by decide)),(R u80 XqG 80),(R u80 XqG 80)⟩,⟨XqH,(zp false [3,53] [46] 0 1 (by decide)),XqH,XqH⟩,⟨XhH,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),XhH,XhH⟩⟩⟩,⟨⟨⟨XqI,(zb 8 2 (by decide)),XqI,XqI⟩,⟨(R u87 XqJ 87),XyB,(R u87 XqJ 87),(R u87 XqJ 87)⟩,⟨XqK,(zp true [14,26,55] [] 0 0 (by decide)),XqK,XqK⟩,⟨Xit,(zp false [24,51] [46] 0 1 (by decide)),Xit,Xit⟩⟩,⟨⟨(R (R XiR u74 74) u77 77),(zb 31 2 (by decide)),(R (R XiR u74 74) u77 77),(R (R XiR u74 74) u77 77)⟩,⟨XqL,Xxb,XqL,XqL⟩,⟨(R XqM u72 72),(R XzF u22 22),(R XqM u72 72),(R XqM u72 72)⟩,⟨(R u87 XcS 87),(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),(R u87 XcS 87),(R u87 XcS 87)⟩⟩,⟨⟨(R u113 XiF 113),(zb 53 3 (by decide)),(R u113 XiF 113),(R u113 XiF 113)⟩,⟨(R (R XbF u77 77) u94 94),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R XbF u77 77) u94 94),(R (R XbF u77 77) u94 94)⟩,⟨XqN,(zp true [28,47,59] [] 0 0 (by decide)),XqN,XqN⟩,⟨(R XqO u26 26),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R XqO u26 26),(R XqO u26 26)⟩⟩,⟨⟨XqP,(R (R (zp true [7,28] [16] 0 0 (by decide)) u8 8) u72 72),XqP,XqP⟩,⟨XqQ,(zp true [11,19,59] [] 0 0 (by decide)),XqQ,XqQ⟩,⟨XfW,(zp false [6,54] [46] 0 1 (by decide)),XfW,XfW⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨XqR,Xzl,XqR,XqR⟩,⟨XqS,(zp true [26,31] [16] 0 0 (by decide)),XqS,XqS⟩,⟨(R XqT u110 110),(zp true [14,35,47] [] 0 0 (by decide)),(R XqT u110 110),(R XqT u110 110)⟩,⟨XqU,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),XqU,XqU⟩⟩,⟨⟨XqV,(zb 35 5 (by decide)),XqV,XqV⟩,⟨XbW,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),XbW,XbW⟩,⟨(R XeT u110 110),(R XxP u22 22),(R XeT u110 110),(R XeT u110 110)⟩,⟨(R XqW u64 64),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R XqW u64 64),(R XqW u64 64)⟩⟩,⟨⟨Xhw,(zb 57 2 (by decide)),Xhw,Xhw⟩,⟨(R u63 XbB 63),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),(R u63 XbB 63),(R u63 XbB 63)⟩,⟨XqX,(zp true [35,38,41] [] 0 0 (by decide)),XqX,XqX⟩,⟨Xcj,(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),Xcj,Xcj⟩⟩,⟨⟨(R (R XeF u22 22) u23 23),(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),(R (R XeF u22 22) u23 23),(R (R XeF u22 22) u23 23)⟩,⟨XqY,(zp true [11,26,55] [] 0 0 (by decide)),XqY,XqY⟩,⟨Xcy,Xtv,Xcy,Xcy⟩,(R (R Xze u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨XdR,(R (R u63 (R XxY u47 47) 63) u64 64),XdR,XdR⟩,⟨(R u87 XqZ 87),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R u87 XqZ 87),(R u87 XqZ 87)⟩,⟨Xbk,Xun,Xbk,Xbk⟩,⟨Xra,Xyg,Xra,Xra⟩⟩,⟨⟨(R Xrb u72 72),XtQ,(R Xrb u72 72),(R Xrb u72 72)⟩,⟨(R Xil u26 26),(zp true [26,41] [32] 0 1 (by decide)),(R Xil u26 26),(R Xil u26 26)⟩,⟨Xrc,(zp true [14,37,55] [] 0 0 (by decide)),Xrc,Xrc⟩,⟨Xdi,(R Xyo u94 94),Xdi,Xdi⟩⟩,⟨⟨XgN,(zb 37 3 (by decide)),XgN,XgN⟩,⟨(R u90 Xrd 90),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xrd 90),(R u90 Xrd 90)⟩,⟨Xfq,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),Xfq,Xfq⟩,⟨Xhn,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u74 74) u94 94),Xhn,Xhn⟩⟩,⟨⟨(R Xre u23 23),XxQ,(R Xre u23 23),(R Xre u23 23)⟩,⟨Xrf,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Xrf,Xrf⟩,⟨XeP,(zp true [35,55,61] [] 0 0 (by decide)),XeP,XeP⟩,⟨(R u63 Xrg 63),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),(R u63 Xrg 63),(R u63 Xrg 63)⟩⟩⟩,⟨⟨⟨Xrh,(R Xud u127 127),Xrh,Xrh⟩,⟨(R u70 Xri 70),XwT,(R u70 Xri 70),(R u70 Xri 70)⟩,⟨Xrj,(zp true [11,47,55] [] 0 0 (by decide)),Xrj,Xrj⟩,⟨XgV,(zp false [18,57] [46] 0 1 (by decide)),XgV,XgV⟩⟩,⟨⟨(R u78 (R u70 Xrk 70) 78),Xzq,(R u78 (R u70 Xrk 70) 78),(R u78 (R u70 Xrk 70) 78)⟩,⟨(R (R u90 (R Xeu u74 74) 90) u94 94),Xyv,(R (R u90 (R Xeu u74 74) 90) u94 94),(R (R u90 (R Xeu u74 74) 90) u94 94)⟩,⟨XcB,(zp true [19,26,31] [] 0 0 (by decide)),XcB,XcB⟩,⟨Xrl,(zp false [51,53] [46] 0 1 (by decide)),Xrl,Xrl⟩⟩,⟨⟨Xrm,XuU,Xrm,Xrm⟩,⟨Xrn,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),Xrn,Xrn⟩,⟨Xro,(zp true [26,35,41] [] 0 0 (by decide)),Xro,Xro⟩,⟨Xrp,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Xrp,Xrp⟩⟩,⟨⟨Xcl,XxB,Xcl,Xcl⟩,⟨(R (R XbV u16 16) u64 64),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R XbV u16 16) u64 64),(R (R XbV u16 16) u64 64)⟩,⟨(R Xrq u110 110),Xzb,(R Xrq u110 110),(R Xrq u110 110)⟩,⟨(R XiQ u64 64),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),(R XiQ u64 64),(R XiQ u64 64)⟩⟩⟩,⟨⟨⟨Xrr,Xjg,Xrr,Xrr⟩,⟨(R u87 XdJ 87),Xtw,(R u87 XdJ 87),(R u87 XdJ 87)⟩,⟨XaN,(R XyL u22 22),XaN,XaN⟩,⟨Xrs,XxN,Xrs,Xrs⟩⟩,⟨⟨(R u87 Xrt 87),Xxz,(R u87 Xrt 87),(R u87 Xrt 87)⟩,⟨XiO,XuS,XiO,XiO⟩,⟨Xru,(zp true [19,35,59] [] 0 0 (by decide)),Xru,Xru⟩,⟨XiV,Xxl,XiV,XiV⟩⟩,⟨⟨(R u80 Xrv 80),(zb 48 3 (by decide)),(R u80 Xrv 80),(R u80 Xrv 80)⟩,⟨Xrw,(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xrw,Xrw⟩,⟨Xrx,(zp true [28,31,41] [] 0 0 (by decide)),Xrx,Xrx⟩,⟨XcX,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),XcX,XcX⟩⟩,⟨⟨Xry,(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),Xry,Xry⟩,⟨(R u49 Xrz 49),(zp true [11,14,41] [] 0 0 (by decide)),(R u49 Xrz 49),(R u49 Xrz 49)⟩,⟨XrA,(zp false [6,17] [46] 0 1 (by decide)),XrA,XrA⟩,⟨Xid,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Xid,Xid⟩⟩⟩,⟨⟨⟨XrB,Xvq,XrB,XrB⟩,⟨(R (R (R XhP u8 8) u22 22) u23 23),(zp true [19,55] [32] 0 1 (by decide)),(R (R (R XhP u8 8) u22 22) u23 23),(R (R (R XhP u8 8) u22 22) u23 23)⟩,⟨Xbt,(zp true [14,28,37] [] 0 0 (by decide)),Xbt,Xbt⟩,⟨Xhc,(zp false [27,33] [46] 0 1 (by decide)),Xhc,Xhc⟩⟩,⟨⟨(R (R XfT u14 14) u26 26),(zb 33 0 (by decide)),(R (R XfT u14 14) u26 26),(R (R XfT u14 14) u26 26)⟩,⟨Xao,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Xao,Xao⟩,⟨(R u109 Xck 109),(R XtM u22 22),(R u109 Xck 109),(R u109 Xck 109)⟩,⟨Xii,XuR,Xii,Xii⟩⟩,⟨⟨(R Xjb u22 22),(zb 54 2 (by decide)),(R Xjb u22 22),(R Xjb u22 22)⟩,⟨(R (R (R Xas u14 14) u22 22) u26 26),(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xas u14 14) u22 22) u26 26),(R (R (R Xas u14 14) u22 22) u26 26)⟩,⟨XfB,(zp true [31,35,61] [] 0 0 (by decide)),XfB,XfB⟩,⟨(R u90 XrC 90),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u90 XrC 90),(R u90 XrC 90)⟩⟩,⟨⟨XrD,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),XrD,XrD⟩,⟨XrE,(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),XrE,XrE⟩,⟨Xgu,(R (zp false [9,27] [46] 0 1 (by decide)) u74 74),Xgu,Xgu⟩,XtX⟩⟩⟩,⟨⟨⟨⟨XrF,Xvp,XrF,XrF⟩,⟨(R u87 XrG 87),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(R u87 XrG 87),(R u87 XrG 87)⟩,⟨XrH,(zp true [11,28,61] [] 0 0 (by decide)),XrH,XrH⟩,⟨Xim,(R XtO u64 64),Xim,Xim⟩⟩,⟨⟨(R XrI u72 72),Xuk,(R XrI u72 72),(R XrI u72 72)⟩,⟨(R u90 XiH 90),(zp true [28,35] [16] 1 0 (by decide)),(R u90 XiH 90),(R u90 XiH 90)⟩,⟨(R Xcd u47 47),(zp true [14,41,47] [] 0 0 (by decide)),(R Xcd u47 47),(R Xcd u47 47)⟩,⟨XrJ,(R (R XvC u64 64) u94 94),XrJ,XrJ⟩⟩,⟨⟨XrK,(zb 38 5 (by decide)),XrK,XrK⟩,⟨XrL,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),XrL,XrL⟩,⟨XiS,(zp true [26,28,38] [] 0 0 (by decide)),XiS,XiS⟩,⟨XrM,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u74 74),XrM,XrM⟩⟩,⟨⟨XrN,XwN,XrN,XrN⟩,⟨(R u87 Xan 87),(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),(R u87 Xan 87),(R u87 Xan 87)⟩,⟨(R u109 XrO 109),(zp true [37,55,59] [] 0 0 (by decide)),(R u109 XrO 109),(R u109 XrO 109)⟩,⟨Xgk,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Xgk,Xgk⟩⟩⟩,⟨⟨⟨XeM,Xdu,XeM,XeM⟩,⟨(R u87 XrP 87),Xuw,(R u87 XrP 87),(R u87 XrP 87)⟩,⟨XrQ,(zp true [11,59,61] [] 0 0 (by decide)),XrQ,XrQ⟩,⟨XdP,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),XdP,XdP⟩⟩,⟨⟨(R u78 (R u70 XrR 70) 78),Xyn,(R u78 (R u70 XrR 70) 78),(R u78 (R u70 XrR 70) 78)⟩,⟨(R (R u90 (R Xdc u74 74) 90) u94 94),XvH,(R (R u90 (R Xdc u74 74) 90) u94 94),(R (R u90 (R Xdc u74 74) 90) u94 94)⟩,⟨XrS,Xwe,XrS,XrS⟩,⟨XrT,(zp false [53,54] [46] 0 1 (by decide)),XrT,XrT⟩⟩,⟨⟨(R (R Xel u16 16) u47 47),(zb 44 5 (by decide)),(R (R Xel u16 16) u47 47),(R (R Xel u16 16) u47 47)⟩,⟨XaQ,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),XaQ,XaQ⟩,⟨XiB,(zp true [26,37,47] [] 0 0 (by decide)),XiB,XiB⟩,⟨XrU,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),XrU,XrU⟩⟩,⟨⟨XcJ,Xwr,XcJ,XcJ⟩,⟨(R u80 XrV 80),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72),(R u80 XrV 80),(R u80 XrV 80)⟩,⟨XeA,Xwq,XeA,XeA⟩,⟨XrW,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),XrW,XrW⟩⟩⟩,⟨⟨⟨XrX,Xye,XrX,XrX⟩,⟨(R u87 XrY 87),(zp true [14,28] [32] 0 1 (by decide)),(R u87 XrY 87),(R u87 XrY 87)⟩,⟨XrZ,Xzf,XrZ,XrZ⟩,⟨Xsa,XwJ,Xsa,Xsa⟩⟩,⟨⟨(R Xsb u72 72),XxV,(R Xsb u72 72),(R Xsb u72 72)⟩,⟨XhF,XzE,XhF,XhF⟩,⟨Xsc,(zp true [19,41,47] [] 0 0 (by decide)),Xsc,Xsc⟩,⟨(R u63 Xek 63),Xux,(R u63 Xek 63),(R u63 Xek 63)⟩⟩,⟨⟨(R u80 (R Xsd u72 72) 80),Xtz,(R u80 (R Xsd u72 72) 80),(R u80 (R Xsd u72 72) 80)⟩,⟨XbY,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),XbY,XbY⟩,⟨Xdq,(zp true [28,35,41] [] 0 0 (by decide)),Xdq,Xdq⟩,⟨XgA,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),XgA,XgA⟩⟩,⟨⟨Xcs,(R (R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22) u72 72),Xcs,Xcs⟩,⟨XbJ,Xxs,XbJ,XbJ⟩,⟨Xse,XyN,Xse,Xse⟩,bk45.2.2.2.1.2.2⟩⟩,⟨⟨⟨(R Xsf u8 8),XvJ,(R Xsf u8 8),(R Xsf u8 8)⟩,⟨(R u87 Xsg 87),(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),(R u87 Xsg 87),(R u87 Xsg 87)⟩,⟨(R Xsh u6 6),(zp true [14,28,55] [] 0 0 (by decide)),(R Xsh u6 6),(R Xsh u6 6)⟩,⟨Xee,(zp false [27,53] [46] 0 1 (by decide)),Xee,Xee⟩⟩,⟨⟨XeD,XyM,XeD,XeD⟩,⟨Xsi,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Xsi,Xsi⟩,⟨XhC,(R XvK u22 22),XhC,XhC⟩,⟨Xsj,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Xsj,Xsj⟩⟩,⟨⟨Xsk,XyE,Xsk,Xsk⟩,⟨(R (R (R Xaz u14 14) u22 22) u26 26),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xaz u14 14) u22 22) u26 26),(R (R (R Xaz u14 14) u22 22) u26 26)⟩,⟨Xcg,(zp true [31,37,61] [] 0 0 (by decide)),Xcg,Xcg⟩,⟨(R u90 XfE 90),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u90 XfE 90),(R u90 XfE 90)⟩⟩,⟨⟨Xsl,(R (R (zp true [7,35] [16] 1 0 (by decide)) u8 8) u72 72),Xsl,Xsl⟩,⟨Xsm,(R Xve u22 22),Xsm,Xsm⟩,⟨Xfb,(R (zp false [9,51] [46] 0 1 (by decide)) u74 74),Xfb,Xfb⟩,(R XyK u64 64)⟩⟩⟩,⟨⟨⟨⟨Xsn,(zu 63 1 [61,55,31] (by decide)),Xsn,Xsn⟩,⟨(R u70 Xso 70),(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 Xso 70),(R u70 Xso 70)⟩,⟨Xsp,(zp true [11,35,47] [] 0 0 (by decide)),Xsp,Xsp⟩,⟨Xsq,XwZ,Xsq,Xsq⟩⟩,⟨⟨Xsr,Xxt,Xsr,Xsr⟩,⟨(R u90 Xhq 90),(zp true [28,59] [32] 0 1 (by decide)),(R u90 Xhq 90),(R u90 Xhq 90)⟩,⟨Xss,(zp true [14,47,61] [] 0 0 (by decide)),Xss,Xss⟩,⟨(R XeW u22 22),Xuq,(R XeW u22 22),(R XeW u22 22)⟩⟩,⟨⟨(R Xfv u16 16),(zb 41 3 (by decide)),(R Xfv u16 16),(R Xfv u16 16)⟩,⟨Xbj,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),Xbj,Xbj⟩,⟨(R (R u43 XhJ 43) u47 47),(zp true [26,28,61] [] 0 0 (by decide)),(R (R u43 XhJ 43) u47 47),(R (R u43 XhJ 43) u47 47)⟩,⟨Xst,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Xst,Xst⟩⟩,⟨⟨(R u87 Xdx 87),XvB,(R u87 Xdx 87),(R u87 Xdx 87)⟩,⟨(R XaO u127 127),(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72),(R XaO u127 127),(R XaO u127 127)⟩,⟨(R (R Xfl u47 47) u64 64),(zp true [41,55,59] [] 0 0 (by decide)),(R (R Xfl u47 47) u64 64),(R (R Xfl u47 47) u64 64)⟩,⟨XhY,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),XhY,XhY⟩⟩⟩,⟨⟨⟨Xsu,Xft,Xsu,Xsu⟩,⟨(R u87 Xsv 87),Xwa,(R u87 Xsv 87),(R u87 Xsv 87)⟩,⟨Xsw,(zp true [14,19,35] [] 0 0 (by decide)),Xsw,Xsw⟩,⟨Xsx,(zp false [20,51] [46] 0 1 (by decide)),Xsx,Xsx⟩⟩,⟨⟨Xfp,Xvz,Xfp,Xfp⟩,⟨Xdz,XyP,Xdz,Xdz⟩,⟨XgC,(zp true [19,28,55] [] 0 0 (by decide)),XgC,XgC⟩,⟨Xsy,XwU,Xsy,Xsy⟩⟩,⟨⟨(R Xsz u47 47),XwY,(R Xsz u47 47),(R Xsz u47 47)⟩,⟨XsA,(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u22 22) u72 72),XsA,XsA⟩,⟨XiX,(zp true [26,41,61] [] 0 0 (by decide)),XiX,XiX⟩,⟨Xep,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Xep,Xep⟩⟩,⟨⟨Xia,XxX,Xia,Xia⟩,⟨(R u80 XsB 80),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72),(R u80 XsB 80),(R u80 XsB 80)⟩,⟨XsC,XwS,XsC,XsC⟩,⟨Xef,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Xef,Xef⟩⟩⟩,⟨⟨⟨XsD,(zb 6 2 (by decide)),XsD,XsD⟩,⟨(R u87 Xhl 87),Xvt,(R u87 Xhl 87),(R u87 Xhl 87)⟩,⟨XsE,(zp true [14,26,38] [] 0 0 (by decide)),XsE,XsE⟩,⟨XeR,(R Xxd u64 64),XeR,XeR⟩⟩,⟨⟨Xhe,Xga,Xhe,Xhe⟩,⟨Xah,Xyh,Xah,Xah⟩,⟨(R XsF u72 72),(zp true [19,59,61] [] 0 0 (by decide)),(R XsF u72 72),(R XsF u72 72)⟩,⟨(R u87 XhM 87),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u87 XhM 87),(R u87 XhM 87)⟩⟩,⟨⟨(R u49 Xdp 49),Xyj,(R u49 Xdp 49),(R u49 Xdp 49)⟩,⟨XsG,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),XsG,XsG⟩,⟨XsH,(zp true [28,37,61] [] 0 0 (by decide)),XsH,XsH⟩,⟨(R Xdt u26 26),(zp false [23,39,57] [] 0 0 (by decide)),(R Xdt u26 26),(R Xdt u26 26)⟩⟩,⟨⟨XsI,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),XsI,XsI⟩,⟨XbQ,(zp true [11,19,37] [] 0 0 (by decide)),XbQ,XbQ⟩,⟨Xct,(zp false [6,39] [46] 0 1 (by decide)),Xct,Xct⟩,(R u63 bk45.2.2.2.2.2.1 63)⟩⟩,⟨⟨⟨(R XsJ u8 8),Xwf,(R XsJ u8 8),(R XsJ u8 8)⟩,⟨(R u87 XsK 87),(R Xvi u22 22),(R u87 XsK 87),(R u87 XsK 87)⟩,⟨(R u70 XsL 70),(zp true [14,31,55] [] 0 0 (by decide)),(R u70 XsL 70),(R u70 XsL 70)⟩,⟨XsM,(R XxR u94 94),XsM,XsM⟩⟩,⟨⟨XsN,XvY,XsN,XsN⟩,⟨XsO,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),XsO,XsO⟩,⟨Xgm,(R Xxu u22 22),Xgm,Xgm⟩,⟨(R XsP u64 64),XuX,(R XsP u64 64),(R XsP u64 64)⟩⟩,⟨⟨(R u90 XsQ 90),(zb 56 4 (by decide)),(R u90 XsQ 90),(R u90 XsQ 90)⟩,⟨(R u63 Xaa 63),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),(R u63 Xaa 63),(R u63 Xaa 63)⟩,⟨Xhx,(zp true [31,55,61] [] 0 0 (by decide)),Xhx,Xhx⟩,⟨(R u90 Xjf 90),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),(R u90 Xjf 90),(R u90 Xjf 90)⟩⟩,⟨⟨XhK,(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),XhK,XhK⟩,⟨XsR,XtU,XsR,XsR⟩,⟨Xfy,(zp false [17,20] [46] 0 1 (by decide)),Xfy,Xfy⟩,(R XvW u110 110)⟩⟩⟩,⟨⟨⟨⟨Xeq,(zu 63 1 [55,47,31] (by decide)),Xeq,Xeq⟩,⟨(R u70 XsS 70),(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 XsS 70),(R u70 XsS 70)⟩,⟨XaY,(zp true [11,37,61] [] 0 0 (by decide)),XaY,XaY⟩,⟨XsT,(zp false [18,39] [46] 0 1 (by decide)),XsT,XsT⟩⟩,⟨⟨(R u70 XsU 70),(zb 20 4 (by decide)),(R u70 XsU 70),(R u70 XsU 70)⟩,⟨(R u90 XdW 90),(zp true [31,35] [32] 0 0 (by decide)),(R u90 XdW 90),(R u90 XdW 90)⟩,⟨XsV,(R XtK u22 22),XsV,XsV⟩,⟨XgM,(R XxC u64 64),XgM,XgM⟩⟩,⟨⟨(R XsW u74 74),Xtu,(R XsW u74 74),(R XsW u74 74)⟩,⟨(R u90 XsX 90),(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XsX 90),(R u90 XsX 90)⟩,⟨Xgs,(zp true [26,31,47] [] 0 0 (by decide)),Xgs,Xgs⟩,⟨XsY,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),XsY,XsY⟩⟩,⟨⟨XgZ,(zb 61 4 (by decide)),XgZ,XgZ⟩,⟨Xau,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),Xau,Xau⟩,⟨(R (R (R Xec u16 16) u47 47) u64 64),(zp false [23] [40,46] 0 1 (by decide)),(R (R (R Xec u16 16) u47 47) u64 64),(R (R (R Xec u16 16) u47 47) u64 64)⟩,⟨(R XdB u64 64),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R XdB u64 64),(R XdB u64 64)⟩⟩⟩,⟨⟨⟨XsZ,(zb 0 5 (by decide)),XsZ,XsZ⟩,⟨(R u87 XgP 87),(R (zp true [14,21] [32] 0 0 (by decide)) u22 22),(R u87 XgP 87),(R u87 XgP 87)⟩,⟨XbG,(zp true [14,19,61] [] 0 0 (by decide)),XbG,XbG⟩,⟨Xci,(R XyT u64 64),Xci,Xci⟩⟩,⟨⟨(R Xta u23 23),(zb 26 5 (by decide)),(R Xta u23 23),(R Xta u23 23)⟩,⟨Xfm,(zp true [35,61] [32] 0 1 (by decide)),Xfm,Xfm⟩,⟨Xtb,(zp true [19,31,59] [] 0 0 (by decide)),Xtb,Xtb⟩,⟨Xfu,XvG,Xfu,Xfu⟩⟩,⟨⟨(R u80 (R u78 Xtc 78) 80),Xxq,(R u80 (R u78 Xtc 78) 80),(R u80 (R u78 Xtc 78) 80)⟩,⟨Xbx,(R (R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Xbx,Xbx⟩,⟨XhO,(zp true [26,59,61] [] 0 0 (by decide)),XhO,XhO⟩,⟨Xtd,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Xtd,Xtd⟩⟩,⟨⟨Xix,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),Xix,Xix⟩,⟨(R Xte u94 94),(zp true [11,14,28] [] 0 0 (by decide)),(R Xte u94 94),(R Xte u94 94)⟩,⟨XeV,(zp false [3,54] [46] 0 1 (by decide)),XeV,XeV⟩,⟨Xtf,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Xtf,Xtf⟩⟩⟩,⟨⟨⟨Xtg,XtL,Xtg,Xtg⟩,⟨Xth,Xui,Xth,Xth⟩,⟨Xti,(zp true [14,26,59] [] 0 0 (by decide)),Xti,Xti⟩,⟨XdA,(zp false [24,54] [46] 0 1 (by decide)),XdA,XdA⟩⟩,⟨⟨Xcq,(zb 31 3 (by decide)),Xcq,Xcq⟩,⟨Xtj,(zp true [47,61] [32] 0 1 (by decide)),Xtj,Xtj⟩,⟨(R u45 XgY 45),(R Xtt u22 22),(R u45 XgY 45),(R u45 XgY 45)⟩,⟨(R XeH u127 127),(R Xzi u94 94),(R XeH u127 127),(R XeH u127 127)⟩⟩,⟨⟨(R u113 XdM 113),(zb 53 4 (by decide)),(R u113 XdM 113),(R u113 XdM 113)⟩,⟨(R (R Xal u77 77) u94 94),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xal u77 77) u94 94),(R (R Xal u77 77) u94 94)⟩,⟨Xtk,Xxf,Xtk,Xtk⟩,⟨Xtl,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Xtl,Xtl⟩⟩,⟨⟨Xtm,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),Xtm,Xtm⟩,⟨Xtn,(R XyU u22 22),Xtn,Xtn⟩,⟨Xto,(R XxG u64 64),Xto,Xto⟩,bk109.2.2.1.2.2.2⟩⟩,⟨⟨⟨Xtp,Xty,Xtp,Xtp⟩,⟨Xtq,(zp true [26,31] [16] 1 0 (by decide)),Xtq,Xtq⟩,⟨Xtr,(zp true [14,35,55] [] 0 0 (by decide)),Xtr,Xtr⟩,⟨XeB,(R XtD u94 94),XeB,XeB⟩⟩,⟨⟨Xts,(zb 36 2 (by decide)),Xts,Xts⟩,⟨Xac,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),Xac,Xac⟩,⟨(R (R XgJ u74 74) u110 110),(R Xzr u22 22),(R (R XgJ u74 74) u110 110),(R (R XgJ u74 74) u110 110)⟩,⟨XdL,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),XdL,XdL⟩⟩,⟨⟨(R XcC u23 23),Xxv,(R XcC u23 23),(R XcC u23 23)⟩,⟨Xag,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),Xag,Xag⟩,⟨Xet,(zp true [35,41,47] [] 0 0 (by decide)),Xet,Xet⟩,⟨(R u63 XdY 63),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u63 XdY 63),(R u63 XdY 63)⟩⟩,⟨⟨(R (R Xgt u22 22) u23 23),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(R (R Xgt u22 22) u23 23),(R (R Xgt u22 22) u23 23)⟩,⟨Xak,(zp true [11,26,59] [] 0 0 (by decide)),Xak,Xak⟩,⟨Xeo,(R XuV u94 94),Xeo,Xeo⟩,(R (R XuN u94 94) u110 110)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
