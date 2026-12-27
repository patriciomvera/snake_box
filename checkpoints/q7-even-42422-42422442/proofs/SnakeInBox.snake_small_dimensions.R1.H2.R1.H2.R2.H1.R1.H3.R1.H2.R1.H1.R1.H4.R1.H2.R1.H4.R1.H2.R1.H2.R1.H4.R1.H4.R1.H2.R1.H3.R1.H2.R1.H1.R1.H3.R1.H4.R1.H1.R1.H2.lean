import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s32274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 7674611224670521081870) (lf 57349)) (node (lf 123705863954585) (lf 136350381621368) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911276699) (lf 864783495888109608) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021966727823514) (lf 1062972118612672548) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 1098971778305130538) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 954842294296150032) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953567392) (lf 105561572507694) (lf 12953567392) (lf 12953567392)) (node (lf 15369543845) (lf 130856849883192) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 3219847) (lf 7010555475006696325162) (lf 711647915559436422)) (node (lf 130303739125901) (lf 774706000279355420) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027415693) (lf 1117015861346893920) (lf 14027415693) (lf 14027415693)) (node (lf 16040935630) (lf 8707601867903835865096) (lf 16040935630) (lf 16040935630))) (node (node (lf 3691192343) (lf 864785697394393132) (lf 1099009158747635772) (lf 3691192343)) (node (lf 11289920815357227327522) (lf 774706000413687838) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098997070630109380) (lf 122605076414478) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121032761) (lf 6493992581253686394892) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1335435) (lf 3359007) (lf 1062927584633257998) (lf 1335435)) (node (lf 417827) (lf 1008885487810871312) (lf 417827) (lf 417827)) (node (lf 1423172670715281436) (lf 1008900880973807660) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 123709958062240) (lf 1071979318001647654) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7379454317793297612932) (lf 3457359) (lf 1071964474192019524) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 7600770210677578252312) (lf 128104984289417) (lf 128104984289417)) (node (lf 15369674949) (lf 837769594705231926) (lf 15369674949) (lf 15369674949)) (node (lf 8121032777) (lf 1071979319612260414) (lf 8121032777) (lf 8121032777))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 1071950177185005610) (lf 44533509398537)) (node (lf 61026184060967) (lf 1116985074618007580) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 116007603994632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893009) (lf 7010555456314998652936) (lf 893009) (lf 893009))) (node (node (lf 10330573011789929414664) (lf 107214866432046) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16376021156) (lf 6863008537417445982238) (lf 16376021156) (lf 16376021156)) (node (lf 1728711) (lf 116008409301012) (lf 1728711) (lf 1728711)) (node (lf 16846332141) (lf 7674611223571009454092) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 1071944682177413140) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 6715389541134645952528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 7600923344060025405484) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876163) (lf 1071972721200316458) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3408225) (lf 8781415881189735350308) (lf 11476885643)) (node (lf 102815948431499) (lf 7600833261072361553944) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120437257) (lf 8265096210403906191418) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020815994978472) (lf 6124949611188743929864) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 88520417976457) (lf 900827138058944536) (lf 1071953475719888944) (lf 88520417976457)) (node (lf 1450033) (lf 8456093724) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 950340894631034892) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306045013) (lf 1071931485487333384) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080612379) (lf 954865386523361338) (lf 2080612379) (lf 2080612379)) (node (lf 105015642742935) (lf 9150539910550412492830) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 122607358967856) (lf 8120967257) (lf 8120967257)) (node (lf 8120967233) (lf 855760899175579660) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 1044925284241702948) (lf 9597689991)) (node (lf 1384489) (lf 9150404794865009737744) (lf 1384489) (lf 1384489)) (node (lf 105015844192414) (lf 9150593961442522431532) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047258149) (lf 116010422599730) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3309933) (lf 8560226089090658467876) (lf 11610988677)) (node (lf 59926403964941) (lf 9150422813661565763608) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 927851482857455688) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941739) (lf 8781316786604770230280) (lf 1941739) (lf 1941739))) (node (node (lf 12013707411) (lf 13087260700) (lf 1044939574134423612) (lf 12013707411)) (node (lf 3288670225) (lf 1117005965339246620) (lf 3288670225) (lf 3288670225)) (node (lf 1008921229322158224) (lf 1062965519932293132) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960965571011592206) (lf 954876381639639118) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524279021593) (lf 900812289283047464) (lf 66524279021593) (lf 66524279021593)) (node (lf 761931) (lf 950350791846445092) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 6493920524759159963662) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 9002776797980024717326) (lf 155655)) (node (lf 106113677861009) (lf 7379382255796850196496) (lf 106113677861009) (lf 106113677861009)) (node (lf 102816351084699) (lf 9150512894450206359592) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1004396186532397094) (lf 794719) (lf 794719))) (node (node (lf 84122371432583) (lf 3293509) (lf 10737909816) (lf 84122371432583)) (node (lf 57728185999369) (lf 756688302966538264) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 1008919572671741998) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 116011630624828) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394321764486) (lf 3408255) (lf 8707655929791062081578) (lf 927828394321764486)) (node (lf 130303739076749) (lf 900806791724777500) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027366541) (lf 950340894362599432) (lf 14027366541) (lf 14027366541)) (node (lf 909421) (lf 7674593206973476683784) (lf 909421) (lf 909421))) (node (node (lf 10268893319) (lf 927836092177694764) (lf 10268893319) (lf 10268893319)) (node (lf 12282388627) (lf 7379472335485979164702) (lf 12282388627) (lf 12282388627)) (node (lf 778329) (lf 1004407180038225934) (lf 778329) (lf 778329)) (node (lf 136905708437736) (lf 7674584201973245181964) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 8707718964792682594318) (lf 7158066364012550996100)) (node (lf 1466531) (lf 6346391609265000529936) (lf 1466531) (lf 1466531)) (node (lf 35738356244527) (lf 7084369473998944649260) (lf 35738356244527) (lf 35738356244527)) (node (lf 876645) (lf 116009885696042) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3424597) (lf 6494001601647080685604) (lf 1006739467)) (node (lf 1044928033423917192) (lf 756688303369289752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 98531217785703672605851654) (lf 927841587252805686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1062965524495695952) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10035389090457605750792) (lf 954852740864573456) (lf 9002866885365735079978) (lf 10035389090457605750792)) (node (lf 25841409253391) (lf 837764092583575580) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 950363984107126792) (lf 131405666967695) (lf 131405666967695)) (node (lf 860209) (lf 7674647250169005228040) (lf 860209) (lf 860209))) (node (node (lf 10330573028832560971784) (lf 123158389325870) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1499191) (lf 7084387480700872769566) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 950373880517230612) (lf 2023647) (lf 2023647)) (node (lf 16779215084) (lf 9002776796880513089548) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 7010528441314304147476) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 7822194185559232315408) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216672815) (lf 864785694911365164) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892547) (lf 116010288349232) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559947) (lf 3228003) (lf 8560081973902582349860) (lf 15944059559947)) (node (lf 8633913990596238000266) (lf 774702707247513624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 1008908579568877626) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 630578718380752904) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817677) (lf 89620399243288) (lf 9003056039848619868208) (lf 114909770817677)) (node (lf 35737416622121) (lf 100064014286876) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436416017) (lf 950349690724188172) (lf 5436416017) (lf 5436416017)) (node (lf 16712114419) (lf 8707800026287440527368) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671579275) (lf 102265521160250) (lf 10671579275) (lf 10671579275)) (node (lf 1107989974220161174) (lf 1116979577463177246) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 14161281084) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 1062926485121630220) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3309881) (lf 91270202982438) (lf 10134610055)) (node (lf 57727112241189) (lf 837748703984304144) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592317) (lf 864791188308672558) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 1044951123972915250) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3178869) (lf 765703200144965670) (lf 43432789811215)) (node (lf 33538393350157) (lf 864774699795087384) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 9150593976835685220424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 801728703729385480) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190542357) (lf 878296495940796446) (lf 1044942872669356092) (lf 46731190542357)) (node (lf 97318390276241) (lf 116556688949276) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728707) (lf 116009215311886) (lf 1728707) (lf 1728707)) (node (lf 16712130803) (lf 7010429357724455305228) (lf 16712130803) (lf 16712130803))) (node (node (lf 86441664369572064459407374) (lf 113262784921678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94300641436780481776779288) (lf 92367432826920) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 614427) (lf 950356289404665892) (lf 614427) (lf 614427)) (node (lf 3178765) (lf 1071944681774759950) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 9002803819577788989454) (lf 1204357)) (node (lf 864779649745617040) (lf 711647907975233552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1126004372998013082) (lf 1008898683964227624) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 116009617260582) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432581) (lf 3408201) (lf 129753110380600) (lf 84122371432581)) (node (lf 92919941079177) (lf 954846689523630104) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 1117009263874179118) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 127558314950716) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3539327) (lf 855777391849963562) (lf 26939175854093)) (node (lf 1062944631225090188) (lf 774711497837576220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114362766885004) (lf 1004392885984198664) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449944145) (lf 765686707202113544) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671546503) (lf 1008900880973791267) (lf 10671546503) (lf 10671546503)) (node (lf 16308920467) (lf 774706005782396958) (lf 16308920467) (lf 16308920467)) (node (lf 581655) (lf 1071979316391034894) (lf 581655) (lf 581655)) (node (lf 136905574121688) (lf 747674507715854348) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 8781713106670514438158) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 9150296708473952649232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211743) (lf 8264961094718503436332) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 950363986388828202) (lf 942183) (lf 942183))) (node (node (lf 5033517067) (lf 3424599) (lf 8707610890496253411364) (lf 5033517067)) (node (lf 32438747504683) (lf 7379454317788934766616) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503843527) (lf 1116992771602710582) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 1071984268823871592) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97316511015053) (lf 1116999919636250640) (lf 96761050234928) (lf 97316511015053)) (node (lf 61026049810447) (lf 1116987273641295900) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 1004417075240370184) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 1044909887320424456) (lf 1990771) (lf 1990771))) (node (node (lf 119307817394325) (lf 13087260718) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638307680295) (lf 9150449838557864919070) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 1098994317488193556) (lf 2023575) (lf 2023575)) (node (lf 115457101795695841518534718) (lf 7231916387398939181068) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 1062930883168141332) (lf 13221666949)) (node (lf 100616656707719) (lf 819734300642885648) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691405471) (lf 9150485875051465343020) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925283) (lf 1004407182319927344) (lf 1925283) (lf 1925283))) (node (node (lf 9887652990688889487364) (lf 3211625) (lf 1062939679261130788) (lf 9887652990688889487364)) (node (lf 33538393350187) (lf 1116976278525034520) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035271) (lf 9150512907644345892928) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 720654014831771656) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 94568939094044) (lf 104457765879864) (lf 114910844559497)) (node (lf 4362477615) (lf 1116994970222805020) (lf 4362477615) (lf 4362477615)) (node (lf 14027448465) (lf 1004399483322499084) (lf 14027448465) (lf 14027448465)) (node (lf 2040053) (lf 720654015100207116) (lf 2040053) (lf 2040053))) (node (node (lf 837756402512576650) (lf 954870336271843392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35737953558553) (lf 7084324435803647606824) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 116011631378500) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 8560145011103226118156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3244349) (lf 801734202898137130) (lf 13356032135)) (node (lf 31338833174537) (lf 9150449830861283524624) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738222010417) (lf 864793387331960878) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 116011227922488) (lf 16443580645) (lf 16443580645))) (node (node (lf 81605370651179753903570950) (lf 3309941) (lf 91263492096038) (lf 81605370651179753903570950)) (node (lf 59927477723173) (lf 900803496814116888) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 9150539936938691559502) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 1044923083607834632) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295408787) (lf 954852741804097566) (lf 1062963868517138492) (lf 14295408787)) (node (lf 97318323159184) (lf 6346436652957855711262) (lf 97318323159184) (lf 97318323159184)) (node (lf 64327672045589) (lf 950350790370050062) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 87970325921804) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014031999119) (lf 116559172321364) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399019) (lf 819747499614322728) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056415) (lf 116009483075620) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 8560027918612425900046) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 855761998687207438) (lf 1204359)) (node (lf 1008911880453030032) (lf 819734300642738192) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 33539064438813) (lf 864785690750468140) (lf 33539064438813) (lf 33539064438813)) (node (lf 12986944728738600517712) (lf 1004407181648838694) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261243017) (lf 3244363) (lf 127554087092284) (lf 110512261243017)) (node (lf 128104447402121) (lf 6198817661073102192664) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940565910645915652) (lf 136347898544174) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 130856849883196) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 774708755769425936) (lf 882798990016872490) (lf 44533509398543)) (node (lf 26941189349391) (lf 864783491727163420) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1004396184519131144) (lf 1695823) (lf 1695823)) (node (lf 7449747505) (lf 8560054936911655288840) (lf 7449747505) (lf 7449747505))) (node (node (lf 1253401) (lf 1116999921515298860) (lf 1253401) (lf 1253401)) (node (lf 16443138213) (lf 927828389891784734) (lf 16443138213) (lf 16443138213)) (node (lf 1827033) (lf 950350790772703252) (lf 1827033) (lf 1827033)) (node (lf 2056427) (lf 765688906225369100) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 87970862825492) (lf 4630618117)) (node (lf 11342749829) (lf 8264898028930557345808) (lf 11342749829) (lf 11342749829)) (node (lf 69823350956063) (lf 8264979109117012951084) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 1044951123436044330) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3391835) (lf 7010528450110397169700) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 774702701878804504) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425576) (lf 1071986468652433516) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114908697059465) (lf 107212584632344) (lf 882802288551755824) (lf 114908697059465)) (node (lf 61027123585039) (lf 105557411610652) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 1071972718918615048) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 882780298319200264) (lf 16846315699) (lf 16846315699))) (node (node (lf 972861642219094152) (lf 107214598553654) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841255) (lf 900806795349000222) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 122606687879206) (lf 5973385289) (lf 5973385289)) (node (lf 1040449) (lf 801717703512834060) (lf 1040449) (lf 1040449)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 792723705108496420) (lf 2617319431)) (node (lf 1035927981128999074) (lf 1008885487811018768) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 105565935583414) (lf 927836089694666796) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876069) (lf 1062965522348212272) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3178861) (lf 1044925280483246116) (lf 11610988683)) (node (lf 24741897609229) (lf 819738703521300504) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 9150593972437638709312) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 8559928836122088685576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 107215269134364) (lf 130849266171960) (lf 1204243)) (node (lf 35737416605713) (lf 105561572507676) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206729) (lf 950363984375562252) (lf 15101206729) (lf 15101206729)) (node (lf 2007269) (lf 639588116927201292) (lf 2007269) (lf 2007269))) (node (node (lf 10478164998020038606868) (lf 107215269642304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524279136281) (lf 774711503340535848) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 129756533358700) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 9003056020057410568204) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 936842191719497770) (lf 22541666230281)) (node (lf 26940786647049) (lf 9150512881256066826256) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 102263037575214) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 127557509644344) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431687) (lf 3449251) (lf 1044926379994873894) (lf 113809185431687)) (node (lf 97318390292621) (lf 954846692342661144) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 1117005965742243918) (lf 1663115) (lf 1663115)) (node (lf 69826438094895) (lf 738665109437841416) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954846693886673028) (lf 89620801896478) (lf 1071984262045827132) (lf 954846693886673028)) (node (lf 1466419) (lf 7379454321087469649950) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 950356287928270862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393785) (lf 1062937482385784844) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140627843072142) (lf 1117015860944044099) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 34638576115755) (lf 837761898123837480) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 1004417077119418404) (lf 1728667) (lf 1728667)) (node (lf 3375377) (lf 7010510423617259749390) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90117) (lf 3391763) (lf 8560054940210190172174) (lf 90117)) (node (lf 106113677910161) (lf 136352529105016) (lf 106113677910161) (lf 106113677910161)) (node (lf 138001528610995) (lf 9150485872852442087464) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321749) (lf 1071972720797663268) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 96767761121328) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 9150593946049359642640) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953452704) (lf 1008916274136809518) (lf 12953452704) (lf 12953452704)) (node (lf 1892455) (lf 134154579509304) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7231916403891613597738) (lf 7600770206283894702214)) (node (lf 97318390243469) (lf 86864505847836) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906463941) (lf 950336496316022792) (lf 15906463941) (lf 15906463941)) (node (lf 16040902862) (lf 6494001586253917896712) (lf 16040902862) (lf 16040902862))) (node (node (lf 3691241495) (lf 878307491996762156) (lf 8707908142365311565886) (lf 3691241495)) (node (lf 11289920813158002606098) (lf 6715389548831227346974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 972894631594852500) (lf 116008006680590) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113643491687329514818043960) (lf 738667308461096972) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1071934784022216718) (lf 1597579)) (node (lf 1351843) (lf 1116971880478375952) (lf 1351843) (lf 1351843)) (node (lf 1423172670715166748) (lf 1116987273641312300) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 123709957996704) (lf 950356289807319082) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7379454317793767399558) (lf 3539279) (lf 1044949473497514064) (lf 7379454317793767399558)) (node (lf 792726454291169416) (lf 8264852997332330070040) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412670170696942895236) (lf 9150449851752004452406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032745) (lf 1044951125180874820) (lf 8121032745) (lf 8121032745))) (node (node (lf 10035244958226898321416) (lf 878307490117713936) (lf 1098971775351881770) (lf 10035244958226898321416)) (node (lf 34637904994319) (lf 92367432777756) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 122604673761288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 892977) (lf 7674638242969750470664) (lf 892977) (lf 892977))) (node (node (lf 10330573028832560988180) (lf 107215269134382) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16376021140) (lf 7084369466302363254814) (lf 16376021140) (lf 16376021140)) (node (lf 2023635) (lf 116008409333780) (lf 2023635) (lf 2023635)) (node (lf 16779215084) (lf 8560054939110678544396) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 6494001592850987663380) (lf 10000343173)) (node (lf 1368103) (lf 7084324422609508073488) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 7822284272944942678060) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876131) (lf 1071979318270083114) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3440993) (lf 792723698129174564) (lf 13624500363)) (node (lf 837764100167843978) (lf 7822194189957278826520) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 9150539925943575281722) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 6272523563778688778248) (lf 1925227) (lf 1925227))) (node (node (lf 97316510998665) (lf 927848735823216664) (lf 1098975073886765104) (lf 97316510998665)) (node (lf 26941189365801) (lf 837769590141796380) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465169) (lf 1004384090159480844) (lf 5436465169) (lf 5436465169)) (node (lf 1675405039932162148) (lf 7674701293364533772296) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3959660571) (lf 954870335869190202) (lf 3959660571) (lf 3959660571)) (node (lf 135802505322663) (lf 954849990877544478) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 116010423418930) (lf 6510288921) (lf 6510288921)) (node (lf 794689) (lf 882782497342455820) (lf 794689) (lf 794689)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 1062939682751217700) (lf 10134560903)) (node (lf 26940786663461) (lf 819734305474789392) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 1008900882987483180) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 950363986925699122) (lf 7852630117) (lf 7852630117))) (node (node (lf 774698310208405636) (lf 3285391) (lf 8707908128071660404772) (lf 774698310208405636)) (node (lf 33538393350181) (lf 837753102030815256) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 8265096218100487585864) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 738678308946083848) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 774706000279396382) (lf 1062953972912341052) (lf 12013756563)) (node (lf 4362477585) (lf 113258154016796) (lf 4362477585) (lf 4362477585)) (node (lf 696403) (lf 1062972117002059788) (lf 696403) (lf 696403)) (node (lf 8523800691) (lf 6493920523659648335884) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777399830) (lf 954876383787122766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511056563710617518104) (lf 927833887449923624) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 761883) (lf 1004393987374891044) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 666610814203101198) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 792711603769704462) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 7600743184681767469072) (lf 123705863905425) (lf 123705863905425)) (node (lf 855786745484361882) (lf 927833890671411240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 950356289538883622) (lf 778319) (lf 778319))) (node (node (lf 92918464454791) (lf 3342661) (lf 107762877497400) (lf 92918464454791)) (node (lf 89464347826477860678582280) (lf 774702701744455704) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1614019) (lf 1117005965339246638) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 116012436029500) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394254614662) (lf 3441023) (lf 8781442906086034505770) (lf 927828394254614662)) (node (lf 792728653582860428) (lf 927828389891653660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906513037) (lf 116009215262728) (lf 15906513037) (lf 15906513037)) (node (lf 7449976913) (lf 8560036922513145774088) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282175639) (lf 927848737165393964) (lf 12282175639) (lf 12282175639)) (node (lf 16308953267) (lf 7822194193255813709854) (lf 16308953267) (lf 16308953267)) (node (lf 974937) (lf 1044951121556996110) (lf 974937) (lf 974937)) (node (lf 136905708437720) (lf 8560027917512914272268) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1089541) (lf 3522847) (lf 8781505941087655018510) (lf 1089541)) (node (lf 1351717) (lf 711647909048991760) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 7379517379178834346028) (lf 35738356244511) (lf 35738356244511)) (node (lf 942181) (lf 122606955462698) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3473749) (lf 747687701855387684) (lf 2885787659)) (node (lf 1044931881915957384) (lf 6715371531134182948888) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893181639) (lf 954863185017077814) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 1071972723750453328) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389090457605734408) (lf 954870333050617872) (lf 8707908131370195288106) (lf 10035389090457605734408)) (node (lf 61026049810471) (lf 864785690750451740) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 936823494854443016) (lf 131405532684431) (lf 131405532684431)) (node (lf 7047094321) (lf 74770817679368) (lf 7047094321) (lf 7047094321))) (node (node (lf 88520954929301) (lf 136350381572142) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638441930803) (lf 8264979101420431556638) (lf 34638441930803) (lf 34638441930803)) (node (lf 1826967) (lf 1044951121959649300) (lf 1826967) (lf 1826967)) (node (lf 1999084) (lf 792710503989641228) (lf 1999084) (lf 1999084)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 792714902304587796) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 8264916043329066860560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672799) (lf 7600959372857044434988) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892515) (lf 122607358115888) (lf 1892515) (lf 1892515))) (node (node (lf 15944059559941) (lf 3309923) (lf 8707655926492527198244) (lf 15944059559941)) (node (lf 1053944578863022218) (lf 900803493190025240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877768) (lf 1116994970625966138) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 630578718649188360) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559501) (lf 107212585287704) (lf 8781713125362212110384) (lf 114910844559501)) (node (lf 26941189333009) (lf 900822184887795740) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510223377) (lf 1004392886252634124) (lf 6510223377) (lf 6510223377)) (node (lf 2007283) (lf 8781587002582412951560) (lf 2007283) (lf 2007283))) (node (node (lf 12550660251) (lf 107214866989114) (lf 12550660251) (lf 12550660251)) (node (lf 1107986125593821334) (lf 774711497971826728) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 14966587452) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 1071933684510588940) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 91270203015206) (lf 11208351879)) (node (lf 31339370061863) (lf 7379562399781945344016) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356228145) (lf 1008906378532012078) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564517) (lf 1071972721737187378) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 3195253) (lf 792724797640802342) (lf 43433863553039)) (node (lf 59927477755949) (lf 7600959361861928157208) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 1008916276150272072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941677) (lf 87970057486344) (lf 1941677) (lf 1941677))) (node (node (lf 10182728842672787832836) (lf 878307491057238046) (lf 1062957271447273532) (lf 10182728842672787832836)) (node (lf 106114751766673) (lf 1117015860944044060) (lf 106114751766673) (lf 106114751766673)) (node (lf 1990867) (lf 122606285078542) (lf 1990867) (lf 1990867)) (node (lf 16712130791) (lf 738678309214519308) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521357615247) (lf 1008922875703066708) (lf 88521357615247) (lf 88521357615247)) (node (lf 11511308769138242289688) (lf 6863008542915004121128) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1007643) (lf 1004399484933111844) (lf 1007643) (lf 1007643)) (node (lf 3195149) (lf 6272631653468280750094) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 7010564466812788293646) (lf 1335429)) (node (lf 1008894837821472912) (lf 756683904920027152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1126002723126591642) (lf 1116985075021316136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827023) (lf 122606687027238) (lf 1827023) (lf 1827023))) (node (node (lf 92919001391241) (lf 3424585) (lf 134151156957240) (lf 92919001391241)) (node (lf 128104447402149) (lf 1008889885857382424) (lf 128104447402149) (lf 128104447402149)) (node (lf 55531042054213) (lf 116556688949294) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 129756532932668) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 878285499884830736) (lf 1044928579018096682) (lf 44531361898509)) (node (lf 1062946280693858444) (lf 92362064068636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129756332376204) (lf 950350789967396872) (lf 129756332376204) (lf 129756332376204)) (node (lf 7449944113) (lf 765686707470549000) (lf 7449944113) (lf 7449944113))) (node (node (lf 12282224791) (lf 1008900885470511148) (lf 12282224791) (lf 12282224791)) (node (lf 133603213631667) (lf 819741997224280094) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 116009215361044) (lf 974871) (lf 974871)) (node (lf 2056315) (lf 747674507984289804) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 747685509006147604) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 711647914417700880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823350956087) (lf 9150404810258172526636) (lf 69823350956087) (lf 69823350956087)) (node (lf 942187) (lf 1004407181917274154) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3473751) (lf 6494019616045590200356) (lf 9597722763)) (node (lf 32438747488267) (lf 7822176175558769311768) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893165191) (lf 8265006138411358617658) (lf 13893165191) (lf 13893165191)) (node (lf 128108474212521) (lf 1071984269629177960) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697059469) (lf 89619862372368) (lf 1044931877552980016) (lf 114908697059469)) (node (lf 34637770711055) (lf 94566456066076) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 1044951121154342920) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 1071931485487300616) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307817394313) (lf 878307492667850806) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104730989123407855638) (lf 864777998329970718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 116009483894820) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1040505) (lf 7674638245168773726220) (lf 1040505) (lf 1040505)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 1071938082557100052) (lf 13221798021)) (node (lf 127005875314855) (lf 837748699420803088) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691372703) (lf 900814491930394668) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 950373882396278832) (lf 1990851) (lf 1990851))) (node (node (lf 9887652997285959254020) (lf 3260777) (lf 855774093315112996) (lf 9887652997285959254020)) (node (lf 26941055131661) (lf 83571339804696) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 927847084810944576) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 639585917635510280) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844690577) (lf 107213926793244) (lf 114354578489400) (lf 114910844690577)) (node (lf 3288719377) (lf 102263037575196) (lf 3288719377) (lf 3288719377)) (node (lf 123709085573321) (lf 122604942196748) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905641205973) (lf 6051171644292049518604) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 33537050976269) (lf 1008913531800387648) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524816023607) (lf 7600833269868454576168) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272265) (lf 114359947386960) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 8781505939988143390732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 93469226237994) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 864770301748576272) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362575929) (lf 927843783054671918) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 122608297689144) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 1044926379994841126) (lf 81605370723237347941498886)) (node (lf 59926403915789) (lf 7822347312344609701912) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328513094792527882) (lf 954876379156611150) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523735119) (lf 1062937482117349384) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268876933) (lf 954870333990141982) (lf 1071971067906097212) (lf 10268876933)) (node (lf 105564995944592) (lf 756691601904173086) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135043605) (lf 1004393985898496014) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117028513516142774) (lf 87970325954572) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 8191075032088930599054) (lf 116561319805012) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064487979) (lf 7084387486198430908456) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 122606552842276) (lf 1826971) (lf 1826971)) (node (lf 3326221) (lf 8707601871202370748430) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 882783596854083598) (lf 1335431)) (node (lf 303139) (lf 837748699420655632) (lf 303139) (lf 303139)) (node (lf 35738221912093) (lf 900814488306303020) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709622460577) (lf 1044951123167608870) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 6198790635083801870468) (lf 3293515) (lf 129753110380604) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 6346391613663047041048) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295834821) (lf 7084387493895012302902) (lf 14295834821) (lf 14295834821)) (node (lf 15503777959) (lf 134154579509308) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 878296495001272336) (lf 936842186350624810) (lf 26939175837705)) (node (lf 61026184060971) (lf 900812289282998300) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 950356287525617672) (lf 61028331806735) (lf 61028331806735)) (node (lf 893033) (lf 8707628889501600137224) (lf 893033) (lf 893033))) (node (node (lf 31337759301641) (lf 94568939765804) (lf 31337759301641) (lf 31337759301641)) (node (lf 16443138197) (lf 1008893184392413214) (lf 16443138197) (lf 16443138197)) (node (lf 1777863) (lf 950352989795991572) (lf 1777863) (lf 1777863)) (node (lf 2056379) (lf 765688906493804556) (lf 2056379) (lf 2056379)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 936836693356052500) (lf 2483200005)) (node (lf 15369314469) (lf 9150341744470226436112) (lf 15369314469) (lf 15369314469)) (node (lf 34638576148527) (lf 9150422824656682041388) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892581) (lf 1044957720505810986) (lf 1892581) (lf 1892581))) (node (node (lf 10403045515) (lf 3539291) (lf 7674611236765148987428) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 6715389545532692463640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 9150485882748046737466) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 5460866824533992112136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 97317584773263) (lf 878301993096364056) (lf 936845484885508144) (lf 97317584773263)) (node (lf 91277957943850287122169894) (lf 113254932529180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465225) (lf 1071979315988381704) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 936823494652952584) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490711134344) (lf 878307492936286266) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642841239) (lf 9150512888952648220702) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 116009886548010) (lf 8120901717) (lf 8120901717)) (node (lf 8523620417) (lf 76969840934924) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4764803079) (lf 3195187) (lf 90170691354660) (lf 4764803079)) (node (lf 1035920284480454790) (lf 1116971880478523408) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 864796144299327646) (lf 8265096202707324796972) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315726437) (lf 1062972119417978928) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3195245) (lf 1062939679261163556) (lf 95117487743109)) (node (lf 59926403964965) (lf 7084387477402337886232) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 1008911878103760960) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 720657313366704136) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 113262784528412) (lf 134148203708472) (lf 3422724115)) (node (lf 4362477613) (lf 954873077803057180) (lf 4362477613) (lf 4362477613)) (node (lf 14027399313) (lf 1004407179904008204) (lf 14027399313) (lf 14027399313)) (node (lf 2007253) (lf 7010402336126691033100) (lf 2007253) (lf 2007253))) (node (node (lf 10478164998020038606860) (lf 927851487487967304) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953443865) (lf 819747494782418984) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 129757338665068) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 8781713105571002810380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 1044928582776586282) (lf 40133852274697)) (node (lf 57727649128485) (lf 927820696531877904) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691323553) (lf 927847081589604398) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676901) (lf 127558314950712) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 3473785) (lf 1062940778772791334) (lf 113810124972175)) (node (lf 130304007577771) (lf 9150593950447406153752) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772278987) (lf 9150593983432754987092) (lf 15772278987) (lf 15772278987)) (node (lf 131407344877774) (lf 738665109706276872) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1237015) (lf 107212987940894) (lf 1099005860212703292) (lf 1237015)) (node (lf 32439284424723) (lf 8264898036627138740254) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974708232082422267924) (lf 1004399483456716814) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131113) (lf 1098966279404814348) (lf 8121131113) (lf 8121131113))) (node (node (lf 8191210140077751713934) (lf 1117015865977405536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550600218) (lf 7600923341861002149928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 1044951123033391140) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 6494019603950962294798) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 8707628892800135020558) (lf 155653)) (node (lf 123705863954577) (lf 6198790635077291409424) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911211163) (lf 900812292907139112) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 1071979317867429924) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 96767761154096) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 1008885489824694288) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 1117002666804314158) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 116011227922492) (lf 7047274535) (lf 7047274535))) (node (node (lf 927820697673220230) (lf 3359103) (lf 7674638261661448142890) (lf 927820697673220230)) (node (lf 130304007577765) (lf 819741997224149020) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906463885) (lf 1004379691844468744) (lf 15906463885) (lf 15906463885)) (node (lf 131407344877774) (lf 747672308692598792) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893331) (lf 900814494413422636) (lf 10268893331) (lf 10268893331)) (node (lf 11289920815357025861650) (lf 6862963501421172195358) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098997070630109332) (lf 122605076447246) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775554793) (lf 738667308729532428) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1335443) (lf 3440927) (lf 1098956382189092878) (lf 1335443)) (node (lf 1368227) (lf 79173293146128) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 94566456082476) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 1004399485335765034) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7379454317793767399556) (lf 3375445) (lf 1071984265401319528) (lf 7379454317793767399556)) (node (lf 1044931881915957412) (lf 9150296712871999160344) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1630279) (lf 864791192469504054) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 1062965523690389572) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389073414974177288) (lf 900827137522073616) (lf 8560145027595900534826) (lf 10035389073414974177288)) (node (lf 61026184060943) (lf 94561087356956) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 116007604027400) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315529777) (lf 8560081958509419560968) (lf 7315529777) (lf 7315529777))) (node (node (lf 84628054252196339615170568) (lf 109964249595950) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134152365310100) (lf 8264961087021922041886) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728663) (lf 950363984912433172) (lf 1728663) (lf 1728663)) (node (lf 2048244) (lf 8707628891700623392780) (lf 2048244) (lf 2048244)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 6494019607249497178132) (lf 11074084997)) (node (lf 30239724216359) (lf 7379472327789397770256) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705567) (lf 8265006130714777223212) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 1098994318964588586) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 792723698397610020) (lf 7453250302387237781643)) (node (lf 1053944578930204834) (lf 8264916047727113371672) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 954865384040333370) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 6493884492663606050824) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697043081) (lf 1008913529116033048) (lf 8707908134668730171440) (lf 114908697043081)) (node (lf 26941189365777) (lf 954863182198259740) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510223433) (lf 116009215295500) (lf 6510223433) (lf 6510223433)) (node (lf 13724918087124272316500) (lf 7674728314962298044424) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3959676955) (lf 1008913531397734458) (lf 3959676955) (lf 3959676955)) (node (lf 855784546461073558) (lf 9150593953745941037086) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 14161281080) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 936825693676208140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 1071946882005975076) (lf 11208302727)) (node (lf 31338833174565) (lf 8264979093723850162192) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356260921) (lf 1116987274044571692) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 950367285460631602) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3457393) (lf 8781695104366632828964) (lf 1171471)) (node (lf 26941055082509) (lf 7822284261949826400280) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 9150539933640156676168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726061) (lf 747685508200841224) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 1071961172301299772) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 1008922871206674460) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 679955) (lf 1071979316256817164) (lf 679955) (lf 679955)) (node (lf 8523800679) (lf 6567707499954620760076) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399822) (lf 1008919579315667022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11511308769138242404392) (lf 1008898681950552104) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 680011) (lf 950352990869733412) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 87970460139534) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 7231916388498450808846) (lf 1106053)) (node (lf 123708011454617) (lf 9150269686876188377104) (lf 123708011454617) (lf 123708011454617)) (node (lf 1126004372998078634) (lf 9150539916047970631720) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1040479) (lf 1004399485067329574) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370119) (lf 3227975) (lf 114359947362360) (lf 110511187370119)) (node (lf 89464347826477860678565896) (lf 819738698689249304) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630403) (lf 113258154016814) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 122609505796156) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3473791) (lf 9002803834970951778346) (lf 1187857)) (node (lf 1062946280693907620) (lf 1116979577059786780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906414733) (lf 122606285029384) (lf 15906414733) (lf 15906414733)) (node (lf 7449976881) (lf 6494019600652427411464) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671546515) (lf 954857689941966892) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 8264916051025648255006) (lf 12550824083) (lf 12550824083)) (node (lf 729111) (lf 1044957718626762766) (lf 729111) (lf 729111)) (node (lf 1121531563521933528) (lf 8707601870102859120652) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 872488965) (lf 3178789) (lf 8781587005880947834894) (lf 872488965)) (node (lf 10773096719422698307588) (lf 6715326490739862650896) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 69823350956091) (lf 7600878308063751618604) (lf 69823350956091) (lf 69823350956091)) (node (lf 827427) (lf 116009885728810) (lf 827427) (lf 827427))) (node (node (lf 5033271307) (lf 3539285) (lf 747687702123823140) (lf 5033271307)) (node (lf 1044931881915941000) (lf 6862945483724127797272) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15503794375) (lf 9150593966940080570422) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 1098994321514725456) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 8781695107665167712298) (lf 79724190736521)) (node (lf 34637770743823) (lf 927836086473162780) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297862) (lf 950373879711924232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 663601) (lf 855758700152291336) (lf 663601) (lf 663601))) (node (node (lf 88520954929289) (lf 136352529055790) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772796967) (lf 9150422816960100646942) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 1062965520469164052) (lf 2023623) (lf 2023623)) (node (lf 8523800639) (lf 792710504258076684) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 855765297222058004) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 9150359758868735950864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216607263) (lf 7822320301741961707564) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990891) (lf 116010288382000) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3342691) (lf 90163980468260) (lf 24740957921293)) (node (lf 1417261) (lf 927825091356901400) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 9150485886046581620800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 7010393326728413020168) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773257) (lf 107212987154460) (lf 1044932977064640562) (lf 97317584773257)) (node (lf 3288719401) (lf 927843783054671900) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 950352989259120652) (lf 14027448521) (lf 14027448521)) (node (lf 16712114405) (lf 9002947931467330224136) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 1107989974220062870) (lf 6715389554328785485864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368585) (lf 116011228725310) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 1098955282677465100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 1044926383753330726) (lf 13355835527)) (node (lf 26940786663433) (lf 7600923328666862616592) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592313) (lf 1116992771199516718) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 14160461880) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 3228021) (lf 792724797909237798) (lf 43433863667727)) (node (lf 59926672416781) (lf 7822320290746845429784) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 1117002667207360584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 87970057519112) (lf 1957999) (lf 1957999))) (node (node (lf 10182981044251920580612) (lf 900827138461597726) (lf 1071964470836232252) (lf 10182981044251920580612)) (node (lf 106114751733905) (lf 123153758814236) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728659) (lf 950349690858405902) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 747685508469276684) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014166282395) (lf 1008922877850550356) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 7084369471799921393704) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 116009483042852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244301) (lf 738668408241160206) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 78069352562702) (lf 1597573)) (node (lf 1008911880453079192) (lf 774698303697944592) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222026797) (lf 819749693805674540) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 116009617293350) (lf 1826975) (lf 1826975))) (node (node (lf 110511187435657) (lf 3457353) (lf 107762877497404) (lf 110511187435657)) (node (lf 97318121824393) (lf 1116976278524887064) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940559313576148996) (lf 1117015860944044078) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 129757338239036) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 89619861569552) (lf 1062942977796014122) (lf 26939175854089)) (node (lf 26941189349415) (lf 819747494782369820) (lf 26941189349415) (lf 26941189349415)) (node (lf 129755929673868) (lf 1004393985495842824) (lf 129755929673868) (lf 129755929673868)) (node (lf 909393) (lf 7010528434717234380808) (lf 909393) (lf 909393))) (node (node (lf 12282159239) (lf 1008900880973979692) (lf 12282159239) (lf 12282159239)) (node (lf 8929061901273685835922) (lf 837756396002197534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038938879508502) (lf 950349691261059092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833403) (lf 7010510422517748121612) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 765699907515662356) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 756683905322778640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356146207) (lf 819749698637578284) (lf 35738356146207) (lf 35738356146207)) (node (lf 942147) (lf 950367284923760682) (lf 942147) (lf 942147))) (node (node (lf 10403029131) (lf 3539287) (lf 765702100364902436) (lf 10403029131)) (node (lf 58827831894059) (lf 9150341748868272947224) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503777927) (lf 9150449853951027707962) (lf 15503777927) (lf 15503777927)) (node (lf 136904835670185) (lf 1099005866588143720) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520417992841) (lf 107212048416784) (lf 1098975073886732336) (lf 88520417992841)) (node (lf 61027123585063) (lf 100059182383132) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 1044957718224109576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 1098953083654176776) (lf 16443662515) (lf 16443662515))) (node (node (lf 720660063086346376) (lf 927848737836482614) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730989123407757334) (lf 7822320294045380313118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 122606553661476) (lf 1777753) (lf 1777753)) (node (lf 8523817057) (lf 8707655913298387664908) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1105927) (lf 3211569) (lf 747687708834709540) (lf 1105927)) (node (lf 127005875298439) (lf 864770297587679248) (lf 127005875298439) (lf 127005875298439)) (node (lf 105015911309471) (lf 8265069181109560524844) (lf 105015911309471) (lf 105015911309471)) (node (lf 1597603) (lf 1044951123838697520) (lf 1597603) (lf 1597603))) (node (node (lf 95117487743115) (lf 3309929) (lf 882795691481989156) (lf 95117487743115)) (node (lf 59926672416811) (lf 7084369463003828371480) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311039013061) (lf 9150539929242110165056) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846250155) (lf 639585917903945736) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674566190327676371080) (lf 100060054863900) (lf 127550328635448) (lf 7674566190327676371080)) (node (lf 35737416605737) (lf 1008911876090232860) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858284177) (lf 116007872462860) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712114405) (lf 6272532573176966791180) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478020865789331144716) (lf 1116999922857476160) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 31339772715033) (lf 8264916056523206393896) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711950553) (lf 127557510103144) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 8707908114877520871436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3309885) (lf 93469226270762) (lf 1122313)) (node (lf 57727112241161) (lf 9150485859658302554128) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575921) (lf 1008908577555300398) (lf 4362575921) (lf 4362575921)) (node (lf 15638241445) (lf 116011630624824) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723245044522893318) (lf 3375481) (lf 855775192826740774) (lf 81605370723245044522893318)) (node (lf 59927477723149) (lf 8265096191712208519192) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695947) (lf 9150593980134220103758) (lf 1695947) (lf 1695947)) (node (lf 8523735087) (lf 1071944681372106760) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295441557) (lf 1008913529518686238) (lf 1098992666072973372) (lf 14295441557)) (node (lf 105564995911824) (lf 6715371534432717832222) (lf 105564995911824) (lf 105564995911824)) (node (lf 102762974726248130400632900) (lf 950352989393338382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 882793497290637324) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 1117015860944044067) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064422427) (lf 7379535391378320605224) (lf 33539064422427) (lf 33539064422427)) (node (lf 1728715) (lf 950363985986175012) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 8781388847497343172622) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 936826793187835918) (lf 1597575)) (node (lf 319523) (lf 900799095143366672) (lf 319523) (lf 319523)) (node (lf 11658630518499585654812) (lf 927836086473179180) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 123709958062288) (lf 1062965521677123622) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 130852622024764) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 711652307095502872) (lf 128104984289445) (lf 128104984289445)) (node (lf 15369576645) (lf 8264979114614571089974) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 1062972120357503038) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 107212047761424) (lf 1044928579018129450) (lf 44531361882121)) (node (lf 34637904994343) (lf 954855485616750620) (lf 34637904994343) (lf 34637904994343)) (node (lf 43435743043599) (lf 1004399483054063624) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315726417) (lf 792708304966385672) (lf 7315726417) (lf 7315726417))) (node (node (lf 31337759285257) (lf 107213927465004) (lf 31337759285257) (lf 31337759285257)) (node (lf 16443023509) (lf 1116979577059917854) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 950356288330924052) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 7010528436916257636364) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 1044923084413141012) (lf 4630683653)) (node (lf 11611185285) (lf 756683910691487760) (lf 11611185285) (lf 11611185285)) (node (lf 34638576148511) (lf 837764097147093036) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 1062965521945559082) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3318163) (lf 8560054952304818077732) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 7084324427007554584600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 900822188511789114) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150634525732254580904) (lf 720652915320127496) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114909770817679) (lf 878304192119652376) (lf 1044931877553012784) (lf 114909770817679)) (node (lf 91277957943850287122169870) (lf 123151745138716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523123217) (lf 950337596096102412) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 1044909887320457224) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711117960) (lf 900827140340645946) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322675) (lf 927828393113272350) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 122606956314666) (lf 5973385241) (lf 5973385241)) (node (lf 991329) (lf 1044912086343680012) (lf 991329) (lf 991329)))) (node (node (node (lf 2617368583) (lf 3227955) (lf 90170691387428) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 79173293293584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105565935583390) (lf 9150539918246993887276) (lf 105565935583390) (lf 105565935583390)) (node (lf 7852597349) (lf 1071972721602969648) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940485) (lf 3244397) (lf 1071946878650122276) (lf 9731940485)) (node (lf 33538124898317) (lf 7379535382582227583000) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502109321) (lf 1116998269160849472) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 6272559592575707807752) (lf 7315693613) (lf 7315693613))) (node (node (lf 82814444134824463330082835) (lf 123158389325852) (lf 1044939574134423608) (lf 82814444134824463330082835)) (node (lf 3288702993) (lf 1117002666804314140) (lf 3288702993) (lf 3288702993)) (node (lf 15101206673) (lf 1044951121422778380) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 720657313635139596) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038557708) (lf 1117002671837872200) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 66524816023593) (lf 837761893560336424) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711884953) (lf 130856850292846) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 720657313769357326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 3440961) (lf 1062942981286101034) (lf 40134926016521)) (node (lf 31338833158153) (lf 8265096187314162008080) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624206496) (lf 1008911876090232878) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547845) (lf 129756532932664) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955787) (lf 3539321) (lf 1071947978161750054) (lf 113810124955787)) (node (lf 95119232770189) (lf 1008889887871205400) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 1008922873220038740) (lf 13893197963) (lf 13893197963)) (node (lf 16040935654) (lf 7674584199774221926408) (lf 16040935654) (lf 16040935654))) (node (node (lf 1677910035) (lf 1008898686447255592) (lf 1071986461069115452) (lf 1677910035)) (node (lf 63225878470707) (lf 9150341752166807830558) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704738771141) (lf 950357387439915022) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131065) (lf 6125057699778824273932) (lf 8121131065) (lf 8121131065))) (node (node (lf 88521357598865) (lf 123156242088032) (lf 88521357598865) (lf 88521357598865)) (node (lf 94905178124557991190806554) (lf 8265006128515753967656) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663131) (lf 1044957720103157796) (lf 1663131) (lf 1663131)) (node (lf 3440913) (lf 765690006005432334) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90119) (lf 3195157) (lf 8781415869095107444750) (lf 90119)) (node (lf 123708011454623) (lf 684626311284719632) (lf 123708011454623) (lf 123708011454623)) (node (lf 138001528610987) (lf 8265069178910537269288) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 950352991003951142) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 97867272749106) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 1116971880881782800) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 109959619084334) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 122608297689148) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764490) (lf 3383707) (lf 8560081977201117233194) (lf 927828394321764490)) (node (lf 130304007577741) (lf 837756396002066460) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906513093) (lf 1004380791356112904) (lf 15906513093) (lf 15906513093)) (node (lf 7449976937) (lf 747672308961034248) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671562903) (lf 900827139401121836) (lf 10671562903) (lf 10671562903)) (node (lf 12550856883) (lf 7084324430306089467934) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 950363984509779982) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641238745) (lf 7010501415318493364236) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597587) (lf 3473695) (lf 8560145012202737745934) (lf 1597587)) (node (lf 1400995) (lf 6198817656675055681552) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 6863008545114027376684) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 950357389318963242) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3391829) (lf 6272640672762163413028) (lf 1138699)) (node (lf 8560081976655523119240) (lf 711652312464211992) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 900819989488533558) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 1044951125986181200) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090457605750796) (lf 927848735286345744) (lf 8707718980185845383210) (lf 10035389090457605750796)) (node (lf 34637770743847) (lf 819749693805658140) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967751) (lf 122604673794056) (lf 131405666967751) (lf 131405666967751)) (node (lf 860241) (lf 801715504489578504) (lf 860241) (lf 860241))) (node (node (lf 10330573028832560988168) (lf 123156241842222) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16375906452) (lf 819742002056183838) (lf 16375906452) (lf 16375906452)) (node (lf 1827015) (lf 950367283447365652) (lf 1827015) (lf 1827015)) (node (lf 2048236) (lf 8781415867995595816972) (lf 2048236) (lf 2048236)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 765693304540315668) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 7600833256674315042832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638307647519) (lf 9150449846254446313516) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990887) (lf 950357389721616432) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3539297) (lf 7674638258362913259556) (lf 1155085)) (node (lf 1053936882281627786) (lf 9150359763266782461976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 9150593969139103825978) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 6567671468958578475016) (lf 7449960491) (lf 7449960491))) (node (node (lf 97317584773261) (lf 1116999920173121560) (lf 8781695110963702595632) (lf 97317584773261)) (node (lf 3288719405) (lf 1116992771199516700) (lf 3288719405) (lf 3288719405)) (node (lf 53331750363153) (lf 122606285062156) (lf 53331750363153) (lf 53331750363153)) (node (lf 1675405039932047444) (lf 8560226073697495678984) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10671579283) (lf 1116999922454822970) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974220161190) (lf 1008893186406088734) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 14966587448) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 1044912086343712780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 765703206855852070) (lf 13355786375)) (node (lf 22542605918217) (lf 9150422809263519252496) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260913) (lf 837769590141796398) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 950373882530496562) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3482023) (lf 8781713118765142343716) (lf 25840603766799)) (node (lf 59926672416805) (lf 9150449835259330035736) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 954873080621727816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941733) (lf 765699906710355976) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 774706001822973982) (lf 936856480001851452) (lf 1220629)) (node (lf 106114751766697) (lf 1117009263874179100) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 950340894765252622) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 666609714691473420) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777367054) (lf 1117005970372755534) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11511308769138242404376) (lf 1116985074618056744) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 679963) (lf 1004396186398179364) (lf 679963) (lf 679963)) (node (lf 3326217) (lf 87970460172302) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 8707655914397899292686) (lf 1138821)) (node (lf 123708011454609) (lf 684626316653428752) (lf 123708011454609) (lf 123708011454609)) (node (lf 1126004372998078618) (lf 9150593959243499175976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778271) (lf 950357389050527782) (lf 778271) (lf 778271))) (node (node (lf 110512261111943) (lf 3375433) (lf 127554087092280) (lf 110512261111943)) (node (lf 97318121824421) (lf 837753097467166744) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663171) (lf 1008922871206674478) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 127557509644348) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3506559) (lf 93462515351594) (lf 9346855575561)) (node (lf 1062946280693907596) (lf 86869874556956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129756332376260) (lf 950349690455752712) (lf 129756332376260) (lf 129756332376260)) (node (lf 909417) (lf 6567806576947399835656) (lf 909417) (lf 909417))) (node (node (lf 12282159251) (lf 954870334929666092) (lf 12282159251) (lf 12282159251)) (node (lf 16308986035) (lf 9150359766565317345310) (lf 16308986035) (lf 16308986035)) (node (lf 974919) (lf 1071972719321268238) (lf 974919) (lf 974919)) (node (lf 136905708339416) (lf 8781388846397831544844) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 8707908115977032499214) (lf 1409359877)) (node (lf 10773348923201055662114) (lf 6862900443329807499280) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356211759) (lf 7822239236948668891180) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 122606955495466) (lf 876647) (lf 876647))) (node (node (lf 2885804043) (lf 3359063) (lf 8560036937906308562980) (lf 2885804043)) (node (lf 1400875) (lf 7084306412609045069848) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 1008906380545622070) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 1062977069569114216) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 88520417992845) (lf 1008913528579162128) (lf 8781713122063677227050) (lf 88520417992845)) (node (lf 61027123585067) (lf 1008900880973791260) (lf 61027123585067) (lf 61027123585067)) (node (lf 8191291231262545068174) (lf 936823495659749384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577299093589848621104) (lf 936823494652919816) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 88520954912905) (lf 10939777070) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930791) (lf 837756400565698590) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 1071972719723921428) (lf 1630359) (lf 1630359)) (node (lf 8523735103) (lf 7010555458514021908492) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 855765297222090772) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 774698309201002512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691405495) (lf 8265042159511796252716) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925315) (lf 122607358148656) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3178857) (lf 1044925280483213348) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1008889885857529880) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 900825487046672448) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 7674476113383164837896) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817673) (lf 92369915805724) (lf 1062947375842558002) (lf 114909770817673)) (node (lf 35737416622097) (lf 1008908577555300380) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206735) (lf 950356287794053132) (lf 15101206735) (lf 15101206735)) (node (lf 16712114389) (lf 8781695088973470040072) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558569) (lf 6862963506918730334248) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885013) (lf 122608298491966) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 7231979437793722482700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3195197) (lf 792727003643379754) (lf 11208417415)) (node (lf 57727649128487) (lf 8265006115321614434320) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592305) (lf 100064014286894) (lf 4362592305) (lf 4362592305)) (node (lf 15906709733) (lf 14965768248) (lf 15906709733) (lf 15906709733))) (node (node (lf 81604190059559036492267526) (lf 3277173) (lf 8560081975002093977638) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 9150485864056349065240) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 8265096221399022469198) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8523735147) (lf 936836692550746120) (lf 8523735147) (lf 8523735147))) (node (node (lf 10268876947) (lf 927848736225869854) (lf 1044949469739221052) (lf 10268876947)) (node (lf 105564995944616) (lf 136347898544156) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 1004392886386851854) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 765699906978791436) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014166282383) (lf 1117009268907638868) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638710399027) (lf 9150404808059149271080) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827019) (lf 122606552809508) (lf 1827019) (lf 1827019)) (node (lf 3260685) (lf 7674584203072756809742) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 855761998687174670) (lf 1138823)) (node (lf 1008911880453079184) (lf 79167924437008) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738222026781) (lf 837764092583591980) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 122606687060006) (lf 1843297) (lf 1843297))) (node (node (lf 110512261177481) (lf 3539273) (lf 114359947362364) (lf 110512261177481)) (node (lf 128104984289447) (lf 83571339657240) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115941660810297348) (lf 123153758814254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 130856044576828) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 878288798419763216) (lf 855777391849996330) (lf 44531361898505)) (node (lf 34637904994347) (lf 837761893560287260) (lf 34637904994347) (lf 34637904994347)) (node (lf 129756332327052) (lf 950352988990685192) (lf 129756332327052) (lf 129756332327052)) (node (lf 909361) (lf 7674611221371986198536) (lf 909361) (lf 909361))) (node (node (lf 6715326495144419672198) (lf 1008913530458210348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12013838485) (lf 864777994169073694) (lf 12013838485) (lf 12013838485)) (node (lf 1777875) (lf 1004392886789505044) (lf 1777875) (lf 1777875)) (node (lf 2056435) (lf 6494019602851450667020) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 87970862792724) (lf 2483134469)) (node (lf 11611218085) (lf 7379454313390888255504) (lf 11611218085) (lf 11611218085)) (node (lf 69823350956079) (lf 7084387488397454164012) (lf 69823350956079) (lf 69823350956079)) (node (lf 942115) (lf 950373881993625642) (lf 942115) (lf 942115))) (node (node (lf 11476770955) (lf 3359067) (lf 765702100633337892) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 756688308737998872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 864793391492759610) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 1071986467847127148) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97316511015049) (lf 878288798956634136) (lf 855780690384879664) (lf 97316511015049)) (node (lf 61026049777679) (lf 102258474074140) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1062965519663857672) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 855758700152324104) (lf 16577880243) (lf 16577880243))) (node (node (lf 972865490711134356) (lf 1008913531129298998) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 93696104730988573316399126) (lf 9150485867354883948574) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288981) (lf 116009618112550) (lf 6510288981) (lf 6510288981)) (node (lf 1040481) (lf 9002803818478277361676) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 765702107344224292) (lf 1006706695)) (node (lf 819747502366670982) (lf 900799095143514128) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 864796144299327646) (lf 9150512896649229615148) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8929278100447367282850) (lf 1044957720908464176) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940491) (lf 3342697) (lf 936838887815741476) (lf 9731940491)) (node (lf 33538124898341) (lf 9150404799263056248856) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035269) (lf 954868682575216704) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 7674485120582419595272) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638247921714299016) (lf 107214866432028) (lf 129749620326456) (lf 7674638247921714299016)) (node (lf 26941055115281) (lf 1116998268757737500) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573265) (lf 122604942229516) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114389) (lf 6493893502061884063756) (lf 16712114389) (lf 16712114389))) (node (node (lf 10478164980977407000588) (lf 105564056043584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524279136297) (lf 9150359772062875484200) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272217) (lf 127558315409512) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 8781695091172493295628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 882798996190953514) (lf 13745036271623)) (node (lf 31339370061861) (lf 900799098767605776) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362543153) (lf 1116994970222805038) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 116012436029496) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 3408249) (lf 936839987327369254) (lf 87420906365067)) (node (lf 97318390292645) (lf 9150539907251877609496) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 1008919574685155406) (lf 1925323) (lf 1925323)) (node (lf 7449731119) (lf 6272631650169745866760) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295408773) (lf 1116999920575774750) (lf 1062977062656868412) (lf 14295408773)) (node (lf 864788446778294416) (lf 6862945487022662680606) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762089264516544363790356) (lf 1004396184921784334) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147509) (lf 1044923083876270092) (lf 8121147509) (lf 8121147509))) (node (node (lf 8191210140627843104910) (lf 1117015863829921888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 67624059232299) (lf 9150422822457658785832) (lf 67624059232299) (lf 67624059232299)) (node (lf 2056403) (lf 1004407181514620964) (lf 2056403) (lf 2056403)) (node (lf 3293455) (lf 747675607495917582) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 1044913185855340558) (lf 1204363)) (node (lf 352291) (lf 927820693310242832) (lf 352291) (lf 352291)) (node (lf 1423172670715281452) (lf 954857684640055340) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1013431976446263456) (lf 1071972720931880998) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7379454313395251101828) (lf 3440975) (lf 134151156957244) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 6862900447727854010392) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495621) (lf 9150422830154240180278) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 1071972722542493758) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 878304191582781456) (lf 1062942977796046890) (lf 44533509398541)) (node (lf 26941189316623) (lf 1008898681950502940) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 950357387037261832) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315726385) (lf 792708305234821128) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330428896601853558792) (lf 100060054863918) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11946721428) (lf 86869874688030) (lf 11946721428) (lf 11946721428)) (node (lf 1777815) (lf 950357387842568212) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 7231889365801174908940) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 1062937482922655764) (lf 4630814725)) (node (lf 15369347237) (lf 774698303832293392) (lf 15369347237) (lf 15369347237)) (node (lf 69823216705591) (lf 7379562415175108132908) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990885) (lf 1062972119015325738) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3375457) (lf 8707628904894762926116) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 7379472332187444281368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 927843786276061242) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129196200) (lf 6051162634893771505672) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 114910844559503) (lf 878307490654584856) (lf 1062946276330930224) (lf 114910844559503)) (node (lf 91277957943850287122137102) (lf 136347495284764) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223439) (lf 1004380791624548364) (lf 6510223439) (lf 6510223439)) (node (lf 66528306159701) (lf 1062924286098374664) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269787) (lf 927848738104918074) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 8265096195010743402526) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 116010289201200) (lf 6510288969) (lf 6510288969)) (node (lf 991297) (lf 1098955282677432332) (lf 991297) (lf 991297)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 936838893184614436) (lf 4765048839)) (node (lf 1035927981061849222) (lf 6863008529720864587792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105565935550622) (lf 954857687458938924) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258181) (lf 116010422566962) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611021453) (lf 3260781) (lf 8707718976887310499876) (lf 11611021453)) (node (lf 59927477723179) (lf 7822257240352062128152) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 7822347338732888768584) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639370194860933164) (lf 7674512142180183867400) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10403094675) (lf 136352529055772) (lf 936853181466918972) (lf 10403094675)) (node (lf 35737416572945) (lf 109959619084316) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 1044957718492545036) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 109964250038344) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 864783491727212584) (lf 66524816023577) (lf 66524816023577)) (node (lf 778333) (lf 134154579869812) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 6272559595874242691086) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 1071950180540858410) (lf 40134926082057)) (node (lf 57728185999397) (lf 9150539902853831098384) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953567408) (lf 1116998268757737518) (lf 12953567408) (lf 12953567408)) (node (lf 16443547813) (lf 130856044576824) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955783) (lf 3187075) (lf 792726996932493354) (lf 113810124955783)) (node (lf 130303739125925) (lf 1116976278928293912) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513099) (lf 1117009264277127252) (lf 15906513099) (lf 15906513099)) (node (lf 131407344877774) (lf 8560027915313891016712) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080579607) (lf 1116999921246863400) (lf 1099008059235991612) (lf 2080579607)) (node (lf 11289668611578869858322) (lf 756691607272882206) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704470204565) (lf 116008006647822) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 6272631652368769122316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 106113677910169) (lf 123158389571680) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276715) (lf 9150449844055423057960) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 1062965521542905892) (lf 2056347) (lf 2056347)) (node (lf 3457297) (lf 7231889366900686536718) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p32274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d2a8f0d1e71e5e07c47a184651e120ebc4058f4d0cfe08748f88edf04460c9c1f8886f1d9e012c1208261053a0e647a38f290d0a056c12491c7a3fe0dfa437c1d301560b7420e87c9856e18d6904886c83e321bc8e3880b1e9a21bc79d8f4903e23c5c16f86c50cfe3c2410e91f11dbe479c79782230482098414e83991e8e3ca4342815b075a0fcc1bf885b10ba1f2c3e7883b109609248f082bc83e3202c7a6886f0cfe3c2410e91f11dbe479c7978223238e0904130829d07323d1c794815b075a07c405380bd016e3b5c767805d006a13bc41d87cb0f92216c0058635070507c676f8f2902b61a1410e8d2d1a620b1c161864f0dae1b4c1f684051e960dfc42d87cb10760924277833700aa3b5c01481650b5e07c4296810aa38f012c029851690df3cec4058f4d0cfe3c2410e91f11dbe479c79782231a5a34c443791c71e2e0b74767804b04820a741cc8f471e521a140ad83ad07e60dfc42d87cb107609848e8920110163d348f382230cfe0b74767804b1e5e090414e8f470f02202c7a68f09043a47c476f8f2f07323ca40ad83ad07e60dfc1f2885911fe218a437d1e710163d348e682231a5a34c44378f17238f1b3416282c70f4210148e3486fa3ba3c248f391fb1dae0ca460c480b9e1247c476f91e70446202c4378f47053a19d48f182411e8a00ac2b9920691a748243f4486f9e5e1dfc32e91f11dbe09cc342886f0d5212e4905874711de1f4444388ed0f9e21c49018f290e7a47c476f88d31e8a121401e849891a7479c8f88edf04461c6c7a488d30e731ce43d2520b8ade15cc7a288db8916014c34084a290df479c797877f0cba0ebc7a192031e5247c476f822311a21f2c43788db11d61d1c3a185730c661cc47a28f3b11a63d2436f82f505be1c1c7678f171e9602dc1ff870291a73cec1d4850d1d9e074c8e6842108460fb416e83951e2e007c36682c890173c248f88edf1e5e482c130829d1e8e19743bf8685101615bc2b98f450916014c34084a309721aa446987d110ce47341f2480b9e12482c14e8f4723ce3cbc3bf865d04c2087440587c7107213bc02e8ed7241a21943e588eb0e8d483679783e508c647ee8fd8eee9017197447487468fab1f54405520ba3e23b7c8f391e31e8a15cc01e9206a41323fc42352078cd21214797877d240b1d1c47787d1110e1262901c21d23e23b7c8f38f2f02b61ccc1d6838310b21f1c474920323c63d1433485730efa1d12901d1e71e5e0eb410e873323e23b7c0ad838310b61f2c41d88590f8e218c130829d1e8e1dfc27783e500ba480677784631dae47ee09d8372a3e3479c111804f23e23d2433d8241053a0e5c1ce8f471e523d3432e91faa3ff20ec8fec90110b547c602791e71e5e088c8f88ecf072e0e7479d8f291e9a0884399866323f6090431d863d0cea3d1c3bf874311d21f1c41c885923f23c248fe838107da0fcc78b80b7059147f61d48258a3f3088413983ad23f147ee399822123f63cba8f8d1e71e5e0e5c1ce8f291e9a0884399866323e2478c8fdc261051e0a747848f47075a1dfc3a188e90f8e20e442c91f989de47de0048382a3e3031c8f851f584b647ce00b82c6a3e31b6c28b51ef8e8e23b48f6c7cf11ba1b7a8f5c1ef0421479e1828f491e760c0c76782f71e2e02ac36282cd23ce3b7c8f58f2907323d343318edf006a074c05586c5059a1b7c06988e10fe322f43f851eb806a074c055821f07e60af48f4c8470f8e1fa406951e78d8a087c1cb839d1e5e3ca47a683f30cc61ccc15e884710961f1c3e7886d11d2217420f874307a60e028f2c7ed110b23cc44251e38446014c3408240a3c30c9c7a180ab1d9e0c0c0578ed70262477e1b991dd88f63bba8edc8f31061476636b80c3059123263e788c90c71475e76b8f4b017a475636982c6a3a7172c30f51d1843e0174194824aa39f1fe4555c9071041042634586b6820f041c00b810887bf0f741e983df15552b561eb83e115a9473679d84731e5d472e02c86850495472615582a30cea1ada8e3c0c30c013cd63c0877b1e6902fe2cc8597017602fc30051c5817a1b341654bb785a20fcc60b46c18d822de43518bb6912b239c44a51c39e123c8c18a8f168d831a943508b7c8d7f1b0431d86bea38318442b385cb0b6546fe30891bd8baa18828ddc6110a9e13d429744db816e0be407144cf89b6133c2d951b98da61bfa8dbc3ff072a193416551b58c9a0b128d9c6d5058d1b4636886fa8f3f1e7c3ce8656a36311c41f144ef8d0a0932274c4ef0b3613a2550c0e715411b4636886cf0c0113ee27d86010d9e14d28d7c5db03712a8654e80eb154146b62ed81baa357240c45351a98c0e15dc0eb91a7915223e440d51a58c0a075c30c91a39032240c46051a18ba618442a9861ca33f184c25584f50a9a14ba8cec6110ab218728cdceeb1dca0eb47744f039e063c741398f248e071b4c16547018e0619143805199834e465e4108907101910362ee81ba837b20a4462890e836b06f42cf81b4881710342ff840aa32b0db4120800f058d464e37086e70cad10568c98b4f082a2cba8c9c417083630e28c7c60f0382463a374c6e30dd2195a8c8c1cb03e9463e218918c8bbf1c4438591768b13158c2c485df0af146360c181e2a3173d2c7a4870d1e45462605a80b90c01461e10f832f07e20ae28c2c21b0461) (ReplayFast.packedGroup 6 0xeb479483ff075247c4111801f236a0e5242cd1f1119a07c47918859016e02f476781571dae044418f8a3e90b30c8c7a191f1119a07c4791822305860b1c3698f4b064230642278c14864747c479780b104c207c4791822310b21f1c41c83231e12087418e83af0492091c343805d23ad0c8e91080b7017a0c8a910c0b105263d1c8f881f11e46088c38f921fa3c23d22191cecf23e223340f883231e4548460888a3e8647055c76b8111064628fa42cc85310b22334058826103e23c8c05b80bd1d9e3b5c191920d82220d9242cc86d03e2483442c86d3231521668f88858a41b47c411186cd059223341f6841f1e7547c611b80b0a3df08741d68380a38f20e447f885306c934be479887091bf07bc77748cd859a07c479182231e760ba416882eb1d9e3c5c7a480b723c1216611182c6902b1b5430047db8ae614347a24499890a19a42b984988fa317342c245038a061802058c1f11e46088c05882cd0fa209040258ecf05d23cea3e8c0b103e23c8c33d8f4905d63cea316c8ff10b115c63ed8814816302c479743f58bf6144a058cf3b119a3d340f88f2308e202c476785710fa218a431686691e8a478c17f8f17242202ac15d88470f8e21b446f8edf072e0fd246fcecf1e76074c211406d80da16ca3e8c57101623b3c0f88f231e7611c41fa88df238e0bfc1cb8f171dbe02ac0e98035084621cc3e887ef01a5237e0588ecf03e23c8c79d8471119a3d34029804f1e8a3b7c0e98573084621c43e788ed11b31df43a343f5919a3ca41fa91c7009e0e8a1fac2210ae207c47918f3b08e20bfc78b921107e91f7603885b28ae307c47918f3b08e223347a68f490ae208fc33180b11d9e236479483971dbe074c211887110e61f3c3e888ed11be1b7c31987dc91b323347a68f490cc61ccc69788dd0f9e23b446c4d2f919a3d347a4866303e23c8c36f86c30e3e462c7a3868b0df934ae34586ba91b31df43a147dd8e861c7c8c587751e8e1f6634586b88c6b238c477457181620fde8f18516816307c47918f3b08e2012c8e382fd1e2e484410f80b11dbe0e5c79483f587e647c4092c635083d02c679d804b238e0c244668f4d1e92198c17e8f170d8a087c90880c71a5e34ac8f7857101be1b7c46c87c7108e47c415d83f107ea0fdc05880af1e8617b476b8eef116e22e40f787dd0fb21fe4411812503ca28aa8f7c04b238e0c2411f82fd1e2e23347a68f490cc61b140f88f230e3e462c7a3868b0d721dd48f751c783e23c8c11182410cea19ec7a3871f1e91233679d91c703e2483417f88cca43b01ac12d521b9202215290ccf09242f095c12c80170c8a0b2a90ac25924271a447a3520da38e19fc0f88f23044609041ce8399001e012c76f8f2f1e523b3c0e984710442484c20e886d0f8e483442c8f09075a202a909c22307da0b0a8e3c67f03e23c8c1118f17043e48448e38241073a0e640258edf1e5e3ca479d8ecf08e20fcc43751c783e2233478b8f3b24260fcc8e3521386123b3c79d92111e2e087c0f88f23073a3b7c797847110dd484678b81f11e46470c18c921100d63b5a908cf1703e23c8c11191c30636096c34b8f4aa41f23fc41c48cd9e921c8c791483d8f9e20f23ebc6390fae2332905c6c5057147c616681f123e23c8a903c48f0c01481632b802904aa195c0148771240706541e651f1a3e20ae476786c506123d228f8c0ab05a60ada8f3c83b0843240442441f1a3ce088c0f8828f23ea3c5c2108f43240a0904006825707723ca48f883f31e7547c68f381f123ea3c5c14784211e86088c9028241001a096c34b8f4b0d8e095c1dc8f2900963b3c05583a9241e47c476f880b10ba3cec3e782dd10960af2210c1f1241e480c2105205a3e23b7c33f8f4d23ce07c414791e30cea13a49058f2f1e8e1dfc32c863b23ea3c5c9078f45007a1214111825904b601540358ed7015e481c8ff8f4307723ca40ad873300161d1490287c4a40f0ea48f88edf0cfe3d348f381f1051e478c33a84e924163cbc7a3877f0cb2483c2108f430772481a8fac28f04464834120863b0c7a47d2907c28f23ce088c10f82211e2e3ca490682410c7618f412c838705894836006800f04b619141635203851e479c11183ed23fe3c5c16282c30c7a003c12051ff87e23cea210d1f123ce07c414791e31e8a47fc7a68f2f0446108402582410cea3d1c3bf9202a40f3ca4399880b0e8a2164902c8ff11d1480e76f85730cd200f424292048f931f2420f44219d9e47c476f91e703e20a3c8f18f4523fe3d342b986691e5e3cec232851703a619ec21088710f9e23b43a387750efe3d1c900c6910d7147fe0f8828f23e23b7c8f38f2f044619fc120800f00960e647678f291e76074c0ad83ef075611941bf88590f8e21b420e82f505ba3d2478b91e18d9a0b1a0f8c1f11e75202e0ad837e89df0c9c9008f1683e307c47a1880b1e9a13bc1f791c787323ca2277d1e71e1207c48f08f1723e23b7c8ff8ecf03a6480c78491e71e5e07c47a183af10163d3433f821d23e23b7c111800f017a090476b8261053a0e6402e8f471e5213bc0ad91c6a407088c7a19201058e1b347a482f51649480619a833323ad47fe78491e71e5e07c47a183af10163d3433f821d23e23b7c111804b016e0904130829d07323d1c794868502b60dfc42d87cb1076092419a82c70da6)) (q (ReplayFast.packedGroup 6 0x11941f887c890e7236478b82cd1e5e02c477e826523ae21cc76b91eb80ba0ca410d91eb0496189c317822f245248d28f5c21b107220ec47f8901105a212411786292469475e0588efd04ca0b3410d8f43075e3cec91588ff105a1f3e117822d0cce1f3c7a44873a3ba47ac77747cb91c621ca398c161045202c477e83950e621cd47a6866b23ae1f2a1dfc21b0cc21e0411783e5105e2404432400391b23c5c1668f2f01623bf410d863d0c8a1b0c1df8ecf060e3d2479d866700063c24132822f105a20bc47f89011072211c43281251e86482c1d492351dae04c491e846306ce0f943ba87810d723d1a91ed23d08aa0844777523d9dde07bc22e5235815e0ca415d520b859a236478b80031e123cbc0588efd04ca086c1df8ecf060e3d243338f3b045e20b447f8839108e04947a1923d06ce3bbc361920b06523b5c0f7845ea41702c477e821b0576482c05783ed24691fae19587eaa47b02c477e821b1e5e3cec3338265045e20b447f8839108e04947a18eef028e11ec1ba47eb8d0e1faa91cd1cd083d04961d7824e80073cbc0588efd077e3b3c79d83071e92199c361864511b23c5c166821b247208d4117800304c248ec7a1846507e2049291dc2290772096291ccf3b0d860b340588efd043620b447f884724720af41f69230a47320c447988711e5e3cec32282cd045202bc76b806b04be0ee47a18465246f0fc420f52318d8602c477e821b057a0fc491b8f42877f1b0c46c8f17059a02c477e821b006e02ac9188f490d923cec7a583bf105a23fc42382bd057623341f6832b1e863c2491bc3b91e890efe1668f2f01623bf410d8235045a19841328f47077e3c22918c2cd246147ae09d91eaa46302c477e8667006e086c11a883111e6237491852359dae07bc22b523181623bf433386c30dbd48be3b685d90d6a1e3246cc8d9236f0be47678f3b1dbe074c16682fb1e9202c477e821b0cce00dc79d8235106223cc43891cd084523660588efd04360b3417d8f490cce0be476780371e7608d4917883111e62374114839b1e9a48c446c48ef84520ee41ca91b70c8e005c12f48d982c202c477e821b0cce00dc79782351066238c47781790ade2362919c21b04ca0cd4124523181623bf4333800f0dbe1b0c165522f81623bf410d8667006e3cbc11a883111e621c41f683ff1e86119420f522d817a0b1a915c839108e093a46fc8df020148a6904882c911322f4444522781623bf41778f3aa44b483c41652238a0a1802910c6850d5147c617782d705e23b3c78b8f49016e1b348f8424f864e0fc415c82b70c5e001c12751ff8d8a1b7a8f8c2f90591475e41988e311de1d0a8c3c4850ae6125a7a2c2290c8a193412f80190729307e7a58f43119b1b1c8c3485b83a61e4242cc017003e097c32383948f9f02c477e803f006e3d142868ece8f97086c335822e8f2302a408880ce8f1320c44798871083d133e05580b11dfa3d0c10d84cf23fe0ada267c84b0f9e21742678f0910921f2c41d882d01623bf401b8f4301623bf410d8789230a189c12483af1e5d1e260588efd04ca3cba267c82d01623bf401b8f430f123d1c3c88f29077f1a4411280b11dfa086c6968d31046a08b432c866b0cda09847a68f450d721aec3c284cf077e01bc12e4791905a02c477e803704360fe411a862b07020eac7974789905a02c477e80370cc2461413f8f2e864701c412e4125824a0af20f8c7890b3a1e42058c32303e23c8c05882930e523d1a3edc1cf039a00a23e3c06b04bd0e4610f83f108ce21ba191c32303e2470c7848f17043e233405882611e5e0e443e38f29075a092441d87cb1092216c79d83f323de18cc15c47c783e23cbc791885923e20e443ed832303e2470c7848f17119a02c41308f231e7608e41cb8edf183e3d2436287eb0f8e214c436836523ae108a60fc0b103e20aac60f92118d1647de36486fc983f3d2c0f887171e451fae10f8839108e092c00382ba8e7324043f54391816208dc79d8391016207c4784862f1e5e0c8c8e18f17043e23341308f2308e21ce415d8007048e20e43e38863184a1ecc1f2473983e23c8c7978471072202c4784832323863c5c10f8261108e21243e387cb10c620ec1f28247000e307c79483990efa3d321c8c223016207c415586751e121a1c7a586831e5e3c8c1d68f290e72009c1c886570d9246d63918f488e730c8c0f891c31e5e18bc7848223075a3ca479d8399236a0fb41d487390729475e08681d301c63b3a8dac1f11e4611c41918f17043e233409282b8983f0c8c0f891c31e123c5c10f88cd0162098431786310576212442587cb0f9e3cbc41d885d075a47dc12347db816208dc3ed4bb78c9a1bf23edc0a7064607c48e18f17043e233479187db07da0adc42387c710da3cbc79d8471083d1f6e0f8832323863cec8da91d706463c5c46681f11e4634b45db8f29072e0e6476f8f4d0f561f6c60f850d0b0d1f163e2800aa3af3b5c46681f11e463b3c0ab9210a36b0c8c78b88cd03e23c8c0598ecf1e762edc79483971dbe074c59243239e5e07c4791832310b311c479d4323a3e223340f88f2304460c8c7a188591e1246d400b80b7017a3b3c0ab8ed7022228fc52183251e961b4c34b82c5089e097a8dac85924423c2242cc3231e8647c4797822310b20eb479483ff05860c8c7a18f2f10b2) (ReplayFast.packedGroup 6 0x46d446ec69723ed20c6337919f0d6d11ae172811108ca11ac1b247eb87ce000c11480bd238a1c0c8c5446ba43620ba1f3cf2f01623bf40018f2307da0f9c7a1846b1e760b8c3c484648f8f0ebc34392328e631a443e344659e5e02c477e80031e4609dc3e743e787da0ffc79780b11dfa3cec0018f231e2e0b3c238827723ad000e0588efd07ce3b3c01b8d2d0436000c1f69227045a20c4479887124723cea001c2291e763cd469687cf105a23fc41c88dd1e2e02c477e87311e1247ac76b846500063bbc23d91fa8e6308a479d8f351a5a1f3c41688ff1072237478b87eb1e9611941dc80f50e611fae2328d2d0d8e1fac78480f50e1e3d1a46ecd2d08ca000c11480b11dfa086c16182c5003e02f432686d3072a23bc76b8f4b07523c2419b805d048d13be060860087cf08a427783e71e6a3cea1f3c229000613bc2678f171e760f9c09884650006477a1f3c3e71e9234b427787cf105a23fc4238465045202c477e821b1a623b5c05791eb1e120ee491888731e961a5c12f86ff00e21414297485984522162398cf470d2e097c00c873087cf1b140588efd0cce34b41f387ce89df34b423280b11dfa0ffc78b8f3b05ae1f3c41888f311ba13bc7a4866723fd34b62328f2f01623bf4132827f1e1203d47a344ef9a6234b4232840388061006200922288cb3cec23280b11dfa0b5c78b8465244e3b3c001822901623bf405b8f3b05e2487a232c4ef070e1192466cd2f1061119623288cd04c213bc0588efd23da3b3c01b91dca3db47b423288cd06da098427783ed1e86000c79780b11dfa086c26d80e31e2e029c0598ed7065a305415b83af10963c24479829710623d1c330822ea3db1194466826109de00ac8eec46307da02c477e821b045a1e2479d48cd88ca118c27783ed119a3cec8ebc7890f9d47362ec85b2a36f17740dc48cd9e5e08a40588efd04ca09fc90a8f0888cb13bc7a180031e5e3cec2328387185230642248c488dbf1a5c36991f304bd13be7a186df1e7609841148f350f9e20b447f88471e5e119405884ef05523d1c0018efd236e3d247a68f1707e2233460b8f4b065a1a5c76b806b04be0ea41df51b784c208a479a87cf106223cc4388f2f08ca46dc91b8f16a36f13bc7a3800304520b1436987071e953d3636682c489df098414b8f091e7608a400184ef1e5e0ebc0588efd04363cd43e7882d11fe20e491582491e2e1a1c7a586d305891b7e7a180031e5e08a40588efd1e9a099413f86df1e123d1c78b920b1dae0cb479d8f3507e2305a7a6cf43000608a47a68f171e763cd41f88bce9e9b3d0c001822901623bf47a682c3058a02dc3668ecf05e63d227a6c00304522f2c16182c509de005c322825b1e111b7e0018f2f045202c477e8265058a3c2432286de9e6b02c48f88efc983f19bc34882970d711b7e161801704b5133e05b82c287cf47b441840f584520ee4348829704b1000e07a8f17059a0bec7a482f91d9e000c0cc83e7099e3d321f3c0b11dfa086c7978f3b0cce00dc11a883111e621c4417890110ca08a48e6877d083e0fac1f383ed04c209941d49218899f03d478b839b236d03d679780b11dfa0b3407a8f0904ca1f3c41688ff099e0aa446c8f4b0d161b7c36186fc8dbf03d405884cf05520b347848f2f1dfa09943e7882d11fe23647a58003033220bc4808865239a0fac3be8f4d0ce21cd41f183a90d1620c447988dd108e0abc114821b0dbe3b3c18880ab0d920af432b83ed004e0e5236fc0b11dfa0b341838f490cce1b7a46cc6c70fd5133e1668f3b1e5e02c477e80f51e1209943e7882f120221940018199099e0cac7a5847307d61dd43be87811e9a3d1c33887d88f931ecc5f444cf81623bf4797826523ae47348ee8bde81eb3cbc0588efd1e760b34114821b099e03d413f8f470d22482c91d8ed71e8602bc19687c881eb000c0cc82cd0f9e20b441788ff1202211c43280f5045202c477e821b183e096400c806b0c8e1a5c1ca8ed71e960fb405786c706620afa267c0b11dfa3cec166821b04c20da43e7882d11fe211c267869724263d2c76b88738d8e0cc405782ba899f000c0cc8f3b04c20b3479780b11dfa1f3c417890110ca03d441688ff108e0a5c7a382290436097c00c806b1dae02bc39883ed057a1b147a48781099d1cc60588229072a1cd41d38f350e6103d679783a907720f8c2328f42800708a44398f090006482c7a3806b01ea236478b82cd1e5e02c477e8f3b183e0da4909825f07520ee47a18465077d484e0358c1f01ea1f3c41688ff108e191c12986971e961b1c4668f432426007c46f5213845202c477e821b072a0fb415e80a711bd307e07a87cf105a23fc423822904b6095c34b83b9183d482e3488297243903d6797822901623bf4130827f2426096a001c8731e12000c46c8f171dae03d41988f4b1dbf1a5c37e44cf859a3cbc3e7883111e621c423983071d9e108c20f81d307da1cc476f40f591b23c5c05788731e12000c166822901623bf410d8f3b2416133c1dc87cf105a23fc42387f505760adc36383ed1e961a5c37f923b04be14641b3805501ea077c22b47cf81623bf410d87ce899f0b340588efd04363d0c1f882b71096211c47988ff1062133c1178ecf0cce0c1c7a4520b9e5e02c477e8f3b10e63c2446c8f17059a086c130827f1e8e1a4491d8f430f93))) (q (q (ReplayFast.packedGroup 6 0x14d2794c0031e510e561148394881b062c20641f98c2a07e20f9c61503e507d630a81f483ef18540fb461f8ba6187a905c2252415476611391d8a3eb0bdc8fa52b58d3e07c20fdc61503f54ace25685b2a56307842f4851e8aab12ac2aa84eca4770604477c5c30c12069c91d88eea55f13d428952ad829e028a955c6470d714aa68c58822839318540e452a789a616ca952c3d503023d0a30fc6110ab2187a931c891101e06842c8817f09962e1c2a49262a5471cf40f852a18cea1aea920d2410f054a7e2d784eca52348540cf528f89ea497e2a7850ea4b71d3c3c552198c1e05fc0f151bd8c0e05a490c519d8f721efc6324f478f321e5c32b489391f2224a2bbc56302d248648d38576986f01fc1ed8c3690ff21ec23c481f90fe207a61bc60702d2067c9099218920b497c630485d91e621722c2d28b1e4231142ea919d105230fc2c2928b1e4231149488c371892175494f87950c1a2af42e386110c3a10fc1ea87670302496c4068907120a1ec4379854f18813c863db8c48904317749414585a5161774948882918921edc6228611237a082c521837706c2467461f807d0d4a4a1461b8c490c422e1c2228611237a082c52185dd0c3a14dc0e1845b18523c848c681af104216144838c430b724a3a435cf4710d54a7e9428c28a53b1db43c7529b8ea207c293ec5d124f94a6606e8028a52f158c2bb52958c0e05a47a15291a4b24a4243dc81910f54a4694a8c650f7e4a4294ac7b925214a4e25384caa5234964945528f911e1fe42658129094a129c07291bb18814a3644e87f8a51731243d98c4697ab2f540d18c5b02ce4952944c67b0f554a1e2ee878aa50b1db4941c7510f154a0611183a0a4df0e8493783a2a4ff209443083b48fa7002c45e87d2a4fb1d6c5e8527b8cde195a93cc17f034549de0e784f90c0149d603c81a6a31b183c225918c82ef1e6c0bb52738ac6059c2bc5271a4da3112937c04f048149b63de8c46a4d7183c223918ca4d320643fd480190fe200244ec907113949663cd9258a4cf010c04d52658f3647c28f0c5d3233906a611391e0833f06a42c6819ea4c70814521525188924942310c61104021882930c81110f916162b385848937159c24d525f8f763192472c8e711c949762cf85b10f15496e0d181a702ce05a403f8c43187e1f462b3875b0fa116163a78584a4b31d443d252538b7a2f5207bc1870c2a07f40f981bb036e03dc9294f03a1de0a24781525782ce05a462192558ea234ba929c16f0111494612283b490a3239c4284bd18ace2f420bbc73d0f4905c60bb817100510f1e35084ca878b0f142d883c6a437181c0b4817f1e852126424921b06c9493e2b3875b0b0946d630a91b4a49b18442ae8622a49714a408352498c221882923c095235949068d588f6811302440448028a317240c435485f920e217a310c5d70c4122be48388af0b29228647388a097b301ec0d34bd78eb61e925eac16903452f4e3088620905320a45eb87b317b12f460ba8584979f0e1c1d14bcd8ad618025b8c6910d752c463cb87a4918b1db43c5482997b218348c5875117a249045ea85d50f161db45e68b11040e2dc40e0844b231a20a4462890f0eba184430e9237179e1e543d886f30a9e2f4a922c5910341462e920918aa48701ec0d052418f6e2f628c8c61508a24642697c5671a5d20ae43f882aa47f157430f4bd197a21ee45ec523d8bfe1e92430c8f910c148ee461881191f2204291cc76b0ed2195a91bc79b0f4948ce2ca880d120e22ba476c8f311d948c60c0843d2461477630481c50c3222fc483817f088247728efd1df104148c62e18609038a02940f1522b866245022c0c5670b09126e24d8580a44f154427a8510a43f159c2c052198386105c0ec521583b2484e40c880ea3f707040bf8ecf03c502968cb81a28147028c00680a4a3ef19bc35d4f1782d2158c78b51f3870e102a8f8c387081d47b62ee81b6a3bf241c45f51dd9042078a8ebc75d0f1d07260e480f703e53d0e2de85631e85229e7a388a6a3ab241c48251d3821e075a8e1c387079146d622a81932321462e8df8bd49e9712ac2764f49914e240c44848a991f222a27a3c90312113d0e2bc81a31e6b229c481880e9e2f15e445488f910360762784c0e902511d363a4874d0cad3bf646288289033240c40c4ed78382463c767c1d91042241c40b4d318c22474a697c5cf0b0934b63ab8bcb8b9e1e2a477c5c30c3108c601f823091bf02dc8ea4839810a20e447f87de91b31a6c34c85b2908f1b4c37e4323844a1a6c19146518ca21914032825a8fd702dc071446b8c5a20b2232c66f0d710f9e33886b8824b04c40714003816223bc7848d2d08ca20b447f884710723cbc77e821b08d63c5c0018f43024a3cea001c8ef1e1234b4232882d11fe3cbc0588efd00063c8c13b846b1e2e23647a582a323862f2c41c821b061a1b241f3824b0d061bf21f3c3e71dae3cbc0588efd00063c8c13b88ef054634b423591c31796119423b830b016620bc480885506ca043402a88de88d70f9c3f58ed687cf23bc78483e71a5a119441688ff10723cbc0588efd00063c8c13b822904360c7c8f5805d1e2e092c3438f4b0e0602dc767847708d534b60018f2301623bf41718f3a88d73cbc0588efd00063c8c13b846a91df000c79188ef0e2e3d2a477c0031e46) (ReplayFast.packedGroup 6 0x1e8c7a3876b24b53d3655e88ef1656495c9198559187e153c62084a70c16171c0588a4300f6158c7a6875d0eda30a40c090a29e9b23bc5958607157a495c9198559187e02c4521807b0c363d32962c17f11f303a447c4f4d8b8e1e2c3c7873d0d3e3d342bc52c19142209a95acf470c0149ce39e9272a4e316b427552638a1e0134251523391de3c5c94551cb8092038a27bc4f70cad46a63b7838b0e7516562ca88950995428e91981a09e9b46ac9314eef839607ea6e9c0410a21063e0c790a291ff209444f88f891df02c410c47cf8b9e49543a78167243e0684248859109911de60c083d9034d0f1e27b8600832b065447f40b1878e02c429b8623016214dc1e38f17188e4ad455e85c9078e08145c3817f165602c429b877902d246a40d0460982fe07040f043c7878e49c2274c8bf155607821e3cc45016216142a2853f187e310404b85d90d6a1552058cf210aba02c20cdc5cb17a505ee25383c681f7200c48587b0816302c431180fa82e346ac40184bd252d03ee622926d11de02c481d84e918862af462285c30b0a26044c18b2b246a230c40880fb1dde0684045817b02fe2e1c0e4817081f72af462280b10f9e13a462188ef165648d44618893117e2aac2e186090b0a01d40cd8f4d170e173c3ab91cb187e374c90f849101f622bc263875d23f71a7c3c640fb81f630fa477cc450f7a23ba851c38902c923be0b384e91886495462344e9988a2af42e188ef09d21f3c3018619118246ac92844e9988a311c27488ef0c062af42e180b10b0a3bbc30c80971182230c61f91ab112620442bc81a10e7a16448fd44e9988e23bc6228603157a170c05885851302260c03a8619118246ac2bc92970e7a12442748c3f0986428c927c6ad234b1ac4846cf470f493d360e088e303c2031c07281549e9313d42964f2f8dee148a477cabd02d22caa446c5e90a3d1f3e058908c8e7f3d2426445cd8eb6487a2c0c6db0f5502c68d280b088d71f4c31c40b196562af47a68c470b9222340588205170e07040bf8c192432209440881a102ce05a4621817d8b96493a058c88d16562af47a68c470b9216146228605246a230446191ab1126204447783d90b0206842c8817d08d6310c3ad8003012e30fc3c084ca8007000c05883a088d709842bc873f0efe132c61f80971e521f3c23583828b032af47a68c47188a2cac91a88c31126085444685c902ce05a4621875b0b02161c2e68491187e03ec26448ef957a2cac91a88c31022224c302888d1e9a311c2e4858511de067c2c8816702d2310c3ad85871e5e124404b84c9187d22365958f4d188e4b041028b87256a1de655e817f0382183c2e485630c0e05a48d49253258630fc60c9219104620ac8d592970af212f43bc888ca587174c30e51a98382203455591a8a5833d3493852bf9e6a068295ad2b11885480e1289202a563172c30e52518efa15e291dc39705260f2a91ac6052571485e1c383c4a397025c35a91cb09d916b62d6878e81f712942538c4101f613d429751fba56a132a8eec5d90d6a13ac8e5c5ad0f1946a60f18c19983211346244f4d9e9a46962ae8f219e4231128cac4ff0c013d367908c451e2f175430e44e98d6a13a256ac00b0fd916162c28b2a920f0f5491d490380ce16ca480c4a1243d23fe0c7802891f3182c95848f38c1e47ea475c6071e2d093e10e824e877f09fc1df486f843e21ba473c5632351238e30491a491af0dac8ca48cb8ece49421c8c5c323b90c5e18b839089f7184c27d42318cda08c245ec2251e9922ee1139216899f0be426748b9844e3d3245bc21d24691b7e11386de916b0f7456a480b8442202a459c2752395079630781e4848f0874123438384420e0a1c0c22107010e16110838486ff08841bf424b843a092a124c21d04910aee10f82ba856f087c15b42bd843e0af215cc21f05710afe10f82be892b121424a4497890a125a2bdc5630af508be10d822e846b086c11a451f8c16147a2bcc5630af115d62b1857483d3183c0f441e18c1e07820f3c60f03cd1ec630687b08a4b182c29245238c16148a290c60b0a4108ce10d8232845b086c11644a991e612a2005c8f300151f8e47987e29163240447548839202220a403c901100d20be480882e8fff239c3ff484591ce2112401c8f910052266481889882bb240c0ae489b920e226a43bc87711ad222e43b888a89e722f427947f7917a1fda3f2c8bd0fc9219e47188669013238c40447c591fe1f123fac8ff0fe918e646586388bdb22ec2f6489b916e17b244cc8b90bd916564598594911b22d42ca480391621652279c89b09e51f3644c84f289532234254415d90060572005c7cd00154af6342824d843a093295dc18303c7183c0f152b98b86186630486188937173424d523f8c2248fa94ec5dd2539126601e84988e6308943984873843e21ca916c22724594876112921c91bf089c46f51c5844e471295bc697237146ce11391b28e07089c38144a38916128a39dc56b0e7505962b681648483088c120425d844a097212fc22504bd0b0e11382c28c471844311461d8c22187212dc22504b50966112825884af089412b45878ace161a2c1c5670b0514be309852e8c4b184431244b7891a12da165c22705950b1611382c48593089c16442c7844e0b1a298c6130a6114b6309852c8a67184c29945358c26)) (q (ReplayFast.packedGroup 6 0x16c56181a7185e317c3d9851d18b9069e1038b8b02fe083c524898d131e478462685c700f6317c96a87b3104a317440881a707aa1d44846882880bf003c04e405b81620dec103820f1602016c25487b300be1474563405f80be2e3c28ec5d52509017e2de816902fe14740b8873d246e121c61d91e11882314402f88248a3b07042de81690c0e2934243873d0af222945559219089a28fa254c6070ac6081c1078ac9149e2e442de81710c1e07040bf885f0e7a31943d287930efa1ddc929880d1556226c45781e1094a147407291bb18b1121e2ea88c482e305fc0e085bd02d2181c9198579114a22b4555881f23a6078202fc8112485016e2b1820700b62aec54d81830c1e2b243b392d5104a47843d98abf158e16e478b8803094e153c560405b8c0e081c10781690b7a16143d9805b170628a45c781810baa017c91992a500f620a41be8b8880bf49645c2896712c625a44b285bd0e7a017c1ea878b03e220a4056c76b2349016e2de816900b6290461985d50f99016e0bf81c10c1a16f40b486070ac61d9c225918d1046209477e882b103246ac4088803121e075c2bc81a1090e1cf40b8805b0f4a1e4c2f687b1015a12a22c2c2071722264461a817f02d2181c1ec85851e86203439e8aab246e17a461e499182fe16f40b486071322217c61991e118a201ec91981a10e7a203491b8aab0bd230ea42fc5bd02d2175442f4991841e293a3e6d1e10c3a30ac29b854f00f61f34616485fa3c2187462985370a9e01ec62c87cd894e495a1bdc37b18b61bc63db8c5e8ddf4bac40b437b86f61a26977846a89531bcc37886ef09521f32250c04b01c511ae9718c60876702f4014437b96023064058837b26060dec10983b325e90ed6227847e87671edc5648b910ea21db430381f10f16167c2ec92ff18a630f42a2839118490dee30384a104062f545628c31149605a40c0837b254a48cc414807b189e0df635a929a86f7318c1018a4b1862264c4ca8991132e1cf40f892371872017c1ea924f1051017e21f879503861d9c306818102d2181c2b181a3101a203c42f91d5115e20648d583b3076a1ec40eb929706f60df402f86890dde032c064866908d530fe33787aa97ab181c3db8a4f159230d42a5816903024b7c46088c3235620442bc925303421cf41ea807b03e220a435a8c5289431d44109810d09422b145c68c31187e070497d882510222f541ea92fd105112863db8ac9021a30fc91b81690c0e4c142128c35172230f40e081e32462208c4128aab07aa46ac40888bf1052068430c84a1260f1514629530588fe30d45c88c3d06da48c41ea8828a6071d440c9876d08a60f340f8878b0bb21a443d5847f0cde0a5c35d52f5958a2e343a892f4a6030db423f52f582fe05a4631876d03e21e2c2cf85d9189e4bfc61c8c41104a20440d092fd25e94bfe22787ab08fe0f34337836d16e14bf64c98997211b1eac0f8866f0d5a423297dd18d18c54be61a98128a5ef1b4c16352f580fe20a2960d2c10a454bce40881a0a4eb0f8493a52f1816e0b1a25dc4bb0f054b9622692e4a5bf180c30c4b0181624b7c5458b0116622cb63d98b329603081c58085d516662cb49428b26965b3c5c3b3844b24b22ca462087951dfa243c3d886f30a9e2cb2977c7bd0f6e3192976c35301ce04a2975caab0bd14ba634586710cad4b9e22392e581ce079a971c7b318c5470e2cf859d089e470a970c44103c94b7e59792dd8f6e2cca96dc1cb24c94b665558c40a5af19dc92dc6c90cad14868fa840a899b03a426685209e431ad43c74c4981d20782250c075033a12848ee4c41838a496a61fc18102fe29041018b829833306456185c318b530662de85b715892e1e03c89069657222c41b40b19e4202c42eb8bd3148702c47908b2b04022e1c1058a430bae18742a78c4101d2478461f84a70a6e07046248523114620ac60c81e4a5ab07048c652d38382078a25bc4b70b6526064c081e082e3158c3078183231a208c0b88824a5a302cc07144ab895614b2967d1931e8e1e8a966c04d259719f425152c981d20792963c4a30cf2144a95fc06b04bd23e625388f8a5473d343d4528ba3be1862624c6f3189149b604981ba87270e4c39d522f8d62195a623c0990369311604c91ae988716c40dd4c29830e06ea55ec5792356230430c49818b22147a2f4c43d038a4aea266c5e903c1128624892968163133425080b1148626042a4861f187d260626684a10336128426691bf188e4a2c55e80b114862cac6218c29187e01ec35086230a9e310425384cb1122225c8d58571130130a6250861f09991f3e3cd87a6899b311493684cd18862af459580b1148631142a592351186170c3a7849b187e01ec3e748a980ea048a2c2c18107b2494a266cc4524da2af462285c3165605a430280b11486152c91a88c123564a5c24885790e7a230c4088893099a2af42c291dd245e01d461481810341133661f807b099a1a7c454528b89422af42e185c9188a46fc62347cf912620443e7525b888a486292bc17f01d20684928c81111fd49168d58578a147129c07490a311fd48ce95f8578a147224c26544cd899a132c2b992449e9b17ec28a4983808e0272454cabd0b7a22a4951857889431284945498182d2181c477d251033d128691988ef0c3626044c18f4d18861d3c90f85070942) (ReplayFast.packedGroup 6 0x2e529bec615085610b45cf51f18c2a4dac5cf937d18dd37f62f985f123e134d669a828904fa37f269acd3504fe344272bc03503a64e7a706c6912741378e72b8de32792392c132827d1c19378e72b82611bd637bc13582831bc64efc68853c984c2098c13b82791c264efc6914e0d84c2395c70693bf1a394f1e032825aa78b019412b53c384d6385a9e0c2611c9e39bc14182851a4e3a449dfc065275b1a4412d5363873a4d8a5f1c61317c64eb45f453bd8be2327a9ddc39d0f494eb630993aca773184c30a8b7f181603b45f44be38dea1bcc5f153ad8dee4eb29abc11101a12f6e05e93568f131e249a74b75821e015c0404b738c2a4ee45ba8b7308962f6a9dcc61516fe2fa42238bf096eb11342248b74a76f06f43d8537ba6f64edc226844117f14ede30a8b7f08862dda6c8cd911aee0ce47214d91865e0cb46c853b587321e929d9c3ad16294d5e3098615269a0a8c09a9356a44b48949c153b18c2a0ffc22e53af8cd64e1e3998742974310e4219842d174139469c38e50a75b1bd460553ab906a1fc406853a988e611d472553a78c22185410b53a59b9611cc6e353a38be617c42d485ab0c2a103c1e5845ea743096c00e8656a73f1fc4067539d9cde11dc727539b87320f2a58fcb1f0f762c8a9ccc61518e22e5c2228c80a72f185422e539580b24dca9c9c44108862eca9c8c69704b54e3e3098615026e041a9c6c6110c2a053410b538b875e092221bc32d015e0aea214c615086e10d42148baea7130164126538788ea3a1a9c0c6130c2a4e029c2c6c705754e0e02e833726e54d7630a935d08bd4e060968106a6ff0194014537d887a31e29bdc61526f32f745f4844516e54dde3098700a6eb04c408353738d0e092a9aed35d08b94dc6309861526df2e7c64680e914b94db636387cca6d7185447a4a538c2618545ca8c7301d2294a9b4c6e50cad4d9e0598102a6cb184c95b4703817a1c0a9b1c5f10f494d860dc8214a6bb17cc2f8935ca6bf16dc96f535d870e104a9adc3990f514d662f887a6908721dc421535780c2040a9aac39d0f514d4e18c87cd8f9a0d929a8c69724394d3e01b822ca69b184c30a80bd00d6042a72bce571cf6392c13d8deea69717743c74e57a696395c13f8deaa69709dc1428dfc970b110c2268b84a69317642ee80a0a68f00c48c2534580e201ac29753438d9a0bec9165341806e46123e6c7cd05754cfe44587e6a67b02ac18a82baa67718940a88482a673175c105923ea66f173c3a7921ea66b137c339804709451e0e3b086a70f054cce7d690c505e644fa998c2c5059602dc18951ef8e6647ba997c141029e144277fd32f219e42bc1388efea65f4cbc132827d1e154cbe798826721e54cb6009802101c54cae33c867d0f554ca63518b1aa64f1a8458d5107a20e447486c82cf2279441e88382d105c642f2883d0c905ae441a7c4cf8921ae0b647e25325859a0dc27c4c2dd05ae3e22991d11b1f420bbc85d5321874e4c7e0b08394a63b15cc60652bfa63a4afc7cd82db1f094afe17092bea63b3f2486d82d9223d4c6e98d82dd05de42fa98dcfa505ae3e3298cc7590f494a5639e9294a62f04c40a5852ea62b003c00f8178a627003400c817883d709a413790c4817707ac05d8100a6230744300530f835e026a986c045261719ec120530986ce11fa55ec5b715794c1698283f907de4472982d16107e6449297fc801118d4bf60ff81f48b0b16dc2c252fb8a9e187297ac20d17a54bbe46686b8a5d73dbc16b8f6aa57f0bcc85b51a3a346076a2f1c24520d1077636982c483ab1a5c95f419183aa178c0ee418d8d1a1dca07ec5af031a064407e852e81ff03fc07ec0fd00514b8e324864f0dfd4a9631e86fe8bcb102c20781cf058d147e41388a1104a183c07484a71006179428f524f8dd21e9a27ec4fd00514906024804d0b0548c67a387a6a3a702cc08251a58bf6143a886c4510396103a07cc4b301f214ba846d22504953d0e571843d15b12cae59584949dfb48b420841f788a207da64fc6eb0f4d31863f288d4989b1ecc57e4c3f8f662a1261dc6f91fd130be3d98a968b2b182c2538594985b16ec92085789857070490c47798b9201ec3bc4bd5a58207a2270c4a709c12e2e8ed87ec9713167c5e948fd91fa2e2c5c490ff05de3e5a5c5c2cf05ca0b8c7cd4b8985ae0b647d648fd91fa43147c082dd216523f647e8f7f05d242da580c2cf05ce0b8c88f4ac185ae0b6c89f48fd85a60b447c248f7a2863edc16e910c91eb23d447b844d08862e8247bcb93088a319a47ac4bf087e112c5ca45898b12327c658844318d9162625f8c77087a2e7225fc447087611245d744bb8f6633220d2c5630976229445691ab115e15c447b81a5097e1e0a052c17f014a486207dc4a701f515ee3d98ad8897b1ecc57c44bb8ac616242bd84bd034a20342b888af11fa12ea25ec4bd098622bc47a878289c301ec92b44d189c213442d94abf8d1e1a342d94a4982fe02924cac8cd1e8d26463d98cae919b19c461f4423845e2334211498f8c2a11824c6c75f0ec2298a0d1c1810345259e3af8761195d258e00782c6921f02bc18c82b686030c040d4485f86ce0c4a3e6c42110a91dde0bf8c41104a1df440892528bdb112c2268c148b0b477c96f44a987c201e40cf437b8f6a2e3a0d3c69104bd016e58080b106f6)))) (q (q (q (ReplayFast.packedGroup 6 0x10ce72183291c4210cc2f282971c0a34ec41445e58d220a3c33a8241001a096a219ce810c2616a430a85991d661e3c3c08c5701da2e3a180c46f277a17c4180935926861b349bb82c50bca0b1c1f68dfd071e005c0078023016e263c2198df71d0e36247508d5b05de17b419b8e1904ae09843c445eda6ee3a843098c1d0de63092219d3bd26b24ddc36682c5060217c42f2838f058e003c011898f016e4d0c22f85ed086635bc1778d3e88674d649bb93bd0d9a0b1c05b82c5060217c42f2838f001e008c4c7845f0bda17bc19c84328bdf35941778e0488670c0422f93bd26b24ddc36682c50be217941c782c7001e008c4c780b7002e37f421986130f5e4dc464693010a3636d45b98257029a054c2f78bdb1bf1263e33d898f17070a7412045eda6ee4d0c6c28e990bda1ebc3099371191a146c6e581531d1917b619c83331d324d9470b445fa77a185422f8b81184a17b42228dfd182d117e9de861517062e4422f8dfd17092e0e9de844d0882111c61e8dfd1869133e30a91f1097e4dac5d3445f8c2a2e445c08449170510ce18093bd08be133c46f890508de373c6ee8d6b067210ca5bdc6f919a1263e36682270b4e16a48fa867b0d3a195a267c45f060217c42f984cf081e263c9bb93bd0d9a0b1c011838f044e169c2d4836f27ba19ec14e865723ea1a72521c5ab0b3249b24c7d3bd08de02c42f8935b1ac5133e9de846f099e02c222fd3bd08de02c418093a7028e117c267c429058a356c74386cd05ea3a7222fd3a7029a0c042f985f1081e301c9b0445d85860b140078dee86031854180847b08ba4ec49d1830108f64ec430a845f277a11bc521822723ea0e849d381471ac61b34163802306de19dc12993ce86034d6418091f5277a133c23788b90d9a0b1c00b80b704ae113c9e945ef96f639ba180d3bd099e0dc4180898f277a17c42f785ab0b322e549ac88b90d9a0ffc163839f0742003c9d286770376491c0ba815127dd358e73d8d571a960bc46b14b95a6b2235e113867b0d9a235a4c7c61508ba4ec49d149058c2618549ba4301816e0c049ac44cfa77a184c2d385a9099e0a3c14e87010d3a24144c79359044e1b341638023246e1d2c8c94905899e24149de85f1089e22e43d344cf8c2a4f9c5ca836d099e184c1b685ef0c224fa41ff839f07424f9402193eb02ea02642b093ed0cee4fbe2518510a7db184430985610bde144a9f5c043277a17c43d393a58d9a4e9416353e9a77a22e49ac53e7852a4f941dc83ff131d4f962d5859903764ef42f8839f26b21b34163800f274b007c5eb8178899f089c26783ff274a0e7a9eed3bd08de4f4e6da80b0a74b012426d446f88de4e929dcc0b7060138fe71f8e2f05b63a5271fc2d705e238fa36cc6d90cad22ce10e88b2a753019404d539d8c8a0b1a9cbc2270592193c014538d859e37ca9a6ce951c9e0b9c6f9530b8cf61ea2237d39d08c611bc0a393a69ce7012c9854def8c7a09026bdc0b70585345633a8d11809609025edc27d04ca34525bdcd5305de37ba482c61523ea2e52237cb7b120a35ec48293a508de118c9ee85f30be2185469193a91a224d82482ce73274911be5bd846f17b635ac6e78dc7120a11dc6e0490588c64ef42d485ab0c2a4e5c22f83870796482c4824e51854620a25edc46f16f6118c7398d7b27524d8472885f30be218545ed8d11872e4e5c209934d172b2e5422f4bdba7524ef4688882917b64d726bdcd811b0a11c46bd4e7388c64e9c5bd813b1b0211cc6c2446f96f64f4c23786110c2a118c10b813b08da36026dacd471b6a0bbc6e54e138276041a6a8c69104b1348e6918d511aae0b8c6a54d239a4637ac1748df29a470b941778e4e96f74e749d28463271a4e942318e731c26348c2f893a726c2054c5bd8c0787361e925bdc4630c2617cc2f886110c2a4e5c1d0841308be4e8c9f293b90f762dec60380ed17c94f9611385f10bde094c3d3874b0eb21b3432b848b0a21384e2f985f1274e05349b08397272e104c8fa93a29a47118c2f8939d274e05349b093bb273a17c469a93e51bde348c13387a70f4a384c3a88c1ea7cb11cc693827d1be54f8e0e29218a7c3184430a8217012608529efc67527bd4d8630885ab0c2a16649b053df853e4f5602282409cf74f5417982ef1d2934d669a8e7b1bdd4f76728846f88de11b472553db906a1f940404e73a7b63a1c2398e72a7b711a42368e6e9cf7348c1408e7aa7b302149ebc7e510694f566f982f51c0124166eb85a90c2216646e3878f0f0224129e9c46d1b8d216e01a885a9a3b184c30884e302721582688d3d31a2237ac13e8d1c9a230a0c13b8d10a7a7392c6f782791a454f46271809ea79f1d2c32b53a9826a4e9a9ced3a927394f36348825c8c5718ac1c153cb80ca09729e4c6c505754e4e4499292972b16a42d583cd07964ec49ae44298c2a10a45ca939308654f0e34b8258a78332643de8c969c131fc443a418f82de063a6c6c47b1b7934ee1308e8104fe09f475993bf1a75341e1308d811ade09fc13e8d8d277e341a6b9cd73066e0cac6bb4d739ae60cc4704539f8b5216ac1e653999c9e4f049e18e6ea6fb01ac12b4b95a6fa10a62148b94a6fb18542198ba9089a32da219c61519024e646fe843297271bcc5cc4433a6fa2e5c2198b92a6fb10e42258c68972b18549be8c790872) (ReplayFast.packedGroup 6 0x15fe33e857e9a0f1a2c2324d05830e4bf222ac0bd058508c622a92da8437086c11848bd85f622f2639c2fb1171312e0c38c4a8b07172c2c14c558bae4bd2299c79b17ad13f62998531096613f2625c1ff232123ae0e5861511d530f60e581f2982f01ec97c4c0783fa061c0dd81c901112f6e3a887aa97330db42414b958916123c92f4b938b96487a5c2c48f0c9e12343248557170917be2ad85ee970b1bf42964b338dfa14d2529c29b0481292e2ff87a6948f1bdc522c6f31361290e7c4932294830dac2414a29a5b222924e9c0e71ead26de11592bf05e24c6a202c4050c012516998830c91d71e6c30047c1888a4b222f7c48b091a02542ed84e68b5716ac3e087bb140516ae4ea87b513b10e4632b85c10b561f0c3db89d90cae122c247848d128a280c4f9896111d625ec0e083910a6e152c29f85ef126a27a424193170a210e469af88bf155626dc212839108fd26de90c92bb129626e44bac5dd25090e46180839124b2272a475c75103e21eac00a802711d607fc0bc83a7074648dc1ca876d0326114c375847f0bca0f32475c75103e21204241845308a20e541d088eb12bb0a7493745e9853a34521c8c60326be22fc55585e9137224144a58391136125162459337140524be0e1846e920b17742b4848d0eda062c2d945ef8916123c24685370a8a152c4ef85ef126916162c281e28bdf176499784e68b57195c2f785aa8d9f122c99b45ef891617044fd933713da1d44013895d0c0e1b3c4e987ab13fe17bc2ee81ff250a25d44db81c1231a208c40c9259138a0e541d1816703b2106437589968bdf25742459337002a009c0bc92590ea20e9c1d1848b266e27b44a2816903e200540138023003a27141ca92850bb21aec11b805b272e10642f790468b57195c2d589d30d9f1ee44ff45ab8cae120c36785c113f61204013875103e249641ca8453250a1bf42ec86bb06da16aa367c4830cae17044fd86cf132e23ae3a883a10f130c143d546cf859a1d441d0926f053a07c22f7c2b1135117063de87b313fd16fe2478569004e008c98845ab935225d4247848d00460074497810101ce14d47f486f713c916a611b83a08aff15fc25145398d5a48ba237c5bd11d511ae34586cf0cad117e05e92f686f717bc180847f0f124ef42d486110c2a166422f8b91171a4a0c1bd445f884a117c9de87890b5218442cc8b2f16661ed49418b3088bf185422f810d060217bc2418611042607049de87890b521664941927d08d6184c29c87b518ae31742a080e90b6e11ba29cc61318b2319462f854101d21704237cb8525bd117e23793bd0f12117c52985ef0602120a22fd3bd120a1e2441485ef0c22117c52582091485117e9de87890bde16a42d5859908be06ec1048a4f0f6a4a0c526445fa77a24143c488290bde0c04309861500ea02640498539148a293c5238a29094e16fc24181af142a0e7c30281c10c3222fc4618aab112646342658a410d3e0a941dc845f147e03b40f245398c26184429c8b9318aa14f46274b938a82151c62545398c2618445258a470a7229125c2d1df03c9294e2f88bd700b51e261808d230f124ee44c7c98f14a638bc1718de694a70b449c6498f9c9e37ac16b8e24920b0c046f14789a69a1e2417182f11cb51e266f582eb1c0117be18093bd08de02c42f78d230f12393c6f582d705e238949dc8e5a8f130c049de846f016217bc69187891be60b441758de7277238023c4c301277a11bc05885ef1a460b8c167934d277238ba2f7c5ef0f124d8c9f093608f134ef423780b1060237046e5878905a20bac6de93b91bb517be9de846f01620c042f782410096013c02293610f1337046e582e91a8d17be2f8867b0cfe1ea2267c41916b112fe534843d14c510ce3db8c3c88530b646ab4301a77a184c2f985f1060210cc212845f082210a425f939f099e17bc1b6828f0e0236443c489051b0a0b5c6b749058c261c0430a8a5326e20fc42228b931d311e2630987011b2218546bb8e4314a64dc43798445173117be9de84330be617c41808425082210a425f939f099e08942d485ab07920e2c22f937b0bde341c3c48e2b1bce09f471f827f1a3238ec328866f1c191e262f985f1084a10449bd832d26ee1e24032825b0d22241416b83f105ba294c0a18d4a920b39bc748827f1be51e263c482d71a4e09f473747898c2637cc70283f118f21bcc63945ef886617cc2f88301084a10449bd93bd097e4e7c2d485ab0792117c2f283990bde4c2c12045ef809601142f78789120a0a2473782dd1aa5241668282dd1a4d1e266af82dd1d2117be68c8e3b051238aa267c6130c2a4e3c083836d26f617bc90e920b0c76090469a44bf8c2a4dac8f884cf097e110465045ef8c261854006800f021510ce180898f08660c042f7935d08f61e244828d6a96e70a841b847898f12351c16e8dca8f134ef430986151ad6371c9c781071a1a0db4414828904e2375c9058db88bdf184c30a8d89020e04ec6e7443388660c049de85ef26ee1e24198898f9c6636349ae47899c863a6419482dd05ae0b7c7108d651c0a3ae41478e728bdf17c430887a50ea217b69e087b70f663252219c301277a18442198c250f6e3082219c0e50c2616a42cc937708660cc46b98e2b0bda1e3c71d878118ae1be463245ed8d220a5c2f2825b1052379c032827d1a31)) (q (ReplayFast.packedGroup 6 0x20ec458877b0e854f7631e867b21220b7c17a907325e23dc28ccc4172331422e286849921154f4e348921c8db315a42b585f50bee1b629e7c6730945336e260849489a3134435f4cd999b21efc3de87b319b548969128232a783038c05a81f2a637005c007809ea57f4afc98d82f505be3dfa9d8c1430082136a0b6c15b02d94e9e3998382a74b19ac01d8232a74703cc3fb884ca6eb198411952c3875a4dd2125c2650465001e12580070575068e1e881a28abf157c9614bd98b8e2f629d0c06123a54e7e09c81c703e5396e07484cd1cb54b860ad816a895b12b42754cd999b21ee43e18d0099b34b8466c5397978a1ecc5e3538f841229029c6d38b181e1edc609538b8f7a1ecc60852ffa5fe049a9bdc2ad054a019412f5375a41e18b49c4863107054cfe99f8494a6e30adc8f38248a6d739e43be8eb4a6cb07140c1843d03d14d8e02b802d021e02129acc65f26b222ca7c0c061013a003c08242e785ce3e022c8c58d0b22132a5e8c5d117a128a63d98c248eef16f430387771452450a9b0d3610f66308a9b0c0b10baa2f4c106932f00b51b56135938a85931b5416446cb88a61202298c6cd0d961042259c52d0a6212cc0805333802e096a988c03503a6033a867c0a901a1430e02e831f04953e3686190cf04de42aa173c2e71f1a0b8c1728fc89f1b0b9c7da82ef26650b9e17882f305ce3eb27c0cf8d26223e0417a9332a6230bac9884f8da1963e3417490da896f236425b535d8daa0b129adc18703fe46b24c0c89d1556260260bc549182d4d6641d888309294d36016865b24eb130c24a4bf580f22fd2603c74f246d03de07b81c7180d1b5e36b82c69e8b05a40524e3f82d223ca480c7b719ad133644e8aab09991d4e3a98900974338fc41349018b9e2402216cba108591e0e2e287828edf16dc93a43938ede0e4a6ebc6d71bad21661dc83ff10b23d1416541a58b8e069299dc20f2675147e29e851e91f314f447c52338b7a48ca99ec35d02514cc62c787b089371d3c24d532f8b9e1d3c46245ad8b3616b2994c7c30f6e29ca993c0e901ce322a991c697108d4c8614b8374a6230bb47c2530f8ed61e3a980c79b193d4bf6355878ea5f3123c2458514a5eb28ec03d8c02a5cf1bcc64552e18f6e337296fc4b10a5d232e1ea88caa5b71edc57f4d8d89ea36325c3c54b170d241e3b683a103e21e2c33a859f0bb20f2c91d8b70911b01fc48341e7913a2aac07481e703ca164444652d98b5e0f321a7c0e7069d326e2208c9aa40f15a490352c9835e0aaa963c10f1f8d35be1148d6ea57702348d752b389ea14c293fc6eb0f5149d63018574941713d45058534a4db142c282852ca4bf220c46844cd81d213342c88522a48f039c60b522f838a48ba19ec1e5067a21444134bcd8cae1e7c5e6498181d22602917c0e725c132ce20c8cb2a3e312c42d941bd837a07a28efcabf0d71310e2ce8c42a3331064058514382d215e289cc2db20e9412e0188667046540fe907824a8aff01442bf500581be1bac74e4ff3a3261ea20b2c16f02c92e8621c8ba09f6f09b49ca4f898452089c205425d80d60972797c183088e49ac122927e9de701240bc4bd58a76129c07684410dee2f5275cc4a71e5d3ace0bf919903c121ee030802883b721ec0ed41cd806208ca0b2c1cd02c93a8696385108bc317840ed4d318aba34c271dce3b03c93a7627a85510a251f060e287c095172a2c11b8a8895d703340ed4a0b8b421802312c5d70c49282650485430a922baa504ca090a76282a746c77125653a1e27885349d03062c6224acd81ce2b3273dc759279d2b360748acc869f0d3c0934e6f8ff204a272dc7f9024d390e0b385829c7f039c3ff8c169c77473c093408b846e0da40454e339166016441c47d38fa62102715c2af0615025e04b84ec8ee7192432987730719389632086490d6d388655f86b69c330a8c39882ac96671924246864f091e2cca706c4610901190e321864b0d7138166578447192d380614d8dc09bf301840804df786ce120a6f7c6cd05952fd603d8bf49bd7138c35f4de7a6420e826eec0b30201376e3b8876f0dd1375e06182ca84a31b34164408b811609441514c9d993a111421e8cae993b33242258c9c9b9f16742cf83ca90bf08dc42f4a5f8b3a167c1e444bf897e11142258a5e9b97018404d4dbd9b7a42426e0c67f060634426ded03f033a3bca6dcc3b907290ef60bf8c4887770ef41dd85b29b6b166430044af895e13b233ec73d0cf936466c88445089a31d26c8ccc90882325a6c6c4b30a69362618687992661360622093e29aef0a546b9c065013d1486227838708fe0f14290839e9adf088c1cf4d6b81ce07921fdc2b107f52e86218842b194110b65d0842d175d3596006800f0201358e2e985531e95356e86585652211355e72c8eaf0e263ada6a9d0211fe60b5c802438d891a15a42d940dba6521a9c99340d581aa036c0144165871a05920c2cfb70ae63d8a0b2c18502c9352e2cb85a5036d351e0c480729a7f08a411283ca9a7744e48a18573209510b6215842c9a6b36046bf85b297130e9c1cf8735072907e65c481f895631a8c3508ab0885b109c2168ba69a4f08949d04d19844a38323c1c3d70f0534362e4927495830b4c99e4abd80864c3a33ec603157915961678ac089e7060c973415d8aca0572244c48909e5) (ReplayFast.packedGroup 6 0x1feaa04d13920ae1b6ca04839d0f5550269fe8ee72272415c16691e320ee130c01994030db640d44c087faa80f01643428275049926068f190770cca37048408573230e221c31a89810e8d501601988b6a7fb4ff4a01d06f05d641d29fed13920ae0b3402286db05361fec0a193fca80302749ffc01701c54ff698d80e296e30a5c5b84f6f833a41ca092c0b302491fee3fd8f731ede0b7c7bc4837a0ae418c16f905c839b19ac2618281039a20cc41b863510ee1d0c31886a8a0fb41f489cc2f1227141f683e82d721351d162b7874494a7011452953fb805a22da9fcd3f920ae0bbc83a53f985ba0b6482e4c618d523184043484390861aa2972d07b05ba42624c0c77f20e51fee3fd907d05ba426a3fdc2f505c241d22f0c77d0ef6423a1acc0e9038203341ac81270ff21fec4c088190bc1498693084788bd72424411844d25ca07f437a85930bd61ec2938c5d924e13c862ec876d1e414fde03581048f8b181c0b4842b082e23ca31bc4a70a7a148a0aec4850cd2125444088870c6a1d0c31b873302ba1f12758c70d0e3e3ac28d4c797235135ae1a28d6aa7eb05a494b47a38ace1d3c99b85030f454fce107924ca7e3081492653efa106173a9f6c20f237d4fae3039142a7d31d6c5c95191840e46442cf91faa73f114477753618a9e1442951c60702d2075a93ac5d323f7081c5e94d2d8a0e1e8c7a3876b1a59479610591be8dd31ba45ed40f78bba03da312c20b0c49477e9418bdb0ed61da437441fd81ce07f28ebc75717a107f622681e483931d749414089830e07f40e4939f01110d3e21a91cf069d35ae066812a893f024c0dc4435886a35aa06ec5fd0ab6127c06e8510a39b080c241518d818e384e37592a298e314a43804b7796ee11042218b7e96ef2ddc2268bf898d319d48ef44d38b66134c0dd4c67845208941e248b78cbe49d2317c6310499001e34386c70656001a2d7d20f2412474431788b68b4f169c2cd85af0b422afc15084d30d75308e88e90f90652407a5c8cb9100422e325c8cb91033530863ad92b11726141c3d54b9188c6016c3ad87ab00422e345c98507256100863db8b908037006c0108104972f1d840c1843d0b8a03a40e2851f03d12e068f280d29207062448141cd8cd6073251fcc71172e10f463443b187f20c9c1d88c669453308451f8ab9145208345c04a3f947e308260ec5d51837157430e4a3f947e2e02406c4a70c16171c2b181690c0e48cc0d0873d101a204c45788950eba47ec9494b8181621ee46124a3f833228a4231805b2562306c7098c23033228a4231805b256214dc59282071702070410785d50a9e28fc03d85c702fe307462490a30a3e1a7c8eb4e13833228a4709846300b64ac48c68c1b8ab2306a8c6ce1308c6463460a936118494636514820f147e2c941038b8103821de44068aab231a3092514cbd30baa28a46114e138f7e02c2641c6bb0d721db48e647079906177e2ef916f0e0e45c2641d17322f21c748be4a81828e04c40f9456595022c042b290fe9503431486d82d5216d173e2e7909080070e2c64a875100062a02377c0110729000e001878900060a745f2847b18424f7c2f28b3d1b8e1bbc83582711dd9311e22884530729000e00186ef19063082540c1f1188d000e709800303e2325407ac7811501000e1d080031352269c07a87ab192e1ecc64a935b8dc214e207acc83074203d4709800317ca4f844d3837126b61eac92fc8cd24bd4f8613e827121594d6e9f082651e0e4d6c87e53e19df643749adc1510e2a3be292fc68b0d920e4277cd0f704ca435a709cc83184211ec6e38b3c99071cdc623c38b19291cde3758bda8ddf2cf420c923718e90e2e3d98c968007000c61087370ddd000e0018c950c8e18fc23d836717ca1ae4351908f07ae0e2c6354737871e3be463a46ef8dde0e3c63a46ef8dde11ec84446ef871631ac0018c950e6a191c31f847b07ae0f645f28acf0dde1cdc64186a115031df48bd4737a116311c04c825f072e0aa2377cc9507ae2f941b68a5907b22b3c23d82a10d6e06d49ad8167167a2e6c06686ef0321000e39a87370c9a191c31f878b03e24a1c2ec8acf19060e2c1c78c6b18ea2a0470983d517ca0db41b382a114b23084162854900f6000c77c8efb1e260b6416d8ecb0a163cfa77cc4191679384e6418acf03e2384c1b683670542296461082c500f63c4479582d71df1384e35d81f0950307c414e86ba94ff07bc7094497805e19742618573092e497c3544a7d8cce0bcc9a041f7840e07da495c187040230f2494ca81125224ac9f08a7d27ce1ecc53f52a9888236066c092a907f54f9e2ea93e597b61d448419090a7c31edc54053dd840e46fa1fdc1c308320fea1e3c3c70cad424e038825aa1231e940f8878b0d1a3d1a845c189011a46b2843c5a50b2e06e2841c7550cde07c27f2c0d901c200a26e3d0891b8e420c16882eb05d23f926e3cdc720b60bc416b82ef1fcb424483993b91ee1371e6e38fe51ee20b740e982f520e640dc84888b9073a48da7f2c04b27ba0904147836d20d24b4426d8fe5065241ca6e3cdc71b8a421c81b81d31ee2012c9ee8241051e0a6c14e836d20d23bac84784db01c622cc83980b510760b7c44190912116488c3d09092a10f013c1ce909327ba09041cb828f05360a7484390691dd6423c39988b30cba))) (q (q (ReplayFast.packedGroup 6 0x179c0cc819f0ade2cbc3d9854f18b1132603d85c502fe428c3c088e4833f129c2b785c5033e179c344853d00f613244478aab113a4b140cc856f0eea0084448873f1302066c3ae88f100412246596856e8d1315bc0108891149e1efc9f980b08bcf15bc34485e6833f0084248819f0b06059c95885370336129c2b785c50d122244564855d149e1efc03d80b124ae23a2448c7b30add067e2b78689033e2cb2344c0210ade1dd4344820d0eb91a269248020833f15bc0cf85e78f662b220cfc56f130215bc010819f00f61a2402d85e70aba1ecc52746898ade1dd48ce419f8a76067a2f3c6230041067e2b781690c0e17142f392930f021dec0cf8f352285179e4488897235615c4477456f804215bc2f38689040e1d768ce80b08e7f181c2e3873f27e91a262b780210c4215bc2f3919d0042185c514856f0bce2b1c0108c65165e187c628855d149a01ec37a854f18ae1c040758ef51f023fa22f3c95d12364f74010456f8ade179c4b289690d11179e4ae87b9016225440e08985004217548f092fb17a618749f6895300b614dc48c85e70d3e26244c586888d3f129c37980e9258231222f3c17f265e2a6a28fc07b01d2428c47f869f0f1e1d7428f88030bce31224c2c95d0042315448dc7b90161246648d89190d11254e4c289870d1125464a989510d1115be2b78b8e91ab171c921456f804215bc6108c5c8adf3194010856f0f7202c462a8ac700b62cbc0bf85bd0c3e14dc628855d0a9e293462b807b21461bcc39488d491cb03a429e84a702fe49445ec41e982fe039c47281e8965f0084958805b0c452b162e3807b2145267655d84731019266e36486fe8fbb07bc08344b78fba12da4cbcfcb0e123f224c9c1c108dd25764ce899b0d134f9c010c68912ba1edc010875117b6420c2ee899d133642424aec0211326265c34488cb8bba4f92435c86b0f611cbe14c93be8de341b413f9054886706044654021804202c421987b918c510ce01087c301610086231802100b61d6c3d586f1133a266c21946f18f6e118c010805b1326265c3ad87ab08674fbc3444021804210cc4c9848307521a243a88bdb03e2420c5888585246e178e98f8395074e00445c1458592ba0e82219c6890ea22c440f8848300420ea42198829053a0e9c1d09237263d10ce3a881f10b0a0ea413083d51aa2178c3db8c2480431cbc61a872f0866008423184530de2016c24046f18ade1bc2397c43308c630c45c686cb00b64cbc3444433886630c43978b2e91cb473c60b472f88c61a24997805b158a316c631906718721114240848300060d0460c817f0c0e05a49698823104a209c8d5881111ca4a143a88bdb27ea06842ec81f10db6313c34f86f509821cba219cc3508661bc6344932f0de110ce231856f00b61a2421985858f6e2b22219c481084a419c21981c502fe4f8c2c28823235641c439e88c50bb21edc98350718c0616dc8a192dca0cf113c2404c358f6e30d27a2c20914293cce30281c1251649aa769c3d103023ace8de921324a539be03d84a701d614f4094928d0a4538fe7998f1106623b4a62fd0f304f643aa629d3e11e0d2f46876900b065243fa55dc1c10b7a3d1254dcabb03062a6a5c8c7b318a526063d98c5e91e3118c02d88e9840e2e4246ac0e9099a39ba45bc079038a3aca406c6071c7d1fee03d880c814b070405244b38966041a002d139000a1b6c41b47e7815e0cc428d93a3057d05b63ef8080800b05b400282d505be1b6c16687fb212a42148f1829d2132142438e909681070664041466387da0e520b6c665000a0b5416f91390db620dc842816d04c20a6c14e828f21123bb484c906b0066130c02c8685116e2204444888b241e23543f393890d520f640434581898600cc9ac416d8db644e441b87fb000a0b7c1668d150e364262002d0730db644e482b816d0972198c83b86650b022f4484082cd0ff641d40258d1505d6090483d906f0c761dfc4c09035072e41c4399874311d223c4907862d111247e48338495000a00cc9d38ee707524f2a4c0cd1520f600f44c04bd1859a19fc120804b0ff51606331907702da12e489c905704c241d4175906f05360a3c773906700660164a06858090ef1a14a054843807a461a331d13920ae0b3434086631dce294ca014663a0e644e482b82cd23c609840b684b90cc642041ce8399206a41d4838802f033a0bac0ad906f051e419c02c93868cc744e482b82cd23c6198c833828f2805198e331913920ae0b348f1826102da12e402c8843206a00bc0ce80870fce21dc83a82eb20de0a7483d877f244123460ad92c29087198c89c9057059a478c130816d09720e5c83a907105d60eb4837829d20f61dfc3428843257905b689c90570db64ff477394032812098414e828f20f6419c839865b0d0a234483b868100a6128c2b7816d21021dfc5e8839720e20eb43a393891a5f483c4744bd180a61a040b690810efe128c5e890351a5e067457784c520f214243fd416d80a61a04251856f0afe0e6481a9071005e06740ad816d25862012468d4032272415ca04829d20f60a3c833868527fa3b9c02c907304c200cc26188d1210250361ce8399206a41c40ce815b270f021c96187de91a3130c32d877f092e1aa481a88d1072e22c49c39070a8171aa446888832809502689c90570db60b34a04907b1a2a) (ReplayFast.packedGroup 6 0xb8c85d48258c2e25a23e2c7c5033e20943dc8a02904b1efc3e248038b920f8445b45838b060e745c947fb838a2f523e2c19f13aa1d5e3d989d88d9f1cdc010460b8386181491a80cd0832468a291c0e90f2a150c29143bd838a0ef22c9d1d50b261ec22dfc021136e4afa1c6d28b25a5067e4b4838d034a067c30585bf23ca248a2dfc5bf0d9e25aa2dfc611120a26cc1f681df01d24d9478b85bf0a6e1e4c29189d88c1731540cfc1a5071a067c30585cd0f8a1d5c9ee89368f8b4f744b94757834a067c1c6860b0b9a4fb400a802702f218441f685690046192400e91e1237e027410381d1129a245c4b6816900f61b444bd86f31dc1182e2ea896b127e26142e68959136627443058923040a48fa305c1810a86175478b855908571fec4e641c9840a46fa0cfc5d5034a182c24593371e2e067c2ae91e112262494494817f0b8e129c2b18935188220940e48802833f06948f0842b1e2e14dc30881c502fe3124412881101d2077c1f685bf0f26148c4b08757033e277a291c82b1222209c45086f3088a4cc4291442ba3c203a478b85371282129c4a586f325821f021c6c38d12d2175421587c5250a24ea3e2c42b12d2184448287778f7226e2215c38d0eee1d844b487c50752118c1f691e508b618441f6801d0046040c01381d1085606942b486490f721b4449a80e9148e40aa3bbc38d0eee1f163dc894a8eef193c32986550c9219041c886cf840246fa1c6c6530caa190432786490eee0e442e687c5106e185c3dc89610d9e0e3241bc7b913e51f1630b81810f720e323bbc7b90ec21d5c3e289608ec31ee44bd475789164cdc4f9438d93fe26e40c9838c8d9f0f4475945cd89161d5c5c9438d8eda0e32243c79b090d06960d289cf0f7227a2243c6150396481a0d2c1a50f36121c4f38761128617344da83d90eee278c41b873d0d9e2794308920712b6072c90d896e906f48dc0d247778a6606922e6c1a50916470c2e681a50ec2005401381790a411d864f4848713ce31543da89e4834b27a424389e70d9e279462a89430b921ddc4da818107b21d840138653072a26fc00a860d087e256c4ae80a512de081c0cd861f13c605e44ed81a50e7a0e8a3bbc7770d9e27923bbcc55128626fc24389e712b61d744f189e90eee25bc10386ca8ebb122c9f446cf890e27a43da89e6871b18442ea838c8a8f41f441b44878a8e1d4424389e90f6e27922a3c54712de256c92c89bf03861b3c4f186070916194c01389b5072a10f40c187510746078c0b38823103207640eb8419018e384c4c54547a4b21b3c2a380270ca60e5400a86550ea22f6c6f383a302f207fc24183050eb9151e4c389270c2a005400e876d120a064c229898112860f242ea85d906f227944ed809d00f6151c2b08f28930f4964478c2030d9623c239fc2030e7d26163b689818c2a064c1c649698ca6259632a86410c9e19241c8495d8916059c0b4858313c5254e2fb85f10b652546366922c92372fd4571433986724dba48cc0e91919186697f861891d31064575489b99a61bdc6404817932a1e9a312c17f158916e6899877d229116567df87811fb112963c0913482bb46b42ed929e819711fc2418135019307bc6fc408985ee294a03bc45108a610940448595040e07fc0f785b918d6269c63a89a9192e296459e8acf0f2a18343b381c303021ecc64a8bdb0ea2420c2e78c8f0ac6181c2de80770f621bb43798c890192205c457889b094a3a1a064d2a3019a1bac51440779212242c40891ab103232544d489a717b61d4484185cf191e181c0b492a30b7a4a5c2bc88d50342032c064807702b916e6312888d0f6e2d042a586050f7a16e464c488d8f6e29722cac0fb0b2a0e2e3de838a8b2b165407d888d192a1edc64c488d81f64cdc245874f179607c43b4876b0ce64b3c3b9c9af0f6e269a301c1f10ba31bac3708371162214e22cac0fb0b2a325c649877301f6325c301808914ba152c2298c6f0b732f6c3a8908303e226c44d787a521221e643cb85d90bba14e46438ad3111a2fa22cac7b70ba203ee30f859501f61ecc643459581f646fc93a8c8481f7185c07d88e901f6165462a8ad28b2b114c07d8c6f0ec21a840448a5d0a92246c2dc8563030201ec2ca8c8d0a9e188a07dc4530f6625443b389190f2a183448d85b90ac610948df8c5515a2188c0c0854f25ce03ec6454951a37e31b248dc19b19261ecc8df8c909233114463c8bd30baa1ecc63b48ff9dce3ba41f98eec91232244554807b17c1224603c807d159517460018482811302242e88203249902261018b990406114c22888f114822244044820300421ef45688be7167e0f546e348f18ea22f6c5208483210607c4588836d0bc623be940926e9123114c312c7b718dd022604487b70c4a02243b9c7bd1931022604485d180064732044c5d10c4a061c22986150bae1dcc04445d18ba2189631289af0f6e061c10186250bba06ec99d89a68c4b080c0c391ed08a2114c07b8653263e29043ae45d1912226ba0dbc5d102ea06da044c203030e175c0dd80890c4923a664c91bf192d1f5e10e86870fad239677d826d215922463d989aa8ebb1d445ed81f12106161424141a78546069c156473f88a21202344cba109e5179e13291328adf1d2c8d4419f82d22352010c021033e15bc8f08b90833f15bc3ba919d0042)) (q (ReplayFast.packedGroup 6 0x38f24c4c5670ada3bca4c3cda5033a34a24c2cda3033a34924c0cd13033a36624bfc5971b6925de1338031033a4f6c125497391a21f7a4b7c51b270621043fb80f292db0b447e4496b92d625b47cb82df1f5925b617a82e121fd25ae7da910905ba44fa4b4c63b0c7a1bf24b0d1cf25d9257e9b587811d05257600e80230201256e0f7813b08f6084410b85d725f629fa4acc031045a4f5c043495786564e5215cc32b0571253610d86bd22d52506363832b272a479c15d4405880e101249fc11d01091c1614a870492733f2c86e82f322f9247e0b08178830b06147d8491d923a451c38d914a923b1c2438791448aa725a4011801d1246247c080893f1346081c8df802712d21234247864f0c921bf42968553134a247c48e8941127201ec00e8015013a008c4918101127e268c1038641135a1adc4a1c6a11de125064b4893f18aa268a49fc7b9136113a61ae84e88cc70f9420f83a90cc524f605981330a524fda49dc42d147d1d5e01f8756926f00b45ba4931817a0322495c5bd27e9249e3328cda8bcf0b542f340fb840e03ea492c5bd27d5210e334884292472ccc013491f970a009a2f4c3030bd1245e1848e728daf030c36b4913972a009a482cc672409239e3098a0a916f1dac348934a871b18141c6484988362baa412c04125a10e4e3ce83928f8b0b9c3bbc31300411d860ce80868eaf19b4595821a8e0b01949c846d18d8e0c6c42482b88d7b199c8c245e7863202bc9e444e189c22e2c53e44e1806e044c0684487890e1384781828505063c2a270c4871e0a43ac14390f2890f121c270826d04de3cc2270c4871e3a09d4899448784d609cc1388f248403121c1008f8d04d609cc8644487890e317c13b827f21dd121e85590a9050a42ba100c26304d2179a0d2c667268d067e31f92aa820b17740ff8c288127188c30e85d70421009e24384e10126193c32486fb0402009c3d98960804f067c0828093034a492400a80270eba05e435e89d9127e2744379816920811af600a875d004e05e491b85210e7a1ecc4dc894b13e617361ec921a8b831e9c2d5c6eb0041138610084e10eae024a270c0930f7a1382274c0cd024d13860cf879b020a13844ff8c55041e25843d2875d129624d439e817113e513863d98092890f1704049419f833e121c04941058126067c08284878f66272a082c487020908063df8092820b024c3d9897a812708040828969012613844a6897b034a005432780270c92007437d86f323c24fb462a896d013a245c49b85cd02f201ec4b981691dc1138608282010ec225aa100c09324b2080404989690baa067c0d289bb12ae315449e85cd138616f40b493ed0c3a247c29b84e123c226f2100c09312d21844100890508c6041478b855d042246fa100c2010eed10c60e081e48403024c0cf820124b22682100c01d0c92097c0118105021610c423181a50ca6009c0768201072a115c8098ff9075a405a215c44b0ece4edc96a4201a4b2024a082c105033e1ee424389ca820b1af404989690baa47ec0cf89bb040216ac49f8923002a009c011801d12b217344e8817902d204142744201924606942a185d5130a26cc100893f0b9a25640c089d123c224fc49185d508551af60cf8093104a123c2b486d1040a1af2368c48f0ad246fc35ec8eb138917be69180208b57061c011801d020a30f2274c1a51fba4b8c0758a45208110e621292d283ef05a40d14093833e123c2b489c7012623ac4bb409392be10e4049894702fe07dc2458015091e009c0e0882513f6157491f8d310c3e16d428889ef02f22774063816911ce4a8c81d881b09824bca21cc95f1406024c4a381f70916123c0e0882513f61574107851113aa031c06f84391332486420d8823101a20644f78e430321024e0fb933913f6024c10485aa812707dc2f789dd0c921904049897f0d7a13a2049c1f70bde024c50189dd034a122c32786491c4a1bec37990a1214a130c77a44e99406069432786490df61bcc35290a483ef07dc0d2819f138e1b442748931128e0054011801d0c3e277404e807b090e25dc081891283ef07dc0cf89c70da2123c2b488eb042107de274801d004607dc081819f2322271a0fbc1a5033e271c49884e90e0a07dc4bb8a0312be0704368894702fe24c427481a50c9e192437d85430de61a7c3e2902c8e0b0394074897703ef072c0fb44e9833e271c274848712ed150637c8449205513a649886d1128e27ec0d2854101d205fc4af81c109d248d2368c96912621b444bb81a501d2007401181030c9e19244d68705041a27544af81c1086a209c45086ff0a861bdc81686370f8b15644ee4705935a0694074864f0c92280c3828c3a8da3067c4e38023003a1b444fd810512551b46501819f138e312c3dd89d4833f193c32986550c9219041c881a5033e22dc3e286d112ee280c379864f0c921bec62a91fb040e174c71289dd0916005400e90a1214a130c77a924d01391b460cf88b712be193c32986550c9219041c88023004e077c1f681d10f8a067c45b81a5002a15a4324861118aa1d744a389ef02f21b4450181690de631048208523041e24c2489c0e91da122de3e2819f034a170462a87b312c21d743d98015004e05e44a589f302d222dc30f8e2513be1a8481e48b782d21724103820f12f624d40b883bd0efa292241bd11b220a) (q (ReplayFast.packedGroup 6 0x379414d85670b46165c52993df23c618ec33f8e391c6a39143c685730efe303413993c71c0d199e34290c28c6b02a4988462f86423eda239c5970c39108e3458662883f054c30e41cd828e0862015ce29045600ac70382251c5a0734711847105c609dc20f8691084620cc417886710aa18bc1b286351aea0c9472084730cc715ac2b4866f24b518d63488e2d1c4611c42b38731243a0ea414c83e31a2e06640ce8d9b1b762624185805a8c5f388c31a8d7500d638b4238862e8c6b043408881150232353468b8e370082019414c93d08c5f1a4412d825f05320ea468b83e3023606640ce862f1a99108e0e68e2304ee38b4171822d045e108c3338e3c883f07347118e2d05c608ac20f8473861a008220fc423083e36ea211c03f006e38d42868d4c883f00ac70384231a2e01940e68e2304ee38b41718e390cc208bc41a87f1044a15a42b68473008e107c26c850d005238dc6a680a7023e0342239c4231a2e07347118e2d05c638e41158e3508e6189e185802088e700ac7038065039a388c13b8e2d05c61984117883310ce01040a089991b3611cc25c809d03320dfa239c1cd1c4609dc71682e30cc208bc41a88890056381c112856b0ad21c4c4218e411c8a1a5c96b44239c72073471182771c5a0b8c1158075055a20a4313830b0986143471a41cd8056381c112856b0ad2108c72086970e0a345c23986c90cae19bc33b86791c72391471a877f039911ce23984630056381c2118e410e0a345c13e80311c5a08ac4c5822d1066219c49f8635052e1be46a84635845600ac70384231c821c1468b803104fa11cc716898b045a24fc41986350f96219c231871d0ad615b471c89271c6a2564722877f275e198c71349598ace165c02685091e964b2a493c02b1c0e108c72087051a2e00c413e8e2d131608b441a87e5111238f4261934d124e353471b893d1aea015c4ac44739c5a11cc0158e07084639043828d170d2e08942b585690b42168c2cb89770d92195c33786770cf238e4722878d1c6a13ac3bf84c3199925664d1895892ef17dc3d3471d8056381c2118e410d2e17dc4cd87a68df30ea41f18199033a18ba211c6ed0056381c2fa85a1084614d490586f88847108c38e802b1c0e168c2cb8977278e1a4471c878f04fe1e0460949779a2e09f460586f717d11c760158e07052e1be63878e3888471c744bb8e2d0056381c2398423132a1a4414b93c71a2e09f45ef86f917f526562d185971c721e3c3c08b7b18fd108e37685f50b42108c29a49778f5e38c423d8dba8e3b1ebc718466b8986131471a85091c6d189e0188277045a20d43f2802b1c0e1c4c0428e4126a235d2042c057022a02122bfc4b90ead107e0238567094619e438f8e3c87d7130c601437f8f0211dc1f541338bea1452015c37f04ca159c01588350fca04cc33686670cd6198471a8e3d1c8a38e428693351a9a345c01b8059134a021404084b9033a15fc6cd413386fe107c099842392b636ea099c265005620d43f286271c6a00fc2118d4d132a0eb47138229083e21ec68b8059026638b4121822b1c460a8c17189a91052142c186441f8846353438e841f028236ea20fcdbb005626541d68e270ad60ea42b683951c5a0fb441987cb12ee388c23882e3083d25de015837f132a0eb4713856b075215b41ca8e2d07da20cc3e589768e3b00ac3138e35007e35d402e837f132a0eb4713856b075215b41ca8e2d07da108c6a688350fca20cc3e58d1713561c7408a8dbb1c4625de23d8373059a268238ec26512ee1c7404049ab84ca159c2b6810d12ee02046cd81991de526564ca8e2c9353345c71a85a10b2e38dc27384c1024228da099c10d026602142608e36932b36ec2118d4d005620cc433882d241e0dfc132847307c606644c48d9b1ade067468b814110f635d402e92bd048e38e418f8e2308f60a841ba44239b7626a411584230ada0e9c02185671329108e1158265135238b417789ab1c4e0e6c6cd81d308e6108a4d5c2430bf217dc2b3856d0b4616941bc83cb082626ac6cd8043135b05e40d78dba935715b40b38b88935300ac3138e35106a1fc41bf8265048636ec68b89a5018e00fc1158e2d05de26a44ad90cf1ae926a61858e50927f0c440104627906a1f943138d4d1352159c49f89ab1a2e4cd471c85070e3638f24d5c03706fe09942b3856d00b226944bb80811b3606640bc49a5821e26924d4c37f04ca011c0288d171b3601640ce8977126e269608d8d751b76256c711493f8c4e353401b82651c6e24fc02380511a2e366c02c811d12ed24fe71b8d4d106a1f9449f87271c7124fe2b39335279e345c25c8059127d189e41a87e504ca159c02685091c6e189c71c9335279e345c25c803100b2021c4d1c7610e3b0664317c9891b35189e286871d1c7900ae01582650c5d0dfe132837f107620bc313862f8cda199c71a8e3d0a1a35349a782ef1c59189e1bf883b105e00ae125802b006200ec68b8d9b070326646dd437f9c620ebc132856706fe18b44168381257a093471c8627049600fc0188e35266a345a1c0c2650ace000402c824b26ea345c3368e39266a38d21bfce2d1c620ebc2d185a504860f3413285f90bee15ac2b68411072a389c1f7837f07020024317487b808215a42b680b310f52686239841e9333159c2b68995835e05e24c5c2f105ae) (ReplayFast.packedGroup 6 0xb34015830508460ae415d803901561264440888b24121fcc1c080d303a63a5a15dc0391c9a074c5c084988573088c015842327be0c14166829f008a19a401c8491000202ac06385f5043a0aec1cb851109c647dc348837f0fda1fa442e920905720e0473f8e6b1c3e0fcc8f7438186364e1215cce5d1c8e382c36383f305710dfe068810d0146027c0d780611b7e04446b442bb807202ac6d78d9d06361b1c15d884b109a22143f8849501a212e40868111013e01846b3421d8446108c18282cd0cd2121433a821f1b46393474b839706361b1c73082bb0e66212c44288c9092a1a0c25c86ba80571cf437c4001805637941d5800082d717dc3d2400b875a309a000c5f70f4e0e040158de5122e0c240008e2d0016388c2d185a51c5211c410e83991c4e05ac9ef82911c72381c1e583ad0ea21e04651416b9b3600ac6f2821d0732389c0ad85f70bf2104c0008381061238b40058e231c5211c4058850d1c6a00f448b82610b4a165c68b81b9033a2b6c20c875102d62b9c402878111a238e41498e06843b38b40058e231c5211c41c085670a1a38d40158de5122e0c240008d9b0b4a165c722821d0ae619a4572837f037100060158de50bee4ed4000437f84c20e040058e2300563794111887b27be0a446ba8e391c0e1dfc3338d2f0e8d087671483810bee087471a850d0f51087672285f70f52002c711802b1bca088c1c0819d1a2e21ec6ba8dbb0282159c2b989290232142c71b40019b36389c1f5800104c238a423183810016388c0158de50446067468b887b05220a7c6ba8e071c720eb4333883f10ce1e041f2400187d6098410e8d9b1c4e056c714846306fe381c1d683e310c62194907862d100e0e0c9708631000209321bfc3eb04c208747138d9b1c52002c711802b1bca0a441498d171c7200bc97087d510d20dfa10ec3eb0056379411b8d9b1c5a17dc2fc84131c4e38a41c085a50b2e008420c8635075a381c14882931a2e06e471c821d033a19ac56e46358056379411b82611c52118c716800b1c46202c316886307ca46c43c0819d1c724f7c68b43eb805637941c085f7122e1e9a1c0c63507d6002c7118e290cc60e0413593bf1c0d0e061f585670cc64cd471a8e290c6a3534716802b1bca168c2d283811b36074c58e85731c8a0e6433c8e26870300ac6f283eb008a0e0233cc72f1c0e0f2c9d94663805637941f580450ace15b44d6800b1c4638a471c82850c6a353471685a30b2e366c0e9878f0f022c8231ac3eb0016388c7168d4d05d200ac6f285a30b2e08dc148829f1c5238e431a8d9b03a6198c1cc8e450f1a1dfc59846639c0e38a42d185a51c4e0f2c1d68b268c6b38e47038e29005637942d185a50b2e0e741cb8e450f1a389c1e5877f075a30ca1f5c00b1c4638b46a682e9005637941f58497846e00821f5cd4d1a2e00b40058e2302360fac2318e2d05d200ac6f285670ada168c2cb8635061e08f471482830cf20e7472284971c721e343bf8dbb147608240bc44978016388c141802b1bca08fc11186630eea108c72084971c0e1a440158de5044615ac2b493688cf3345c0058e231c520a0c7168d4d05d200ac6f285a50b2e366c0dc81d3033a2a2a24bc00b1c46125c907862e892f01640058e23050600ac6f287df10c602041f2819d075a125c6cd46638016388c68392011c82381c3178321238d18d60058e2310520a0c71443eb9c5a35341f58d9b03a6002c71182e9005637941118e2908e202c4187823716320a141358e391c0e1a4433187171c810fae0158de5075717dc9dd421d8b42165c275850909d9002e0158de5043a0c142fb87a91c52002c68b802b1bca08741818d4d005a38b416685a50b2e0e746cd81b903a60674545839904e20a247138e071c724b8490588091aea1fbc0878634843b002c68b802b1bca16942cb83ab073a366c1f58dc11c5a35340e98e290372067410e8a8887d7002c68b802b1bca0eac1ce8d9b005e0984147829d1c0e38a471c80590d0a0fac71a84c30ec21f7c907824d075a0e6471343eb80b200ac6f2839d1b3600bc2b388db09720e643b089731c4d0eae005802b1bca159c2d085971c8a0eac1f58261051e0a747038e291c7219743bf867911b613b428385091c5a38f46a682f5004119e671c86851a2e01640158de51c6a130c35488cf241e09341d68497872e389a1f5c02b1bca013c7228d170b42168c2cb91e3048238d471486751c721e34275877f05120faa1d5ce290016345c6cd802f005637942b385a50b2e06740dc83ab04c20a3c14e8e071c720164342865d0efe125c71a88db097231821d5c00b1a2e06740158de50ace478c71a85731566087613882891c0e179471c400b8056379411185f50536002c43d821d14a6478c33d8514843b002c030802b1bca011414d8137013619e46a5895b1c62366c111887b1a9a38a42fc85f70b461694716841103a608741cc8e2707920eac1f78b42843b00ac10e8de48cf300ac6f2800b00c20a6c09b8abd1b75002e0158de50bee002c1ce86792616294a33cc02b1bca002c1ce821d8bee0c143d4400b9aea38a40158de5008a088c2fc85f50ad215b42d185a51b3619e41668303060a35340628e2d015200d40e9802900aa0194703821d0df20e641e58e27075a056c4aa800b0fda034a37cc5f70f5119e66cd8e290056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c1578341018e0d24015822900120b4c15785a30b2e108c0558e8b1d4e074c15e83991cee1e3475682850efe2cc411b8b20815700ac1148009084602ac0e980d2815708a421180ab01a71cac74740ab815600d408f82d3019e1fc442b80c7004208a421186c9055e0d042b58569061608fc32b86970e5639e470d847104d60c541b2402b80120aec16982af0682031c0158e6701a60084185822308461cac73440d3818e17d4289402b8576367c0048e61062e398c0e982d301560abc1a080c700564c443f68349110a0abc06985071cca092473494051a3e053c6e142499ade108a069c6c9068215ac2b48a15122a0c2c11b823f0846195c5098e690d2e09bc707402b821a04446be8dc303de492a004c2bb00121c5c735400987e200ac16980ab0012034c6d08e7f006a074c1af40d380560fc4004800b046e034c6d78e1f03a60c541358b1281a700ac1f8800905a602ac1c0884d0fe209246cc803503a6034a124c2d300560fc40048471063602ac1c08713109620f4005823d046e0abc2b5856d0d0e09ac317824907c64dcc1d4810d023e01541ca83ed10de36ac1bf93d11b5100261cc82d301560abc2b38e151d2e3a6c736826b056e25047478d2500124cd474443f185a60abc15ec341018e189a015c2bb0056398415e83f105a602ac74b8e6d1be20e04914808287e30e6474d42bd80560894157856b0ad20adc15e8e8f0d220a4c33a80090db2195c74486e523c50af639e83a6856f1c4c74b402b805611c46d084711cfe074c01a82d301560d7a015c2bb00561a4415b8daf0e2636aa15bc317056e0fb415e83f10e2639a215ec56b0ada18ca15bc1d3006a0b4c05582af0bf217dc20e82b710de21c4436887508260e1c18d831923b648243f88d8f057a4c449be8629023608d469c82911c0500ae2fc82bb055e17dc015862d07da104c1c3886f06360c6412f806b1b1d18b618b856b0ada18b418d86339cd636e474f462d83a60b4c05582af0682031c1f88e6b070221343f893110236347c592863106150fc60e98317006a0b4c055856b0ada0e541dc8e9f06bf47a41c0402b85760b4c055856b0ada367c6d7831b07024824429835f072a00ac1dc83f11b490d7e15d8d9f05a60e1c12f825900d609849068d66805702ac1698daf0702212c8ed82bb1b3e0abc2b38da101061c4c6ca8dab07320a4c6d8802b00124cd46d342bb85a602ac15785f90bee0de415d83f308260adc6d0839f06be36bc18d8381109620f41f587131b3236ac34882930c6200aa1afc2bb07e617e406385f7055e0de420982b71b4235bc1d182d301560d041af86830d161a5c6d58d99050a0c541d6937086bf0e0c1a4c30f00410ade16980ab055e0d0406381d316520c2c11b8b17056e0d2c1a493111c12107215bc2d301560adc437884d06be395a15dc2bb04560de41cf43838ad615a496b42bb857637c210fc6db0d92087a15dce6d06f20b4c1578341018e15ac2b485a50b2e088c15d83830c5a0e8c74b867f0d2e195c31886c9037226141878ab88c630a449e3462d86f20c64111856b0ad20e8c74b8d830cfe1a5c9a8865705261b241c2ce8f0e3e3a4a1c1c383062a38521c1ce6d06f2168c2d283cb057638541c183ad05a60abc1a080c7061e30521c1c3ad044615ac2b4867b1d2e1b2432b8683070a20ec8fe8421158218cc1c1815b1b450aee73682d301560c6c1c0884b107a0aec70a83eb84d60eb41d2c68704910e1613583ad04910aee37682bb047e0e143488038870b088c157856b0ad2195c37286d885770aec1698829050a0a0c74793df1a490aee1498038857309bc6fd421f8ad615a4112869704b6195c11d83a50cee37fa10ec6970cad020e01b8277045900e63898e8e805711c42d28597037200ac69c8d09063621ba015c2d302360a0c55686d1033a36ba004c491018e17d4004851480170b4c010400980020b4c0158669090a02ac11185670b4a165c211800904c20a4c11b80390016059c2b981b9158606744c08d391a160c54343838100b6212c1e8883d0491002e149826100020b4c055800b0d8e0e0442780831a12344c1cb87d70e66347a041c2d30156046c041400b846e0a4c00085f90bee168c2d28daf1d2e387c91d8397082639ac1f9800a810725041f184711c2900e66908e7f12823842004c22308460004169802b0cd200e424280ab0cea087c2b3856d057208746908da11cda39fc08d804f072e1b1c1c08e5f10960fcc399885d0fc623241c2868300121aec25c808302f10876015800105a6088c21182b901560aec1bf811b043a0e5c6d18daf08e20f8a10ec02b0446108c00082b905a60aec1bf811b105219a401c8485015617e42fb841307d611c410e43eb8cea088c2b585690b4616941f18e971cd60fcc39983eb0d86195c34883cb1c3e0eb45f543eb87c6087c15e87cd26a6212c18a8d8f1192387c341921c87c70c6c9b6437f800217e42fb8d391a12349418d83970826347c1f98bdc8577088c21182d30cd202ac33a828304d634e46848d1307020e5c348884b1a3e1ae447687330eea1d0a15cc73d0ae6165c2d2816703720b4c055856707460ae40e98317163a2a4415d8d211cfe046c1c088d326210aee2b38283130e09ac1ea8d1307722d1215cc5970b4a06e42b38e6d1a4a26141418ab280570004055822327be) (ReplayFast.packedGroup 6 0x31c3bb800b001211d406940098016002438b8dae8013016c01c82490156056c11688330f96002c00483ed056e034a004c0090002002c02d80ab007209240ad822d0d9a20d43f891c50596029c11581112622034a115c00b0e2e363a110c3210749056e01c800b0e2e380a055c0ab0073002c0ad8039092e056c02d800b0012000401c882905fe08847588eae8443002c02d815b0012000401c882905fe0d0438f8d5680730ba401c8e96843f0bb4749415b818e17d40ad822a84030c841f5415b8012000417f821f0016034e38b8e9680b7002400080d30402056c02d826304d637b2100c05b04c609ac6f6805b04de09ac06385f5045639e2069c05b04d60bb473e82cd00b609b4131826b04c237b49868d2080b7016c06982e91c29034e069805b018e17d42b38221047e236c10085131c3613641438d12847f088406381328443034c004800102b70bfc01040d380b6378413b8e108057089c2b585690055016e02d815b0d2208840698dfa844309dc13d8e7882b7016c13093c702b6343c1418dec82b709dc13c8d20810737c413b8e6c80b7020c318805b1a4a016c1418e6c80b7002400080830372016c1308227018e17d40ad9333044234841428d330457080428a42218ad215b4022937e82b706e41308283050e1be40e982e9006a031c1cc8e5f1cf208840ad93d3040235fc73a80a900ae1e442428ad4840317d42b388db09ae144a0dcc2270ad615a4366867b0cad020e348808305060a1c73c40838d22020c69982851a41020e348863b04c20024000804504820bfc0418eaf050a39f2041c69100163ac202dc05b0d2236ac1428da080b7016c3188d090506368202dc2610ace09246ca82e504f609e46d58d0927a64cd46b38da70152044433693ab046900ae366927a8017002c0158da0801700ac736800b03a611d402d80090002089c1a0845f018e1c0c18984230056092416683ed0372020c115841d040221c2115c2630571020e0418de1045a20cc3e58475083906e634b8383074d020e1309351047d002e04181d3037208ac02d800900020d0406382430626002a121c22708460e9c1c18697047f378413d8e1a84570ba402d8249005635fc3c887ed0403476c9a78dec837300ac02d824905d2002400082270402098c11688350fe206e46bf421f85d20082100c2e90682031c6b687910fda20f41008dfb043b09bc333420188461dda0dcc0a926ad020e0158e6c80b700ac736802b010639c46d0800900020d042b382e903a6119c0dc845f016235fc23e81111e8a016a0dcc2270da6080473c856b0ad208dc11f86570d2e3844137831d1625020e0048001044e1b4c100802b1cf2368473682e903a6020c17f871f1cf9020e36982270ad615a422f81dd164a35fc1ff831f0746384433f821c8057002400086d3044e168c2d2802b0456020c16682e905da117c10081b903ba0b1c1ff8017014e368c7498d831d1e398410f8035050a08840ad8e1507960c7c02e8667075a267c3e941b9801200040158083059a17e42fb81b90732103c0ee42018ad615a434586750cad06e62d185a50012000404182cd05d206e412183cd0682165c23b878b1d363a1423f877d075e328a0dcc3a31c2a07741c386de810700ac00480010da6089c2b5856901061a5c32b823b047e19fc9e18bcf03b9020e015800900021b4c113856b0ad2020c32b823b047e19d41008828810700ac00480010d160af41f680831c2a366470d831703a600d443a87f10f2235c422f82ff055d020e15e868b0d0600ac01082010012000411385690ada0bfc11b823d058200a402a808300c20aec1bf85970b4a06e406385f503a634944c28dc90236281409e85128577165c2d281b90b462c4c544831d130e0ffc1e58b15075a367c0ce8d1e81070fb41bf83850576074c4388875162620f43f8831d049a020c1d483ff06bd0af634582010056002400085a30b4a1c0c0ee82ff046e0d241bf838503a62c4c18f8d8b057a0e641e5835e86ff36ac38f8dac86bf2c5458983ad063e35f21a4ce1b055f1c7c70e420184d60a1470d40839d0a369442d8d868057002400086d3044e0d04063800b059a0e9c189802b07061a0c34b82a504020abc1cf800900020fb41c383ff0692020c6f88d951bc237d40e983af16290d264168833241e1f2c18b83491d0a0aec6d24349863a1b5218bce151b320aee23882b783a61072157c3410012000411386d3074e00ac00580c706260e0c34b8201054a1a0c16682490ada1c0c5c483a9055e020c4168835241e1fc415b90c30f2238540e98d98856f360c6c58471077d0abe6f88d951ada37840e9831f1625002e00480010da6089c1a0839f074e07741c386df0056002c055c2e505d237c2015c56b0ad24ba2005c2a5040220a2004c02b0452002416982af0682031c005834908461ca46d5400b87e2031c15b80ab005608a400482af068215ac2b485670732002c11b823f061e1b2421186570d2e0aec0e982bd1d6a386c1358b1d0ae6141c75142bd8b2e168c3c6828516421dfc4af42bb8b2e168c3c685671d360aec7478e890efe0a1498e42bb8ace236c28384d707090ade015822900120abc1a080c700160c3c21187291cf1092601b80351b29034e1428dec815700ac1148009015636a406984230e5636aa069c0c705a60abc1a083488157)) (q (ReplayFast.packedGroup 6 0x2d9c6788cff0a76070434f44c9899217423afc1bd0fae149667e87b324b233ea0dec52523c2083c1038929037a32e45768bb50a3e337c1f1868999ca1ecc673451f877a148c67341bd8a4a081c10791e10a3e153c27a83e325f6166c25e81bd0c4b1a245e044bd897a2bda0dec92902fe18943af81bd0f66330a0dec1c50f2a11140de475f92521d7c3f38b668c4b20245b4451f8a4a081c01386251e2e14dc28f897127cd147e10789290a3e2b7c57c8af30a461f0228fc5d5004e147c4f093e68a3f05fc2e3860f094e147a312c525041e24a4103883715ee2f0467885490b8e01ec074880d0c4920de292820f1252081c25e85d109921a263d98bc28ba31ecc67945258fae14945df82030fae33f449489ed13d633043d98cfb191e1bd41a987510e6e2f6c3d281f100424d742e88688905327b44f5876b0ed2464c5ed45258fae2bd45b28cc103be084c67e87950a4a33bc2c7d00500424aa46474525988220ac4888827114211143ca817f0de61ec42c78c8f25521fec076802119c6149437580df0ab613c4289480d8e1e132e2a484a70c6e227c45188931002132c39481289013339c3e58c92900f0f5c797480588a611fa0c8c1910fdf49a409547e799ca1f2c64847d78fa61edc5b447d38fae1f9c3f787d2900707fc36547f383fe120a3f7c80312ea1fba3f6c1c311d11f9e3eb88050fa61fb43f988030f9a1d4439b842508a61e9401087e70f263602402c7d30fae1fbe3f788038f7a1edc67f47ef8fde1edc65547ef8fe60fb45ed87510dd622e40f88021242210643f747f38f6e324a3f7c3ed08760ac488b907508c211ec0f7877721fd1fb63db8af882bb156c0ae47e381da3ae23ebc7e30fad1fa629a80268fcf1edc5e147e38f7624023e6c75124ba1f3206bc0d725311f5e3e18cd68fab03340c847d38f6e1ef4662925919fd1f363b692850ea22f6c0f8847f079a17648418b708a7b0c1c1b844c98a7a132220ec09508391f2e2a480e7248e473c30444b787820f0c25b47c98a124ac23a3c74d0f551d0e41b874705ae1d0a3a3c74721ad1ed610484828f230504241478d8b36167434e4777a2420c947fe476f9ec63b140ce8faa8ec31e6c2094747906e0b448634743a2360b3c89d473b8e621cec16b82e320dd1cee82c82d120ad1cc682e9075059e4212296c48d091e14b4013472f804215962b2872f0e620b4417590be8e63432c16f90b28e5f159458082f11ab50bb617680208e4b32745d28bab087e2f1a38fc79b26b91c764b18240887305fc49288a508fe2aac21c471391724d743d347038cda4892363c75b0f55009636387e68027004c01281791add1be62268afc8dab1b546c88b9b08862f1a378c419125d1b9647b86e51f9a0b4c89146e585d20b447d442ed92d60bb437282d312d91b96176911f05d23e92176c2eb05da0b547cd46df863e43a236cc3c307721cec68c46d59b222eaa368c58b0f611b0e020882527811b061618455018207ca35cc04b25a11aa6222880c8d130ac4908910a8cf31ef45e44677803e004407146678f6a2d3a331c5670c0118d633a86b8881b1a449e3840c8c5b18b437890688c5b18b4847826520c118b6134827320b518a61f08aba88cf4224776828921310e360bf85c30719058e333848102c6114c1b5836708ce289c62a91bf153218b45be446786d60d9c3148a3d18aa119a314c48102c6113c1b386290f6646fc5fb462986ce18a40e286350f6607f42918623237e153c60441638cee199c331848106d60d9c31487b302c6315430f8623237e14dc5be8ab518061a245f741638f661bd43108bd30c3e188c8df80a30b3e2ad46018bef00f63bd423e93c318e2466c0f98163188d19de333866306d60d9c51e8677147a1884233c61f237e2adc2338c128cef2fc45bf80e709e6209c3ff91e1180a315460b8ab68cd701ec5bc4669947a1edc51c466786ce4e2c33383670f6e1cdc607466786ce4e2c39b8c128cc70d9c31acbe90f6e11d48df8be48c67482c1e6440d831610348d686be82eb05d40da462f83961042316c7b30c3e119e05186bf08cd18a61b3836b0c5228e42b491bf147518a61b583670f6e28f2313c3051bcd15a63d98a3c8aab1ecc5bf44e18d823b62242c5ff193d11f63238bb688ef2ddc9bc44758f922f9a233cc0500f6250a211c209012206d20c4c18925750e3e1c7873a883b176c2aa43f1889e082424041bd8a5a14bc37680e5037a1ec21f5c4910edd0f8e2ea92fa83b7076c23c43df90fe21221eec91f07410f2616386d7058a073c30043bf85e613821d2c42d12760e9421d844717510e9664d8ba2872b2c541ee8b46870b14e40f8438387062abc1ef8ab487070e0c5f683d917fd0e0e1e883df17dd0e0653b8ce101d22ee21bfc67b060a294c283830511b6478c14e84ec86bf1984140918486930b6416e8df0863b00b471943178262474a189c31318fa1efc64a43138f7a1f0c63f42c18bb2139a15ec05911661314017883885773cdc78983f91e4d0ae6968800d23a50ade0738802855f070c767922e81a7034c783424985024172069c0d321f1090e194833121f908fe18588fd004108ae18685650041056e78f82752279034e14090ac8157153c27a9263255d016e2ee88c4807300e438687251d5500e675b87191d51002e2d185a50791002601c80ab0682) (ReplayFast.packedGroup 6 0x109e2ed84d288371d3c2e740cb817a032a20bc27111a10f4637b917c83471ee457f40ada64e2e740758bba812702b404981a308450f1e37586c6834730840d1435b8c261dc48f8435986d20082108c48d091e1fa20e4c5330845068e056821081ef45648878331202902b605691d701ed02b60d180ad012603dc0e485d524b20d6420b84bd1382270c8ef4359a3ca24a478b85370baa1ee441089f313e21dac3b486e900424bec1ac8cf281ef068c8df85d5015a03da0e4c7b91785068e04981c906b61eec92c81a286b71f4c0e443558b5249fc1148f468393072492c87b9034507263dc8cfc815b024c0e480ad06aa1d743a78f1706b60d8e114928086b74cdc3a787531a590d5628e92590c4224a478b87b919562be46628363084e0f440c0841708f221f44088bd90ab2339a0c8c4b1237502b63dc80930322068c05641918126064405642b18f3e0f1a0e4c7b903910abe63c86f7197d076629780268393024c0e480ad0322068e92a8167093649f499787370042106c3e18afd199233ac65783d1084e171c1ad92610345064630a81cb0f361e8a056c7d319f9024e3dc80ad0322024c1a782b103b24ce42eb8bc9150e326421a882723c24bec450835519d9024e3dc82b108c6064405681d92672024c29b8bc9150e0abc64c41d98f7206440568bc903b22bfa0c8c42d0562188423487b905624784056872f0c0e332c57f8a8719da070c20b81690b7a15dc03d854908de10bc24881910e7a46340104469856202b4310842d0e5e478498084bd00421ee4217caff150e33b40b480cd00f615240c8442da7e20ac21aac53b19f10d463eb83a0869f07040e18bac856302b4108c46319b107660b481d883b70bcc7b940f788c6306c10840ad81ee02b40ed42af83820abc1a741db85621ee441087690ed6147492c842d0ea247940ed89350b622974534893310461ba48c5802107f61e4c7f941db86c6076a158d1bf08c6307410840ad81ee1ee492c851d039218840568516855f03343f340f78f8611a430380f70f721d442318c97178e4964664841706aa497408682af042e059c8f640f788d21ee43a885dd08c627f464b89ff06a203dc54292850f1632bc3b58769085e1ba40108373019a4964664845905623ebc6bd910088d3496423487b90ea21f0c65789ff13fa15bc94281f10bb2163c35886ad259d11a63dc87c315fa3b4c664445b8dae23aa1efc7ef0fd9076e3a8925910424a6c3b581db082e1e9446689cb13923d1a0edc8210ed2188492c851d085a118c22d875103b600845ed8627226d076e41087690ed61d4492e862124b21474216929b1e2e14dc30380cd07be070c3f681db103a1ffc0958075236e059c2348ba706b2153c65444698c0e3b5c1e7897912f611a45bf43df89ee2ebc41181c110322122056c751015a12f40fbc6eb0f5502b639b92590a3a1d4478b853706c6181c01080cd015a2b6465081690b7a15dc0c8849100ea01e403d8bf123ba329a056c02124b21d442ea83630c0e07dc4a5894915c6070c21383df079e1e2c0f880ad156d11a635892ce83ef05a40fb92130ebd07664ce84690382181c0ec881b102216f4479846d24f10d5692c88210ed21dac4ba8cc9150a27f44ff8caf082e03dc3748427178e00848c78ed71556059c43c849f06aa304228bca6914c63b4c50744f7975e463c650449d8a2e144c24e84f68faf49cc1cf47d58a9e3d223e5c5b311b2424a3bcd3930ff91d7e25e87d5004116c6531918f1465163e6648afd19d630dc60841f78b7a07da1aac3550b1d127e2ce85b1093d1cbe1a8836314b514ee29d87e28d3f153c9574689a07242542b9909e8c4b402c91590fe8c133f8482283292085180e186872e8ba31c8489d458f879e11e2292d0f90e3643ea28fc1510a2d132e93f802089931bdc0758636897b106c0104423884612f43dc8cfe897b1efc211c0fb19aa1ecc66b40dd81ba1f6a0bdc5c900f605ea1dec0e71ea107e60738e3a83c305cc21141bd8bf61e9207dc7d701f631544f689eb11961f5c07d8c5503c103ee0de85250c22478492691bf17a6188c4948597097a03ec344807b03f21f3c980850b09fe00840668f731d7a028c2408483080a0a6c97540fb8a4a06f48df80fb097907e65b387b316d103ee29281bd0c46153c29b8bd30b6a493449491bf23c20ef4264851f0f663394678807b0de6132c07280eb01f607e228fcce719fe33cc03d86a12526225c2b887790d9632aa264d1bf0c490ef60de8525249a24a4311854f237e478428f84c9198633c467f85230779147e65c851f19bd14963eb85250ba21f5c57a8b65037a180c5df858f19c620a42ec92828c0727b44f5875111e22f6c30184828b1f33043048cef0b1e24a43e58c8e8b1f33f43ca858e8c1305fc3fd8c8e8ba31f5c0f0c69f19f506f60f081bd0ebe0f8c34441bd83c206f401385d123c2083c1038b5b15da337c4948bb501d2182441387ff0d123c5c29b84e90fcf4c040104689a3c21a222e8c7d7037a0784671869f19f617644f5879b0f9e48dc98c86e10e920e4491c92fc83c317440f0875f040e0f8c31241e18ba213d40de875f041e0f8c97d89290b3646ec07284bd02fe01ec3cd930112fe00840df81e1104e1ffc2a4933c8d3f1ecc67e45d18ba249640de45d18ebe081c31284bd0ebe083c494817f0992))) (q (q (ReplayFast.packedGroup 6 0xc643d582cb09aa327c7a6875b11b6153426b870113011356165831923c63d343d342cb8f560fdc4d183190622089c476836b193e4c0497c87991e9a0b2c00789af2656257c9c6874f2472128c26a84d70f1d26be26c931a935b14d42b048ed80420c641fb88ed06e126ae87d872121ed26a67768f73023a425a1fbc31907ee0fd464f43f786320fdc18c83110dae144a4d2d05d20d60994844496b8dae1c04423845f12d5268e3d5875119b1268684c871b2135267e12187bb8f76024c64087b718f9267684b8721213525667c98f07023a43da18cc31905f21f663e78d7a86331f6406f83190fb31eac4ce87ab06e20c0c3a8895912d21f64134499d8ea24e3243ec87d01262ff43db8c00933701641d78247107e0f9643383e4933301bc641495992b226024cac8b70f1e1764051498b8cea34aa4bdc97b0a4926064bc8980930f3a543848e98930b26147364981a2ee1c248bc4959928637ac4ac497b98461c6c88f8329204125e6387871b22f925ce132915692e33be48a942dba21e455c16d90cc92db296c3de8a5892d71a5429749638652447a4afc95f18a643c24afc95f04ce4f84866495f9df60994795495992b21c2486d90fb04ce3cfa4acd0fd21ba099c7a0495592aa45c438d916e92ab1c8439391769287250c8b9870922e1250e38a872122f9250627a9344919f3c4c1938f3684d3233c134915504ca436249fd0cd04ce43c249dd0dd05b64482448c63b04b5044e79d8ecb02263b5219ad17d21f60cd48b147d391221f4c503431780d60c5a499d177223a0b847e3492b926624aa1dfd17721b20efc7e3465b8cb6198486d493591ca45da18cc147063124ce4998ff7064e3ff2499c333065a43a2498cefb1e7e0b6c789492ba03243d4194911684d309a446748a1914245c2493c92721b23bec14490cc924f249c13e827f1e79249e8aa82811e5524668bc911d0662407a48ad11721a60b6c8b1426984e609a486645bf8b7e3e4a481c25904ae18ec006824092033f2c7c9832b1f3523f612188f7865e256c2d848d19e7a4b1c80f40d391a2034a479d179066e407a179d0211eb20bcc7f648ed82a6076a475c25704b2005c9ce48c98b7e2324179917d066e4082459c8b321f523a644f90fa91cb436416d911c91a3234413482751df5237e7f682db1ff9234e7898f4106623b52468d0d91e7a099c87c45b18b6241aa197c8d1065e43f4193912091a3445c8b2832b21e9233e87c90ad04fe43c2197c335065e43a2464d0dd066e3fb2459cf9305e642b22dfcfcb066e3d62188c3110b7d1d4e23d87528487090c87e90e906623fda121c8b304860cac81148b3a2420cdc7fe48a1a2360b6c86b489fa15a0b6c874446b8f2e2334235489794964ad2449c2152109222e1338f1e910b1c6c89e453b8a763eb243fc117201521f658f8b188f772cf45a087bb167121e654b807b16bd06b60d981ad0b6521d61118227045521c63e280df11bd1d1e11386d30e8d21be34588468143005c00780a081930aac23f80c9090509ee13d826304de436213dd0ad04f643e23aacd1504821d540f8486d859a0b12391c7230f3f1cb48b846df8e461ca48bb43198ea6008218ac6970c6104860908ffd062a3fda090c3190dbd046e090811b1f8904663cf8f3b02323b5242ac2a50d2e4dea3eac855227e1c248a04325808a4ea20cac1950795040e581879d142d01b63ea859b25f501a6081806900d9018e031809b035a120a187c0091aa9045619290fd063e408a088c1151d96044476a42ed861e0bb208ac11502363d62434c74d24721e3c2cd869c90cb027c05185dd12050a1e143826d21f101a6034810284d709ac7954283850643c2431d209000d1dde3bb8f3d050645523bbc287050a3caa18dc77706360c64811427984f23bec14390d884f309ec13c8f3c90b7239413c82631e0d10be8b1842f21350c9619083251fed1d5e26187568f3f048408a901c8593089c3cf82c890ab1c8c429c71722f9213e10d916a90931b2417d884391721e6c1e44837864e20a61d78246904b1b4c40a481d80ae045c079481b983e1a4414b82250cde1b3445e8d271aa20e4e3a68392856348b4327864d0c8a18f436b84550262089c05b8373080a0ac424080e3001a02ea40ac2f925e1203614c93d28ffb01843fe47fb89c61fea0a2c065053201040a293d089f713ec37e48098cf60c1452947fd8272027a3fdc68b053e4a823f7ca13151201ec58d40cf8152043c06747e98a5246e23f1c0411b950dde16683768faf1d7c37986f516751ba63eb86f50dd11f5e67b86f7192d1f4e52b807f146919ae03c866a8f471e7450f80ed142d1e7607380e916751e2e58686a116111d7e5a086f716c50c3618689451bae20523aecf5d1eea15cc7bd4753800a426a0edd09b03b64172397c04128011ba63798c888d8f378c3e546b7a1ba3f2c16c91208d4f2f941a98a388c4f039c48c45cf8d4a3bc22dec6f50de631ea2d8d09d065641d22c7c27b20b915de74086b68a773c7c087900a8a2f1a9c03e828a89fb08dc15244bd801e12f227cc77f2221024e3df809289ef208c0e9924489a74c4c55e44bd89f23a8224fc4f506b64ad224dc07b00fa2ada23cc52d09f911a609792d0877f02a41df435f80620d7a1c7c79d071d10d60968824885f04d4498442d8c0e24aa09fc13f2495) (ReplayFast.packedGroup 6 0x458c416920f257a0ea48ab83ad229e0ffc22c409993020dcc17b82cd104a098438d901f1f8e43640548a7d006e20d43f8809901a1085e4c0855306261d1c341821722ee3f2481090db0cb601748469340842f1c6c80f8fc721b201748468a7c813309847478e91203e3f1c47983bf2132043c8b78219042e3cf404c81870366158429385b30d26211a019c01b00662554638898085630ac41938f9b023a446a158d15f023a3f02019c2cb00660c4414d801b05620d9c010893312f61c6c7e490211e7e043c23642b1859600cc188829b003625ec15f8fc920420ac479f42bf86220a6c38d82c9203e3f1c158c10f1141029e1948f9a8067006c1658033014e0d9c15c89550a522602053c0330166091c00d82cb04c2029c86d895513021424294837322d61584166857e814f0b2c00d80330e3602cc053824786061282053c261126a43644aa89810a1214a443291688067006c1658261006645dc88f90210d0a474441d8883014e447c8bb86852042474441d882f21b62554284916b007e4dd2053c29b1e7e50148b5850912a900ce38d801b05960ac41b3833505360b2402c84a1014e00842318261223a308c8aa86c512aa1b742849169006611b484c847b22c20ebc123883b107e10844418867057e1254982807b229a0fa41cc80f4866b0d9c010871b12690ac6158830306e50b2638d8f3c8563006c165871b04c224d488e901f23d64362125c3990f5503c6199833722ca3a64202401b85960a74078801b06d20084459814720d5006e07882b10496006c16487e91355006e16580f10562092c14e90fb113e0084164801b13550b2607890fb0e1243f2158c2cb01e20a741b3802111661f64474424b85960a840788f071fee015c87d829d04961c8c01082f90e41092e1508f071fee015c14e90ad0062385487d8261113e43a435e80af105a20d490487e510e64f2487e892b0d1626ac0f6906a81e30b2c14e824b062221bc16582c905423cfc14e824b06223f24158802106ce0da407882272136256c19a85530d660c4a078c05904c2408408785af0d1646e428c909b021e02a410c82170332077c07889368b5f40848be833708d90ac6165829d04960b242d782b08d0f04ec84d45af862221bc4a182f382a6426a158c2cd05960a741258311044e0b247e482a11e7e3a4c74a82b1245a1b5c31e86450c9e0bca236c88d14b10bce7498e95112d0ac6166829d0622089c179810f0dae0ac42a9896d0d5a1ac444b42b190de2322125c2cb05420b2479f8059053a436c018915704c2092c010836706d20be488f82b1204211b48b88509003625348be882d0d0e0cac81f446da136256c8b1846d064e29542a58c7c865f458c4ad909a8563436c13091ea84970b2c15082c91e7e0a7486d803122ae3a4c74a8261059a0cbc092804d22d619b4125882d106a483c4448495098245c415887fd223e255c8be432f85920cbc1c5c14721350cbe164902105960a8479f829d21b600c48ab8261065e447c391832908c61d4c1c5432f904a136c8be804d270645ac41d866d105e092a164c2cb05420a74164802106ce0da4384832f062216bc02c872110521fa486e80210fd245641b4836704c206944198867213a256c10c91650332336423683af0eea0fa23f4c68b0fd120a614e831110de250a390c3110e120b2c13087210432085c0cc81df105243747f68f850d1646e4054810f126e1464078c0f10fea1f7a414c1990e120b2c13088cf10de265c08790228e43140482e81a5106a1fc40188fe7219e3dca2d7c86f1e810cbe384872105960b24010836906ce0a8414e826105f216bc4428059106e006c86e9159034a4274416895b241e0cbc414916480370da4345801a906f0164390829d04c2446c8a990d7034a20b4907899d12b620dc8af48859df63cec7a085090a523ce4432c57f0ac116be39082cb04c2219402c899f0d16222c28488850432085c0c388ed127237c486a8fed216e00cc2d787df03d924e602c8031034a20b441a87e503da360c2d7800091db292c0fd48cf80624f6c0d2488584c241d47f3888520b9228652a8093142d222e88d901d21ae22162d7882d0349219677d8ed51e263cec2d78509105a086c79c46b38d5a1ac4338cf47193d14067b9810f1fcd13ee27d8fc5021e407227dc11d022e3d6200dc529004e158400d86b324611266467895b1dd907b610c8217033207b404384b90ac2149c27d42c985960a7416483110e1221bc49c42c9859a0b2c14e87210e120b2424c8825130e3a5c1584499859a22843fe893a85930b2c14e82a10e12219436e82cd04c2221441280b71286084486e814b0a12140401891cb22da414c82588351112125424c84b92302158433885350d1e0b243d3488585960a74150870910ca1c8413082db1142052c39184630ea624ac1c5c9150716266a432c931104a3d023fec14b0a520ae2391c2cd06e5174639185d1227d04860908bd08f0f393c72687fc85970b2c3c386df8dbe221489f478797b60b2c3ea868b25dd1e163c2878710c9098e13190c490cb4a9c432415b82b609bc1368f3c850743b41418f068ffb06b4842426b8ffa09b413547fd9e3e09c4898426384ca098c89847fb90b6222c86244d794a619fc3d544d5808a1fec2718561013e1ff46c643f794a64f7c33f81f0863309c48ab42cb87ee)) (q (ReplayFast.packedGroup 6 0x1a3c135827b09fe14d42b081530e26257c240857f0642101470a8d83066e3a5a190cbe31d3109ee00d82430d9a0bec40a87130dae06a46038511001e128a135c243044e006c366811f05f616bc9a182110a720dba08fc11f09f60a8c9c6411f99b2006c33782430d9a089c17d9343042209ac13d84ff023e0db42f6871303521e6c06088e70ac21abc5e68e171d320cdc6c2427b822614941b6811e84d7006c9dc8242823f257c9c6411b84d6047c89d811b1e75047e08e811f1e3d09ae7d6811b1d95098e36693b9058e02f4088424384864a6c00d826304d61bac9ef426b84864a6c00d86eb04d6090c3568263053a006c01085af08da0c842a9426b88c61ac413d826b0906174409e81210afd1ac6231801b0dd6006c131891704f6090c33d802104820c8402784830ea211fc92e8077236e084a231c01b04c6245c13d82430cf60c1412091e30ea2013c99b80fb08c60dc40a9868888c71d4432d4249808a092213dc24308c64a6a0adc15b04f643b2341c6eb0035118e00d86eb0486006c13193df0b5e118c356867b04461a0a231c46304d621f2346c0930f721f0c5b6465b837a1442236c2230a161a32143c28708d918c6155891688db4504387913c850f1c5c394917884f7056c14342438cb6090c66c863104f6120c09e846c8d1b14b48c946838dc20e4232dc24304c6006c318865b0dd6008419085ec84f7090c13d85ec8cb7006c025830925a10a1e1438f0685073d9c7e185731f9909ae1358282864309ec48082d3064116ce6268afa848716cc12185ec8c4b0c141b945f1860a0dc206fc0df047d11b62f8846c81bf037c3124631824217b2190d0e906424482312c731004114a6312823e8a4b14a429245d18be21742131c263047e006c312c6eb0a1600843a185f18e2a1cb48a045d1a27611b638b917284c7098c236836d08c5140623d84e288db098c00d846306ce11b428085b311ee154e84185530b5e1b843b985a7870a14e44344501848617b401086b704c6006c2d786e108b2090c2f682110ee614e2236c263003611b42d985010a16006c23185b30d5a0d9c29685af0b4d16ce47b85ec88db006c285826304c2006c28685b3048617b400d85af0dc216c412185ed042214e4236854b134d16ce87b90d722e640748b3803f0e0516c6393871522f10d2600083491aa916be3a48b108b4f4cb48c94501855216b493693a084c7098c2d3823f0b5e14042bf45af8b4e098c2bf827b0afe0d4c33445a784c623f42bfcbe50f6e2fa222cc70f086f43647e382d922391086869911705b23f02131c42108b21c5c1314421886e1082271d3f91ee510de4af814d13491086134895f003626942bf845908421c544b844218cde169c21b84e31a3a10848fb868d035915fe70a8df104ca39b229dc7bd25b514a63db87bd150d149e3a690908a4b30fc541426384c643b2280c121025e16c213dd0ed21fe0cac8a041eb84f643b40f5913c89f71fec42d90ec88c7267c47b87ba886f19bc2d3843688b343f486e826522b110de27184ff1359108627192ac875f04bc1d743e98cea0f961968d50877f1e440d24119801a01149d682788037006c08c8697044a25a437e864f24610c6e18d8624875f01ac0f78ddc84f31ddc89e913105123c7a0d2c279218a3c7c140913c823306943ea40838d8e020c72640998232026478f43358a023bb20d2c01b034a4c8c19a411389f6044a196c691275a01c44cc42c98d224bba10ac2152135096e1449156834b006c19a81a506220a3c34b825b003a08943d5867f246109269a4878e848f294c31d8630834b06941c581a50036091c166830321b609241308297052a0d9c8bb8f3f06be00c441a87e51302255449e90210592130c189c50922d50b2602b80870332086484d4249834a091c18190db059a006c19a87051e7e0c4c1d791770a120a043ab916a848f069400d824706e60c4c8bb8371051e0084165869704be0b6c3c0826108c60ea43828f3f12aa14248b5940507ca221a123c01b06e20a5c4c0405b8f0a016a0d2c01b034a0cd4123836d02960eba123c01b04920a3c18182468493006c19a870505920694124836726a24f0c1d785090e36447479e901f124e058c9c6847b253a49c48b0832d0fa50ebe34b825b12821c02124c2c900421c6c4724247848e344400b8890834b0b2400d83350492069449e89548493052c4aa41ed84923bb20d2c01b066a1c1434b82c906ea0dcc130828f059a255438d8e8f21b2447479e901f006206943628057105a20d490487e5086e45840f69098866b0b244c04327a53a22dc12f424984924262164c01b05920c4e14b920b061b25a4380919f1a550b2e00693fe8593006c90582110d22089440b422b859a0dba019c0df0041006e00d80330f8a0bb443a87d50dbe1a2c36986750722194c9184111822214ea064c0b3019100ce5ed801b0dbe00cc4d1801b05960a7c11580b70082120c0a080e3053e0afe52587a7260217dc2f8830c8067006c16582ab003621d416580330cea0afc3ea868b239215340139230857f006c2e84217816e0bf4250409990fe44ea019c2cb0546006e00d8525003600cc4aa8153134100ce00d82cb006602641b389810f9e077204cc03300360b2c4aa898118e226041b982f7059a20941308217013245dc7e4902121b6196c02e83332682) (q (ReplayFast.packedGroup 6 0x17c1128691052e11fc241850b01e2090c06986c90141090e03b9211063500ae00d802b00e2017c00e824304d20dc41828113124e19a2121c01b00be01c401581d9003b19bc9d6801d0dc2091a0ecc1d90a0e49c20ecc5ad0ac21b8427f8edf0a6900ae00d805f00e24a6c1128691052e0a4c35a823f0d9a00ac12180f103b1090e2b086eb0c26030a0f6c305124d056e112908302b648e44ca41a58222245c0d2411580be0a6414b801b00e2090c08f40d38422017c00d866f0d2201c411286e10141020e493938c80e3006c02f80d30106045446e814b028601c40a393b9122e07b4154857e80e31a4433793ad0d76307c038850d0581020e08a801b2772034c48b805f124609ec18d87bb0afe17b41df86910cde4eb46a886bb00de1db42ec80828233163c84c4115822a0a8c10880d300be006c08c8cd910fa420c1b787bb05f60c1437180f7048e246413f81ad835a4372123c2250d221aec2ec85268233045415180d300be006c1b580210232307c9c685ed048e235c45e88eb124e05348334247923203dc144827f11a6091c35b81ad9fda0cc485b4119822a0dac151821100be006c08c82250d9a206c0d486d7018206b208cc05f01a604541b582630036420c010811906920ac4196929a856337cc2148e2e84c7179494d4119822a0dac01082a301a6017c6a88903054d045608c80d310fa336400d82a30f760c6c08a86cd00be4e6413181f10f4203f2131d0830422089434886bb0bb2149c37186cd250a0ac208cc47f0546034c02f801b0dc21bac08c826311d5046623f821100be089400d831b047e17b42bf867b02320904371929b0ea21a446a88f470db10ac611f8241001a4f3414342ab84f24e32154c91904d716c4387917281a709ac154805f052e051c0a580d2855309ac1b4802106da017c14b828f044a006c1518211054e1b3416386d7018233640d6d08303e248e40d6878e854f116435b42a59ffa0b647f642a380be237400d426b8036017c491827b04d64ee418d87bb090605242e8426b8036017c491827b04d617b418d86cd054a1a0c15142a585260a1a135c01b00be248c13d82a50c8a09aa152c01b00be07bc11f86eb054700841628d230f3603f213dc2250d921a5c4b4847d0cad09ae11282110b5e464a0f7c293253507662d7874d0709056e3a681f082430ca42c0411b8a16006a07ec23f0dd6008417283c881a742643939096814f19dc0e840a18cae48e43a492870425017e050801b0d921bf4325864908fa017c05380d281931bac1b940a78ea20e1202fc0d30036028466c80a700be48440ec801b01a63364053805f01424844380852b0d921bf434980c918e217b4292811b08fe120c0f786eb19b2120c2928021068a1e1c10940c9819204b431882a680bf029c66c80d30036028436480fd02b609ac23f848326ee1c0437e85ed0d2a1a4c09093b905fe25ac36b82c7058a15448cf805f080a4b24187878684d7056c05382a501a506b63d0897e81fb029c06980a100360aac364868b10621bea053ccd901a6006c05086c906ce0db401092110e021bf42f685250d2a029c9a18c7101fa202435c89591352126423d82b081fb02840698cd900360d9c01092110e0217b41b685250d921bf434a80a718e24d0c27a86930c9619249bb826b00c210d42888349008e138c0d680bb013a140c26e895301fa084a135c0a101a6006c90882a8814f13d49bb919f0a5e142c0538809066a11ec49588491c2a360c1998e84814f4ddc05380cd06da0d9c154826b10924bdc0ee8d831d1e017c62580e70f1509ae280892a814f3e4c6aa8f591092029a134c2690e5a1c9c89e4269a2761ca48b7424382220266285809883d7006c375837081a7034c94d815b8036484405040d380360284683938d01a607ac33d815b008a1bac12040d3a71a336468386c904860dac38086fd0962154427a852f262e04dc91391e301a5090e9c68d0706e20c1413441d9890604d415540f1891a123c0ec40c38d9a210a050c0a1050e03c4121801b2686084405086cd044e09ac1b688d7018609a49c640f18486006c9a1821101421b3411380c30036090c17d88b90f3606a406086d70d9a205401093430a4a17b42df80cd11ce09ec87e8e9701e2408a13dc6f50ebd09ae121801b2686084405086cd044e3364061d0830185047e9948a6f0f722a1208ac2ff0cf6047a02fc01700bd030e43481f08143006c12186cd044e19bc05082ff04d60b1c01180c30b5e169a061c2430036028406186cd05fe0b1c05e827b0f3617b408a8e4f1c9a0f2213dc2430036028417f88b884d70bfc08fc6cd0e39030e121801b01420bfc33786cd053a1c72050c01b0dd6006c12180a1023e4ee436680211a460b9423f82c701861014162411f823e006c12182a105f64ec413581510e261b5c91b8511266a137c3a786be84d7090c08f801b05f62dca131c44f0589028600d86eb19b2047c00d866f048609ec35686ab0ed6208405081a8823f09ac151801b0dd6090c08f826b09f60c8400d93b90ba2098c0108d230a0e13fc99b82e50d9a120c10482c7001e007c06081790c0211b63d083a685cb37c472682e51aa9098e00d86690dd6098a231c65307210c8613584fb054621f213dc6cd044e16bc1c8426b823e006c33782430d9a089c17d9343042216bc32b85390d56) (ReplayFast.packedGroup 6 0xe743c442478162312c12f81ff1482185c12381d484bf09740588c4b03fe1774082848325062f6c3a887691012379a12ec803016109263db87bd1961091e0d6802083ab1edc0ea412986ce2012058c1290162185c121c73719b102c6094861719b2496404981290162185c00d841904631edc65b41e786a6079a094c617025104e60868138844b0a4c1f440a7816a029a108c04b0ea903261ed80c8819f00b406741efa5f212720f6c40d1aa105ee2a4817a83d709d418e41d984ea0af20adc09302b507563de8cca836708f41d380490615069e11b83670dd6362464f41a18dc20e12094c1d903da006c3de87b703aa04a40d981ef260218142a592b9118e2004461881106a6170c39b8cb119962e1c0c08c13046e0d9c0f58019034e01d409581d3034107be39b8524836707543db87bd0036170c3028021068e10640f7854b03664ae407288c7100235ac03d8079042211440e5879b1dde10442d2845a8423332c5fc837d197907be2928a690ea22f6c92e845103961e6c77785311df904a63db87bd00361814118930308a6064c4028ccb0a4a0d0420c854b18ca4ae498488c71826200409441d58f6e170c30280770bda29743a8930324ba152c23f81d50c160d040d98c7901ca3bba094c0790252039424281fa83db1ef439f88f10406006c3db8ccb0832290463241d983da14ec3db8751253625244a581d9141e4974466854b083603ec2db935f118220640f78737159107be30287ed03662b8c072939e83db1cfc478853a83d708dc1f681c31712059c47180c70dd6217a0f3c361155107665698353141d07566128c6f14ba4c245c38be883671814066854b0c3106b620c801a8183476445c82c5058635ec06085150c7a003c33184a281f313d42a88e9d01f2035a0d2cb0f01262eca09bc43f0ece1e5437a813681a70d7403d854901a5068e49280fa82b70e541e783d31641002668180091a3504e60cc80790fdd04de43583fa826b068c573412d8f662c3a08dcccf0f66333208cc4cd0f5e079a08ac3530dee39ba089c7b315c5042e3dc8b6e81fb260c6e9406780ce46ea07bcd3f26fe065206fc5431e11034e06683de819729ac0498a1c8193066445a83d5194502fe5b78b51088a2c32050c5bd1135020e0418aa4813305fc0e0860702d24854929408395fe1114570407d8a9201ec1b98f2280e322d41c1406b80d601e403e8aee80d729d403f8a0c80c74bd455a405f8936301202dc4c527b20d7a015c02b1f42045c7aa402b821e0474800401d85f6030a00dc05f003a00ac00d8137052a07aa00dc02b00c6016c00e801b26861bac0108373026204ec271406380b60074015805f2416018c041805f00560074905929a80c7016c00e801b00564d0c02f920b00d608941b683670042018c46e82a7062e3774285861324da064c22986e70a5a166c2d084810176127a031c02b06ce008402f805b003a006c9a1920b00d6075412f869b054e49b418b405b80be0074015801b00b60a3c182836e80b70a3c18289030cf60904007891723c601ac1b8813b244e1b2c085402b80be00ac00e801b00e2018c04c921d0c92194403593ad26fa336443e805b253a08fc8e280a1026a056a050d1b50232224a04cd21d0d3201ac9d6824919b1018e90e937d00d6120c09a8abd01421a6434d863b122e01149ea83251ae6018c0d98787277a0c3c746405b825a1f8c112887b00824e0404c818b00b64a7204cc12d0fc622dc12e407180be00ac00e806b275a01c4015827910f901c6038805f003a00ac035801b243a4df49d68699055607c4402878f0f4202fc080407180be00740159351090604f42e8402b80be007401580710522028466c40718056336404c805f003a01ac0648ddd00e2201470c40c9803a0264097801b277201c406f40998056336400e805f003601c411f91c500d60ed40d340718036017c14988dd050d00ae02f807101320a6400d802b050d028623f80cb09060ebc11f409980be01c414c801d027209a2038c01d00e2386402f8253055a006c8418225242214a436691c50722118c1c9407183de017a00ec05f003a026414a8705042201949d6865100362024038837105f6056c9c685ed035a246413f80f68133017c00e806501324f1c9d68697050d026604c8cd9003a017c23f82a30522026400d85ed06361b349dc885907421e8437585ef01f9026602f801d00ca01c400d8099278e19449d6864902b5026602f801d05324a6a015c06505320c9c0f88291044a1b2434b88550e9a3c8400a809c803b0074038805f003600ac1648525013214f400d8071003a00ac02f82c90a4a06949c6409982220dc40f6938c8057007402f801b0056026414b88dd0a164ee415485ec813300ac151801b27720074038831b013225b2015c071003600ac064805f00560a3c14b8071044a006c1b38021054608440508113066a234423d84ff0a0e034c45e81a90f3648dc06088e712fe103c2b08735095a464a069c70f0d6d028600e80710a4900ae00e80710222149200ec07100be006c00e802b06ea248c3dd811f04f604449dc831a80570074038801b0056028418383728143028400e811504d1028608d802a803b01c400d802b014214f400d805f0056028400e850b04d10286015807100be006c05081d911ba16c4135916e8143006c84193b900e2))))) (q (q (q (ReplayFast.packedGroup 6 0x46ac1ed41e78226110412341e38246315498081df056e07040be847f084a078c0f3819b04be0ab43ad80fb04a716ec12942ad8b721dec25242538382078c08982470dd61eac3d3873d0bf6094a12fd1310f0244f2129c607245e208c8d585750922094c29b850e8337478435f417d82464c041588325054617240f4817d07c2069c2b4417d957605f40524127824631540ef93010906058c240819b17a6188c30f8df70682109407d85b50a6e1afc05182b70c520a8c23385e1024e091c129c1c10c0e039c91784f71c75049e3d9830e82474c040ef83e7042649f43de84bb04f603ec30385bb0a4a006c0bb85ed1b22039c9178823104e46ac3ff825f04a60d041b3847b271a0cb40c581230e7a1dec3be87ab202e45746ed86328247181c2dd85790aea059c0e981270246130403a91af064d094e109927d01f616ec0bb93010f7a11fc23086eb24fa03ec13d860704be006c98087ab0e7a1d642bc816703a60f4c1f483eb04a61a5c156891c87d71eac3ac867087d3149427e938d055a22a424343d383160f4c32287710d224e6c4a243d38aee0f4a1f3c27b0382149400d81df26024ef4241816309020d041b3842508c217b40f180e7055610c493e818b1046209c07d91ab0ffe16ec30381050af21cf42f0877d0f56119435f8dc50bb62afa082c16703a60412196c27b0bda07c44b3832d13210a8e2928c5505450f761248cac83d311141ee41c588862c340e281e903f90ade18b82b10f660ada1efc7b3146507a60e281e90a462d748d08b60871b0c141e7429385260e3215bc2b716450f7652e844114d10f6e0d181f687ab3d1c92742ad855a1a9a1e9c3e70c6a0e9a1e7cb111bcd068e39e875b03450d5611b89fb1bce18fc3238354877f288c0588a82876b28940288a84875f258427943a384c20f5403f824501463c1445d93c326fa38fa0d9c0fb252a08dc1b383a706fa4c541ee8ef3036637bc42f43958d5a4c3a1c9c8db0a1e0c247504335811e12ba149c33514561124149438d94c628cc2238a5c86fb0e9c0b083a086e7181c0b489252466164c452436f927e3caa1b4c3e107aa298215bcb41161e2dbc15b8b5286c3392c72487ca86bf3bac81b931324cd0d2e1a5844908962e6a1a5ce05178d058e0b18482866b112c149432d8382201a193c7b319d507c60f89396864b29a43d98a668643075419041b78f0623ec42281b683c705fc686919703c50c8e2e78cba864312ec663431d8f662bc20bec16702fa03ea18dc30716a10c5e6178a94861f09840518a6912361a8c778430b99961edc66343078f662d4a17fcb530cce2d4216cc445087e2c12164c2c5166a110c5a442c5858a10ec2248b52858b2cdc21f8b4085832a4c3db8a96857b1be455142b1944a1ecc51142ad869a0d8452c42ab8a7616ca154cb210f662c8a153cab50f662ada151c7b3141d0a665088a19142e289450f87a30a8109662b48a3a80df096412b83230d324c4c03791c0852729442268a2c850f303c0288b2084f709a45b787b716d509a63de87b316d9098e3d98aa6848f1ecc569417792ba248a0b2c923027a091a028c0b100a2098c0f8816501f616dc30286170a964d7c45f88c1155646ac0bb824909e617b2131c05103aa098c07d816500a2185c0d680210c2e17b49178823155646ac45f935f0a6e1bac64f87ab0bf61cf41f5850e84c7014405881f18f6e19e20ded28703e2233491c4051a4b202c40288751253625d41b1882104d22334230876908fe4c7c1318de680a3185c0588165021a084c3a8929b17b609ec24081bd2422118494289070b3617640b0891f1de6359402885350ac21442134c97508c209a213dc75125362f6c1d38483053a17c2131c2630b0909a62ee875125362f6c94183a7074611fc4668769060a178a0dbc3d70696091428b416584d2185c0b2852482ef0e1c227921723e60d448fa847e82cb09a40db80fb0b6e1edc0bb81e1041205941f88481090610941a0836d0492185c9c685ed048a02c43de8679140207049358f33104e14dc38a853f0a8a214419f8cf919da039423c830d083905de058867903821ef457f8c99001609249358823235605dc492427584821d64944400b870e113c6fe91f3076a002c00e87ce84d7011402183a684d349640db425f8452088c1a841b7836e075407d85b70c2e1edc4e489cb25362f6c3a881bd0b5e497c134825f11962b8a12fc0b1175e097c6508f3318f109a629b853f0a8a32fc2558cbc84bf1d440588baf118a1f342ec8425197a15141c641b78c2e06b401080fb0c2e1edc3de81b70e6e14941b5938f0a7610e439e81f6836f02c439b8bc8816306dc058861719b106de92c81b684bb132464041b7836e02c43db8093196d091e324864f0dfa14b2121c75106c506de05886170036466430b80b10485041645481b4816302c462581ff030e185c123810d036e09ec1b386c10042006c066841903aa04141fb86c325d506de135807704be091c086825d016207fc0c386150c2e06dc07d8275278a09ec1b88163050e0c0c124801b048a098c1348f6c850f18b40cf8dc51b6609946db427b8fe602c213ac10d189607fc0c381b5235a059c35f87f306e2058c131862d04b2191c6f3854b0cf9067e0cf86be84d702c40ff8480833f067c0c6842684d3074c819424784be185c123852484c7) (ReplayFast.packedGroup 6 0x7409440db8006008416e82ef217a37ec061409581b6014435286a319d102463da81430412000c010809109ae048a048c1e50f6a02540a88091028649f475041e58f6a202410481430006008436b80a483c7050c28f40db84c2036c3528b5c83b70bc417a8f8283ab09f478c41c986060a3c68841c7a1820bbc7d341238246076a0e2c4c303d506de14b83e48367000c6bd41a7890a00820d0c63b2549067e00a82270765065617790bc81e3005406a80030ea24a6c5ed83630b5e19bc92c81a11bce23bc3778240804f00543d590830baa4242011c4510c5d005601380150c9e194c32a80230c9219041c88913032a153c37580e30c46052409780f0832b009c245848f26c1061e285861c830349f4028417d97be024c589416391b20f2a06ac0d50c2e058c028897504f5058e93e80d4825b0b7c7f5412382460bc41778f7882473dac17a906281ab002c00180210c2e15bc00d812301aa4cbc3e692850ea22f6c94d80fb0026165c2cc85d911720b044b2812d11b64f7c1128dcf072e058c0be935b042105f637281650ede05de1688f610ae63e7a0b2c2e905ba41142b9910282c7000c9ef847b0bd21d7416e9073206a0674773412d800600841be83a71de608fc23d93f925d5035609180d482533dfc7cc827f1f45048e00580030042185c02881ad265e0752060d35d0181041605e86d723661802081c2e70fd61592072c675021102969fc92eb09c5017e02f8a3c81170b241628b4280071cdc082810301ca022c001938f15f60dac23f84251482080c0be8bc48117000c1b5847f084a2904101938f020a040c07280a50246002c0f882ab02ca12ec0e08c2b0146208c211918b0eb62f5c1b185a90f26022a091c00306d611fc2128a4104064e3c082810303e20aac09180a303910296001836b08fe10945208203271e041408181f1055617b49c685c901460d3435183e10846029489981670fa21afa051c4390efa2aea045c2370116028a091c00306d6290423f820308c1041639b810301ca09a45b541038006083c52040e581ca1cdc06a40e5878e014206ac61704f502c616c8b49087a2c3a051c37907120ff406a8e2a80071cdc001408391ea3d0a037c1030f3a03ac5854003800631540919301277a020c8fd82070b2e16742cf85cb0ba6120c0b184810c461b2c6fb84d101f6004c051806b00ee067c3a58759016203940b48eeb1de23b6c139806f1dc903965a383a316b902c656b8aff128e2bbc12283d50dea1a947a786971e15020e1e393010246000c62a80e5025202c4082847b06ce03ec37587ab0e7a1d648f080ab01461afc08380ad0106409c38d902881071afc041847702e201e427040e582464c041928a3103d20392082c3c70dd6000c62a8013260211fc23080b102ee4ef43d587a7057e1d647a3823d07321dc4082412996a22dbc18b81c5167d04162fd85f723c202ac1c988db0c363d3425b80d9032903960018c5502460ac4518817d141902c60018c5502464c0424181630902187c7068df700d6028c35f8eeb1de209cc13f8ee51dc60ee417b88ff0645000e0919301020a0efc13d80b11a02331c3ca85ed0dea000c22186cb02524e340ff82ab00f207dc39e875b06e603ea001c123020a09ec0588d010bda1bd49808cc70f2a0f7421f8767000607fc15580e50f62229c0d140e59a020f743b38cc7087e1e5437a87b1121621841aa84332719000e091810504f602c468087672602331c21f87950036120c0b184810682000c12286f50f622424485890d235621844288433067e0cec15580e507e649f40c383b701f607cc2c68607038e292c91e83050e96311c1a8410582464c049de812d0a4a09ec0f885ed02ee0d3c30780e7020a084c93e818b01f601442b186071a0227d44fc8cc713ee1b543ca81fd0bd6148c37a8353113220ac8d58cf50dd6327c242833d09e224443d585f7056a0acc3d8873d0eb24ad41ad84890b161d943b185db0c7215d42498ce8820b07c429285ed01ce4c04091827b069e006c2418481068210940f28823104e20ac8d587ff122207dc39e875b034603ec02882ab0c0e340466381050af21e5437a86d0825b048c980827b03e20f741858e0d042649f40288d010f2a10ac37a85ec824f289c50984391409048e98081a7024e315498093bd024647ec10385970b3a167c2e585d30906058c24086cb0c46134407d8077025a067c39e81b3030215ec0db831c8367181c151898d06d205a43518c2c833f0e343d5412d81460ac4617813901b60f847984123824e3154091812d07be098c0cf855483030d0403c83e10b924c0416680fb03ce181c0b484a9101e204c8d58845034615e421687ab0ef61d0417d830505160a341e78351074e00fc11a83a9123e20b4135920f24123cac1278f10824f09ec09382ab024607c4058930103c604a411b899103020f640d9875b079d079e07d816906be11ec79684d32099078e13d938d024e0aac292819f833e0f1c07d419f82d2097c2544127824607c413d80b1277a07fc0c3848302c612043658df7000626441eb8245024e1a8c847412783da38440cf4123a602069c0918c5503be4c0415b8127054e11dc0becc2b048e208a093c12318aa4c040ef82b702fa049c0f1834108f60ab40f3819b03ee1d6c07d825322a21e048b042ad82fe343412fc80f048f)) (q (ReplayFast.packedGroup 6 0x9c6166871c84d70b343894269859a1282131c2cd0791097e166843484b340140104257859a19da129c2cd1af509461668468849f0b3415c4249859a2542092c2cd0249091e1668a52848b0b349ae4241859a115211ec2cd0dad08de16688b8846b0b349ef4211859a34520eec2cd03b90826166845e84070b3496841d1859a48b20d4c2cd23c50616184802082ef0c14010413985fa0082093c30300410386070802082270bdc010411185f20082080c2cd0829036606c802081c70b3412040bf859a0b0a048c2cd058d01ae22791f280570b2c071815d016e104200ec42514bd0046000801105a20b3c6f840119c9a0b5c6f4400d87ba09244c84009800601ac33f8d1127aa0e7400480110122003423d8f711d7a06747ae400d80560034035875107320072048c02b001a01ac3a88399003a000c035867f001211ec3a893d5073a06d4155802b80220024001806b0cfe34449ea8751073a3154015847b1ee23af47ae861f0d7e06740488f76805731540158011001a000c035875b01f619fc68893d50ea20e641ce873d004212042058207017e0c5c20c8112817f04047638ec31d763b341f98169060e02fa080d3f3000600848f0810108320c940b8866a820304e4158402b80220034004800300d619fc68893d50ea20e641ce801b1ee63e6c7dc8fbb1ece3b2c62a847b033a102c7e083f9022500460068009000601ac33f93d50ea20e74010802b00363154008847b0c3e3bb481c90890d7e067404892e480233154001806b0eb603ec33f93d50ea20e6439e802108164fcc0088101019a0c9449782a314190406205831b05620c5c03c82ba80570034004800300d61d441cc839d00420b740158101083203340e9903508f6083c2058324820304040158c5500d61d449f98317055201e415841018056000c01082dd001a0024035867f27aa1d441cc839d1dce3c4476e8f0f08f6081c0e98f15081602fc1f7878102ee3c62015c00300420b74006800900d619fc9ea875107320e740158ee71dba3c3c23d81d31e2a102c1f782fe8057000c01082dd001a0024035875107320e74080802b1ede40d2080c00300420b74006806b0cfe4f543a8839d020206d481a907303a62a545498a8907ae03545464101801a00240358751073200ae23d801d881607e2008c2a9019a0962006c00300d619fc120800f001a06a43e7400d80061172004c01d090601ac3a88009040e07e2004c01d000601ac33f82410022003c0e880211a22061412887a1090611fc3ad80fb001a4f543a8839d0e7a07e4230820d27e6066c0808111024e121c9c891e111ce002415884190649002624383c3078218441ab802b0c3612dc1b0800905123952093c003004211d415482a7024e0d14066876e822309e4088812683f3000c0ed8020830b0074001806b0cfe344422e82ec803b00743e7402b822200ac16e8fb31d8a045c7ab402b80563c3200ec003004201ac33f8241001e11fc0d4875b0ea20e643b0839d0a42240c228848301f6004400693d50e7a007410693f3032e04040c2848705520a9c093847502d20d1430441858be617e435f85d318d10076001806b0eb61d441cc867f0482003c23f81a90ec217f40df80211a22114421280fb0e7a478c13d938d03e217b421c834305560074288852502cb14dc06681f880d7000c8f180210f5619ec48b824111de003c0278587030a11fc07d816507fe0942031c06b00c5044e0898ae0830b48dc00187ab0cf600848f189170482013c00782510b0e03ec0c2865b02a60dc20ffccc708322daa0fed1570efe45da0c2c6890eba0b7483b90350ae642020b2c6e502ca34ec14182d3208e15cc88c41778d7e4784190416582ca05dc0c240238f36008a0c0c725030202c417f41f7a306449416f916083e7483c43141ed8da6025200ac0151fc907ae00a8ff281ff005407f41bd802a06f207cc01501f103de00a80f683d3005423541e7802a4f920f2c0152471078600a838483ab005496741bb802a39ea0bac01527cd057600a87da825300547a340dd802a1d3206dc0151209030600a9192812b005432b4029802a00a2048cab115de1a9455a405584122e6400ec055002a007462a897d11964e3202ac01524fa315400e8051129e232c3de8286803b024400e82090bba310c941401d812208240ba87b506020754001802118aa006c00e805502ba1f3c04a80c102450156104809118aa078401281b502de1ed418081d504c21afc3218d512116035c094401d8412024401287b50602000c061801c804b165c2d281ba803b00541048091036a31540018021003609ec20c8321246e0e6c1308761003a1afc321908b01b900763708209012231540f0801b02ea1ed418081d504c2000c010810d02ba025477f80db1dbe095c9be801d00aa00920f0c0030042419c0edc27b035a0c820eac1e10006098413a4129825207549f08efb04ca3c1a0eac0030042075413e82711efa0bd416e90b10186429a0eac0030042075417782f505ba3c040618ef683ab3afc1328ec08253000c010836f03b607540948ec881af005406b41d5800600840ed81291f06099c7c841298006008417782dd21a2030c85a40258296009416b81292225009685e8ff121ca0094870412985ae0752091c12321c60b5c895412385e20b7c85e401d9f8e3e2c6ae8d5f05ae) (ReplayFast.packedGroup 6 0x165c2d1878f0b2e061c0fc4005805600f44bb867b039205dc2fc85a30b4a05ac1cc83cb08e601140028a8108ae0e946e6404592ee20241d59087039900f62b3803911b617d4288803d00a625dc0bb81530e4500f6029802b12ee159c01c88db0bea14440a98065040e153c0838809044600241478239008a00f2032c0530ace00e446d85f512ee0eac2fc851102a611ec404908702ee088c2b685a5042615840fd80ff04724c92029c02b12ee05dc2cb8bd3003631cc181402b805625dc02988090756421c2cb8bd3003635146c98d0b1b8a074c0ce82c080a700ac4bb8809075605dc33d85670072236c11185f90bee012c0e48125054e02dc2098399059900ae4bb8177044617dc029804b028e00ac23d872280a725dc0bb85670072236c2fc85f70bea14440a9872308f648dc1cc840e807b17e42fa803c808b0a3c14e81770b42168c0dc81dd0d3900f606282a68073014c032803d0d0215ac0d48185053a011403e82350072084472c403985d600e2032c5f70b81014e0ad803d00a6088c2fc85f70bea15b42d085a30b4a165c10f84ed011e000c2d581eb0a2621ec09c801501b200040328335011a0e741cc8751082603dc0388e6d1b42397c0908e48811f16842cb84ed007a014c34082230ad615b42d181a9048e025c0478291008a067c10b80c9233e086404a421f807a141c4bb41eb8ace17d42d0859706fe049c28941858b42159c2cb803d06fe06a402286af0371056e2fb84cb007a06142b582230bee06a435781ea808b00040ad850d008906160c2821e812f16842cb855b012d0616111803d0ace06a42b585f70b42168c2cb87a901820dfc2868507008a13b4000829105121a7201cc03d03520d040298681044615ac2b6859702b606146b08509016e00a419a807d0071087e2fb84ca842300f40d486db00a61a04111856b0ada165c0ad81851a9e142405b8e5300520cd403e870b1cb906160c2821f1c99061617482f51cb1048600185a10b4616942cb83f3030a362c0908d34830b0fcc001890f1096217441e880b030a048410e8e10830b39e41d68e1a824311c41428bf2807b00f4090854d0ab617d42d085a30b2e061428a867b042213ac4048279008a0a4400081b904331c0434e421184220a740048376842319ec022800103721b343578270830b00f4090855b0a160614108829d043108d67498e4d0e1a3a5a0c2c1210a1600f42ad85a10b2e13ac0c28219842e056a0c2c5f7011338043d44045808a35541688d4e808b0b741698e4c807b17d411a82230ada169400a803d011a46bc0c285f726a900f609c8001030a000c09085590ab612e42b3856d04323bcc01e8dd91ba2364c6858665005e125444488e1051900f610c8dd10446159c2b68045053e05e46ea8d930cbe00f424a8881241202241638185042e049c43d8dd9000236fc2f38d68858f17d411ac5ab0a2902260028088824317d42d085970a1e144427384e5046a0612065c0fb15ca024c54840898ace16842cb8d451b920bd416e82e91bb200046df867b06fe02249a18d0b1ad2043c065829d06ed032e6858dd10b42165c6ea84eb0986032a002c2c70096085c00282030002143433d8d691ba237241688dbf0bd220240e48dd51a1604846db42c785ee0b1c9dc8000858f0b1c6e442f785ee001610b80051bb10c2e16b8d48860f0c2c85c82ef060d0b8e17182e4861f0afc1778fea8617108416e83068613412416e904e860f10847ce82d71f0d0c161a289d285c7353c1718d48838f1adc0e382dd05ae3e3a181c00105ba351217ec7430e4e441a17dc77125b21a72162c2c521310be6553844315390bde6ec8db305e23722173d0231fea0b5c80342db83a61f5a16cc2dd225213e489242d5800a36f2167c30101850b366e88d930ae6377a165d079212e0b5c82f42bb857645da153c5a50b4215b415340738b36167c03942b7856e2452096cd5311be0bc409642c99dee0b7c780412d825a354a152c2a5057d0b1e16b8db2858b4b9483d8f7705ae245c83042bb85763e8c17a912a85770b7c16e8fd4832b10dc0ca82dd05750b0e897917d05ae439a075c627177a03ac5cf42bf9eaa3d4c16b8f5885770b5c7c542b9856a000a05fc23d080a02fa091c123126909161228fd90efa3ef2122c77b0b2903d607a91550ef6456a05fc23d048a13bc05f4195832a3e8a15bc2b705be0b5c86f42b7a1720bc489341b5808201240da42538006094c9dc87ce856b04143d3406f821a01ba159c3a9069501f6113807c845308a439a8094853f0a7c26a40ed82521e9a056c0ad14f228c40768a5a834b2d643be92b127e2108c4c981a483df4ac4211415b8002056c16882df1cb1056e72682d51d25032611386450c9a1b340f740718706056c03880c915cd0ab6666809316b90aa65508acd15390a9e039802883db462413440fd85b603f485a82f1222903f616b82df21a102760ae841280fb1a2c0f6406786ba12e4086819909ea153c03e806701fa0272033c06100cd037e06f87f91556227447c42a381260d92080c10119662d52146c66523fd00ae166802a820b0b3438f4103859a0412010c2cd0205005600a80208007000c010428b859a1cba03ec2cd00f90a26166896a850f0b349964283859a0b2a061c2cd018509e616693d4814f0b340534275859a1ff2139c2cd2395))) (q (q (ReplayFast.packedGroup 6 0x408410e88410fee1f94137831f00ba043403a909b022a3f240ab80a9126e03bc0cc81df0aba03c208ac14902171cac8b8410182021a1c084c79f227d040609e909a81ff053484d40f1842a00e600d93f301e200e400d80ff14ba45dc080870107a229ea078c01b27e6000c1ae913f01e2478462a828b1e7e017c13080ff22ee0a7414b90db21f600c40808701049e45f48108715244a45c433683128203478403683e312d2042207fc9790e4e1c042a7917081e3000c1ae913f1f9203c407f8f3f0536002207fc003019a006c1ae913f023a043c84d917120420834103847b027e458c8be87af23c221e2078c2b9062102de066830480c70e74031823f00ee348c06140638f420e740318273016e02d44c780112445018e3d0839d2772263c008922302be018c02a93390065018e5eb8ef280bf31548f0805f00c603c40c34063a3c2017c5ed806281e31754031c7b318aa47840314029808202cc01440e982860dda02dc03100b50386285862281bf065c7104021804249043e240dd872a037204ac71b0e120252015c02b0769036e37085af0ea20782017d15720a2453c87d8f3f082e00bc02c816c811302247fd82dd2015032e06d80df05a2032a06fd011201a15cc7f040db9ffe40242b98fde81b30be454f40538cbe014a069cf651ec23da41d88f5e813300140f640959fae0b84896407b80b220e4a03406780f6019c0788b4e80f70bfc033c00327e6286c1ae831b237e47841f18207041a2d2c5a68b07151e05fc03d80de80a7130c43b40338d1a014c3db803316b1014e5aa8033802a1d44013809300361eac3d285ab0f3610641188100804f00543a880330446009a019c0150baa4a143a89237079d00760e3870f0329005600a8033026a00740498cdd19b20254063806700a603342d591e10d3e046c0698cd080cf0254063801519b20074049806719a2155c30e859b2562188c2af806d0d3e096491391bb0412236c09d921105f9019e00a8033026a00740498cd90abe046c2e38cdd0c1a129c60d93f10b962ec4211817f0382158c033873d124a229455588af0f5a486204ac015006604d466c801d0126337404c8423256203642ae809481b3336400e80150126337401981350132108c95880d90a9e334206cc033003a336400a8093026a478408d80d3822a31fa04cc09923c20ab204cc1690c0e019c39e8925115622b444a87ff0ae2207c04c80530a9201ec46a812b0e52164204cc09327e22ec40e081d680cf181c04987a50f561e6c2d58cb508321aa45d893f101a60252019c01d012633642eb861d0a6e005466e933900a618845d891e125f6046c66886f301d2046431b87f9114613a441587e70f8232d200ec01502162d5c00ac7b30eea33643df80150d42478466740158f661efc00e877519b218444eb87e70b8216ac0d391e1196e17dc3cb87990f56046c04c80d90066038453980a119a6019c57485d70c422ecc5cb8ca50316063c0dd8759002a036c3b88163096a0eea050d1e1251e153c95892cc80cf1efc3d9817b00ce223a04cc7750f7e33648f0811b0b8a00742d587b30b821a7c7a683f519a6124429b855d094e131c44787b30f7e29cc033c89d04b9007607f873d0eea33643df87b316b2019c04a93390aba306c9f88ae925622ecc66b817f013224942e68419114a329465b8aab070e007496940678f661efc5ac877519b2478408d85c5019a0d742a4806715d2175c31092fb1766334c0508e5a80cf15241ae80cd00ce01ec095877919a5047e49291a7254503fe08f80ff0efa1ecc3df877519b21e943cd8cb70f56142c0c391e12562175c08d8b5919ae2ba40e184190c0e02640b4929100f629ca08fc7b30f7e1dd466c87a50f3632dc5ac8419023e02542ae809903dd047e0668fcd0efa3eea04ccb590eea4934102820b0aba2ecc57481a5013103fe3d987bf0f4a1e6c65b89d7099e1eac8bd81e92302142c38a917481ef0c1c210407f8446089c3014079825203043d3405f80be01fc53b807915e1032e812901b0ae63f8a04bc2c3012e0b7c17890c0819324c416482f105ae3c6a03fc05f093601fc03840c5896a351a04bc93b058502560298a72811f40bc80f82df20050236154807081133d5c7ac82d11ea901de17182e505d20bbc6f4407180a6283a032c751079d00a6030802880a700e408f8039007a1ee44908174807b00e43dc87b314e100e63db87b30072288c0228a2080731ecc3db8003007a2a0c0d69259007100f601e8045848605d201ecc2112521ecc0158003141a011491e9237064a10643548a31040e1b2c8fd8a610b3e04dc01e40458f6600ac5068c210e7a068c4528aab008a0c94005919114c24b54518404592521bc4001403d80ee07d201cc7b714c900ae62a85250bba1edc62a892d03cd0096107801a800b159c00280fb0bee00ac01e8089005617dc0129355210d009601e8025028e049c2f4804b1312011401c82df09b6000201cc03d131217a401580050ace00e446d8ea51cfa3abc69b8dad098606745764045800a159c01c88db1d1234944c28e8f09862bb2012c02b0ace00e446d85f50a1e009401e85670ada052c779803d024e012c0158005004a159c06584db05a900f62b3803911b604cc015c02b0b2e189491f8597083d00ae66c85a30b2e4a0a002c977005600f42f4850b000a) (ReplayFast.packedGroup 6 0x1e9401fc75103f100ee2b78015004a001c01b850d0dce1b842ff87a106fa0d8c1d381d5009200ec779921f007e167c101821308a607ea01fc0d7025e050412a807280770d8c0de81f8806f141462a93f31842081c0c38257014e25fc779846c800f005401286030f4e11ec0a3879b0f560adc1418257006e01240268b89234a03540038275012e1ebc01d820701424d9a01dccc9035a2db201bc0250c06051c12b801508f60adc3d587a70f3617fc5ed8125000e2e240108c551a0a0602003c025025a180c0a38287002a1eac3d3879903761e6c23d8bdb01aa00dc62a91e1040e028414580c900be098405687010f66025c15787d70e12106400340378ee20adc07e879b003607fc3c081230d220f340c986d4806b0e9c0de8ef2802b00543a89259006614741e740318e021e32017c2bf054a0b74187402d89ea4b7a000c00106920b741854029814a009600186cf002900863ad8178803300141674007800e009486d86ed003200b4088882d223e07cc87d920b0069006601c80190e45001e01290db22ae001c13b827f04ca44fc8bb920b21f5001e012802f1e7e455c03090db003200a4828803b000e177c01b93a5006208cc8bf866d22d6137c99a8047013e15f41508020806f00bc79f8025101a43ec86d882d241e1f1c2174007a1b600a4828803b005e3cfc37687070c0600e400c8007054220b41bb80308053455c012802f1e7e018486d8019008600fc8bb8029105a00dc30180390542027c1bb84df109d00de0178f3f00860094030880d033e43ec0ac8161229e0eb4020913f044220ec01b91fd0c5501060308043033e0064150816f013500a601f9177005e3cfc021802500c2483c003880d033e43ec0219157004a0064014839b229e05bc1008dcb054244fa003d209241e009400c911f0c0600e490582a121f60ddc003402980c20d8c1be8028807f1c448b84037a1b608bc119803704be3f22014c19f00520c42018c22d21b500be01290db00ea00c4017913f007e177c90590fb22ae257c11690db004a20b490787c7065d00fe8b8802f227e177c01f8e95004a3a4c12086ed003202f411e84b30396040a01fd0db004a482c87d82670062447c18880b300820cac9ca88410fca0164043854901010096012803e8083455c00c819d04e6414201fc717227d00be38c9170805b086c1894025805a408486d8019005e3cfc02080250222447c439884b23b620f438a9171009e43ec0a28d7722ee13648ab866122d609fc01f9184809f25cc9c140258dda00bc79f8039005a03a401282a10e0d00960178f3f005a408486d80390a1203a48b58261052a00fc3368024805f00b481090db003200c401c802f06ee0984029804f0a1245dc8b59405111220d49ba4053a0421bb400c91712566045c28d8a6d0126287a017c111223e02bc1988873109621348ed87f7005e086c8b5850922e2146c40e404f84c20a5c28490fb0e0645aa016d0211f921f14016804f1e7e00e40878019264243ec19b88a0809f1f140168019054200e41ba402d8e1e45da012d22521f5006603e80252136054c38380f31e7e426c03e802d004a45dc00c90db0202408402b810d02a645c402d808505120c42016c02522ee006486d807d050203ba012c01921b600b479f8025005f09f48ab4025804a01f40808085003200b479f867322d619647e490db006e408406784c1267e4d8a016c0250ce6078c03e402580fa03bc08090211d2a3a4c03e81b721f6006486d80851f9202a40868267004a45f401780ce804b0064042886f062100667498e95003219d4112802521f50066027802d044601f48bb8053004a43ec1479391003203e2029c101204203cc79f80e5010a3f24340916b09864d8c3f0888327f5013e8be80f31e7e02147e481012042043402790fb004a0cdc340867522d607148bb404f80fe00d64bc9176805b088c0d0802521f61a5c076402580fa03c40428fc901e63cfc01681012042015c0129051009e039403e810d01c60e7414e917f072e455c0fe9177229e014c342865d075a1ccc8b5824d00f620ec25c88b10e8a236a017c05d066e25ba012c07d005e01fc01281510e0a1c1a012c07d005e0a3c03f9177010a3f2401a80e502024084054810d1e7e426c0128153045645c426293630fc21ce4068402f80fa033c87d807d005e03c61ac80f0805f43ec0798f3f00fa0404042853702aa00940b380e520420434115829d22ae45dc0ce81d9005e0ca419b8333223e45f48b183ff03b903ce07f807c81e300e4072807d02024084115817d0226258a072c07d01ca03be07f8f3e81cb096c8bb807f063243ea03fc675044601fa067c2f322e102161c5807da27e01f4429407f8d2203b203ec07f00fa43ec34b8085019e19d407640cf810a01f487d913f020245dc84d8315022a055c17692b70aae006a042c8710c0501f684d80ef0d160404810913f063e0174086810902923f2417680a90da601f43ef87f501e6146437f407d819e03bc084814905da1f1433a807d1f92053c79f802d227e09b436981012042017403f810d010a020425c80e503ca455c0ce9051073a0e3c0ee40cf821205247e4814f1e7e00b489f826d020240843e280ef063e043406780850972125c4c540cf8fc21f9439c88570546033a077d09b22ee03bc79f913f029e042a077d13f0202)) (q (ReplayFast.packedGroup 6 0x466a082ef1b290036011800ba7e60012004c0230012000c23f800706f64ee40088483080600ec1d0400988fe0dec0018013047d001600280030f4e04140044005801a184400a800500060004005847f002701dc05f400b801a308400a86e1000a000407d804518aa184400193430026081c23d8237018602440058597262a4bec3808017007a00d41498da4802f1c046c78d671a7a0b6c6c140138c22000c2408bd30b2e02fa006c015000a000c0038013001a1204241845100024d0c2f6852504f607c406683bc801b001c002879b246e003488682130002089c370879b00060dec0dd839f00c606bc0d581b102e611ec0e8840f0bf2057446c80c4801b001c00280010f361b8400183ff03a20dec0068eef0b4a098a006c007246e001400083ff08fe14cc204926506f6004c37080030736005410980c3264a02442d29087188a01d425e852503e217b40068537075d005600293b90001004e0098007000a1e6c3d380030dc20004113923701ba165c2cc80c28027000c99280050006002400980771a4611fc05f80028027001c00493b908fe101c3d3400980020016004802f0006001405a8268800b00bc10b8013000a001c00a824b08250056002879b000d004e01793b9000a001c0018269016a00943b04005800a00bc02580130006184411d8483041a081c10b820304d202e405a801923c24c5407d84a3002a142c0c3802d1e2e165c036802b019600f401c40158026000c0178005090608ec025801923c2080c10b8207041a02ac022803906ba00f400b900a800b00540178003000e09a40e780050f9e1e6c1809222805f00a401780158476004c23d828f053a088c5e98623002a153c018402f8026000c0148611006e31548f08239090600bc10387dd008a00e41ae803d1af2030c044403d81d61ecc0564039984203ec0228071084a00f41588a87014628ca01bc003056a0bb2015c7a10c0100663e48582802711fc009800300560064012840a80571f3c009c00308fe08ec11c829d05360a3c135802b000e12041038013020e358c017d2fb0a9e13d42e58ea0802700ac0038013005e1a7c380402f8006025401c82bb0e1e3f6c16e912e8027001c016800700da47842408207041a088c0018c212536005407d88db05f600fc1cc839d002600bc01b80350611004e009808b01a605a404180d8807f001c2408207000600fc00982450b1100fe0178037015a0b6407a4037a0561c3c8134035811a05a40378298805f3e547e98ecd1f9e3d6c7e883370b0100b6111870108fa0644060402b88fe001c24086110446000c0d98251013204a4015850b030e00b4018402b800e1204610929b23c2081c3d580ab07321c041e28003005e023c387802a805f000c05687b3070203ac350829303ed00ae047871b2061004e0018013019a12fc5198a2d087e28ba014c009005e001c014879b221a088c00185330046036c91b873d01f609ec00e81f10bda092421c82ab00aa02dc015402f800e1f3c004829d2536001c0018019003900a60038025873248da011c7cf000d004e0588066800f001c00481f900062f6c370886d0001001e00180230026089c0034023807e1eaa00ec5ed004607c4035800d0306111c001827b25a6208c8d581c1068e14cc3cd80010f4a088c004839d073208e40d18761013a0aac2fe81cf00aa0624015826902ca3a8200bd00f05be3fea00ac12900f21d2c3d240138006004c3a881da80270004004800304461eac003c0db03b5000600380150002009439d85470a160384165801b0e2a1c9c009813106da0b14186907f05ae4192009c02500020054003854701c2142c165850d0dc20a1c0099259004614cc91b827b03e2149407d873d037601440b885430556010c0da82030059004e12b82870a8e03840ed8751266e00d2003c029000300540128007047e11ec023801303b64fcc00040138f9a0192000c0070622005411f847b004a03dc000837b18aa30841038013002e15bc0608771006e290c30d854f003a0e9c98a8069005e1c040e387af067100760128007002a08fc188847b1842315400980170ade030401b8a430a9e1dc40228423040e011c07b800106f61cf43d09195037e1c040e3801d0f5e066c90180bb0fae0abc017841908de023200bc0151842001c62a8013040e01148f080470622009437386e100020dec1e7874b037600dc521861b0a9e1c04020801d002e007c06f4047800e0c4400a823f08f6009407b86e124b2008c299806b246e3e240dd8037148601242ae8046809309ec00680510565011e0128007002a08fc188847b0dc248dc7c481bb006e290c3cd874b06f6000493b806b004649642a780419486186c11f847b01ee000438081c7003a1ebc0c68069052603ac01740378e4e1c540ca868b038d001e00a8007006e48dc3cd837b004a00ec0208011080211fa020c0070dce1b8400a8037246e009401d82290e7a14cc07d806b004649643cd850b08f6051c2088283037e010462a91e1030e166c023828326ce031c3808049023e1f5c173806f056101260468a0920023fbc16b901c808f02ec8dd404188f609ec00680510081010e67a87b319ed010629281f1017617b4159802d01ce1c04374902a80770e7c205847b00c500de012803b002a001c01b80410f420f3a01dc025002a001c01b803b0083) (q (ReplayFast.packedGroup 2 0x401340038066000600580010052094c005800724b2002c00e80068003002c003800124b209ea000c003000a002c004800d0002001c91b86e10122007c02a800f00424ee400d80110e7e074c00985671a8a03ec028847b02d2356415e8ace80270034001800106f6030a008d3b90022030c6a182ef1b2d) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32274 : (runProg 6 (evenMask 217) (s32274,get4 s32274 0) p32274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h94 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,Z7101,(R u1 Z3 1)⟩,⟨Z810,(R Z4726 u127 127),Z810,Z810⟩,⟨Z1504,(R Z5381 u127 127),Z1504,Z1504⟩,⟨(R (R u109 Z2328 109) u110 110),Z6336,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z162,Z3632,(R Z7330 u16 16),Z162⟩,⟨Z1005,(R Z4893 u127 127),Z1005,Z1005⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5550 u87 87) u127 127),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2558 113),(R Z6560 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3868,Z7570,(R Z347 u87 87)⟩,⟨Z1131,(R Z5058 u78 78),Z1131,Z1131⟩,⟨(R u102 Z1973 102),(R Z5867 u127 127),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6789,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4330,(R Z7794 u94 94),(R u43 Z522 43)⟩,⟨(R Z1276 u26 26),(R Z5208 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2202 u110 110),(R Z6132 u92 92),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u64 Z3070 64),Z6934,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7141 u94 94),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1542 u26 26) u62 62),(R Z5426 u87 87),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6392,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z191,Z3684,(R Z7380 u16 16),Z191⟩,⟨Z1034,Z4930,Z1034,Z1034⟩,⟨(R u102 Z1774 102),(R Z5662 u127 127),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u56 Z2645 56),Z6620,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z372,Z4010,(R Z7602 u94 94),Z372⟩,⟨Z1155,(R Z5085 u78 78),Z1155,Z1155⟩,⟨Z2020,(R Z5990 u92 92),Z2020,Z2020⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6821,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4380 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5247,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2232 107),(R Z6194 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3189 126),Z6965,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R Z7185 u16 16),(R u65 Z62 65)⟩,⟨Z932,Z4801,Z932,Z932⟩,⟨Z1586,Z5466,Z1586,Z1586⟩,⟨(R u113 Z2509 113),Z6438,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7420,(R u65 Z237 65)⟩,⟨Z1076,Z4959,Z1076,Z1076⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨(R Z2680 u120 120),Z6717,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z390,Z4088,(R Z7657 u94 94),Z390⟩,⟨Z1201,(R (R (R Z5114 u78 78) u87 87) u127 127),Z1201,Z1201⟩,⟨Z2058,Z6034,Z2058,Z2058⟩,⟨Z2960,(R Z6853 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z622 45),Z4530,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1403,Z5300,Z1403,Z1403⟩,⟨(R u43 Z2248 43),(R Z6248 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3283 64),(R Z7001 u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7302 u16 16),(R u65 Z115 65)⟩,⟨Z989,Z4846,Z989,Z989⟩,⟨(R (R Z1624 u87 87) u127 127),Z5500,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2526 49),(R Z6498 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3816,Z7474,(R u102 Z292 102)⟩,⟨Z1105,Z5009,Z1105,Z1105⟩,⟨Z1880,(R Z5801 u127 127),Z1880,Z1880⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6761,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4188 u78 78) u127 127),(R Z7771 u94 94),(R u65 Z440 65)⟩,⟨(R u56 Z1220 56),(R Z5175 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2100 u120 120),Z6086,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3009 43),Z6904,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4650,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1433,(R Z5331 u87 87),Z1433,Z1433⟩,⟨(R u45 Z2299 45),Z6294,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,Z7041,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z7105,(R u1 Z9 1)⟩,⟨Z820,Z4742,Z820,Z820⟩,⟨Z1509,Z5400,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6352,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z172,Z3639,(R (R (R Z7353 u16 16) u92 92) u94 94),Z172⟩,⟨Z1009,(R Z4905 u78 78),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5567 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6574 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3882,Z7574,(R Z351 u87 87)⟩,⟨Z1140,(R Z5064 u78 78),Z1140,Z1140⟩,⟨(R u102 Z1982 102),Z5962,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6800,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4342,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1283 90),Z5213,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2211 43),Z6140,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6940,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7148,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1574,Z5444,Z1574,Z1574⟩,⟨(R u49 Z2491 49),(R Z6410 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,Z7399,(R u1 Z195 1)⟩,⟨(R Z1039 u92 92),(R Z4938 u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1807,(R Z5692 u127 127),Z1807,Z1807⟩,⟨Z2652,Z6658,Z2652,Z2652⟩⟩,⟨⟨(R Z378 u16 16),Z4026,Z7610,(R Z378 u16 16)⟩,⟨Z1160,(R Z5091 u78 78),Z1160,Z1160⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6833,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4404 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R u107 Z2236 107),Z6210,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z6969,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,Z7219,(R u65 Z66 65)⟩,⟨Z958,Z4807,Z958,Z958⟩,⟨Z1590,(R Z5472 u127 127),Z1590,Z1590⟩,⟨(R u113 Z2513 113),(R Z6454 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z249,Z3769,Z7429,Z249⟩,⟨Z1093,(R Z4965 u127 127),Z1093,Z1093⟩,⟨Z1859,(R Z5746 u127 127),Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z6721 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z394,(R Z4118 u127 127),Z7680,Z394⟩,⟨Z1206,(R (R Z5137 u78 78) u127 127),Z1206,Z1206⟩,⟨(R u56 Z2068 56),Z6042,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 Z2973 126),Z6870,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4550 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1409 u92 92),(R Z5311 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2252 43),(R (R Z6258 u16 16) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3319,(R Z7005 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3586,(R (R Z7310 u16 16) u92 92),(R u65 Z125 65)⟩,⟨Z993,(R Z4858 u127 127),Z993,Z993⟩,⟨(R u64 Z1629 64),(R Z5522 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3842,(R Z7492 u94 94),Z309⟩,⟨Z1109,(R Z5020 u127 127),Z1109,Z1109⟩,⟨Z1886,Z5808,Z1886,Z1886⟩,⟨(R u126 Z2778 126),(R Z6768 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z472,Z4196,(R Z7777 u94 94),Z472⟩,⟨Z1239,(R (R Z5182 u78 78) u127 127),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6106 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3028 107),Z6909,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z750,(R Z4672 u127 127),Z750,Z750⟩,⟨Z1438,(R (R Z5339 u87 87) u127 127),Z1438,Z1438⟩,⟨(R u45 Z2310 45),Z6302,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3372,(R Z7065 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z7116,(R u65 Z21 65)⟩,⟨(R Z824 u78 78),(R Z4751 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1516 u94 94),(R Z5411 u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6362 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z178,Z3653,(R (R Z7358 u16 16) u92 92),Z178⟩,⟨Z1018,(R Z4915 u78 78),Z1018,Z1018⟩,⟨Z1731,(R Z5574 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z6584 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3886,(R Z7589 u92 92),Z356⟩,⟨(R Z1146 u94 94),(R Z5073 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R u102 Z1991 102) u110 110),Z5972,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u56 Z2846 56),(R Z6808 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4349,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1290 90),(R Z5221 u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2223 43),Z6160,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6949 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z7167,(R u1 Z38 1)⟩,⟨Z906,Z4781,Z906,Z906⟩,⟨Z1578,Z5449,Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z6418,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7407,(R u1 Z213 1)⟩,⟨Z1044,Z4943,Z1044,Z1044⟩,⟨(R u107 Z1827 107),(R Z5706 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,Z6678,Z2669,Z2669⟩⟩,⟨⟨Z382,Z4040,(R (R Z7643 u92 92) u94 94),Z382⟩,⟨Z1164,(R Z5099 u78 78),Z1164,Z1164⟩,⟨Z2046,Z6008,Z2046,Z2046⟩,⟨Z2893,(R Z6843 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z604,(R (R Z4420 u87 87) u127 127),Z604,Z604⟩,⟨Z1371,Z5274,Z1371,Z1371⟩,⟨(R u107 Z2240 107),Z6226,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3237,Z6975,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R Z7261 u94 94),(R u65 Z70 65)⟩,⟨Z970,(R Z4814 u87 87),Z970,Z970⟩,⟨Z1601,Z5478,Z1601,Z1601⟩,⟨(R u113 Z2517 113),Z6464,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3794,(R Z7449 u92 92),(R Z270 u38 38)⟩,⟨Z1097,(R Z4976 u87 87),Z1097,Z1097⟩,⟨Z1869,Z5771,Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R Z6732 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,(R Z4130 u78 78),(R (R Z7733 u92 92) u94 94),Z398⟩,⟨(R u56 Z1210 56),(R Z5145 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z2079 102),Z6056,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6885 u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z665 u78 78),Z4568,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1419,Z5317,Z1419,Z1419⟩,⟨(R u107 Z2272 107),(R Z6266 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3324,Z7011,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3601,(R Z7321 u16 16),(R u65 Z130 65)⟩,⟨Z997,Z4865,Z997,Z997⟩,⟨Z1636,(R Z5532 u87 87),Z1636,Z1636⟩,⟨(R u113 Z2550 113),(R Z6538 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z322,Z3848,(R (R Z7522 u92 92) u94 94),Z322⟩,⟨Z1113,(R Z5028 u127 127),Z1113,Z1113⟩,⟨Z1890,Z5840,Z1890,Z1890⟩,⟨(R u56 Z2792 56),(R Z6774 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u90 Z495 90),Z4230,(R Z7783 u94 94),(R u90 Z495 90)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5193,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2174,Z6114,Z2174,Z2174⟩,⟨(R u107 Z3045 107),(R (R Z6922 u16 16) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z767,(R Z4690 u127 127),Z767,Z767⟩,⟨Z1468,(R Z5362 u127 127),Z1468,Z1468⟩,⟨(R u109 Z2320 109),(R Z6314 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,Z7077,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7137 u94 94),(R u65 Z25 65)⟩,⟨(R Z829 u78 78),(R Z4756 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1527,(R Z5421 u87 87),Z1527,Z1527⟩,⟨(R Z2457 u16 16),Z6372,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,Z3665,(R (R Z7365 u16 16) u94 94),Z187⟩,⟨Z1025,Z4921,Z1025,Z1025⟩,⟨(R Z1756 u38 38),(R (R Z5585 u87 87) u127 127),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2616 113),(R Z6592 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z3990,(R Z7598 u94 94),Z363⟩,⟨Z1151,(R Z5078 u78 78),Z1151,Z1151⟩,⟨Z1996,Z5980,Z1996,Z1996⟩,⟨(R u56 Z2850 56),Z6813,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z565,Z4360,Z565,Z565⟩,⟨(R u90 Z1342 90),(R Z5228 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2227 107),Z6178,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6961 u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R Z7179 u16 16) u94 94),(R u1 Z42 1)⟩,⟨(R u90 Z923 90),Z4794,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1582,Z5459,Z1582,Z1582⟩,⟨(R u49 Z2505 49),Z6430,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,Z7415,(R u65 Z227 65)⟩,⟨Z1064,(R Z4952 u87 87),Z1064,Z1064⟩,⟨Z1837,Z5719,Z1837,Z1837⟩,⟨(R Z2676 u120 120),Z6692,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z386,(R Z4068 u87 87),(R Z7653 u94 94),Z386⟩,⟨Z1168,(R (R Z5105 u78 78) u87 87),Z1168,Z1168⟩,⟨Z2054,Z6018,Z2054,Z2054⟩,⟨(R u113 Z2937 113),(R Z6849 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4512 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1397,(R Z5284 u127 127),Z1397,Z1397⟩,⟨(R u43 Z2244 43),(R Z6240 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z6983 u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R Z7295 u16 16),(R u1 Z91 1)⟩,⟨(R Z984 u87 87),(R Z4821 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5493 u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2522,Z6478,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z283 102),Z3810,(R Z7456 u94 94),(R u102 Z283 102)⟩,⟨Z1101,(R Z5001 u127 127),Z1101,Z1101⟩,⟨Z1876,Z5780,Z1876,Z1876⟩,⟨Z2731,Z6743,Z2731,Z2731⟩⟩,⟨⟨Z406,(R Z4152 u78 78),(R (R Z7738 u92 92) u94 94),Z406⟩,⟨Z1215,(R (R Z5156 u78 78) u127 127),Z1215,Z1215⟩,⟨(R u102 Z2086 102),Z6070,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z6892 u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4588 u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1423,(R Z5326 u127 127),Z1423,Z1423⟩,⟨(R u107 Z2276 107),(R Z6278 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3331,Z7029,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z158,Z3614,(R Z7326 u16 16),Z158⟩,⟨Z1001,Z4886,Z1001,Z1001⟩,⟨(R Z1646 u16 16),(R (R Z5541 u87 87) u127 127),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2554 113),(R Z6550 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z333,Z3861,(R Z7534 u94 94),Z333⟩,⟨Z1124,(R Z5046 u127 127),Z1124,Z1124⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5851 u127 127),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2807,(R Z6783 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R Z507 u78 78),(R Z4250 u127 127),(R Z7788 u94 94),(R Z507 u78 78)⟩,⟨Z1254,Z5199,Z1254,Z1254⟩,⟨Z2178,Z6122,Z2178,Z2178⟩,⟨Z3056,(R Z6928 u16 16),Z3056,Z3056⟩⟩,⟨⟨Z775,Z4699,Z775,Z775⟩,⟨Z1477,(R Z5372 u127 127),Z1477,Z1477⟩,⟨(R u109 Z2324 109),Z6328,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3392,Z7087,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3403,Z7102,(R u1 Z4 1)⟩,⟨Z811,(R Z4728 u127 127),Z811,Z811⟩,⟨Z1505,Z5387,Z1505,Z1505⟩,⟨(R u45 Z2330 45),Z6338,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z163,Z3633,(R (R Z7333 u16 16) u92 92),Z163⟩,⟨Z1006,Z4895,Z1006,Z1006⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5554 u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2575,(R Z6562 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z348,Z3875,Z7571,Z348⟩,⟨Z1133,(R (R Z5059 u78 78) u87 87),Z1133,Z1133⟩,⟨(R u102 Z1975 102),Z5954,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z6794,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z531 43),Z4332,Z7808,(R u43 Z531 43)⟩,⟨(R Z1278 u26 26),Z5210,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2203 u110 110),(R Z6134 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3076,(R Z6936 u92 92),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R Z7142 u94 94),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4765 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5428 u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6402,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z192,Z3688,(R Z7383 u16 16),Z192⟩,⟨(R Z1036 u92 92),Z4932,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1781,Z5669,Z1781,Z1781⟩,⟨(R u56 Z2646 56),Z6634,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4012,(R Z7603 u94 94),(R Z374 u16 16)⟩,⟨Z1156,(R (R Z5087 u78 78) u127 127),Z1156,Z1156⟩,⟨Z2021,(R Z5992 u92 92),Z2021,Z2021⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6823,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4384 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5248,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2233 107),(R Z6198 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z6966,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,Z7203,(R u65 Z63 65)⟩,⟨Z936,Z4803,Z936,Z936⟩,⟨Z1587,Z5467,Z1587,Z1587⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R Z7424 u92 92),(R u65 Z239 65)⟩,⟨(R Z1089 u87 87),Z4960,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,Z5740,Z1853,Z1853⟩,⟨Z2681,Z6718,Z2681,Z2681⟩⟩,⟨⟨Z391,Z4096,(R Z7658 u94 94),Z391⟩,⟨Z1202,(R Z5127 u78 78),Z1202,Z1202⟩,⟨(R u56 Z2059 56),Z6036,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6857,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u45 Z628 45),Z4532,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1404,(R Z5302 u127 127),Z1404,Z1404⟩,⟨(R u43 Z2249 43),(R Z6250 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z7002 u94 94),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,(R Z7303 u16 16),(R u65 Z116 65)⟩,⟨Z990,(R Z4848 u127 127),Z990,Z990⟩,⟨Z1625,(R Z5502 u127 127),Z1625,Z1625⟩,⟨(R u49 Z2527 49),Z6502,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3823,Z7479,(R Z294 u78 78)⟩,⟨Z1106,(R Z5011 u127 127),Z1106,Z1106⟩,⟨Z1882,Z5802,Z1882,Z1882⟩,⟨(R u126 Z2769 126),(R Z6764 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4193,(R Z7772 u94 94),(R u65 Z449 65)⟩,⟨(R u56 Z1221 56),(R (R Z5177 u78 78) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6088,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3011 43),Z6905,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4652,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1434 u26 26),(R Z5333 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2301 45),Z6296,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,(R Z7044 u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R Z7109 u94 94),(R u1 Z18 1)⟩,⟨Z821,Z4744,Z821,Z821⟩,⟨(R Z1513 u94 94),(R Z5402 u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6354,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z173,Z3641,(R (R Z7355 u16 16) u92 92),Z173⟩,⟨Z1014,(R Z4906 u78 78),Z1014,Z1014⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5569 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6578 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3883,Z7575,(R Z352 u87 87)⟩,⟨(R Z1142 u94 94),(R Z5066 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u102 Z1985 102),(R Z5966 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u56 Z2843 56),Z6801,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4344,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1284 90),Z5216,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2213 43),Z6150,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6941,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7149,Z35⟩,⟨Z883,(R Z4770 u87 87),Z883,Z883⟩,⟨Z1575,Z5445,Z1575,Z1575⟩,⟨(R u49 Z2492 49),(R Z6412 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3712,(R Z7401 u92 92),(R u1 Z200 1)⟩,⟨(R Z1040 u92 92),Z4940,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1815 107),(R Z5697 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,Z6662,Z2662,Z2662⟩⟩,⟨⟨(R Z379 u16 16),Z4028,Z7623,(R Z379 u16 16)⟩,⟨Z1161,(R Z5092 u78 78),Z1161,Z1161⟩,⟨Z2041,Z6005,Z2041,Z2041⟩,⟨(R u56 Z2859 56),(R (R Z6839 u92 92) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z592,(R Z4410 u87 87),Z592,Z592⟩,⟨Z1361,Z5263,Z1361,Z1361⟩,⟨(R u107 Z2237 107),Z6214,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6972 u92 92),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R Z7229 u94 94),(R u65 Z67 65)⟩,⟨Z959,Z4808,Z959,Z959⟩,⟨Z1591,Z5474,Z1591,Z1591⟩,⟨(R u113 Z2514 113),(R Z6456 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z258,Z3773,Z7430,Z258⟩,⟨(R Z1094 u87 87),(R Z4970 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1862,(R Z5751 u127 127),Z1862,Z1862⟩,⟨(R u113 Z2712 113),(R Z6722 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z395,(R Z4120 u127 127),Z7682,Z395⟩,⟨Z1207,(R Z5139 u78 78),Z1207,Z1207⟩,⟨(R u56 Z2069 56),Z6044,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6871,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4552 u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1410 u92 92),(R Z5313 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2269 107),(R (R Z6260 u16 16) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3320,(R Z7006 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R (R Z7311 u16 16) u94 94),(R u65 Z126 65)⟩,⟨Z994,Z4859,Z994,Z994⟩,⟨Z1630,(R Z5527 u87 87),Z1630,Z1630⟩,⟨(R u49 Z2531 49),Z6522,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,Z3843,(R Z7502 u92 92),Z310⟩,⟨Z1110,Z5022,Z1110,Z1110⟩,⟨Z1887,(R Z5810 u127 127),Z1887,Z1887⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z6769 u16 16) u92 92),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R Z480 u26 26),Z4216,(R Z7778 u94 94),(R Z480 u26 26)⟩,⟨Z1241,(R Z5184 u78 78),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3033 107),(R Z6917 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z752,Z4674,Z752,Z752⟩,⟨(R Z1439 u26 26),Z5352,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2311 45),Z6304,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3373,Z7069,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,Z7120,(R u65 Z22 65)⟩,⟨(R Z825 u78 78),(R Z4752 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1517 u94 94),(R Z5416 u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z184,Z3654,(R (R Z7360 u16 16) u92 92),Z184⟩,⟨Z1019,(R Z4916 u78 78),Z1019,Z1019⟩,⟨Z1745,(R (R Z5576 u87 87) u127 127),Z1745,Z1745⟩,⟨(R u113 Z2612 113),(R Z6586 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3976,(R Z7592 u92 92),Z357⟩,⟨(R Z1147 u94 94),(R (R Z5074 u78 78) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R u102 Z1993 102) u110 110),Z5974,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u56 Z2847 56),(R Z6809 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4350,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1293,(R Z5223 u87 87),Z1293,Z1293⟩,⟨(R u43 Z2224 43),(R Z6170 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3105,(R Z6950 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R Z7174 u16 16),(R u1 Z39 1)⟩,⟨(R Z907 u26 26),(R Z4783 u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1579,Z5451,Z1579,Z1579⟩,⟨(R u49 Z2499 49),Z6420,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,Z7411,(R u65 Z221 65)⟩,⟨Z1056,Z4946,Z1056,Z1056⟩,⟨(R u107 Z1828 107),Z5712,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2670,Z6680,Z2670,Z2670⟩⟩,⟨⟨Z383,(R Z4046 u127 127),(R Z7647 u92 92),Z383⟩,⟨Z1165,(R (R Z5101 u78 78) u127 127),Z1165,Z1165⟩,⟨Z2047,Z6010,Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z6845 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z609,Z4476,Z609,Z609⟩,⟨Z1383,(R Z5276 u127 127),Z1383,Z1383⟩,⟨(R u107 Z2241 107),(R Z6234 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6976,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R Z7262 u94 94),(R u65 Z71 65)⟩,⟨Z971,(R Z4815 u87 87),Z971,Z971⟩,⟨Z1604,(R Z5480 u127 127),Z1604,Z1604⟩,⟨(R u113 Z2518 113),Z6470,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3797,(R Z7453 u94 94),(R Z272 u38 38)⟩,⟨Z1098,(R (R Z4978 u87 87) u127 127),Z1098,Z1098⟩,⟨Z1873,(R Z5773 u127 127),Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R Z6738 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z399,(R Z4132 u78 78),(R (R Z7735 u92 92) u94 94),Z399⟩,⟨(R u56 Z1211 56),(R (R Z5147 u78 78) u127 127),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2080,(R Z6064 u92 92),Z2080,Z2080⟩,⟨Z2986,Z6886,Z2986,Z2986⟩⟩,⟨⟨Z688,Z4572,Z688,Z688⟩,⟨Z1420,Z5320,Z1420,Z1420⟩,⟨(R u107 Z2273 107),(R Z6269 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3325,Z7013,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3602,(R (R Z7322 u16 16) u92 92),Z139⟩,⟨Z998,(R Z4867 u127 127),Z998,Z998⟩,⟨(R u64 Z1638 64),(R Z5535 u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2551 113),(R Z6540 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z323,Z3854,(R Z7526 u92 92),Z323⟩,⟨Z1114,Z5036,Z1114,Z1114⟩,⟨(R Z1913 u38 38),(R Z5842 u127 127),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u56 Z2795 56),(R Z6775 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u90 Z499 90),Z4232,(R Z7784 u94 94),(R u90 Z499 90)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5194 u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2175,Z6116,Z2175,Z2175⟩,⟨(R Z3047 u127 127),(R (R Z6923 u16 16) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z772,(R Z4692 u127 127),Z772,Z772⟩,⟨Z1471,Z5363,Z1471,Z1471⟩,⟨(R u109 Z2321 109),(R Z6316 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3380,Z7078,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R Z7138 u94 94),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1533,(R Z5422 u87 87),Z1533,Z1533⟩,⟨Z2479,Z6382,Z2479,Z2479⟩⟩,⟨⟨Z188,Z3668,(R (R Z7366 u16 16) u94 94),Z188⟩,⟨Z1027,Z4922,Z1027,Z1027⟩,⟨(R u102 Z1768 102),Z5653,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2617 113),(R Z6594 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,Z3992,(R Z7599 u94 94),Z365⟩,⟨Z1152,(R Z5079 u78 78),Z1152,Z1152⟩,⟨Z2006,Z5982,Z2006,Z2006⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6814,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z573,(R Z4366 u127 127),Z573,Z573⟩,⟨(R u90 Z1343 90),(R Z5230 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2228 107),Z6182,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6962 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R Z7182 u16 16),(R u1 Z43 1)⟩,⟨(R u90 Z924 90),Z4796,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1583,Z5461,Z1583,Z1583⟩,⟨(R u113 Z2506 113),Z6432,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3741,Z7417,(R u65 Z231 65)⟩,⟨Z1065,Z4954,Z1065,Z1065⟩,⟨Z1840,Z5722,Z1840,Z1840⟩,⟨(R Z2677 u120 120),Z6714,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z387,Z4076,(R Z7654 u94 94),Z387⟩,⟨Z1170,(R (R Z5108 u78 78) u87 87),Z1170,Z1170⟩,⟨(R u56 Z2055 56),Z6020,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,(R Z6850 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z616 u92 92),Z4516,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1398,Z5295,Z1398,Z1398⟩,⟨(R u43 Z2245 43),(R Z6242 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3274 64),(R (R Z6992 u92 92) u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,(R (R Z7297 u16 16) u92 92),(R u1 Z92 1)⟩,⟨(R Z985 u87 87),(R Z4823 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1621 u127 127),Z5494,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2523 49),Z6480,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3811,(R Z7457 u94 94),Z285⟩,⟨Z1102,Z5002,Z1102,Z1102⟩,⟨Z1877,(R Z5782 u127 127),Z1877,Z1877⟩,⟨Z2734,(R Z6748 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u78 78),(R (R Z7739 u92 92) u94 94),(R u1 Z414 1)⟩,⟨(R u56 Z1216 56),(R Z5159 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z2088 102),Z6072,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6893,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z695 u16 16),Z4596,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1430,(R Z5328 u87 87),Z1430,Z1430⟩,⟨(R u107 Z2277 107),(R Z6280 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3339,Z7031,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,Z3615,(R Z7327 u16 16),Z159⟩,⟨Z1002,(R Z4888 u127 127),Z1002,Z1002⟩,⟨Z1659,(R Z5544 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2555 113),(R Z6552 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z3862,(R Z7535 u94 94),Z335⟩,⟨Z1125,Z5048,Z1125,Z1125⟩,⟨(R u109 Z1930 109),Z5854,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6784 u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z512,(R Z4252 u127 127),(R Z7789 u94 94),Z512⟩,⟨Z1266,Z5203,Z1266,Z1266⟩,⟨Z2179,Z6124,Z2179,Z2179⟩,⟨(R u64 Z3063 64),(R Z6930 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨Z1490,Z5375,Z1490,Z1490⟩,⟨(R u109 Z2325 109),Z6330,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,Z7095,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z7103,(R u1 Z5 1)⟩,⟨Z812,Z4735,Z812,Z812⟩,⟨Z1506,(R Z5389 u127 127),Z1506,Z1506⟩,⟨(R u45 Z2333 45),Z6340,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z164,Z3635,(R (R Z7334 u16 16) u94 94),Z164⟩,⟨Z1007,(R Z4897 u127 127),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5556 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6570 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3880,Z7572,(R Z349 u87 87)⟩,⟨Z1134,(R Z5061 u78 78),Z1134,Z1134⟩,⟨(R u102 Z1979 102),Z5956,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6796 u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z542 107),Z4334,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1279 u26 26),Z5211,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2204 u110 110),(R Z6136 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3080,(R Z6937 u94 94),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R Z7143 u94 94),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4767 u78 78) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,(R (R Z5430 u87 87) u127 127),Z1572,Z1572⟩,⟨(R Z2486 u128 128),Z6404,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z193,Z3707,(R Z7389 u16 16),Z193⟩,⟨(R Z1037 u92 92),Z4934,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1784,(R Z5671 u127 127),Z1784,Z1784⟩,⟨(R u56 Z2647 56),Z6638,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4016,Z7607,(R Z375 u16 16)⟩,⟨Z1158,(R (R Z5088 u78 78) u87 87),Z1158,Z1158⟩,⟨Z2022,(R Z5994 u94 94),Z2022,Z2022⟩,⟨(R u56 Z2856 56),Z6824,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z589,(R Z4388 u87 87),Z589,Z589⟩,⟨(R (R u90 Z1357 90) u92 92),Z5253,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2234 107),Z6202,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),Z6967,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,Z7215,(R u65 Z64 65)⟩,⟨Z941,Z4804,Z941,Z941⟩,⟨Z1588,Z5468,Z1588,Z1588⟩,⟨(R u113 Z2511 113),Z6442,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3763,(R Z7425 u94 94),Z244⟩,⟨(R Z1090 u87 87),Z4961,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1856,(R Z5742 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2688 49),Z6719,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z392,Z4104,Z7678,Z392⟩,⟨Z1204,(R Z5132 u78 78),Z1204,Z1204⟩,⟨(R u56 Z2066 56),(R Z6038 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2970 u26 26),Z6863,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),Z4536,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1407 u92 92),Z5304,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3317,(R Z7003 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,(R Z7304 u16 16),(R u65 Z117 65)⟩,⟨Z991,Z4854,Z991,Z991⟩,⟨Z1626,(R Z5507 u127 127),Z1626,Z1626⟩,⟨(R u49 Z2528 49),Z6506,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3829,Z7480,Z300⟩,⟨Z1107,Z5015,Z1107,Z1107⟩,⟨Z1884,Z5804,Z1884,Z1884⟩,⟨(R u102 Z2770 102),(R Z6765 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z455,Z4194,(R Z7773 u94 94),Z455⟩,⟨Z1222,(R Z5178 u78 78),Z1222,Z1222⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6092,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3016 43),Z6906,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4656,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1435 u26 26),(R Z5335 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2306 45),Z6298,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R (R Z7058 u16 16) u92 92),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7111,(R u65 Z19 65)⟩,⟨Z822,Z4748,Z822,Z822⟩,⟨(R Z1514 u94 94),Z5405,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6356,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z176,Z3645,(R (R Z7356 u16 16) u92 92),Z176⟩,⟨Z1015,(R Z4909 u78 78),Z1015,Z1015⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5571 u87 87) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6580 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3884,Z7576,Z353⟩,⟨(R Z1143 u94 94),(R Z5070 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u102 Z1988 102),(R Z5968 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u56 Z2844 56),Z6806,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4346,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1286 90),Z5217,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2214 43),Z6152,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3102 u92 92),Z6942,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7160,(R u1 Z36 1)⟩,⟨(R Z904 u26 26),Z4772,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1576,Z5447,Z1576,Z1576⟩,⟨(R u49 Z2494 49),(R Z6414 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3715,(R Z7402 u94 94),(R u1 Z201 1)⟩,⟨(R Z1041 u92 92),Z4941,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1818 107),Z5699,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2663,Z6666,Z2663,Z2663⟩⟩,⟨⟨Z380,Z4030,Z7624,Z380⟩,⟨Z1162,(R Z5095 u78 78),Z1162,Z1162⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6840 u92 92),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z596,(R Z4412 u87 87),Z596,Z596⟩,⟨Z1362,Z5265,Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z6218,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3218 64),(R Z6973 u94 94),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R Z7249 u92 92),(R u65 Z68 65)⟩,⟨Z960,Z4810,Z960,Z960⟩,⟨Z1592,Z5475,Z1592,Z1592⟩,⟨(R u113 Z2515 113),(R Z6458 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3774,(R (R Z7444 u92 92) u94 94),Z261⟩,⟨Z1095,(R Z4972 u87 87),Z1095,Z1095⟩,⟨Z1863,Z5758,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6723,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z396,(R Z4124 u78 78),(R Z7700 u94 94),Z396⟩,⟨(R u56 Z1208 56),(R Z5141 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u102 Z2076 102),Z6050,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u126 Z2983 126),Z6872,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4556,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1411 u92 92),Z5315,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2270 107),(R Z6262 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3321,(R Z7007 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R Z7315 u16 16),(R u65 Z127 65)⟩,⟨Z995,Z4861,Z995,Z995⟩,⟨(R u64 Z1632 64),(R Z5529 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2532 49),(R (R Z6534 u92 92) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z3845,(R Z7503 u94 94),Z320⟩,⟨Z1111,Z5023,Z1111,Z1111⟩,⟨Z1888,(R Z5815 u127 127),Z1888,Z1888⟩,⟨Z2787,(R (R Z6770 u16 16) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z483 u26 26),Z4220,(R Z7779 u94 94),(R Z483 u26 26)⟩,⟨Z1244,(R (R Z5186 u78 78) u127 127),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6110,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3035 107),(R Z6918 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z753,Z4676,Z753,Z753⟩,⟨Z1466,Z5353,Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z6310 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3375,(R Z7073 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R (R Z7128 u92 92) u94 94),(R u65 Z23 65)⟩,⟨(R Z826 u78 78),(R Z4753 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1521,(R Z5419 u87 87),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6366 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z185,Z3656,(R (R Z7363 u16 16) u94 94),Z185⟩,⟨Z1021,(R Z4918 u78 78),Z1021,Z1021⟩,⟨(R Z1754 u38 38),(R Z5578 u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2613 113),(R Z6588 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,(R Z3978 u78 78),(R Z7593 u92 92),Z359⟩,⟨Z1149,(R Z5076 u78 78),Z1149,Z1149⟩,⟨(R (R u102 Z1994 102) u110 110),Z5976,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6810,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4351,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1306,(R Z5224 u87 87),Z1306,Z1306⟩,⟨(R u43 Z2225 43),Z6174,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3121 45),Z6951,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R Z7175 u16 16),(R u1 Z40 1)⟩,⟨(R Z908 u26 26),(R Z4785 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1580,(R Z5453 u127 127),Z1580,Z1580⟩,⟨(R u49 Z2502 49),Z6422,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3724,(R Z7413 u92 92),(R u65 Z225 65)⟩,⟨Z1057,Z4949,Z1057,Z1057⟩,⟨(R u107 Z1830 107),Z5714,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2674,Z6682,Z2674,Z2674⟩⟩,⟨⟨Z384,(R Z4048 u127 127),(R Z7650 u92 92),Z384⟩,⟨Z1166,(R (R Z5103 u78 78) u87 87),Z1166,Z1166⟩,⟨Z2048,Z6012,Z2048,Z2048⟩,⟨(R u113 Z2928 113),(R Z6846 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u92 92),Z4488,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1385,Z5279,Z1385,Z1385⟩,⟨Z2242,(R Z6236 u16 16),Z2242,Z2242⟩,⟨(R u64 Z3270 64),Z6978,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R Z7293 u16 16),Z88⟩,⟨Z982,(R Z4816 u87 87),Z982,Z982⟩,⟨Z1610,Z5489,Z1610,Z1610⟩,⟨(R u113 Z2520 113),Z6474,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z276,Z3799,(R Z7454 u94 94),Z276⟩,⟨Z1099,Z4992,Z1099,Z1099⟩,⟨Z1874,Z5776,Z1874,Z1874⟩,⟨(R u113 Z2725 113),(R Z6739 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z401,(R Z4143 u78 78),(R (R Z7736 u92 92) u94 94),Z401⟩,⟨Z1212,(R Z5152 u78 78),Z1212,Z1212⟩,⟨Z2082,(R Z6066 u94 94),Z2082,Z2082⟩,⟨(R u90 Z2987 90),Z6888,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z692 u16 16),Z4580,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1421,Z5322,Z1421,Z1421⟩,⟨(R u107 Z2274 107),(R Z6274 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3326,Z7027,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3603,(R (R Z7323 u16 16) u94 94),Z141⟩,⟨Z999,Z4873,Z999,Z999⟩,⟨(R u64 Z1640 64),(R Z5537 u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2552 113),(R Z6542 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z326,Z3858,(R Z7531 u94 94),Z326⟩,⟨Z1115,Z5042,Z1115,Z1115⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5844,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2796 56),(R Z6776 u16 16),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u90 Z501 90),Z4236,(R Z7785 u94 94),(R u90 Z501 90)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5196,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨Z3052,(R Z6925 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z773,Z4697,Z773,Z773⟩,⟨Z1474,Z5364,Z1474,Z1474⟩,⟨(R u109 Z2322 109),Z6318,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,Z7079,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R Z7139 u94 94),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1540 u26 26),(R Z5424 u87 87),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6386,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z189,Z3680,(R (R Z7367 u16 16) u94 94),Z189⟩,⟨Z1028,(R Z4923 u87 87),Z1028,Z1028⟩,⟨(R u102 Z1769 102),Z5658,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2626,Z6616,Z2626,Z2626⟩⟩,⟨⟨Z366,(R Z3996 u87 87),(R Z7600 u94 94),Z366⟩,⟨Z1153,(R Z5082 u78 78),Z1153,Z1153⟩,⟨Z2009,Z5984,Z2009,Z2009⟩,⟨(R u56 Z2852 56),(R Z6819 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z579,(R Z4368 u127 127),Z579,Z579⟩,⟨(R u90 Z1353 90),(R Z5232 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),Z6186,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),Z6963,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R Z7183 u16 16),(R u1 Z44 1)⟩,⟨(R u90 Z926 90),(R Z4798 u127 127),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1584,(R Z5463 u127 127),Z1584,Z1584⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7418,(R u65 Z232 65)⟩,⟨Z1067,Z4956,Z1067,Z1067⟩,⟨Z1841,(R Z5724 u127 127),Z1841,Z1841⟩,⟨Z2678,(R Z6715 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z388,Z4080,(R Z7655 u94 94),Z388⟩,⟨Z1172,(R (R Z5110 u78 78) u87 87),Z1172,Z1172⟩,⟨Z2056,Z6030,Z2056,Z2056⟩,⟨Z2946,(R Z6851 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z617 u92 92),Z4520,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1399,(R Z5297 u127 127),Z1399,Z1399⟩,⟨(R u43 Z2246 43),(R Z6244 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z6996 u92 92),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3557,(R (R Z7298 u16 16) u94 94),(R u1 Z100 1)⟩,⟨Z986,(R (R Z4825 u87 87) u127 127),Z986,Z986⟩,⟨(R (R Z1622 u87 87) u127 127),Z5496,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2524 49),Z6482,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3813,(R Z7458 u94 94),(R u102 Z286 102)⟩,⟨Z1103,Z5003,Z1103,Z1103⟩,⟨Z1878,(R Z5787 u127 127),Z1878,Z1878⟩,⟨(R u56 Z2747 56),Z6751,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z429,(R Z4172 u78 78),(R Z7743 u92 92),Z429⟩,⟨(R u56 Z1217 56),(R Z5162 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u102 Z2090 102),Z6082,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2999,(R Z6901 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z697 u16 16),Z4612,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1431,(R Z5329 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2278 107),(R Z6284 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3341,(R Z7037 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z160,Z3616,(R Z7328 u16 16),Z160⟩,⟨Z1003,Z4889,Z1003,Z1003⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5546 u87 87),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2556 113),(R Z6554 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z341,Z3864,(R Z7536 u94 94),Z341⟩,⟨Z1127,(R Z5050 u127 127),Z1127,Z1127⟩,⟨(R u109 Z1931 109),(R Z5856 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6787,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u43 Z516 43),Z4294,(R Z7791 u94 94),(R u43 Z516 43)⟩,⟨Z1267,Z5205,Z1267,Z1267⟩,⟨Z2195,Z6126,Z2195,Z2195⟩,⟨(R u64 Z3065 64),Z6932,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z808,(R Z4706 u127 127),Z808,Z808⟩,⟨Z1492,Z5377,Z1492,Z1492⟩,⟨(R u109 Z2326 109),Z6332,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3394,(R Z7098 u94 94),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3413,Z7104,(R u1 Z8 1)⟩,⟨Z813,(R Z4737 u87 87),Z813,Z813⟩,⟨Z1507,Z5398,Z1507,Z1507⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z165,Z3637,(R (R Z7343 u16 16) u92 92),Z165⟩,⟨Z1008,(R Z4902 u127 127),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5558 u87 87) u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6572 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3881,Z7573,(R Z350 u87 87)⟩,⟨Z1137,(R Z5062 u78 78),Z1137,Z1137⟩,⟨(R u102 Z1981 102),Z5960,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u56 Z2841 56),(R Z6797 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4336,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1281 90),Z5212,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2206 u110 110),Z6138,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3092,Z6938,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z7147,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4768,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,Z5443,Z1573,Z1573⟩,⟨(R u49 Z2490 49),Z6406,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3708,Z7398,Z194⟩,⟨Z1038,(R Z4936 u127 127),Z1038,Z1038⟩,⟨(R u43 Z1789 43),(R Z5679 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,Z6654,Z2648,Z2648⟩⟩,⟨⟨(R Z377 u16 16),Z4024,Z7608,(R Z377 u16 16)⟩,⟨Z1159,(R Z5090 u78 78),Z1159,Z1159⟩,⟨Z2028,(R Z5996 u94 94),Z2028,Z2028⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6830 u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4402 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5257 u127 127),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2235 107),Z6206,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),Z6968,(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R Z7218 u94 94),(R u65 Z65 65)⟩,⟨Z957,Z4806,Z957,Z957⟩,⟨Z1589,Z5470,Z1589,Z1589⟩,⟨(R u113 Z2512 113),Z6450,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3764,Z7428,Z247⟩,⟨(R Z1091 u87 87),Z4963,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,Z5744,Z1858,Z1858⟩,⟨(R u49 Z2694 49),Z6720,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z393,Z4112,Z7679,Z393⟩,⟨(R u56 Z1205 56),(R Z5135 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2067,(R Z6040 u16 16),Z2067,Z2067⟩,⟨(R (R Z2972 u26 26) u62 62),Z6869,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z657 109),Z4544,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1408 u92 92),(R Z5306 u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3318,(R Z7004 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,(R Z7307 u16 16),(R u65 Z118 65)⟩,⟨Z992,Z4856,Z992,Z992⟩,⟨Z1627,(R Z5521 u87 87),Z1627,Z1627⟩,⟨(R u49 Z2529 49),Z6510,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3830,Z7483,Z308⟩,⟨Z1108,Z5018,Z1108,Z1108⟩,⟨Z1885,(R Z5806 u127 127),Z1885,Z1885⟩,⟨(R u126 (R u102 Z2777 102) 126),(R Z6766 u16 16),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z459,Z4195,(R Z7776 u94 94),Z459⟩,⟨Z1238,(R Z5180 u78 78),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6102,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3018 43),(R Z6908 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z749 u16 16),Z4664,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1436 u26 26),(R Z5337 u87 87),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 Z2308 45),Z6300,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3359,(R (R Z7059 u16 16) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,Z7114,(R u65 Z20 65)⟩,⟨Z823,(R Z4750 u127 127),Z823,Z823⟩,⟨(R Z1515 u94 94),Z5409,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6358,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z177,Z3652,(R (R Z7357 u16 16) u92 92),Z177⟩,⟨Z1016,(R Z4910 u78 78),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5572 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6582 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3885,(R (R Z7588 u92 92) u94 94),Z354⟩,⟨(R Z1145 u94 94),(R (R Z5072 u78 78) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R u102 Z1990 102) u110 110),Z5970,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6807,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4348,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1287 90),Z5219,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2222 43),Z6158,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6943,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7163,(R u1 Z37 1)⟩,⟨(R Z905 u26 26),Z4773,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1577,Z5448,Z1577,Z1577⟩,⟨(R u49 Z2495 49),(R Z6416 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,Z7406,(R u1 Z206 1)⟩,⟨Z1042,Z4942,Z1042,Z1042⟩,⟨(R u107 Z1819 107),(R Z5701 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,Z6674,Z2664,Z2664⟩⟩,⟨⟨Z381,Z4032,Z7627,Z381⟩,⟨Z1163,(R Z5097 u78 78),Z1163,Z1163⟩,⟨Z2044,Z6007,Z2044,Z2044⟩,⟨(R u56 Z2863 56),(R Z6842 u92 92),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z602,(R (R Z4418 u87 87) u127 127),Z602,Z602⟩,⟨Z1365,(R Z5267 u127 127),Z1365,Z1365⟩,⟨(R u107 Z2239 107),Z6222,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3220 64),Z6974,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R Z7257 u94 94),(R u65 Z69 65)⟩,⟨Z962,(R Z4812 u127 127),Z962,Z962⟩,⟨Z1599,Z5476,Z1599,Z1599⟩,⟨(R u113 Z2516 113),(R Z6460 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,Z3793,(R Z7448 u92 92),Z268⟩,⟨Z1096,(R Z4974 u87 87),Z1096,Z1096⟩,⟨Z1866,(R Z5760 u127 127),Z1866,Z1866⟩,⟨(R u113 Z2718 113),Z6725,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z397,(R Z4126 u78 78),(R Z7701 u94 94),Z397⟩,⟨Z1209,(R Z5143 u78 78),Z1209,Z1209⟩,⟨(R u102 Z2077 102),Z6054,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u126 Z2984 126),Z6875,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4564,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1418,Z5316,Z1418,Z1418⟩,⟨(R u107 Z2271 107),(R Z6264 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3322,Z7009,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3599,(R Z7320 u16 16),(R u65 Z128 65)⟩,⟨Z996,Z4863,Z996,Z996⟩,⟨(R u64 Z1634 64),(R (R Z5531 u87 87) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2549 113),(R (R Z6536 u92 92) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z321,Z3847,Z7507,Z321⟩,⟨Z1112,Z5026,Z1112,Z1112⟩,⟨Z1889,Z5838,Z1889,Z1889⟩,⟨(R u56 Z2789 56),(R Z6773 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u90 Z488 90),Z4228,(R Z7782 u94 94),(R u90 Z488 90)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5191 u78 78) u127 127),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2155,Z6112,Z2155,Z2155⟩,⟨(R u107 Z3041 107),(R Z6919 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨Z1467,Z5360,Z1467,Z1467⟩,⟨(R u109 Z2319 109),(R Z6312 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3376,Z7076,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7129 u92 92),(R u65 Z24 65)⟩,⟨(R Z827 u78 78),(R (R Z4754 u78 78) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1522,(R Z5420 u87 87),Z1522,Z1522⟩,⟨Z2435,(R Z6368 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z186,Z3660,(R (R Z7364 u16 16) u94 94),Z186⟩,⟨Z1022,(R (R Z4920 u78 78) u127 127),Z1022,Z1022⟩,⟨Z1755,(R (R Z5580 u87 87) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R Z6590 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3984,(R Z7597 u94 94),Z360⟩,⟨Z1150,(R Z5077 u78 78),Z1150,Z1150⟩,⟨(R (R u102 Z1995 102) u110 110),Z5978,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6812,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z559,Z4352,Z559,Z559⟩,⟨(R u90 Z1341 90),(R Z5225 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2226 107),Z6176,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6959,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R (R Z7178 u16 16) u92 92),(R u1 Z41 1)⟩,⟨(R u90 Z920 90),Z4790,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1581,Z5454,Z1581,Z1581⟩,⟨(R u49 Z2503 49),Z6426,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R Z7414 u94 94),(R u65 Z226 65)⟩,⟨Z1063,(R Z4951 u127 127),Z1063,Z1063⟩,⟨Z1833,(R Z5716 u127 127),Z1833,Z1833⟩,⟨(R Z2675 u120 120),Z6690,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z385,Z4056,(R Z7652 u94 94),Z385⟩,⟨Z1167,(R (R Z5104 u78 78) u87 87),Z1167,Z1167⟩,⟨Z2049,Z6014,Z2049,Z2049⟩,⟨(R u113 Z2934 113),(R Z6848 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u92 92),Z4496,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1386,Z5282,Z1386,Z1386⟩,⟨(R u43 Z2243 43),(R Z6238 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6980,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,(R Z7294 u16 16),(R u1 Z89 1)⟩,⟨(R Z983 u87 87),(R Z4817 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1619 u87 87),Z5491,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2521 113),Z6476,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3800,(R Z7455 u94 94),(R u102 Z277 102)⟩,⟨Z1100,Z4999,Z1100,Z1100⟩,⟨Z1875,(R Z5778 u127 127),Z1875,Z1875⟩,⟨(R u113 Z2726 113),Z6742,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z402,(R Z4148 u78 78),(R (R Z7737 u92 92) u94 94),Z402⟩,⟨Z1213,(R Z5154 u78 78),Z1213,Z1213⟩,⟨Z2084,(R Z6068 u94 94),Z2084,Z2084⟩,⟨(R u90 Z2988 90),Z6889,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4586 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1422,Z5324,Z1422,Z1422⟩,⟨(R u107 Z2275 107),(R Z6276 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3328,Z7028,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,Z3613,(R Z7325 u16 16),Z146⟩,⟨Z1000,(R Z4875 u127 127),Z1000,Z1000⟩,⟨(R u64 Z1643 64),(R Z5539 u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2553 113),(R Z6546 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,Z3859,(R Z7533 u94 94),Z328⟩,⟨Z1122,Z5044,Z1122,Z1122⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5846 u127 127),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2797 56),Z6780,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u90 Z505 90),Z4244,(R Z7787 u94 94),(R u90 Z505 90)⟩,⟨(R Z1253 u120 120),Z5197,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2177,Z6120,Z2177,Z2177⟩,⟨(R u64 Z3053 64),(R Z6927 u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z774,Z4698,Z774,Z774⟩,⟨Z1475,Z5370,Z1475,Z1475⟩,⟨(R u109 Z2323 109),Z6320,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3388,(R Z7086 u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7140 u94 94),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5425 u87 87),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R Z2483 u110 110),Z6390,(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z190,Z3683,(R (R Z7368 u16 16) u94 94),Z190⟩,⟨Z1031,Z4926,Z1031,Z1031⟩,⟨(R u102 Z1770 102),Z5660,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2628,Z6618,Z2628,Z2628⟩⟩,⟨⟨Z369,Z4008,(R Z7601 u94 94),Z369⟩,⟨Z1154,(R Z5083 u78 78),Z1154,Z1154⟩,⟨Z2018,Z5986,Z2018,Z2018⟩,⟨(R u56 Z2853 56),(R Z6820 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4375 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z5234 u87 87) u127 127),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2230 107),Z6190,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),Z6964,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R Z7184 u16 16),(R u1 Z45 1)⟩,⟨(R u90 Z927 90),(R Z4799 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1585,Z5464,Z1585,Z1585⟩,⟨(R u113 Z2508 113),Z6436,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7419,(R u65 Z233 65)⟩,⟨Z1068,Z4957,Z1068,Z1068⟩,⟨Z1847,(R Z5737 u127 127),Z1847,Z1847⟩,⟨(R Z2679 u120 120),Z6716,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z389,Z4084,(R Z7656 u94 94),Z389⟩,⟨Z1173,(R (R Z5112 u78 78) u87 87),Z1173,Z1173⟩,⟨(R u56 Z2057 56),Z6032,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2949,(R Z6852 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨Z1400,Z5298,Z1400,Z1400⟩,⟨(R u43 Z2247 43),(R Z6246 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z6999 u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z7301 u16 16),(R u1 Z104 1)⟩,⟨(R Z988 u87 87),Z4838,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5498 u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2525 49),(R Z6494 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3814,Z7464,(R u102 Z289 102)⟩,⟨Z1104,Z5006,Z1104,Z1104⟩,⟨Z1879,Z5796,Z1879,Z1879⟩,⟨(R (R Z2759 u38 38) u62 62),Z6758,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4180 u78 78),(R Z7770 u94 94),(R u65 Z437 65)⟩,⟨Z1218,(R (R Z5164 u78 78) u127 127),Z1218,Z1218⟩,⟨Z2093,Z6084,Z2093,Z2093⟩,⟨(R u43 Z3005 43),Z6903,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z724,(R Z4620 u127 127),Z724,Z724⟩,⟨Z1432,(R Z5330 u87 87),Z1432,Z1432⟩,⟨(R u45 Z2297 45),(R Z6286 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,Z7040,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3620,(R Z7329 u16 16),Z161⟩,⟨Z1004,Z4891,Z1004,Z1004⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z5548 u87 87),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6558 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z344,Z3866,(R Z7569 u94 94),Z344⟩,⟨Z1128,(R Z5055 u127 127),Z1128,Z1128⟩,⟨(R u102 Z1972 102),(R Z5861 u127 127),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6788,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4304,(R Z7792 u94 94),(R u43 Z519 43)⟩,⟨(R Z1275 u26 26),(R Z5207 u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2201,(R Z6130 u92 92),Z2201,Z2201⟩,⟨Z3067,Z6933,Z3067,Z3067⟩⟩,⟨⟨Z809,(R Z4708 u127 127),Z809,Z809⟩,⟨Z1503,Z5379,Z1503,Z1503⟩,⟨(R u109 Z2327 109),Z6334,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3395,Z7100,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32274 ok32274)
