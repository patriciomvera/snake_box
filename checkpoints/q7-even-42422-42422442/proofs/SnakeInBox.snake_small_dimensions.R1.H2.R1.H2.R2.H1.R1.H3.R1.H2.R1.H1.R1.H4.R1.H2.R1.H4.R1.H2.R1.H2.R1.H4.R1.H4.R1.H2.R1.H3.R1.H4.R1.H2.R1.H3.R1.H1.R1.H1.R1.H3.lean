import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350717116456) (lf 57349) (lf 57349)) (node (lf 130304007577771) (lf 1004393985898496014) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 1062946276330930224) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1076488969238724782)) (node (node (lf 1138699) (lf 7822257240352062128152) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430824) (lf 1071972721602969648) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 679955) (lf 16846332141)) (node (node (lf 10671546503) (lf 105564391079976) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 792711603769704462) (lf 34638576115755) (lf 34638576115755)) (lf 2056403) (lf 3227943)) (node (node (lf 1035927981531652230) (lf 109963645616186) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9371810785588751483038) (lf 936838887815741476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16577798375) (lf 3162467))) (node (node (node (lf 1122437) (lf 109963645616186) (lf 1122437) (lf 1122437)) (node (lf 61026184060967) (lf 950357388916310052) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082885) (lf 9002893911361545863218) (lf 114912724082885) (lf 114912724082885)) (lf 16443547861)) (node (node (lf 13758734469) (lf 9150593950447406153752) (lf 13758734469) (lf 13758734469)) (node (lf 133053390676114) (lf 134154579509308) (lf 133053390676114) (lf 133053390676114)) (lf 1098997070630109332) (lf 140204578824383)) (node (node (lf 1532059) (lf 6863008546213539004462) (lf 1532059) (lf 1532059)) (node (lf 4362575931) (lf 747678906030800916) (lf 4362575931) (lf 4362575931)) (lf 1826975) (lf 3391797)) (node (node (lf 11879653543) (lf 9371954898024021098554) (lf 11879653543) (lf 11879653543)) (node (lf 46734412128261) (lf 9445831934216913190948) (lf 46734412128261) (lf 46734412128261)) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 4764852231) (lf 1671244) (lf 4764852231) (lf 4764852231)) (node (lf 97318524510351) (lf 116009617293350) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 1153035862406725692) (lf 114912858300615) (lf 114912858300615)) (lf 9372063017957968363702)) (node (node (lf 927837191354310794) (lf 8264961087021922041886) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11437512784544503578662) (lf 738665109706276872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2023623) (lf 17249018081)) (node (node (lf 999903581552427150) (lf 136351119769646) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576148511) (lf 1098959680723976212) (lf 34638576148511) (lf 34638576148511)) (lf 1990885) (lf 3195205)) (node (node (lf 8560081976655523119240) (lf 9150593976835685220424) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 9445669805729839185958) (lf 15503794375) (lf 15503794375)) (lf 16846266603) (lf 3441023))) (node (node (node (lf 9740061028098481635332) (lf 6862900447727854010392) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384938639) (lf 1044951123436044330) (lf 131403384938639) (lf 131403384938639)) (lf 53331750395977) (lf 16712016089)) (node (node (lf 14295408787) (lf 9371810767442782191646) (lf 14295408787) (lf 14295408787)) (node (lf 12282306713) (lf 801715504489578504) (lf 12282306713) (lf 12282306713)) (lf 14564368537) (lf 3391763)) (node (node (lf 1368103) (lf 8265096208204882935862) (lf 1368103) (lf 1368103)) (node (lf 106115691307167) (lf 9002776810074652622884) (lf 106115691307167) (lf 106115691307167)) (lf 16443580645) (lf 3424597)) (node (node (lf 1053944578930204810) (lf 139652204838996) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 99135164195684672269221896) (lf 1071950177185005610) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906480301) (lf 136349643374616)))) (node (node (node (node (lf 1106053) (lf 109962840309806) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 1004407180038225934) (lf 11879686309) (lf 11879686309)) (node (lf 1663051) (lf 8560226095687728234544) (lf 1663051) (lf 1663051)) (lf 16443662515)) (node (node (lf 1400971) (lf 9371783742546483036184) (lf 1400971) (lf 1400971)) (node (lf 106114751783081) (lf 1153044111965552688) (lf 106114751783081) (lf 106114751783081)) (lf 1744981) (lf 16779215084)) (node (node (lf 1677893641) (lf 113260972589096) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124557991190806554) (lf 1044913185855340558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2056347) (lf 3424553)) (node (node (lf 57727112241189) (lf 112162668904506) (lf 57727112241189) (lf 57727112241189)) (node (lf 70922862583857) (lf 1098968476816998436) (lf 70922862583857) (lf 70922862583857)) (lf 16040911047) (lf 3211625))) (node (node (node (lf 1220741) (lf 136351925076026) (lf 1220741) (lf 1220741)) (node (lf 34637770743847) (lf 950363985986175012) (lf 34637770743847) (lf 34637770743847)) (node (lf 15906480331) (lf 1044939574134423612) (lf 15906480331) (lf 15906480331)) (lf 8121147447)) (node (node (lf 43432789794827) (lf 7600815249972386922526) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852236851) (lf 140746079068220) (lf 7852236851) (lf 7852236851)) (lf 974871) (lf 9445881518900173848766)) (node (node (lf 12550627475) (lf 7084387489496965791790) (lf 12550627475) (lf 12550627475)) (node (lf 1423172670715281452) (lf 6567833605142233874452) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 8657838161) (lf 3424567)) (node (node (lf 15637749927) (lf 109964048269376) (lf 15637749927) (lf 15637749927)) (node (lf 117111747322053) (lf 8560081975002093977638) (lf 117111747322053) (lf 117111747322053)) (lf 136904835670185) (lf 3375481))) (node (node (node (lf 11208302727) (lf 139651802185806) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 1044957720237375526) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717255) (lf 1071986461069115452) (lf 131405532717255) (lf 131405532717255)) (lf 13872528070710259515496)) (node (node (lf 82814444134824463330082835) (lf 7084387480700872769566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388647) (lf 6494001586253917896712) (lf 12282388647) (lf 12282388647)) (lf 1777753) (lf 1157564758855778496)) (node (node (lf 6510092319) (lf 7822257256844736544822) (lf 6510092319) (lf 6510092319)) (node (lf 69823216705567) (lf 747687702123823140) (lf 69823216705567) (lf 69823216705567)) (lf 133056612319460) (lf 3162439)) (node (node (lf 10994520702001000833034) (lf 116561923440716) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15503777927) (lf 8560081977201117233194) (lf 15503777927) (lf 15503777927)) (lf 16040943819) (lf 3244417))) (node (node (node (lf 9740205152083657170948) (lf 9371657641756916432920) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8781442908838841073806) (lf 1153037514493132842) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 114912858317001) (lf 8523833403)) (node (node (lf 14295408773) (lf 116558836432926) (lf 14295408773) (lf 14295408773)) (node (lf 16711688361) (lf 1044909887320457224) (lf 16711688361) (lf 16711688361)) (lf 16711885001) (lf 3522841)) (node (node (lf 10847144907794660253702) (lf 123157516910646) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 105015911309471) (lf 7674638258362913259556) (lf 105015911309471) (lf 105015911309471)) (lf 15906676933) (lf 3408215)) (node (node (lf 33538393350187) (lf 9372063005305799114848) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614601) (lf 8707800044979138199594) (lf 114912455614601) (lf 114912455614601)) (lf 13503584176538450182190) (lf 105563719991326)))) (node (node (node (node (lf 1204359) (lf 1425454) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 950356288330924052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772278987) (lf 855781789896507442) (lf 15772278987) (lf 15772278987)) (lf 2007157)) (node (node (lf 13624270987) (lf 9150503878454858579992) (lf 13624270987) (lf 13624270987)) (node (lf 105564995961004) (lf 116011630624828) (lf 105564995961004) (lf 105564995961004)) (lf 102762974726248130400632900) (lf 69826975227967)) (node (node (lf 10268876937) (lf 9371954888128416448552) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 6272631656766815633428) (lf 102816351084699) (lf 102816351084699)) (lf 6241820749) (lf 3326251)) (node (node (lf 26940786647049) (lf 113262180548666) (lf 26940786647049) (lf 26940786647049)) (node (lf 8657575985) (lf 8560226089090658467876) (lf 8657575985) (lf 8657575985)) (lf 9076870068535266164902) (lf 3178861))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585067) (lf 1044957720103157796) (lf 61027123585067) (lf 61027123585067)) (node (lf 15906480325) (lf 936856480001851452) (lf 15906480325) (lf 15906480325)) (lf 17114800375)) (node (node (lf 113811198697611) (lf 6715398556030482104350) (lf 113811198697611) (lf 113811198697611)) (node (lf 4093943829) (lf 1153044113307729988) (lf 4093943829) (lf 4093943829)) (lf 1777863) (lf 70927023808577)) (node (node (lf 1302559) (lf 8265006131814288850990) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 7010564470111323176980) (lf 35738356244511) (lf 35738356244511)) (lf 140752589668560) (lf 3195197)) (node (node (lf 128104984289445) (lf 9371954901322555981888) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026932878649892996) (lf 855775192826740774) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9150634525732254580904) (lf 3506553))) (node (node (node (lf 13355835527) (lf 139652204838996) (lf 13355835527) (lf 13355835527)) (node (lf 105015105904807) (lf 1004399485335765034) (lf 105015105904807) (lf 105015105904807)) (node (lf 8191291231262545068174) (lf 1153052355081388092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872528070710125199448)) (node (node (lf 12013756563) (lf 8264979101420431556638) (lf 12013756563) (lf 12013756563)) (node (lf 16577454263) (lf 6494019600652427411464) (lf 16577454263) (lf 16577454263)) (lf 5973385241) (lf 3252619)) (node (node (lf 3020234789) (lf 9371783759039157452854) (lf 3020234789) (lf 3020234789)) (node (lf 69823216607263) (lf 6494019616045590200356) (lf 69823216607263) (lf 69823216607263)) (lf 7047258181) (lf 3440973)) (node (node (lf 129204361732267) (lf 136353133035596) (lf 129204361732267) (lf 129204361732267)) (node (lf 40136939708425) (lf 801734196187250730) (lf 40136939708425) (lf 40136939708425)) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 110511187370117) (lf 95667712540696) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 122607358148656) (lf 1450033) (lf 1450033)) (lf 1008921229322191048) (lf 2056379)) (node (node (lf 3691192343) (lf 136350046027806) (lf 3691192343) (lf 3691192343)) (node (lf 136352328237224) (lf 9445777875628221857800) (lf 136352328237224) (lf 136352328237224)) (lf 1007709) (lf 3277089)) (node (node (lf 96218610196615) (lf 139650191573046) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200551866527) (lf 9445525689442251440164) (lf 140200551866527) (lf 140200551866527)) (lf 15369543845) (lf 3359067)) (node (node (lf 59927477723179) (lf 1004393985495842824) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668906181) (lf 9445795908718429044778) (lf 128107668906181) (lf 128107668906181)) (lf 140203773485263) (lf 1294366)))) (node (node (node (node (lf 4630585349) (lf 1490998) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349391) (lf 950352990869733412) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 1062947375842558002) (lf 59928820162629) (lf 59928820162629)) (lf 16712114419)) (node (node (lf 1679499) (lf 116558433779736) (lf 1679499) (lf 1679499)) (node (lf 133603213631667) (lf 127558314950716) (lf 133603213631667) (lf 133603213631667)) (lf 134704738771093) (lf 141304358985967)) (node (node (lf 3959676955) (lf 123156845821996) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078618) (lf 7010501419716539875348) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 778271) (lf 3244337)) (node (node (lf 10920940892388331913224) (lf 9150539925943575281722) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 17248559281) (lf 8707908128071660404772) (lf 17248559281) (lf 17248559281)) (lf 13282128667113555558440) (lf 3342701))) (node (node (node (lf 1543577607) (lf 123158724870216) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 1153037514090479652) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 1044949469739221052) (lf 61028197556239) (lf 61028197556239)) (lf 16577880247)) (node (node (lf 113811198828687) (lf 9371729702649489375262) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387172460931465236) (lf 639585917903945736) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 2023635) (lf 1729453183464112192)) (node (node (lf 105014031999119) (lf 9150503890549486485550) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356146207) (lf 9445534687845413175316) (lf 35738356146207) (lf 35738356146207)) (lf 876647) (lf 3440961)) (node (node (lf 11879653513) (lf 9371864833728054919240) (lf 11879653513) (lf 11879653513)) (node (lf 6912811079) (lf 1062940778772791334) (lf 6912811079) (lf 6912811079)) (lf 7315742763) (lf 3416479))) (node (node (node (lf 1122313) (lf 2031736) (lf 1122313) (lf 1122313)) (node (lf 131404458746027) (lf 950363986388828202) (lf 131404458746027) (lf 131404458746027)) (lf 1712209) (lf 17249018101)) (node (node (lf 5704458261) (lf 7379562407478526738462) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 792708305234821128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120901657) (lf 3178761)) (node (node (lf 125355869667493) (lf 112162400469046) (lf 125355869667493) (lf 125355869667493)) (node (lf 106115691405471) (lf 7674611236765148987428) (lf 106115691405471) (lf 106115691405471)) (lf 7852564549) (lf 3244369)) (node (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (node (lf 57730333745221) (lf 882798990016872490) (lf 57730333745221) (lf 57730333745221)) (lf 15906726093) (lf 112160387203096))) (node (node (node (lf 900812293645844612) (lf 9150404799263056248856) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 1004417077924724784) (lf 35737416605737) (lf 35737416605737)) (lf 123159329751240) (lf 16846315707)) (node (node (lf 10268893319) (lf 7379481348182792060968) (lf 10268893319) (lf 10268893319)) (node (lf 136352328122520) (lf 8707601871202370748430) (lf 136352328122520) (lf 136352328122520)) (lf 1827019) (lf 3309861)) (node (node (lf 819750800968704134) (lf 7822284280641524072506) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 140200551768223) (lf 9002812838871671652388) (lf 140200551768223) (lf 140200551768223)) (lf 7047274567) (lf 3375457)) (node (node (lf 59927477723173) (lf 122604673794056) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 855780690384879664) (lf 128107132035209) (lf 128107132035209)) (lf 131407143362735) (lf 105564391079976))))) (node (node (node (node (node (lf 90117) (lf 109962706092076) (lf 90117) (lf 90117)) (node (lf 11611234469) (lf 950352989393338382) (lf 11611234469) (lf 11611234469)) (node (lf 8560262138234951729288) (lf 1071953475719888944) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1144045712696787118)) (node (node (lf 2885804043) (lf 8264979098121896673304) (lf 2885804043) (lf 2885804043)) (node (lf 1369129474381414440) (lf 1071979318672736304) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1745107) (lf 17248985325)) (node (node (lf 12282224791) (lf 9150449844055423057960) (lf 12282224791) (lf 12282224791)) (node (lf 94902964506261946789871642) (lf 855761998687207438) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1728667) (lf 3260711)) (node (node (lf 1384489) (lf 9150485882748046737466) (lf 1384489) (lf 1384489)) (node (lf 9371810785588483047582) (lf 1044925280483246116) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15638257863) (lf 3228003))) (node (node (node (lf 10000343173) (lf 116560715481146) (lf 10000343173) (lf 10000343173)) (node (lf 34637904994319) (lf 1004400584444756004) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432139) (lf 9445831941913494585394) (lf 14027432139) (lf 14027432139)) (lf 1117027414004498644)) (node (node (lf 1679533) (lf 136349643374616) (lf 1679533) (lf 1679533)) (node (lf 1089973376620322962) (lf 134155384815676) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1098995421161226388) (lf 9445881521099734106334)) (node (node (lf 10671579283) (lf 7084369475098456277038) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026797) (lf 6494019607249497178132) (lf 35738222026797) (lf 35738222026797)) (lf 1843297) (lf 3522869)) (node (node (lf 97318121824393) (lf 136351925076026) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940561512800755716) (lf 765703200144965670) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 128108608430249) (lf 3342703))) (node (node (node (lf 2617434119) (lf 136353133035596) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221931) (lf 122606687060006) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967755) (lf 1062977062656868412) (lf 131405666967755) (lf 131405666967755)) (lf 2039929)) (node (node (lf 927837191354310790) (lf 100066161770526) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11437512784544503578646) (lf 8560027915313891016712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1630359) (lf 17249018049)) (node (node (lf 8191210140077751713934) (lf 139649654702126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705591) (lf 1153002877057728532) (lf 69823216705591) (lf 69823216705591)) (lf 1925351) (lf 3227973)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 6567833617236861780010) (lf 13490512007) (lf 13490512007)) (lf 15906726091) (lf 3473791))) (node (node (node (lf 9740205152082650513412) (lf 7822131139562495524888) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 1062965521945559082) (lf 131404458745999) (lf 131404458745999)) (lf 1513254010252525640) (lf 9445854497302812360920)) (node (node (lf 10268876933) (lf 109961766567966) (lf 10268876933) (lf 10268876933)) (node (lf 16711606441) (lf 855758700152324104) (lf 16711606441) (lf 16711606441)) (lf 15101272265) (lf 3375385)) (node (node (lf 30239724199943) (lf 116560447045686) (lf 30239724199943) (lf 30239724199943)) (node (lf 140200686117039) (lf 9445498667844487168036) (lf 140200686117039) (lf 140200686117039)) (lf 15638241477) (lf 3473749)) (node (node (lf 1053944579064422538) (lf 9372062998708729348180) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 99135754527527676485861384) (lf 1098971775351881770) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1067481769849749676) (lf 92369580261406)))) (node (node (node (node (lf 1138821) (lf 112161863598126) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 1071979316391034894) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 8707800048277673082928) (lf 5302231115) (lf 5302231115)) (lf 16577880243)) (node (node (lf 1663115) (lf 109961363914776) (lf 1663115) (lf 1663115)) (node (lf 106114751766697) (lf 122607492366386) (lf 106114751766697) (lf 106114751766697)) (lf 64327672045637) (lf 17181868268)) (node (node (lf 10330573011789929414664) (lf 9371873823335123632168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 1062927584633257998) (lf 105015911276715) (lf 105015911276715)) (lf 1126021966727823514) (lf 3162411)) (node (node (lf 26940786663433) (lf 9150503897146556252218) (lf 26940786663433) (lf 26940786663433)) (node (lf 8657575999) (lf 1153011673150750756) (lf 8657575999) (lf 8657575999)) (lf 16040911015) (lf 3228009))) (node (node (node (lf 1351813) (lf 139650460008506) (lf 1351813) (lf 1351813)) (node (lf 25841409253391) (lf 1004407181514620964) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 1062953972912341052) (lf 130306155323589) (lf 130306155323589)) (lf 7986896951)) (node (node (lf 9961593105863866925062) (lf 92369580261406) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3422855189) (lf 140752454680636) (lf 3422855189) (lf 3422855189)) (lf 103367511432038938879508502) (lf 9408965512754617893054)) (node (node (lf 12550627467) (lf 102266258800686) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 792714902304587796) (lf 1564735) (lf 1564735)) (lf 106390194929471084095537232) (lf 3506487)) (node (node (lf 128104447402121) (lf 112163071557696) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 9445525690541763067942) (lf 117111478853765) (lf 117111478853765)) (lf 1117020816129425608) (lf 3408249))) (node (node (node (lf 13355786375) (lf 123159530176596) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155279) (lf 1071979318001647654) (lf 105015240155279) (lf 105015240155279)) (node (lf 113813078204559) (lf 1099008059235991612) (lf 113813078204559) (lf 113813078204559)) (lf 13872528070710259515480)) (node (node (lf 10134659219) (lf 7379535385880762466334) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 747672308961034248) (lf 12282388631) (lf 12282388631)) (lf 6510288981) (lf 3162371)) (node (node (lf 6510092313) (lf 8264979114614571089974) (lf 6510092313) (lf 6510092313)) (node (lf 34638307647519) (lf 7674593222366639472676) (lf 34638307647519) (lf 34638307647519)) (lf 1876069) (lf 3375433)) (node (node (lf 10994736881380318609451) (lf 123158993305676) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1035941177416278150) (lf 8707655929791062081578) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040943787) (lf 3342721))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959783715651726) (lf 1153044111562899498) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 123709085573325) (lf 2089211)) (node (node (lf 954846693886673028) (lf 9371900839435329765406) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711688345) (lf 1062924286098374664) (lf 16711688345) (lf 16711688345)) (lf 14564270233) (lf 3359007)) (node (node (lf 10847144912192706764806) (lf 9150593966940080570422) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 140200551866551) (lf 8560081973902582349860) (lf 140200551866551) (lf 140200551866551)) (lf 15906676901) (lf 3424599)) (node (node (lf 59926672416811) (lf 139654620758136) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 9445669807928862441514) (lf 128106595147913) (lf 128106595147913)) (lf 13503516619794991923246) (lf 112160789856286)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 801722103908155412) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 882803388063383602) (lf 13893197963) (lf 13893197963)) (lf 7852679253)) (node (node (lf 11476885643) (lf 113259898847256) (lf 11476885643) (lf 11476885643)) (node (lf 105564995961000) (lf 116012436029500) (lf 105564995961000) (lf 105564995961000)) (lf 102762089264516544363790356) (lf 115457138711704186634616894)) (node (node (lf 14563877013) (lf 136350717116456) (lf 14563877013) (lf 14563877013)) (node (lf 138001260109995) (lf 6493992585651732906004) (lf 138001260109995) (lf 138001260109995)) (lf 794719) (lf 3440941)) (node (node (lf 57727649128485) (lf 9150512904345811009594) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806492703664705601584) (lf 8707800041680603316260) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1908841) (lf 3195245))) (node (node (node (lf 13221798021) (lf 1572928) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 1062965521542905892) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027697860) (lf 1062957271447273532) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16712130791)) (node (node (lf 96217938911367) (lf 6862972508620426952734) (lf 96217938911367) (lf 96217938911367)) (node (lf 7852236837) (lf 1153037517043269712) (lf 7852236837) (lf 7852236837)) (lf 2023641) (lf 70927023611969)) (node (node (lf 4228112399) (lf 105564793733166) (lf 4228112399) (lf 4228112399)) (node (lf 69823350956091) (lf 7231925398996240449556) (lf 69823350956091) (lf 69823350956091)) (lf 1153045214564909264) (lf 3277119)) (node (node (lf 11342749833) (lf 136352327729216) (lf 11342749833) (lf 11342749833)) (node (lf 1026937276696404100) (lf 882796790993616934) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1117020816129196200) (lf 3539321))) (node (node (node (lf 11208417415) (lf 1835104) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 950357389318963242) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 1153055653616320572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712130805)) (node (node (lf 7748434236364146507923) (lf 102265185058846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282290327) (lf 765686707470549000) (lf 12282290327) (lf 12282290327)) (lf 8120967257) (lf 3293443)) (node (node (lf 10773348923201055662084) (lf 105565330604086) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 96111964126363120197550110) (lf 6567806592340562624548) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7047258149) (lf 3457357)) (node (node (lf 102815948431499) (lf 116562057658446) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 7674647268860702900266) (lf 57729259986953) (lf 57729259986953)) (lf 1639370194860933164) (lf 102264782405656))) (node (node (node (lf 110512261243017) (lf 6863008534118911098904) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189365801) (lf 950363986791481392) (lf 26941189365801) (lf 26941189365801)) (lf 1008921229322191048) (lf 17114816755)) (node (node (lf 3691241495) (lf 139648580960286) (lf 3691241495) (lf 3691241495)) (node (lf 136352328237208) (lf 666610814203101198) (lf 136352328237208) (lf 136352328237208)) (lf 778315) (lf 3178789)) (node (node (lf 127005338443943) (lf 9372062982216054931510) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015642808479) (lf 801730897652367396) (lf 105015642808479) (lf 105015642808479)) (lf 1892455) (lf 3391835)) (node (node (lf 33538393350181) (lf 950352988990685192) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 801737494722134064) (lf 128106595131529) (lf 128106595131529)) (lf 140203773485231) (lf 136350046027806)))) (node (node (node (node (lf 2483200005) (lf 136351656640566) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060971) (lf 1004396186398179364) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124504285802504266) (lf 1071954575231516722) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16443662549)) (node (node (lf 13758734475) (lf 9150539907251877609496) (lf 13758734475) (lf 13758734475)) (node (lf 102266796662930) (lf 129756532932668) (lf 102266796662930) (lf 102266796662930)) (lf 134704470204565) (lf 141304358953151)) (node (node (lf 1302683) (lf 9150593961442522431532) (lf 1302683) (lf 1302683)) (node (lf 1126004372998013082) (lf 7674584206371291693076) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843423) (lf 3260721)) (node (node (lf 97318121824421) (lf 9371900854828492554298) (lf 97318121824421) (lf 97318121824421)) (node (lf 140750441922736) (lf 8781713118765142343716) (lf 140750441922736) (lf 140750441922736)) (lf 13282196222757367775272) (lf 3162479))) (node (node (node (lf 2617319431) (lf 1638472) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585039) (lf 1153044111160246308) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197523471) (lf 1062963868517138492) (lf 61028197523471) (lf 61028197523471)) (lf 17114783975)) (node (node (lf 783713206178758790) (lf 6863008537417445982238) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1387172460260261908) (lf 6125057697579801018376) (lf 1387172460260261908) (lf 1387172460260261908)) (lf 1728663) (lf 17249067257)) (node (node (lf 999886538786652302) (lf 123156980039726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956079) (lf 855765297222090772) (lf 69823350956079) (lf 69823350956079)) (lf 1594336947366314084) (lf 3522881)) (node (node (lf 15637815465) (lf 113263120072776) (lf 15637815465) (lf 15637815465)) (node (lf 4899528711) (lf 1071947978161750054) (lf 4899528711) (lf 4899528711)) (lf 7449960491) (lf 3359103))) (node (node (node (lf 40133852209159) (lf 2080894) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384971407) (lf 950367284923760682) (lf 131403384971407) (lf 131403384971407)) (lf 44535523156041) (lf 16712114409)) (node (node (lf 5704425477) (lf 7527136360068471586846) (lf 5704425477) (lf 5704425477)) (node (lf 12953510057) (lf 8560081958509419560968) (lf 12953510057) (lf 12953510057)) (lf 15101272277) (lf 3293449)) (node (node (lf 1026915284316102788) (lf 9150503894947532996662) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140200686117051) (lf 8560054952304818077732) (lf 140200686117051) (lf 140200686117051)) (lf 7852564517) (lf 3293521)) (node (node (lf 837765199746654346) (lf 9150593983432754987092) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57729259970569) (lf 936842186350624810) (lf 57729259970569) (lf 57729259970569)) (lf 15906726061) (lf 116558433779736))) (node (node (node (lf 7379454317793297612932) (lf 9371765728147973521432) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11215908654132681343016) (lf 1044957720908464176) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 123159329734856) (lf 16846250171)) (node (node (lf 12282175639) (lf 95668786282536) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 747675607495917582) (lf 1531963) (lf 1531963)) (lf 2056415) (lf 3326245)) (node (node (lf 1035927981531660455) (lf 8265006138411358617658) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7084410014100092207262) (lf 9445534696641506197540) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7047274535) (lf 3408225)) (node (node (lf 11068532865974057410602) (lf 1044957718224109576) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 128107668906121) (lf 882802288551755824) (lf 128107668906121) (lf 128107668906121)) (lf 140203773255855) (lf 109962437656616))))) (node (node (node (node (node (lf 90119) (lf 116559775957036) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 1004399483456716814) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 1098975073886765104) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1144045712428351662)) (node (node (lf 1171595) (lf 102264782405656) (lf 1171595) (lf 1171595)) (node (lf 97318524526761) (lf 1098994319367241776) (lf 97318524526761) (lf 97318524526761)) (lf 1990867) (lf 17181917428)) (node (node (lf 12282159239) (lf 9371810772940340330536) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 882783596854083598) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2056395) (lf 3309863)) (node (node (lf 26940786663461) (lf 9371846811632964010042) (lf 26940786663461) (lf 26940786663461)) (node (lf 9371806279240076607646) (lf 1062939679261163556) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15638257831) (lf 3309923))) (node (node (node (lf 11074084997) (lf 123157785346106) (lf 11074084997) (lf 11074084997)) (node (lf 61027123601455) (lf 116009483075620) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886871749) (lf 882809985133166652) (lf 130305886871749) (lf 130305886871749)) (lf 2023543)) (node (node (lf 112161729888388) (lf 139648178307096) (lf 112161729888388) (lf 112161729888388)) (node (lf 4094058533) (lf 140746078969916) (lf 4094058533) (lf 4094058533)) (lf 778329) (lf 9445881521099733975230)) (node (node (lf 10671579275) (lf 100067235512366) (lf 10671579275) (lf 10671579275)) (node (lf 4094124077) (lf 6567806583544469602324) (lf 4094124077) (lf 4094124077)) (lf 8657838173) (lf 3359031)) (node (node (lf 128104984289447) (lf 139650460008506) (lf 128104984289447) (lf 128104984289447)) (node (lf 11953940565910847266820) (lf 792724797909237798) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 136904835899561) (lf 3482023))) (node (node (node (lf 9597689991) (lf 123159127523406) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155303) (lf 1004407181648838694) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 1071984262045827132) (lf 114912858300559) (lf 114912858300559)) (lf 70926621122665)) (node (node (lf 7600842271574514024582) (lf 9150404802561591132190) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11437512784544503480342) (lf 8707601867903835865096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 2023575) (lf 17248821441)) (node (node (lf 4362330137) (lf 9372062977818008420398) (lf 4362330137) (lf 4362330137)) (node (lf 34638576082975) (lf 6272640672762163413028) (lf 34638576082975) (lf 34638576082975)) (lf 1990887) (lf 3293509)) (node (node (lf 32438747504683) (lf 9372062992111659581512) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503843527) (lf 792726996932493354) (lf 15503843527) (lf 15503843527)) (lf 15906726059) (lf 3506559))) (node (node (node (lf 79791760605869319544422404) (lf 86871619387416) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7010555477762724118670) (lf 1071972721200316458) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1513262256791076936) (lf 2056315)) (node (node (lf 14295441557) (lf 113260301500446) (lf 14295441557) (lf 14295441557)) (node (lf 16711606425) (lf 882780298319200264) (lf 16711606425) (lf 16711606425)) (lf 16711950553) (lf 3424537)) (node (node (lf 10846928735012546469894) (lf 9150539923744552026166) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 140200686117023) (lf 6567833613938326896676) (lf 140200686117023) (lf 140200686117023)) (lf 15638241445) (lf 3539285)) (node (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1153014971685634090) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 100066161770526)))) (node (node (node (node (lf 1204357) (lf 113261375242286) (lf 1204357) (lf 1204357)) (node (lf 15906250925) (lf 1153044109683851278) (lf 15906250925) (lf 15906250925)) (node (lf 5167996939) (lf 9445669811227397324848) (lf 5167996939) (lf 5167996939)) (lf 16846315699)) (node (node (lf 10403045515) (lf 9150485864056349065240) (lf 10403045515) (lf 10403045515)) (node (lf 864788446912544936) (lf 1099000916571226162) (lf 864788446912544936) (lf 864788446912544936)) (lf 51132995510293) (lf 2089087)) (node (node (lf 10268893333) (lf 116559507521576) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 1071934784022216718) (lf 105015911211163) (lf 105015911211163)) (lf 6510321749) (lf 3195179)) (node (node (lf 57727649128487) (lf 9371864826031473524794) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575921) (lf 8707718976887310499876) (lf 4362575921) (lf 4362575921)) (lf 16577781927) (lf 3309929))) (node (node (node (lf 1613957) (lf 109964048269376) (lf 1613957) (lf 1613957)) (node (lf 61026049810471) (lf 950373881590972452) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432133) (lf 1071961172301299772) (lf 14027432133) (lf 14027432133)) (lf 8523800631)) (node (node (lf 96217938911371) (lf 9150359766565317345310) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852154917) (lf 1044957721847988286) (lf 7852154917) (lf 7852154917)) (lf 1777875) (lf 2105473)) (node (node (lf 1269909) (lf 9150422825756193669166) (lf 1269909) (lf 1269909)) (node (lf 35738356244535) (lf 9002803822876323872788) (lf 35738356244535) (lf 35738356244535)) (lf 123709958062288) (lf 3522871)) (node (node (lf 11879653541) (lf 113262583201856) (lf 11879653541) (lf 11879653541)) (node (lf 1026937276964864197) (lf 801731997163995174) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1117020816129425576) (lf 3424633))) (node (node (node (lf 10134610055) (lf 1736788) (lf 10134610055) (lf 10134610055)) (node (lf 131404458762415) (lf 1153044111294464038) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405532717199) (lf 1153051255569743932) (lf 131405532717199) (lf 131405532717199)) (lf 13872496543863466164312)) (node (node (lf 12013707411) (lf 7527109338470707314718) (lf 12013707411) (lf 12013707411)) (node (lf 16577388723) (lf 8560036922513145774088) (lf 16577388723) (lf 16577388723)) (lf 5973385289) (lf 3187075)) (node (node (lf 158336117375006) (lf 102266795671606) (lf 158336117375006) (lf 158336117375006)) (node (lf 69823216672815) (lf 8560036937906308562980) (lf 69823216672815) (lf 69823216672815)) (lf 7315726437) (lf 3408201)) (node (node (lf 10994736874783114616842) (lf 9150593979034708475980) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1646665) (lf 9002803834970951778346) (lf 1646665) (lf 1646665)) (lf 16846250155) (lf 86871619387416))) (node (node (node (lf 110511187370119) (lf 9150359763266782461976) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715618958) (lf 801737496265637936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 123709085573321) (lf 2056435)) (node (node (lf 2080579607) (lf 123155906297886) (lf 2080579607) (lf 2080579607)) (node (lf 16711491737) (lf 1071931485487333384) (lf 16711491737) (lf 16711491737)) (lf 16711884953) (lf 3440927)) (node (node (lf 10847144912193109417990) (lf 9371954895824997842998) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 105015911243935) (lf 8707655926492527198244) (lf 105015911243935) (lf 105015911243935)) (lf 16443547845) (lf 3490135)) (node (node (lf 33538124898341) (lf 116009886015530) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035269) (lf 8707908131370195288106) (lf 128107132035269) (lf 128107132035269)) (lf 13503584176538449985582) (lf 116558836432926)))) (node (node (node (node (lf 80273610948740) (lf 116560447045686) (lf 80273610948740) (lf 80273610948740)) (node (lf 26941189349415) (lf 116008409333780) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053955576194228362) (lf 936846584397135922) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8121131093)) (node (node (lf 13624500363) (lf 9150512885654113337368) (lf 13624500363) (lf 13624500363)) (node (lf 105564995944616) (lf 122609505796156) (lf 105564995944616) (lf 105564995944616)) (lf 102762974726248130400632852) (lf 115457138711701987074490430)) (node (node (lf 14563877001) (lf 139649252048936) (lf 14563877001) (lf 14563877001)) (node (lf 855786745484361882) (lf 6567779561946705330196) (lf 855786745484361882) (lf 855786745484361882)) (lf 778319) (lf 3178801)) (node (node (lf 57727112224777) (lf 8265096210403906191418) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575601) (lf 9002947946860493013028) (lf 12953575601) (lf 12953575601)) (lf 66527500509225) (lf 3244397))) (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 1062972118612672548) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 1071964470836232252) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 113810124955783) (lf 7084333437505344225310) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852236821) (lf 1153049062921994344) (lf 7852236821) (lf 7852236821)) (lf 1777815) (lf 70926620958785)) (node (node (lf 86441664369572064459407374) (lf 9150449847353957941294) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 7674647256766074994708) (lf 35738356211743) (lf 35738356211743)) (lf 843877) (lf 3350935)) (node (node (lf 15637749925) (lf 139650862661696) (lf 15637749925) (lf 15637749925)) (node (lf 1026937276964839556) (lf 936839987327369254) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1117020815994978472) (lf 3187075))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 116009885728810) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 8707800059272789360708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17249018103)) (node (node (lf 1220629) (lf 9150422816960100646942) (lf 1220629) (lf 1220629)) (node (lf 16577388711) (lf 8707628889501600137224) (lf 16577388711) (lf 16577388711)) (lf 8120901705) (lf 3350935)) (node (node (lf 125905692598437) (lf 9371810780636921724982) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405495) (lf 765702100633337892) (lf 106115691405495) (lf 106115691405495)) (lf 7315693637) (lf 3440975)) (node (node (lf 129205167038635) (lf 123159127523406) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 9002812842170206535722) (lf 57729796874309) (lf 57729796874309)) (lf 13429720636300764741676) (lf 105563317338136))) (node (node (node (lf 756688309476966532) (lf 7822239225953552613400) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416622125) (lf 1004407182319927344) (lf 35737416622125) (lf 35737416622125)) (lf 114912791199944) (lf 17114816747)) (node (node (lf 10268893331) (lf 9372062969021915398174) (lf 10268893331) (lf 10268893331)) (node (lf 136351657033880) (lf 6272631653468280750094) (lf 136351657033880) (lf 136351657033880)) (lf 1007643) (lf 3195173)) (node (node (lf 127005875314855) (lf 7379562422871689527354) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833775) (lf 7010564478907416199204) (lf 140200551833775) (lf 140200551833775)) (lf 7449944167) (lf 3490139)) (node (node (lf 59926672416805) (lf 1004399483054063624) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 7674647272159237783600) (lf 128107668971721) (lf 128107668971721)) (lf 140203773452495) (lf 139648580960286)))) (node (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994343) (lf 950356289404665892) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124504285601153092) (lf 1098976173398392882) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16712114405)) (node (node (lf 1417349) (lf 9371900836136794882072) (lf 1417349) (lf 1417349)) (node (lf 133053390700723) (lf 129757338239036) (lf 133053390700723) (lf 133053390700723)) (lf 1098997070630109380) (lf 141304358887615)) (node (node (lf 1269907) (lf 9371954890327439704108) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 9002749779680795328532) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1827023) (lf 3309873)) (node (node (lf 11342766245) (lf 123157785346106) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 9445795905419894161444) (lf 1613893) (lf 1613893)) (lf 13282196222757233557544) (lf 3211631))) (node (node (node (lf 4764803079) (lf 136352864600136) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510375) (lf 950352991003951142) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465358) (lf 1071971067906097212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783927)) (node (node (lf 927828394254614662) (lf 7084369466302363254814) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 6272631650169745866760) (lf 1499191) (lf 1499191)) (lf 1827015) (lf 17249067233)) (node (node (lf 999903581552459926) (lf 9150593962542034059310) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823350956063) (lf 936830091722719252) (lf 69823350956063) (lf 69823350956063)) (lf 1892581) (lf 3547567)) (node (node (lf 128104984289417) (lf 116561655005256) (lf 128104984289417) (lf 128104984289417)) (node (lf 12027736546106405347334) (lf 1153012772662378534) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7181262891) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 139654620758136) (lf 40133852209157) (lf 40133852209157)) (node (lf 105015105872015) (lf 950373881993625642) (lf 105015105872015) (lf 105015105872015)) (lf 53331750412365) (lf 16712114393)) (node (node (lf 10268876947) (lf 7822284265248361283614) (lf 10268876947) (lf 10268876947)) (node (lf 12953510041) (lf 8707655911099364409352) (lf 12953510041) (lf 12953510041)) (lf 14564368585) (lf 3326217)) (node (node (lf 125355601207428) (lf 9371864823832450269238) (lf 125355601207428) (lf 125355601207428)) (node (lf 106115691372703) (lf 8707628904894762926116) (lf 106115691372703) (lf 106115691372703)) (lf 6778560549) (lf 3375445)) (node (node (lf 1053944579064430763) (lf 9371954912317672259668) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729796874249) (lf 1044928579018129450) (lf 57729796874249) (lf 57729796874249)) (lf 15906676941) (lf 123155503644696))) (node (node (node (lf 900812294652502150) (lf 7379535382582227583000) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369121227842879528) (lf 1062965522348212272) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1728595) (lf 17249034485)) (node (node (lf 10671546515) (lf 7600878305864728363048) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 765690006005432334) (lf 34638710399019) (lf 34638710399019)) (lf 1826971) (lf 3162407)) (node (node (lf 1035923583082487942) (lf 105565599039546) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9371810785588751548590) (lf 855774093315112996) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 7449927719) (lf 3490145)) (node (node (lf 97318390292645) (lf 1153044109281198088) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 936845484885508144) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1144045712696983758) (lf 123156577386536))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1409068) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15906218155) (lf 116008006680590) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443753096) (lf 1153018270220517424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577896691)) (node (node (lf 1269899) (lf 9150422813661565763608) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 1099000916437008432) (lf 106114751783085) (lf 106114751783085)) (lf 1728659) (lf 17181917420)) (node (node (lf 1253401) (lf 112161460944936) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 936826793187835918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1663131) (lf 3326247)) (node (node (lf 22542605918217) (lf 8265060181606887161914) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 1071946878650122276) (lf 1581121) (lf 1581121)) (lf 16577847527) (lf 3178857))) (node (node (node (lf 13221568645) (lf 1523770) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 122606552842276) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980293) (lf 936853181466918972) (lf 13758980293) (lf 13758980293)) (lf 8523817079)) (node (node (lf 1171471) (lf 9372062965723380514840) (lf 1171471) (lf 1171471)) (node (lf 4094058517) (lf 140751649374268) (lf 4094058517) (lf 4094058517)) (lf 974937) (lf 9445881521099197104318)) (node (node (lf 12550660251) (lf 9150404811357684154414) (lf 12550660251) (lf 12550660251)) (node (lf 4362575917) (lf 765693304540315668) (lf 4362575917) (lf 4362575917)) (lf 8657838169) (lf 3408183)) (node (node (lf 11342766217) (lf 9372062984415078187066) (lf 11342766217) (lf 11342766217)) (node (lf 11953940565911115702276) (lf 7674638259462424887334) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 128108474212521) (lf 3252619))) (node (node (node (lf 10134560903) (lf 1687630) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 1004417077253636134) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1153049056546455612) (lf 131405666967695) (lf 131405666967695)) (lf 113643749955258445950943320)) (node (node (lf 1204243) (lf 9371765731446508404766) (lf 1204243) (lf 1204243)) (node (lf 12819292339) (lf 9445471630853560107016) (lf 12819292339) (lf 12819292339)) (lf 9076798002143725928598) (lf 141303956119745)) (node (node (lf 6509813785) (lf 7084387493895012302902) (lf 6509813785) (lf 6509813785)) (node (lf 69823216705583) (lf 6494001601647080685604) (lf 69823216705583) (lf 69823216705583)) (lf 1990891) (lf 3342661)) (node (node (lf 58827831894059) (lf 113263388508236) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893165191) (lf 7674638261661448142890) (lf 13893165191) (lf 13893165191)) (lf 16846282987) (lf 3539327))) (node (node (node (lf 9740205152083657170950) (lf 9150296712871999160344) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8781505959783715651750) (lf 1098994318964588586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1513262256791060552) (lf 8523833459)) (node (node (lf 117108257235077) (lf 9150512888952648220702) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953395353) (lf 936823494652952584) (lf 12953395353) (lf 12953395353)) (lf 15101272217) (lf 3490073)) (node (node (lf 10847144912193109426215) (lf 9371900852629469298742) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 105015911309487) (lf 792723698397610020) (lf 105015911309487) (lf 105015911309487)) (lf 16443613413) (lf 3359063)) (node (node (lf 26941055131685) (lf 139653010145376) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 8707718980185845383210) (lf 110514274869385) (lf 110514274869385)) (lf 69826438094895) (lf 102265185058846)))) (node (node (node (node (lf 1138823) (lf 123156980039726) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 950352989795991572) (lf 15906218149) (lf 15906218149)) (node (lf 13893214411) (lf 8707908134668730171440) (lf 13893214411) (lf 13893214411)) (lf 9224480056519836713138)) (node (node (lf 11476787339) (lf 112160387203096) (lf 11476787339) (lf 11476787339)) (node (lf 97318457409704) (lf 122608297689148) (lf 97318457409704) (lf 97318457409704)) (lf 64327135043605) (lf 70927023726655)) (node (node (lf 10268893321) (lf 123156577386536) (lf 10268893321) (lf 10268893321)) (node (lf 138001528610987) (lf 1152999578522845198) (lf 138001528610987) (lf 138001528610987)) (lf 6510321741) (lf 3244331)) (node (node (lf 57727112241161) (lf 7822347331036307374138) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575997) (lf 7674728330355460833316) (lf 8657575997) (lf 8657575997)) (lf 15503777959) (lf 3342697))) (node (node (node (lf 11074183301) (lf 112163071557696) (lf 11074183301) (lf 11074183301)) (node (lf 34637770743823) (lf 1004417077119418404) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906513101) (lf 1153025966801928252) (lf 15906513101) (lf 15906513101)) (lf 16712130803)) (node (node (lf 113810124955787) (lf 9371720695450234617886) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852154901) (lf 1071979319612260414) (lf 7852154901) (lf 7852154901)) (lf 1827033) (lf 70927023808609)) (node (node (lf 1261716) (lf 9371783754641110941742) (lf 1261716) (lf 1261716)) (node (lf 35738356244527) (lf 801722101559345172) (lf 35738356244527) (lf 35738356244527)) (lf 140752589668568) (lf 3391803)) (node (node (lf 97318121808009) (lf 123158187999296) (lf 97318121808009) (lf 97318121808009)) (node (lf 954875284611965060) (lf 7674647266661679644710) (lf 954875284611965060) (lf 954875284611965060)) (lf 1049465172316979368) (lf 3449251))) (node (node (node (lf 11208351879) (lf 136353669906516) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 950356289807319082) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 1099009158747635772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13872528070710259417176)) (node (node (lf 12013723795) (lf 7822257243650597011486) (lf 12013723795) (lf 12013723795)) (node (lf 12819292327) (lf 9445480638052814864392) (lf 12819292327) (lf 12819292327)) (lf 8120901717) (lf 3227907)) (node (node (lf 1351717) (lf 9150422830154240180278) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 9445480653445977653284) (lf 69823216672799) (lf 69823216672799)) (lf 7852597349) (lf 3391821)) (node (node (lf 102816082665643) (lf 9371954907919625748556) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259987013) (lf 9445525692740786323498) (lf 57729259987013) (lf 57729259987013)) (lf 15772246187) (lf 92369177608216))) (node (node (node (lf 110512261111943) (lf 6862972505321892069400) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781505959233624260750) (lf 116010288382000) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 123709085556937) (lf 2056427)) (node (node (lf 1677910023) (lf 9371954882630858309662) (lf 1677910023) (lf 1677910023)) (node (lf 105565331456152) (lf 1152996279987961864) (lf 105565331456152) (lf 105565331456152)) (lf 778333) (lf 3490079)) (node (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866543) (lf 9002803831672416895012) (lf 140200551866543) (lf 140200551866543)) (lf 16443547813) (lf 3539287)) (node (node (lf 59926403964965) (lf 1004392885984198664) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 8781713122063677227050) (lf 114912455598217) (lf 114912455598217)) (lf 13503584176538181550126) (lf 123155906297886)))) (node (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994347) (lf 1004393987374891044) (lf 34637904994347) (lf 34637904994347)) (node (lf 1679437) (lf 1044932977064640562) (lf 1679437) (lf 1679437)) (lf 7852564565)) (node (node (lf 1417355) (lf 8265096191712208519192) (lf 1417355) (lf 1417355)) (node (lf 3959873587) (lf 127557509644348) (lf 3959873587) (lf 3959873587)) (lf 102762974708232082422267924) (lf 115457101795695841518534718)) (node (node (lf 972861642219094152) (lf 9371846803936382615596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078634) (lf 738671706776043540) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1040479) (lf 3211569)) (node (node (lf 57727649128457) (lf 116560715481146) (lf 57727649128457) (lf 57727649128457)) (node (lf 17248559295) (lf 9445669804630327558180) (lf 17248559295) (lf 17248559295)) (lf 13282196222757368004648) (lf 3309933))) (node (node (node (lf 1006706695) (lf 112163608428616) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585063) (lf 1099000915631702052) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806735) (lf 1153029265336860732) (lf 61028331806735) (lf 61028331806735)) (lf 17114783987)) (node (node (lf 113811198697607) (lf 9150368773764572102686) (lf 113811198697607) (lf 113811198697607)) (node (lf 7852040213) (lf 1153052361456877678) (lf 7852040213) (lf 7852040213)) (lf 1728711) (lf 14167680482238152835136)) (node (node (lf 105014032031887) (lf 9371810776238875213870) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956087) (lf 9002812830075578630164) (lf 69823350956087) (lf 69823350956087)) (lf 876645) (lf 3375425)) (node (node (lf 128104447385737) (lf 112163608428616) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302198343) (lf 1044926379994873894) (lf 5302198343) (lf 5302198343)) (lf 7449976939) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 139653010145376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015105904783) (lf 122606955495466) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 9445777908613570691140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130793)) (node (node (lf 5704425491) (lf 9371783745845017919518) (lf 5704425491) (lf 5704425491)) (node (lf 105015642841255) (lf 6567833598545164107784) (lf 105015642841255) (lf 105015642841255)) (lf 5973286937) (lf 3547567)) (node (node (lf 94569275629700) (lf 109963377180726) (lf 94569275629700) (lf 94569275629700)) (node (lf 106115691405487) (lf 7010528450110397169700) (lf 106115691405487) (lf 106115691405487)) (lf 7315693605) (lf 3457359)) (node (node (lf 102816082649227) (lf 9372062995410194464846) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535120437257) (lf 855777391849996330) (lf 44535120437257) (lf 44535120437257)) (lf 13429720636300764741676) (lf 109961363914776))) (node (node (node (lf 900803497552822404) (lf 100065759117336) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622121) (lf 950367285326413872) (lf 35737416622121) (lf 35737416622121)) (lf 123159329751244) (lf 17114816699)) (node (node (lf 10671562903) (lf 94569274638376) (lf 10671562903) (lf 10671562903)) (node (lf 1116998272919339160) (lf 738668408241160206) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 104576584825608356753915930) (lf 3227941)) (node (node (lf 127005875364007) (lf 7527136375461634375738) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833759) (lf 7674647265562168016932) (lf 140200551833759) (lf 140200551833759)) (lf 7986815079) (lf 3318163)) (node (node (lf 59927477755949) (lf 116007604027400) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311039013001) (lf 9002812845468741419056) (lf 119311039013001) (lf 119311039013001)) (lf 140203773452463) (lf 102265856147496)))) (node (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 1004399484933111844) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285802504260) (lf 1153019369732145202) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 16712114389)) (node (node (lf 1679493) (lf 123155503644696) (lf 1679493) (lf 1679493)) (node (lf 133053122240658) (lf 130856044576828) (lf 133053122240658) (lf 133053122240658)) (lf 972894631594852500) (lf 140204578889919)) (node (node (lf 1269899) (lf 139649520484396) (lf 1269899) (lf 1269899)) (node (lf 9224227823600260169882) (lf 9445471637450629873684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2089183) (lf 3326257)) (node (node (lf 92919941079177) (lf 9150593969139103825978) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412161093) (lf 9003083054849314373668) (lf 46734412161093) (lf 46734412161093)) (lf 136904835915977) (lf 3244399))) (node (node (node (lf 2617368583) (lf 123158993305676) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155307) (lf 1004399485067329574) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644899552838074382) (lf 1098992666072973372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577781943)) (node (node (lf 927837190347636870) (lf 7822239229252087496734) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11437260579116744491030) (lf 6493992579054663139336) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1826967) (lf 17249067201)) (node (node (lf 999903581552459918) (lf 9371954891426951331886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576148527) (lf 1044916484390223892) (lf 34638576148527) (lf 34638576148527)) (lf 1925349) (lf 3178821)) (node (node (lf 15637749897) (lf 123158724870216) (lf 15637749897) (lf 15637749897)) (node (lf 13893181639) (lf 8560226090190170095654) (lf 13893181639) (lf 13893181639)) (lf 16040960235) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 6715326495137909162008) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458746023) (lf 1004417077522071594) (lf 131404458746023) (lf 131404458746023)) (lf 53331750412361) (lf 17249018089)) (node (node (lf 117108257235091) (lf 105563719991326) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711688375) (lf 9445525674049088651272) (lf 16711688375) (lf 16711688375)) (lf 16711885013) (lf 3162383)) (node (node (lf 125355869642884) (lf 113261912113206) (lf 125355869642884) (lf 125355869642884)) (node (lf 140200686117047) (lf 8781415881189735350308) (lf 140200686117047) (lf 140200686117047)) (lf 15906709733) (lf 3391829)) (node (node (lf 1053937981860438154) (lf 136353669906516) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 99135754527527676485877828) (lf 1062942977796046890) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906676909) (lf 1245208))) (node (node (node (lf 900812294652502148) (lf 7527109335172172431384) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369129474381430828) (lf 1062972119417978928) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 696403) (lf 17249034477)) (node (node (lf 12282159251) (lf 8265006128515753967656) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 8707628892800135020558) (lf 33539064487979) (lf 33539064487979)) (lf 1728715) (lf 3211559)) (node (node (lf 1035927981128999046) (lf 9371810782835944980538) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 9371810785588751548574) (lf 882795691481989156) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16040927463) (lf 3514795)) (node (node (lf 11879686315) (lf 950349690858405902) (lf 11879686315) (lf 11879686315)) (node (lf 7969930299079227113608) (lf 1044931877553012784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1144045712696983726) (lf 1376296))))))
set_option maxRecDepth 524288 in
private def p23725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1282369c0070eee1b4a6d6c4831b59357e28f8d5e9bab130c08b4dd38a363746273852e8943120c2504dcf8a3e1aec31886a48943187c2504c638a42318a6e6cdc10c95372e207850a9b93037c00a4dc787d2131a6e2c63d1b0b147c35f8d849ae714846b94d5f86d6357a6e1c447018137062ce87aa9b7f1854325430782320b0c18387270e5f1ee43974dbd80420292392c7bd0e4936ee1cf8c129b7317cc6d84db7810a005267dc64b19f61c926dacd7f0f5136ce1db87678f7a1d9c2554db18c6e18ec2a44daf8ace178a6d6c4e109411cee39e873a8eaf1e943ab4dab8c5231826d4c6c50a5d369e290837118c519ee35e852e83b319ec0ec435d82360d720ecc36706320c6c14c81d89b4b16142d74da3810e00526d0c66d0d09367e290835918c5367628486849b370acc5bd4d9985861ca63d787288dcb1ebc37246338c6618bc2a44d978ce21a1239bc7370f75365628f836518b5364e33a86730a91364624286730c1d363e1198c029b1b120c250449d890612723bec77f0ef9362e2df8d509adb147c6b6407f8786131a03ec07d001201fa6c4c57f0abe16ba6c3c5f30bee15226c2c66b0d49360e14b8c1086bb14841ae810302791cb639e872c8d8f146c27286c69b0317140ef4d7f8f7a1eea6bec659073535ee072812e9af3145c316834f0d2507660ec85489aef038c06e80149aeb146c6b6475f877e101215cc29705711b1e363852e8e9b1d7c3dc874c8ec31ebc3b04d7386d2040c6314d6d89ca35b26b8c57f0d4535be30c861d0a911bbe3bf86ee9adb1b042974d6b8efa1dfc3d847378f7a1cda64fc51b193d35a600f81529acf137424f4d658112329e12a8ca68dfb1bf43da86d89ac7163c2c684c69ac3172c2ff4d5f8cee357631e86a48a9f153c32285969a0b163c6824d33898e163c69940d18a8e03441504d5b8a863566024817c8dcf1dfc3734d57871209ea6aac55f0b59354e29a85370bd135462af85e28def1bdc3d387950ba5353e2e28089040e078266fccdf0de935362c585fe8127024c2854d4b8b8a07726a4c08903bd351e27484c6999717146654d458b9607726a1c55f0b0a06942d64d418112076a69fc5bb0466020c0e64d3d848e16140d28ce09a7702ec02684c69a73033414d4d378afe17fa69ac08304560732699c05502f9349e0478d269a63159c3424d2f824219c418d4d2d81120292695c609053d34a6306829e8e8b1ddc3a24d278482077a692ccdb0de5348e2a085470bc53486214850a9a3f023c0f14d1d819a04ba68dc5b90bad34661ca824b0525345e0ff81e09a2b0f0c00a42a38a86151c0c080110545344e37a8cdf04f534460078013030215141514d0f85ca188a686c5b70ba5342e16580cf053d342626e84c69a0f15842d74d0580aa05fa24dc0310935340e3048c589a03182414e4cff810a02ea3c5c71902571e9c3c54129825604a400a4c6b8b16013c6354cfd82d200140e64cfb8f7a1ea267cc70f0da21baa67bc67106391b2e365800699eb089413d4cbd8aca32f238dc5cb011e096c38d4cf3805e15bc101815e99e304e405d4cef8b9a142a676c7a70f2933ae0f28cbc8dd310c41da45598ab2123c1d34425884a142a36bc6d70dd133a62b2815c99cf15ac0ae4ce58ba609ec671ccdf0f253386027817c99bf1edc38b4605811e181266ec08903c11e660668cb28dab1b543cc4cdb8f6a1bf2380c0330ae20572366c6fd0d9a1e442e946d18da21c0238dc20303bd1bc638d87a10de133660178cd78ade057a66ac5b90395334e2e085c30a15334613d8ccf8dfa1ed438a4ccd8dfe1c363db870c9993066c6644cb9833608f4666815b0a7a14fc65c4ccd8012002c0be854303bd332e11e81dc99930824663c02b02ad33160908318998715bc65ec02b02bd06c60d88cbc998300cc2b883b08d3b1a743644cbf8b8a0782643c033190d32f62b281588e171ed43854cbb8ad6057a65cc17d001e077a65bc4eb080932d63d38742996718241504cb1806615c40ad430d861a142a657c795195b1e9c37b4cab8b9e02540f04ca9819a0a823c1c6d10f0614ea653c5cb03bd32962ea8ca38e161ed43c84ca185360a74006854102bd327e26d852c8dd700fc115816881871ef437540c18182003c0614c9d8c12188a64dc2c705e5326641d884108b6211a64bc11d02420a8264ac03b0af605a2455c0950a151ce63d687af0e7116d647188ab0b2a23c22d9c5b50a7a16ca561c18d030a2b0a649c51b08d6103c2284c91823604ea63cc51d18f1323e1f883e5098d32362e681de99172fd410c8bd2991317242fe467b8cf619e42a44407824a0052200c4070962100224dc49b0ada0ed2643c57102bd1a6e34d86c88b9317242e3850a990b047408f801499071dec2cec7b90ebd166e2ce85350b35320620984568d3f147c263869f0a1531fe28e83bf081e11a42284c7d8ce231ee0e7831a98f30efc22a4c778cee1a9a63ac6710d1131ce20784328c0b172c0f146038c0a150c301431783b6077c09085cd0b9e142a18ac3170a120c52638c5b90ba531be2ba8c6d8b7617aa635c261030131a62b085aa98cf17642ee854898cb176c2ef854898c7049c09e4c61852e0b0a62fc0f101b2042a62ec4d90c9513be41a885502921fca252c47f094a13bc24a4c5b823604f2043c0870116142a62cc0cd053d) (q (ReplayFast.packedGroup 6 0x143471549cf9546192c3d487251afe3a8c71584f10a221a4c4e74ea3912e2584750c0f11b553a7e28586850c220e143518449098e132442a8e979d2e1fc474ec1470fbd3a5e40b883f109618a474b4e178a3614c42858d21082a2636222844319221a8c1c2498790521a143088687065626344c38822931b1a1c08e84870026189c314887312a2147c1b286a30a16348445d8415028e110c298894a930f133c08e84871c56192c27885110a1a1ea46bf8693131a26844c3851f1a41263608e84870026146c298850b1a42105470b898c9d2b0b9c090802901d6004c0668e95072e0d5c51b4e9b899e3a6630a8e978a2238aa74ac2e7005203ac06681211d2719c418c4e91828e2272747c629103937be6f786929d1b21d40a388be9d17189c31489669d13051c4634d6b9ad614aa743c6270c5221ea551c6270c5225b242ac7e10fe6051c42a460b8c163162546c319191a0c5251bc671146d2a2e0418219039128de18e8e850d0d288e5118aa3144e0ab45454a23946e2a341598a22946f0aa41528a369d0b081c6c04c23854a308a741c35718f53a0609e80fd1cff00a40754e7d8e5a1f1a73dc3431b5536d6284812e9333373c6da8dda92cb26644b2889a9cf3376c31683431b3125964b289e31cef376c1a180f1052e18b46cccd990f8139d638687169ce7095c1084e5f8242397a1d5c3ab01d2359a738c6d50ba91eee3dd87789baf157c3454c77809237b21adce650d7e19ac343856706b631dc6eb8d849cdf0f3c3264e6d8962113a735c4c5028539a62d185a70a91399e732866b0d7e1a1c2b38d851bae1a9a732c6bf0cd61a12731c5670c4539862df85489cbf19dc18c4e5d8492180272dc7470df517c62fa85f10a9139662b483b09caf18a43264125824a02bc09d4e5580423882729c491083f381c20f4647892237043234e518e921f02727c6770d5539361df844e9c9701ac07c81169c9312cc26281169c8f00b41d74e45805a390e2b683b29c0714342658461073e380a720c0ad0166005271fcc85025d38f635d866b1c7718c435142998532183a2d2c5a50a9138e62b883b49c6f03dc6484df581f237d271ac3bf08ed38ce2fb85f31add38c62df85e29c5f130422b4e2d808a027c03b4e2b9b9a1252714c0f10215389e01683b09c4b183462c4e23816a3242710c0850149387e271852c82eb05d431f85908e3b009c03b46d38da61c7270ec1210ce2385270dc04500ed386633b86a49c0b048433b8e049c2f110c351407f809a01fa70ac6870d0a142c2b385c30bc5384e0eb831a9c23021c0524e0f8b6e15342cc85d51c1b1ddc3c44d799af236d46e7474d824e050a1f1c3e30e9a1242705c5e70d2911362e4844d082938261df8450820b378434240ff820a03fa641cc830921381e3a987629587143430a8ac29c0b1a8c221850a9c07124c2ce877b0a5513de33484f70f61380607e80149bff12d46484dfd8ada0ec26b4cdc1092132560a98cdf0505317e090812e958714ac64184948f9703f406947bd8cd61a9a3b6c6d30ed91ee633486928f5f1af43d747b78c7a1a923dac56307611ebe31e87ad8cd61a923d3c66b0d451e9601883b08f47008c013849e8f4304143cdc04b098d03fe07f80148f27134462f478f84f2201a3c2c55d1ad11e062a68d0c8eff062c561473d831e325224bc47f092d125623f8494892311fc248452b8a2614aa349c5170d2504d628c81348d2f145c34b443f8a2a10fa21ec51508791c8e39e872289ef1dfc27b46e18efe1b82003c7a7000d1d063db87408e631edc39846f58f6e1bd23bbc7b70f251d4e3d287528e931ebc3a447098f5e1c223bac7af0f591da63dc876881931ee4064474f8f721d3a390c7b90e411dae3de876a8e6b1cd43e547738e6a1e8a3b8c7350f1d1d1e39a87468eb71ddc3ad46db8eee1b6a399c7a10e6514ee3da853a877b1ed41de46cb8f6a1b2a3b7c7b50f351b7e3da86de8a771e0429d476d8f0a14ea27bc77509ed1dae3b884f68ed31dcc27b44ab8ede12aa3a4c76b09551b863b684aa8d9f1da425543bd8e920ef2064c6e10191001e367800683bb0c2c0ee854703b637ee00982a09a1718246854df9823637de07b813c8d2b145c34a4dcf8c5231726b8c51f1ae1359e2418d668cf7147c33d4da98a3636a22acc01d0ab132462908c90993b15bc64e4c778a3e31da640c51d1901183e242860e81a7121c06945318a3614c2296c51b0a59128e24184a2893f120c24f44518a3a1142299c51b0a65114e28e8452889f147422744558a3a115222bc51d08ad1aae28f86aa8d47147c35146a78a3e1a9a0a0c521028104ee290813a827b148409e46a58a3e1a92354c51f0d5111be271846e9b8b19ac6e7435f86be37126c8c6371b2132e60fe8cb89beb00546bb80f5022d14be28d84e30a5d050e290814298b7148462d4df38782131a6f8c01101d504fe290813e9bdf36d43254de98a3e37a26f6c02100e937ae2a285ac9bd3040c1bb8c5a9ae318ec6b84de78a3a0efc2634de587d6131a676c48f150911be28d846e8e8733b43a1446f88de14b239cc7390725378e39b83929bc319bc33685489bbf14243444ddd8a9235bc31786628f771ef428b87bb0d25376e3348517068618b43494d5d8a420ddc6ae449388fe124a6e8c5211ba1376628d852e9baf16fc6d844a189be) (ReplayFast.packedGroup 6 0xd8c3c9c793038d1eee3dd8450914336a4271807690db143424a42b9864a0ae2428c5251d4920563148ea888831074173802901d600440988077077e11042078c7f08d21eee131844e88830b9c01480eb0022107403b83bf05d20e5c3e480cb090e004c09880a50882159c31186071bce1324173802901d6004420e80770196121c1748131072e1f241df8013014a11042b386230c0e379c271868106c20d8c16d80d510aa1eec4294441872a0e5c34382111ce6141412c8456883b0ba41738397005203ac08e87c90196121c28e813106c20d8c1ca82db01aa107412e81c10b260e8440a86850d0e142c3118d21088a112c30385310882131a40ac2e7072e0ba401480eb0f920e54098841d04ba07041d0825704c6004c10982db1d2a34e41c381830a0a19b43378de10c4639a41e2868b0766113c21780a503ca2164413875110320a5c5fb8bd516f2308468987348f93057c343868b0cda11262b78622883b0b9c01480eb02620d841b18395072e0b6c74a80d505d2107429884490382097c22984550a0a103c20884c110aa1e4c4c387c909a6133c42547c9872e1a14308832b0f76273a3c9c75310a511261ca841d05ce0e5c298802901d60474243851d02620d841b182db1d2a0354174859303520e843c986850d0e142c3118d4f1a421ba42a282690b5611241ff8441899221541cb86850c2211041cb86850c221eec4b4884b1cae14446e084948f770e5c34286110a4a3a5a220c9cb0a4a11043148ea513911e4e2828de10bf2114a20ec2e7005203ac08e84870a3a04c41ca8397083a17e4221825f0a1607041d08de0883b0b9c01480eb0196121c28e813104260e541cb82db1d2a34e406a82e90306107422b84090a0a103c34286871a9e159c134862302c2181c26384c9023a147424383971c2a079434385d10d0a184422c839506560e1c3c987bb10861e0c42747bb8ba21eec4e487c9052e26223e4c62905821c9c39287210b3a1ea415d84971cae007c2ae87850df21bd43a2871707460f6c13d8ad68f7711643c1884c8f2711644ac89630f07144420d8e0709291106195881510363a3c220876389e238aa220c64b1c561ea42888d7f0d26257220ec45905ce00a4075811d090e1474098836106c6084c1ca839705b63a5469c80d505d2060c25883c5077e11046ec850b0cca19b46f0854b074207040b08251083a1a042178c650ad21d8c0e3875312d11d8e0e387530ec624644ce89d9052e0c9430a8c1c8ec7267c4ed891b1382273414b83251b751d4e29288a3028e23c2293c8f5028e229a292c6af114a051c479441d872a0e5c19583870d160844308841d0ea6134c754852715861abc4d28525123d149e26985270d5e2782293c6290c961ea43928d7f05821a4c29347538ea61d86462814710f11d4e10887531346149614b83250a491d4e456814710d914965b98bd117e6306c60c81e70b76339220ec96912322674192829716e62fcc0fa8c18874315846eb4163852e205a0a6c6af1d4904c60148395072e0b9c16d8e951a720ba41c380eb0022004c08e80cb02c61414336866f0cd6078c1c2813102760e84340815f083a02fc292814c8e6b079c3c246f1843631b235cc1ed03e62f3a0a6c14d038f071c35c8d9b183d1ae615482ad1715071e5d08c2318a505360e3814d0d7230141528b6e8d731bc41528be30e6a1ae410d892b052e249239ac4590a62214a378cb8916c20bfc4ce892b0a62086c2238b9e8d7330fc2238c4e829b30745fb8b7903e6060c0a686f10505071e2b986b905520acc5a9875113be185c0e346b98ae61cd45b98bd10ab61d440e3c6b91346277c4a087c90c26071c3c147518c2a213239ac7350c2a258c14b89968e6b206c372c2971051149e4b382971335149617382db02c63a54335866501aa149429386b78d5e216a293c4d30656149c428881d0c2a18a4752452789a6189c34987c10eea1ca432586151132205441180f11cf51496174885889a31eec295441d8a92319c20e43a18d160e84311853d0ade15842b680bf0302070421984691c5910762ef80a482bf15ac0af43a18d16188c2b782110149058e17380eb023a032c243801300220b6c74a8e9f072a0e5c1958d3901aa0ba41c381830d0a1a1c30885d10ace353c31185450a8e181c0c08e170a1634842048415131a259437281630a52149c292884f092a1d8c3a9841b1316256c49c829717a62fd410a8bae82c7267c450896b13b624f44e684d101e20a5c28884950eba1d8c3b287250ea61b5c15f82c3083a1e4c0b1862d07420e7c03186b70e6a1b72372c2e701d604741cb86870d0a159c0af82db05d2035474a8013090e032c4b28e9f1a42188c2a3850b0812181c70b80110a8a06042e8861110a60e5417382db09a61abc29485250dca256420d87510ec21254746836512cd1b9637284950ec61d942ce87530dae1eac20d8e570b26070402c8793111d1b964e4841b0ea21dd43728e570b26070402c8e2911313aa643b81471185057e107815e92cb0e5c34386850ace188c2a38607090e1a1c08e8e9f1a42004c4b289869d3f148428f838492cb1a1c70b86850c220cac28584151d3e0d9409d844b098e1324754896513ca143424a875d1afe206c6ed885c9d53273c4268ea51d1f189c7474ea79d0e192c3d48d7f1d4a22746ed88749d4b))) (q (ReplayFast.packedGroup 6 0x1854078829714260c24597818305fa36ac25287270e561c9459487210b3a1b9c3d482bb1142125c7148e570aa6005c39a872d9cb60e8a391c2b910491bbe02d84aa8dcb048c3e546e385ce0ae444f46d7868203cc24081190e561bbc09a46d380b6317a326c0fd1b3d185e2cc80630db61e32293c44708ed10f6205843c8a2b141435344f382023802252c1ad072a2c6459d843b854a2cc220fc5151b650ae616d82e700b6129420f884d087618a430a829709e6036407882b9099e317c362812f0a6214bc284811d0d0e0a6c2178a13061220da15cc4a505ce016c20f884d09e603c406c843b0c2a133c31484ab0a222284715875d0eca1ab439287231bb236ac73d82b909660cac1a08d8507360a2c457448181e61202279c6c5025e14c429785090d0e174421787d70a62116430a84cf0926223a21dc4cf0956317c362812f0a6214bc28484590d0e1a142e8842f0c2210ec43e849310fd10ee267862901b203c421d88cb119a0c2427987828877133c28c843a883f0ba420f884e8a4b1b14298441f85d20b9c16d805b083e1292278c11d025d107e62f86c51b5204bc298852f0992142408e84590d0e1a1414d85d10ace10bc30883ad083e22342498890883f0364278898b083e260a278c0d9052e2ccc421839f107912ae08d812e894b0b6c40c441f8a220e7c20f88a0892714441cf8e5289030d046d5443b86122082140c1e703ea07cc5ef413183da07bc600405d801237c202dc2e705b63a54174805b050204c43628da907360eec25884c909c60a2c144802900b903260648351068e22ea064c8b10692248202ec41d0a620a0406a80eb002202ec0528c93085e1a2c30880c900ba10ec4a78973068e249a21dc43b125a0d0445b443b86960cfc1a688d681933a3c21d8481103203243f84481929a234c426851901e60c24437834b090110ee4718957130203261a080f31b560324240428182363a02098c2e705d20a0402d839907762154429852502611076005801301d50eee732866b1b0a1a1c3038e628503016c1738e9505d20b6c1cd86ad0d7e0a041dd8761083a221c0a388d4883b149c1a18752877725ac4cf89e9052e1e4c73c428185ce016c1cd86bf0d5a3a5416d83bb02630b6c74a80d505ce134c21d841d05023a9c74484d30c4e051c098428192a2189c140441d89a618a4752841d07a110ee26986151d160f4420e88750261107620e88ad110110766ed83430f822464394886301e639ea1e8ce9111d50eee06a83d3077618544ee43bb883a03541dd8aa3112e19a41e887c10e520d0c30a8ea2883b18544b043d387762a8c44b864b0f5235fc1e9866907a10f4e4b688a3068223ba1e8c6931bb60d2409843bb9546225c4a58883132a23444d086150ec635e21dcc4d3112d0c2623f83d10eba1d942ce87670dae1eac08583d30c990b0e4d0814711ad04c646088bf0262231a140c94b12922544098c61502990326393872101e2032415c882310ce2082064c80510ce200a018c0310769016e098836106c6084c1ca832b05ce0b6c74a80d505d20e1c20e843b1b521324271805b00bb01744b7862d13d50176249896f0f26017447a89a713c6275c4e28519052e11fc140405d9386277c23f8517094a239c4c98119052e19a416187270e561ca4433872f01921b9c37786e10f82185c30983091c5204d41dc83bb0d2e16ec041805d0ed9129628b83b709561cb437282c28927226c4538879110e2254446847f0a2e1e4c14b8281876e0a04161405b9d1e016c240c89910ee229423f888b0a2e2214432889301e60edc6d582818e5a12aa02dc0d51d1e34e40c1849312c627844de851701e223a44cb89d302320a5c6d58669076e1c9c39586e10e5e1b9c377848114da0c2408581350502020c02d805d0da5124e06a8e8f10a203c424984f10c2a03c44338dab13490f4623f84a5092e0f4408586e30dae1d9c3d98e6e87a30f441ed881490cf11fc393872b0b3a1b9c252849702160f4437044f1930a18546d587270e42167415c88a1122e028c4dc449381aa145c078847f1076124c3d487250ece0edc6d589908927145c078847f0926264430a8dab0c9a1c9c395859d0dc20f3c24b44938926185432644938a2e11fc1db86cf09561d242ce86d70f82042c1ed849709261914278869290a311fc4b8851712ae230c4af8615076e03b436784ab0dc2167436b87b1092e042c1ed864c902b1d9c3d4864c88771074098836106c60e5c19582e71d2a035417482db0876219c40a8851113a3a3243ac14710e922764288525118a246444e88631bb603cc3e087291b55246607881471b5623ac39487c11bb52316428899b118a2202428c4d30c2a2142462c52509a623143e086930cca1a140a3861110a2233a462c4d30eea192c30a88ad828e233a433c76113461d4e3c982970a4e18b4334875305851e4e07980f110cd1d4e39487c10ea61a4a21dc9e501aa1e4c308843b12d2228c334899c8877225c55189691146145c4ec889f11da26744ea847f01e204646d5872b0e521bbc37087c1026a10ec34b48a3912e23bc4ee89a101e636ac39387210b3a0ae4450891d0146272a44bc4cf09b2225a450c51109291e4e69c80290f921e4a220c5830b02131a20ec131072e0b9c174802901d600443e4841d1142110416d82e71d2a0d841748d39072e) (q (ReplayFast.packedGroup 6 0x7cc50d491b83d2246a4a3ca71143e07b4528493981123a141ab8d4e926b002400780a49233246449a81f303f229fa49aca1f03ee28d2374c02d0ad21ba2498ca3b155607cc544492f94562a3c0f98a74923b2474517492d945e24a652f81ed1529249e53581ed15551e4e28e851b0f2524964a1893b0d5e2502491c931126e1abc49a492181123a12427c03f109d247e32f86c8919f12fc2578116917f22fc467491d94f207cc54a491b83ce289a48cca9d14e207d45134917859e0e0a484c2cf11eb16140bd41659a4a0592460c1ab118123be36d86f891d7150c2f148e7886e211a46ec9f90322289a45fc8bf13f6064451848bf832622fa46cc2650b1617f246ac58b02fd23461fc8078919f287c4fa819514f523362c2817e919701240228268919323741cf88d8918b0cc4415488d911a2382461c349128d23062c2804902fd0d1e2dc81cc868b1484197834506a20d1c46443458a3e1484470834512fd22fe0cb89ee9177162c0bd48b1809e05e2197c32f116122e645c8a3f13ea061c50f48b9917206140c589ee917327c40c88a16916f16dc2ea48b3867a0d3c49148b18a3e1484458892f067a22ca458c51f0a420cc419988b8915f10dc63748ad944e29c40c28a42914f01240bc48a38b0a05f244ec89d1146285c0c98a48914706340c28a30913b287c53d8189147d222628e851f122a23ec2f38908910f227444382251111221e4438a74913b282c55782231505226e19e8337066622ea44bc4fd09f6147c290837f070622560e7831c91270d3c1a188c89123147c2908929116a0d2449b40c584a60312447c03b10f122361a0897e9113084c11d8237140a031451f48878426089c1108a09018a291219dc58b02f90ce638b827c865f147c290833b06720cbc46b416b807605aa441c51d0a42021443748818b76073243fc5750b3121f601f823910f121ee2bf851d0a3e16fc2fe48798afa05a243bc16910eb1664439c7710e0d21be02280bc8f9f1f8c254c7fd028e1f3a160c58b19c1031628e8521011e013c06242bf858212a415f407b89d213b403d4869811e094c0ef4867802e054a431c055009e1142430c5c50402349a42fc5bb043609f473a81cc90a300fc428485584b6077a428c57b109f087c13e8ccf02d114d629a85390ba9212e42189b708be271a421c45d08c226ea411c47b089d208626f861f0939205626183eb022d124e2668492900b157c2b38662900702240f147ed804e158c1f983b08fb7090c0ef47d781ca127a3e9c5690ada1a2a3b0c761032606340cb8aba8ec31d840ca818915911d863b08abe8fa31f445ee8b8303ce2ffa3e8c7d103d207cc5ad47d196d607b45e447cb8b9635223e4c5dd0d0d1ee60c4818d16cd1ece33586868f2710bc23b4783904a1f4c0a387e68edb0e842d6476580820bd23b1c2431a89193e6b5864e8ec3063c5a34753835e055a395c56b02b1190626d8dd88b031604320472787fa06fc1ff47238c4e1ee2390c50f0a551b8e05a80af00291b860178033093d1b4e29f86008d97136c6d446958246316c08d80e9020236dc09f466588260052312c5c30829144e26e8404892f00a4016849e880f378434343d195a2042459143bd8636389418a43bb8246050409f8101080d0ee66d886a885fb316c091811b096a040409f849f010a00b400a415f8056057a162c085017d0b0e6c982bb8d4a36e435342b98ee21bea06dcdb50d0903261ac81270631016e25a84c30805010606482bb07a20bf430a80d905b6016c17382b90772010406d86ad028e053417483bb09561fd206dc6150a1a036424a859d0f5605346e78ea50c4a051c6c2849681930aec1e882fd0c2a0b9c15c83b900b60b6c36980c90d5a1afc44283bd01b621ec255834910bd0326369804105760f4417e861505ce0ae41dc805b05d20b6c1dd84ab07360a2428987d3077a036c064887a80831b4c1ca839706560aec1e882fd0c2a0b9c15c83b900b60b6c16180411d0e036c289864b077a1ea444480c30e4a35fc34a86930bca13d433284ab0d0e0e144308d4f01e604d416280a702c209a2289c6af11490ef674386150c961ea43928d7f0902376c255886881b73a1c43d88730d5e19a46f7404185b6016c15c82bb05fa0b9c1dc83d105860d9402087d08153151c31140418a1a18544328041092a1d743928481110901060c1888501e6035c06d86290a1a185423f851309021b5c393872b0e4a167437087a90922010472b8551079e15e42cc8787077a02a436542c38656051c1618365028e230c30a850d01b212543ae872501e236ac46942c38c2a03640a6850d092a1d74392849701e236ac25582c2892f12ac463414d8c4e05321e8c2e705720bf415d805b05b6125c1dc83d106ca1fb40a387da87a31b8c25583d08dc73a2c357839718be12ac09785090d0a18443258e8d0f521b8c39288630902220224bc2fd0576016c17482e705b6317c25584971d1a0f4435786e310c62204377c0f309491b8e357814701e2233c252cddb1cfa39ea24bc6bf07750f4e01587c88247048c07e813c85fb0ba4173805b09560ae442a42bb8572016c17482e7057612ac42a42bb8572212c02d8c5f0c2a1b8c06c86ef05b60ae417383b90e46016c0978509023a0a6c17e86871a9e205c06c829705762c9217ec6ad0d7e0f4a15dc62901b2) (ReplayFast.packedGroup 6 0xd3c461446d8c961ed423684f7092111b6592864b10a6139c29687b5082e13dc23a843505c2185423644f78f6a214c32587211316254c313851108fe14644d6897d00d2102c08c84f692a71c8431384cf18be035474c47218e421ed44da864b8e421444267885b0c4e1854715864b01aa1ea462f8d7f12de209a248c49112a51c864298947164911b648089ad0e4211b44d44b9f8c7e37ca5b0c2031a592d4e0f28e1086d718f41b58e4e875b15a41d64647899e191a592c7b5164905be0b781c0964b2c943ef4b4d89c611b42994b2999822ca41d84b3386362cc62e78414965315a41084b25828a20ca57fc63d06ea1aaa4d8c09701fd268631e86a292f7079c5c548ab91560c5a2d5c55f0b550cc6198897b067a2682198c331069226c2435c0ff14851ed643589730f692be66b1817e95e311042d540318a7a00c256dc4e101ca35ec4ca83ab15af266c6424acd899e38aa564c00901492b0e0428898957703cc6cc4a6d81ea00524e3c2090ea5226602280ba90d729b443587b4806700cc71c486b882e190c55d8da90d8a138c0208aaf1132222c43585b3138d2aee0208da90d8a138c03e80410c8616cc3ff883b0b2a017c5784aaf8fa60eb2551cd710ed90576017815c941719c40908355141627ba541c3f90b6529fe0178cba94f719bc0f04a6d8d961ed252bc17902f6014c6b14a519b2e1a241cb820706352926338831d063224e41cb8686948b02540f14a43878625b251ac6bf0f651ed61c380ca87db0fb43da4a0b819a0c624f0c1210cee0c6a4ecc4450a15269e28585c9134d26f60228074937315bc1048158930f15b401683b492e318f43544969895e142a4abc5670ad2128a0e9c1d3063522962b7815c91432f945e781f316c522163a98b8a8f6314741df896c8e431654288839f1371124e2e884928ddf02dc00a46e78a0e04ba326c4d30a1e185429544d181fe379a252c0d90c2a2282195c3c10b2105361a4872281971bbc065883301ee0d746ca84ab01ca282a065c6ef10660d74065814d113e25a407886290956261c4ec80e9094905363738a3509561c84308814d01d218a4269850f02160cac1b283590c9a229444584d111091936074810b06ca03c4326414d9cca0532390ca350c52134c32587b10efa282439046e786ba122425580d51c0626f44ab40cb86ba032c44f896901e21b9c4ec83ab095612964b886111cca279c08584a506b226724b8c35d12d203c46e787a90e4a042c19583591b562672373c35d12d218a44c340cb819618442558a350dce03c43ef46e79cca1936014810b06b2216c24ac4a5104d053608d889913de2784078864d094a265a085c11b092a316a065c4d3082e05342558a350c52192c3d8877d0dce1c8422e845901aa134c290884d0fbe211c24183ab09ba03c408583bf00b20ffc24d8e6510b612944138d9f0ce2021c0654495827e0214065414d89a6143c1ae811b091212ac06a84950b3a1eac4f7864b029a048c314836512e128d61ae88188ddf1bbc4194a31880638d42004491935218a424849bd8c52134c74c89bc943718a43254a17809201e2295c461073e320c2954a1388a6115c1df847a934f17ec20a46ef93f20b7437744d18cd2118426846ef8fe2214c2698a130dde39943088819134e209a377ca131032209c377885a942704841ad8c5f1af6282e06a884d1d1e3a6a504c461107525460448950932713844c94a058c2a12524fdc3631ccd27e63f889f59d3a214a4a8c1ff0149235e3d1811691670cd419889509137226c45988d6912b0484338889493e3038407480148f5f0dd43d749ef9cfe04ba4f4cb6d02622f2a4f1c36f0cee048463d49df96162be40f68afe93bb147c241866b010d26e626789b893b735542af88ea93af092412286aa93a71f5c2708dfd1325273e25a8df4939b14fc2a185b081a703d406949c981f2015a4e3c39f0b2a315a4e2c4b11ba9270e1e1805691670cc445949c1880a0ffc2b183b48ca30114324c02100f101a62678dbe80cf019c0008068894f1924253865093771ea46bf896e937335a432849a78c5233ec240499f816232024cdc0f900da045a0ebc1d7039e02924cac7d713261884713449189aa14441cf86150921264e0728d8c931b0db463140a98a7e02a24c5c4e308da14b24c3c4d901b23a62415c67118fa0c6c0eb80a4903b207441583371025231e081837318b5032e08080cb002920761968333103922ce1968333118d1f763e681490fb921460c68850829b134c0a6489389a62b0a448c33711250d461a888b2868b0d14448481589622052098c1e7026125be358896e860b14341824985834631da1a2c2130689260e2bf8d548fb7172c3ed4753804a1d4a4c0c201199525fe26d849e92e7139c6d4496f8cd20ccc349c6270d25199622a8453078e19924b6c4831a1112466e68490889b142c048844c92d7049c09d496789b612720adc1af02b5257628486868eff126426347618ec225743bf8b4d03222b324b2c9390735258e401821092c319c4343495b8c7a256a4afc1210ce2142a3ebc4e10fad25763b08adb16d6061c5d4495b81f6131a4acc12d0a15253e18c894d92720c724a5c357073513d60448d16860b132c2954303860a13d418145a58b4216924a4c57f0b8e15224a3c4e70cf5215604785cb10a9246e4a3891b14ae)))) (q (q (ReplayFast.packedGroup 6 0x2f12753c4870906140c4f74ea5859e22ea011c02301d50e1662f84ab070905ee0bd88bb0c761e9a751c5450b61344608d8d111b0700a40974335865a360a183c62d01e60cd41908669052e0c1a74fcc5918bd3a6e3208040928724cc49d86b50d66250471e894287db10b41f64c898a1619ac6444e998ac6389a19dc24906753a5e26382d515f13a2e2bd8e8a9d2b15d42cc8e918f0e336c116873c9d1b15ec0c78e8b8b3221cc3754e898ede17aa743c4e1093921d60c788749d0b00840428651049e39fc23480a490eb15ec1ed855510ea1cf2740c047021e01d273fc24b1b6d39ee0c4857b007e21da73cc24902f939ce1f78e6f875e01da735c1a51b49398e28d851f0d91396e12687a69caf374c23d40d98f121e3406c86db00c9394e2bd8e0682b700940ad4e4f804e396271cc5e30cde021a1d7c9d3075d38d612389529c6715741d28e5b0f0938be30f89ee9c5b008403b44a193e21282700c4f3098d369e08d8d7a815f38040574341866a0d044be4b7b9b4e0dc433b8b7a99f7049c28545158a2a33ea715ce331c790bf608582fc9c5313a46f347c782360d643e34e25888e180a711c6af121d22ce2a888b299fb15f42dd822d19f9385e66d870b0dd614e469a4e15897a12c426184b7088206f41f585ae9c272f745db822b1611381e0b488730b2d38166288be5045a2ef2566c6270d622b32701c04f04a605e2700c0f91c452b3630a8acc995732ac2e2809303c137f60dc81169beb12141504df38a222b326f8c46d13651e3e3c7883293a30de46fc4091812202fa4adc51f12b51e6e07c879a8f6b1ed44e8498b9316142a046c08d023602f26f7c17f021e358a5fac0fb01ee0dea4d3c0f517e91a6628f8699134d01a6313806893b304dc4ec4dd782420c3c4554d478b5e16b431a8d468263375c14081311789375e5b38b8503d62d5239dc73b18bd2a8e3358aa29bab033462c83550541074e00a812903a50f8e1cf83e298ab06a44664a0b8222282a0b5c01702d634940a94a0b804606e44de494f929e2e4c2aa8b8e929f15742ab8c548f8f04bc085c02902151efe5058c5e8e770484361867112c2365c30c8c59129d1cbe0ef831c860712cc6ec42bf8f7e1f043e3872f0e521cec18182bf042a0e4a5bdc4c5027e1134355467b8236146c33d86bd095a12cc25a8b7b1921373e1b48df89b9719c40908dca9b9b046c6904dcb9a42258239bc7371bb536366268b8b014307bc5f2409b8136028400a41df83be0d5c0f04cf999f234d24abc9570946363421884dd1c4d3076129858519c12de62b183b296e710641eb83a2966f07942f14463886e118a4f5c4b505a62cda4f3c9e713d52d061fd8de4966f34140bf8053098d203621b880c965f0e541494b1d8afa0614427464f8d6a193a005c00f001601e258acb15183a2cbc15982a5166d2c5658a8b1d17120abc5b94b1d854e0ad45bc4b15962a2c5c1548b1c965f307459782ad1681307615b82b1055630726ddc00f001601d26dcc2d5118136de4de80451bf202f26dac111025d36ce08a83fb00f90fd633083f50b6523be00c88ef00c536ae383871119f901b62758d15002a01b41ff40af815e368e6bb84aa9a3701141624bab83de346a5bdc66b089a1a8a59cc18703222eaa3eecd85146211ea0b1c16310491f563ee87d4963f368c59c8b1f054e2dea59cc2b1054a2ce26d1cb8b16860aac60f4d9b95de0f6c61b4d998b821a122b6c56d1c4d361627484e508f535e62088456999b004400980be93d726cc4f286b313d5279e4f389b50d5e26ba4f3c6b10d6a279a477c8ef0f09193e269864e8393072466681669ae3009467448d7811e076a073c4e101ce235a34acdf9023612ac09186949ad715342bd83dd0b3135a62a8873d1a8b0e8c68bc7410dfd03662ae874101b1344e2268e6a929b04844a64d118236388409d4a8d89ca14ca522c03f043e05a209fc11b027d266e33586bd0d091a5634a89ee81b303641d248b387b60e8a44dc205197521b60268051098e044c02e84df05e50d961b28e668ecb048404c80a3151918e63b282f289af22cc44d4345899621b214cc63905310cbe275899a86170cbc1a242d78b9e2912151c2d704a20c2c68882a303c50c2626b83089a13147470244cd899e3a921f1c4cd07c533ee71786a899cb167c3314ccb90661acc42d4c9398fa28da49bc0e509410d460d2829286970d444aa834b126d320e1b78e4e9903336453f868898fb121c242829e984331fc1278468940b134c50241d986ce30840ec4c7b86de20aa63bc3c51bc131b654981ed14b9315e2428622989f103c2294405880a10b42014a058a1a28124e4c1711391308e28e8dca8ddf10bc214844e816302c43774c2182ee09b260dc7410f1111a620784691c9930661b782ba97eb12ec07c8da297ab0f142634bd38252384c00a4bd18ee61c1a5e7c02f02ad2f2e63386889793093c57f48b3867a22ca5d7c18b111d2ea601788a49743186c46146478c4e191a592c5690ace127256bc045002926562168e468f1f1e3c3ff498b810e10524a9c04f0175230e6c38afe90d704846bd43a987521f5a3dac9b70b2a241a390c4e70a59192e1d5886b13e113de3b986fa894f1854253446d88da2c94429841709ce13dc4ca884c89ef2c9442984e709ee03941d58ad7025d13de236884c8923) (q (ReplayFast.packedGroup 6 0x6ec030850109720a4c77a89d7123e29a21d9c0ef149e08940dd87fe875b08940778a4f037627cc00b85030a0213fc69e8d19147a29640c3855b0de6336c77d88fb046e04f46e18a64844b29844f98017032a156c37c86db01de293c1128a65075a018c01b803b140628f40d0858b1d8d0eb64ca89f2844b27cc00b80ef149e154c0ca855b0df21b6c37d8771044a297436a8ee503ca21fc1d6878114c508961ee8063006e00ec5018a3d03423b1c2b9859881df27cc00b8ee503ca06442ad86f30df61bd466d87710e2e100c52e80ef14ca10ac13e8a3d0426089452c890914c2154c1ee887e81df27cc2018a5d002e06442ad86f50e2e1bec3b886f90eb61b6c77281e513da11f41d98a6107ba03bc205c2830296019a1d9c57f1cc227cc2018a5d002e06442ad86f90e8a3b9424184b7095a298c5b98a5b0ac600b41d980a31381100e4f980170322156c37a871708060f344ca8a61081610fc501846708ca28f2233cee503ca087c13e443f8806102c1e68061088e11e2205c9f308062654530843f14c9100e4f98191002e156c37c86db1dd2280c03084030816149c530845913e6005c0c8855b0dea1c5c3798cdb00c23b940f28501090629942158579147a29a40d48585009e31540be865f121a0b3c1098aff121e2454489850d14b209ec348864e88173b940f2859a8807064400b855b0df21b6c7748a030df61dc42a9887f14ca396451e814f8af61662030c9f3002e053c0308a4f0322156c37c86fb0db61dc4205846714c2154c4ca8ee90806280c0e08e5910fe2992201c9f300c2293c0c887fb00c227cc2338ee5029e120c25b84ad08061ba4108459b882e10b43968a5a8af3005c0c8855b0dea1c5c3798cdb1dca07942158ba7147a296412e890888cf293c21f8a650afe3984772814f0421119677281e50352396467a85b31406296432f82231aae29a221fc0170322156c37a87170de6336c77281e5085628f40d4858504fa084c1138ce1140510ae1108bae8817005c0c8855b0df61dc437c875b0db6148c4f6847d090629740778a6108160f341eb8a5b005a2de2205c0170322156c37a87170df21b6c77281e51dd2018c501803b147a06a42c28ce1042609f2077c191002e154c1ee8ee90b32166c232806300ce119c2ba85790aee136420580ef0e921d5421f406193e63bf40308183037606845308a3d0af6005c2ad86fb0ee2154c4ca8598875b120c1e683db14b610ac1d64efd895a0e646ec406193e6140c25d829300c206540c38a61147a34f41228a030ff304ec52c81330fe1018600b85030976156c37986f919b61b6c77d8a03027600dc3f180610ff1156e77281e502a6156c2a98a671dee298277dc213049e091c532888f14793be62bf8e609deb140425c8187147a275c124824514ca2964347885a932b120c4ca4ee59dca0acc52a4ef3890e008e08880229ad30f6c6b44ee59dca299c2418567090a188c28184871de60bac4f74ef39de63b945338ef70906201c3748ef503720a5277aca5b14c212dc25689f308060f6c52a85030a020c9c1928ef5063625d2772cee5100d3bde24284830ac2196c3114ef39de6293a77ac487054a0acc5298a67058e34aa779ca5503e6201a730c4850abe3982778c021009206ac4684eef8a72174a776c5bf0c013bae1068290932b0f341ed83dd14b6265452e4ee9806e018a772cee514a93b9e010848715af021456b4ee583f207b45314969895a25a2771c18717a1118e20c846297a315f443e8bd10bd501860a280609dc3013405d4edf8906142a225c51d096e112c2854edd8ac2188a76dc57d02d5072e2dd822d03951d663c28b9118650c3e31a863107050c36187830c8677068c19d446396e60f5c65a875908c53b361ea872c9d831af42984ea59d7a37e21d2c3db074939660428447009e3b32706c54d0aea1e04706859893d713144f54c198cee3062406c227101935a600c8d688e5b007c396435986b20e6a4e4c06b139138ce00f8e3296e715545b94bab8aae2eaa295c50f0a550e9e2ae83a6868f07ac1a34db3872e3a6a67ac25f1d4930260df8db2921306a44844bbf804a3b02598c209036119e6107872a812b02545984491867a12421d3c01f074d0a6633c8298974f0e2467a472d8aba1cb43c2433b80920cea0b2c005000605940a94513805a1ba421885131cb10b0613082c09723155c0a943478432020c1a34b4b96962e9c5b4818d17212e9e0c4818518112d2e5df8ba703262d2a09ec5210a1612ec09e445d88ba211a76cc55710cd3b5e711891280e313ac03881168c0b096c3024deb8a8237aa76ac4b30f4d2f1e5ed8bc703e62d62711ce2312293b4e5f28c0703d63132768c97f19b2259a767c10302813b3613080be8a57132c2954ecb82420dfa764c4e1093d35c60db8d70995f140427d84c690d316dc2ab85d3195e219a2f7c5c510d117b62f685390bdd3b1e1238ce09d8b15846a34ec383fa056a760c1b311493afe10581b09d7b0d844084ac9810a2b2416243df8c8a0f7a75dcac103162d2275cc0a7192103c631680f11bb51e8e30f86848f431e843d180749cfb142c2118e1098c3141c21940f19cfa03c46304eb78c2a18a42664eb581ee2632759c24f049a04fa758cd2510cd3abe3708cd69d5b0fe423d4eab995e1e12459c01911653aa65d28b010456) (ReplayFast.packedGroup 6 0x4bc62d813b1c8e00a40428c371c3633bc48680a515de02e44ec8c5103ca19ec2e68be511920df415e8809180e0a4c104820d03062e2c62685571db60b3c5de48098436202c426839f101123261ae8ebd008222c470245cd8b9a347a44fcd851bcd20f60c181bb037206b40d08c4715de2e2c5de855310ce0ae40a747e1891e30da3dac66b13b1193e3ec88c88b6b19047238c371ba61ed43f04331866216d43278d75066216d4327883d0fb21ed60a287b4907b19042978aaf186e1f863f58b5d10991f666f889aa8f6b1f8423687d88c9f23b444f8145135d16d64298d7510a60cc42da852f1bb2136c7238e9b0b6601f46238d9b0f6a11b441e45b58a4a37642978e9b07ea16d216bc2150432086c32740938b8a0b5c04981e28663374c19840d181a2142a198ce231bf6383c4768331185e0b941bf4e23928e37ec71184ed1c7a3714318866b154e2aac3438685100a18647188d8717ea131c2c48c649c4737ec707c8ed09de381e236883e9bf737ec1758973139611b44f24dfb92e623b26fac47b188133be64c8475188123166fa8cef118a26d22dac5b5188d37d646f88f30666234a677c33d069225f246dc21112c60b5c67748c99192236a050c1e512c2313453380a09b87079463a868914f604c2212c569084a370a5a7c18b169d370e66985e2974318845d0464f98a2193c5874d8f901e09dc3fe4d6b876e211a249c611092505ae0c3816a9a6f153445b4a4586262912231c01908c50e962a883a493d712ec4f54a0f831e35aa485c6bd141d18be00b890a8c1f18bc3074b7380322dca1f6c02d07d934a61278dc2867f025c71c42bf867e0afa06cc01b01b134660c78e94934f12fc4d349d98a3a27624a6c6711299344e2a98e7a915f08cc4574cfb8aea383a67ac43704722f425bdcc871da1049e0938b7a97ab357c34c836a8773147431f8bd485770ee415d43e787ce01e2641cd8719051e8624187a099e336446c34803900619d2670c5630b5d31561bc83bb82460eea355c66b0d552f8e3d385db1b612f1e5808d8f17892ebe211850a96f3364c71d4b6d8a0604ea5aec39f11c5049609280b500292d4666d873c968f06145c04b45942611da4e6c5050d0925164e681e0927f178451a493d841a0a3a225c0950619024602884b70a16112c048460d8a420a7c14d8c7d0c1a33ea488caef1716065462349059ade1a2a47fc913122223fa481c9030d6a1acc4a24903927e1ac449e48ff920623fc357890492231ad43588910964f27a460281e717c529760a88a5d0f72063415acb13056a2dba450c56d0fad1ae65e388a103da1ae2450c8a1170115062a08ea2964700ac65d8cd70d152b4600b8617807615ec30b4a9795b207b45684a699656079c59349e983da07cc1588b2292f72f841138afc91432f1c0f48b688d732f6c0f38bfc85032284140897b180d0a0635c81e916e104c6098828113d207a40fb8b5c93d32db40f88b50850304c414081f913d1299e0448d4f14f61a1a532ca610a91298e04481de94c319b430d868494bb2d145a381e91691296e10f8ba294b3009465d43bb9c820eea529c4e1190e294a52ac025033e055a529ceaf0939293e2df8d36948b19b46fd8a7a8b6311042d84a3d804a055a50cc9ed11ed283e76a8dd88ce719cc30386aa940714bc23a49f38c82374c0754315862a34a418d49ed85161ffa4cac9131cce388a350c5050d42115a4a0c66b0d761a1a2ebc7430bad1f5625c8d12828f1f540a3814b028a1fba0a3c831028e1fa248fc08f017d243622384749217154c0ca815291fb16ec11681cc91d714f447548a98a3e1474301460f8c32183a41bc837127501360268cf0910335bc342483792661ad44a047f989d20ffa161c601058617f23f1c1eb04320d1c73a827c8eb739b42964675842204c440343b98ce619d46c383b88eab30bc60f830117c9156e2ad8aca8d2300fc2bd821f1c0d156e2ad8bb68c9f31ac5de459b845608cc5dd457995b2063c5ff455b832a2d2223ec4871be90a8611082a088cf089c13e434f91fa242c1a788a888cb28940c98a96876706341d9443f859e097445843ad8b16097c0c042a18afa059a112c21b110103be60d859880c3140c2808485090e018418d831d058e0a7a030c485090e0a845298a5500c22864241802b054e0aa40778a0f044a299a18fc1b519d1089607582ed089103be0308a19054e0aa45078ba914cd0186241848700c203bc0118a0e81df03bc530855300c2140c24384bb00360eb4501813b044a293c0c980210ab61bcc37d8cdb0ee20ecc51e81a70092005400587e3079a04cc43f8a5919ea2992112c50309760eb409d8a03056e299c0308ee50a02121c25c8225147a10fc122828713ae296409984651a560c7c26b88de88cb0b241558a52887f01240dc8485090605f445382930a7a0b7c311422580c206e41d68a03003603bc53081890af600fc2ad86f319b608940b443b38af629121d6cee700c108961098235165e29620a7c5530312053a077c0ef141e3bdc15b8a6681df01842418ef280c313fc25b84ad13e608941d68a5d00c2157c2b18a630866296c1ff841907ae20da030c22513e60ecc0c38a3d0b0a03bc52781bb1dca01842d6828708070b7c47a43ad875a280c0778a4f0a0612ec1d98061072a1fe2030c9f3030e28f40778a4f044a))) (q (ReplayFast.packedGroup 6 0xf342eb83a28817060c0108aa715563ab46238189177a3a044c28049022a01e457c83e905ab0b5426342d383721ffa0dbc6fb0ee221fa037c0390042049c603806f036e060c6b88c47031a2ef40248bbf18a601d44c9811100662d0c3f0884c803b0e8c00e8b4283bb3a0403c83e907ee3a5a0dbcc4d180e00845b08be51da616e40ee83cd036e311c2a680d90ffe067c5de41b7836e1ffa0eec52300aa301c0108b6117ca3b4c23d83cd07f207746238b0f010614da037cc0700722a9c5558b8b00de060c0c98185188e2ef402488c11b720b4c5a08648861f0084468406f989a301c5c581f50072049c187840b100e31345c58c0703ea0c3c1e68c41099630dc3f687ff00e61f7c0378c4704221454587885107ca2ef463c858b04aa06042e58d611abe258a28acc0703ea31042658c370fda311c28a8c5104b618145618359029620ca28ac1f51c19132e20c872c88170f340fa855707de0fe461b8c470f0a1bec36a87711dde1662187c30f00ab0e0c62040398072102c02a445d8306055a205caef189a2cc46238209005625440528be5010a2c3c6648bbd045621d41facc87186d015601c802b15de049c60380550306065c6748c4680ab01541a5c1e51da6019e4b08a6680ab2bbc626852300ce0d2c6208055080200cc26e875f07cb1174420434b989a311c2a68c0708f60f340ee8b0f10a21f8c5de8be50112080c6538c5110fe1e2c23341dd989a311c2a68c0700560214052820317ca16e406c8bbd1cb2314443f8575043611dc3c384351d11036610a857b0b321dc46d54067836a1ffa02accc10696015461b403995de31340938b8b0072301c06c801703ea064476c86f90db60f342ab83e500cd036657781270072049c5c58c07032231340fa8ed90df21b6c37a871703ba03621f2c14b19290776187812681b3301c620834b081500e65c58aef189a2a9c555803903ca07bc5f2808901b2061c26540d9989a2e2c01c81ef17ca02240f287db18a2155c577852307ca0f341fa8c4112a200a40168b43186e1454623805b10fe036401b803b161e2ef458f8e350482077462d451581121f6c6288477086a14540dd828e8a2b16dc1098241047a2c3c7718bbc87eb0f340f78be5011207943ed8c51002e2a9c555845907ea2c3c01b80630db2336c43e84cb977a08f418b43f581121f6c69382410b9e393456443e58a4637d41f28c37005a25421f2c34b189a015620c89b680732e2c2ab8aef002e148c02a8c41007a3b6401c86f90df60fb436d8771188e0f941e683f190fe31442938ee9161d0f96620830f8a4611ea01ecb8b15de2a9c55581831222061c5de847708f634f42c283f513d60efc263865705aa37ac52b85810492091428a4039986e31042918aef0aae1e1437d877108f60f3471983050ef2132c5528aa9061e311c4778039007a1d9c2bb8598861f23bc01b803b061d01565c58aef1556116402a8c37005a14e40c18911030e3a642b183f107ca2ef44e0858513d625b432b85ac8a7311642ab8aef002e3b6437c86fb0db61dc429c853d0ac6311c1ee8a0f0b32018c5de8575006a314441e8e788a7300b45778e27076a0f3426e8063006a00dc01d8b0f177a34f4123875f058901565c5855715de2a9c55583d708322dcc3968745030624440c38797177a22dc2c28c5113d6092447a817d0592015476281c68a6f217c628864f04fa1c6438a812b0e16073429b85390b31193e10c8215161e2ef40cf82c08b6b195c647415b8ad6082c0ad45339c2e1bcc3c244e5840238743b18d4b133e32fa26dc1e51975110e1ea83a28707282442043518ad2389a1a5c3dd07ae311c74c8c368663178c2e28280861f2c3c69e8bbc839f2bbc5c58911030e157c7358bbc824f214c1988127039d0bbe5538aab03963b4a0e7caa71556387418782ef0a5e25846038dd300fa2bbc0e781910316065c5c58bbd188e15ac6d241cf99de258460381cf17ca079409082fb0ce2365c44a86090cf231941c1857306a21bca177c30f039e084c17d8287041a2f940f28dd3189a33543878cad0a5e079403e8aef04122e2c76c8911030e16cc5de865b05de0b240e3430f954e2aac70e8dd302420bec5538aab03ca0c3c603834b17ca2584669852f00fa33bc57786711b2e177c67b86090a9215cc1a886f30cf22e2c0c8838397161e142b68c3686a32a9c55584350e161dbc5458b0f089a1bc4628427784ee20421a5c20712c10c3e6e982930d8e14bc4f6807d0b66082448841cb81120c5a093c85306620c3c09382891295049e0e581270a5e110a187c8531d36214c297833110a60c3c0e5812705c6136a187ccef0662214c0938121154e2aac1c1834b0cee142c1a8830f09b71f6446f44438c82376472384e50c9e30da1c1c3310396214a1a5c383185e0d2c45e88b5069a23821a8c6770d4e386422184b30a65072e09381ca861f2a341878d08839714bc6ec84e50b69049e0c18dd302422a9c5558dd90a62049c25a84db09c635cc0978e471b3e318c4b5898d010a00a470d80a503ca30dc17d8aa7155611d471280b5088a31441868be51012301c1048b8b0aba1e1437986fb0e161dc40e58bbd06a2060462385731b3616624d7c1e50149243601089bc9193211422d88388d431a84351480b83ca0a52198c331154e046c4298dd90a62374c25a84db09c6) (q (ReplayFast.packedGroup 6 0x742af803d0b0a23040d58d59044a0b3c1354225807a012400e81d98042353c09481d880b7301c628801d007a002c20b805b177a061421882a1186e2f9439683cd04490a8610381bf11ed016e00e803d154e2aac0d588c10b0a157c01080850ca203fc1f58d4680870b4c00e40398356307200ec01d1882313420d8c470a9a301c1f8803d0016105c01c8043177a06342bd805b03ca3b4c42a8b0f07661c1c3b8859907aa30dc0d98cb080b7102c2068b0f0e362f92021cc4d180e067c160858b161e356412a8be51da60d1a01cc41b003a31046038c4d188e0fc401e8c510b6e00e40f28ed314aa2ef40c6822100b62c3c177825703660e6c3c7401d88360fc401e800b189a311c6038417085a30dc00e804303ca3b4c6b28855177a2c3c1d986ff0e822efc0d98bcf18a615645a140438a9a301c20b8043177a06342bd840d17ca080c0d988f6808700945538aab0092067c46a807900ea03ec1f483f705a9007661b8c4d188e301c5528aa918a200745de834b044206342ba85b70a9a33ec69b83d9079e1e443ca86d519b61dbc29d812b0e3e0a840b485e90c56199c2cb827b066e010c7288692803b00946268049033e01e403a83cd003a055e0f28156803b153469b8795196a044400e441b87e210466b8803c881b16e410a8e711b55102e10f884f04fa338c29a43478b7232941a343f1989a301c5c581f500710f0e2348db6824f028c403403d824e057c01e433f84be0b0a169c42f0015049e626803d15de301c01c81e51da60b4c62081270f9635941098bbd197a311c39e8873141d049e6288c87024d0b4e577800b082e10b461b812718a21f2c6b28213177a35a465e8c46824f30dc2aa8aef0016105c65e8c47032e047e6cd88b300df306c43f40398072201a02ace710df500f6577800b007a301c5c58191002e105c2178431188230dc2ae83d70e5a0e8c0f282810e8e1b747748063161e00ec2f78bbc807b002c20b8c07189a2e2c2ab81f515de005c0c88b910df61b5445b8c510dea1c5c2ea827d0b72084c5f280a30f9500e6051800b824e00e401e806f0016056c5c5400b95562a9c037820d007a00840528217188e022c042811f12a22f9402a8c4100160e0c4758e091911002e2a98c41161e314421b85bb046631bc3cf879d02561c3469f81510aea2f442cc8bbd079a068c00542178abe0cfa02ac06f041a00f401080a5010a2c3c045895117ca148c5538aab1d5a102c02a847b08ee311c2a583cd14260cec7458bbc80df057c01e802100de34b4140880680df00f40378c411716301c01081e5040e025c5f282d3188e064c1c183cd042e30dc37483f107862ef21f8c193042a0ce21e1c049190a27c409743398aa615ec0a787870f12336c37a816905af00040a94217980e0ce410a82d7042e2ef41678c2e85a7081c5f281e500422a9c55587ed186e0b4c628838307d60fec1f881831306195c1e143f18fda30dc3ff81ab067208545de42d380422a9c555821b05a60fac1fd8339030606145de8db907873a0426343398e6a0cc637a833885a700841128183030a01e40248bbc844b1cd43798cdb0e1633f469f8bbd161e06ac328406f9716301c01085d10a4611647568c4703260b4c69680a517ca0a04040808500de2c3c62882191c6211ec3e983cd04490b4e2918ead188e064c22c85d103ca081c5f2806f18a2149c23d8b0f079a0fbc10c8083044b30dc39a8e330e5a1bcc28683050e161dec0e6874f0b7a106a037cead188e154c0c9806f079a0fbc43f8c370f121bd439a406f84363ab4623819308e6393c21a8c3718de13dc39a403d82be00f202dc43717a10156106833f014900f602d803d188201541068aa715560e0c200802d0ad2144c70883c11bc1016e01e8c4115de01541068aa71556157c6a8833f19a604b45a18109070602943ef802d09d620541ff403d95de2e2c00b8055041a148c5538aab007a11ec23b88eb079a0efc2728be500de311c2a9805b0a4e16fc7188b0f0ace1a1433585ff04923a345de405b95de005c1e683bf15562a9c272806f041a016c2b38c530d0a14145098085014a00a415b8b4280b70efc1068aa715560cfc2f180a519a635e40048029005a046c05d805b00e21f3c144814680df08345538aab0abe38c46a88c5119a635e40968d3d16862ef470281090076223c37e806480ab057c5778aa7155601bc1128055080200b437485690a260f041e18c8519a62992112cc071716157c02a8225079a157c0c887ff0b460b4c718809d066230dc1da8a6118c90cc65538aab11de00d401b8c85161e378422642d3988206443ff85a9079a157c2c98c5107ca210440388591c9a143c103850508222f94734885f17c61a14530800510b6184442688ef0c8d01be5778c071716148c0378c4708f60f34169862f03ca0a0469685c500522d0c15b8daf18a50b4e2a98191002e1be437d86db0ee20fc2037cb8b180e157c037822583ca0cc2037c3ed186e1574291847b079a11640c880170ba2219c719872d0de61be4286830519b61c2c36d877b1dd21d3c587841b0a4e1034628822508562f945de8253124100e6093803900de271c0108c4d154e2aac5c582d3030614546238189177a3a044c280490222045457c82c9163d14562918b8b08163104010895117ca07bc2ab85b90fda30dc00f84190706) (ReplayFast.packedGroup 6 0x19e2005c025003a001c0058aa715562e2c01b8183007a2bbc19d8bbd0312311c2af8e151b12260c1fd8657098e0084740403d971616fc02c81871222073c5de857f1a7a31fc72e4037800e009400e800b007a2bbc01b805517ca0cec5de8b8b085208340408b0f0106311c2bd80a11a2e1baa041c5bf0abe15fc0de82951c2a0a3c4fd84510bf90206106824f03720a3a01ecb8b000e002c01e8bbd006e310401d8017082e10c461b855d07ae0e8c3a386dd00c501560408006807b0094003801d001609242c58eed081e00dc43181a102f900de1698007804a00740058c4d000e311c01b8b8b041200f43a98aee807b00dc5c58209082e01545de803d01ae310201ec03d17ca105c2168c371ad208ac0418b0e81af283c3c4874111660fd2041c24f088e34a47128291058a04046ca40558492066c1474037807a2f942dc841703de00dc577833b177a062419d8bbd0af600f45f281ef0b72153467c8b0f0baa1e546568b910036282c5a140378a9a105c02a862e800f009400e800b006e2ef42bf8c4d082e2cc45c5803d17ca16e40f780d70306061c577811f161e00fc0418d350e1e001c0778c36800f007c003411f849e0114328830f058a0fcc63940d796622e2c01e8be503de15fc06b8b0f1c2e1bcc76c878515de30dc0de80ef87e6338206bc24f03762864149403d8486172c0374037804a00740058249034a028c1474025803a002c6288025006e056c577803d188e035c5de818f0aea2bbc20b8431186e366c2a880d981de22ca06bc01d004a00dc0cd8678807b00740128ebf006f00940058b8b006e311c01e8bbd085e10c40508c41186e1d141ea878d029d02862a98417085e10c46208c37003e110a01ecc51006e311c2ba8b8b0aa6009400e800b082e00f45f2842f0862310461b801f07aa0e8c39f87450ede1e344578599161e04a4488403d81ae009201bcb8b007a0094628801d0016105c01b8bbd014238142178431188230dc06c8aef037a031a06cc55d003e061c01d83d71a8a21e201bc55f18a2105c5538aab1a7a06942c28e6b161e0f3406c8be50466020c2178431188230dc21b801f0aba0e8c39f86df006e2bbc70a88c1130a03ec6a34037806e02aa06ccd430b0a06942af85c5130208f42a488f51ade0a6206bc01d047a2482063c28f052a3a141ca826e81430094040c00b154e2aac0404007996a0e9c0038489018e035c0118b428103372c6a7403d804a083400e4025803a313401281e5007a010c5f281ef1109010e0f28066807b00940f28c51189a0074005841715de02040218be500562cc4623854d0142117401e40a19662311c658842d033631045de83dd1a31010e5778c4d0b6e0074005841719722ef40508c470a9a063c01e8aa71556010a050c1b1003902060408b8a808710b40218c4119ea2c3a040c0a10049010e12081ca807b2bbc08f8c36804b314462685b7003a002c20b803d188e15d469b87910f2a1c2c3b78cb501b2010c57781af004a04ac5de816917ca381469f88fd0bd62c3c0408435008a39fc1624169835e3b0c0fe856f0ae2314c61b8559179e2d0a095c025035e2a9c5558cb900922f9469f8b0f1d8e091c4de8079114e03ec2758d6280870364628800b082e34dc3ca8cb502561e4466d801d154e2aac4598c3702d22ef40c78a0f0e7a21f462082131c0a08dc587842103fa010c6174169803a066c1048cb081b3314400584171a6e1e5465687910e16336c00e8b8b0c5e2bbc06c8be51a7e2c3c0948bbd031233f2094c2470346011416284690ca1036600584171a6e1e546568b8b0c5e2bbc095879119b603645de8189029e2e4443e8785079a006c5878c3701122d0c0228d770e3903665c5862f15de00740d1823d1ab601be0ff8d48807b00f4598801c807b3134628801d001600f457781bd1716155c20b806f17ca03642ab8651079a0fcc61b88b7003e1d0c1d140d9961e34fc65188b680df2e2c2ab85b7082e2a9c55581ff01120c5c1098241047a2c3c5de857d00de310445b84371d121e42037c1bd07f22a0c14a805b85d601f201ecb8b0aae314400e800b007a2f9402d8bbd1c0a00ec0c3857d1d6205a202dc4171a7a2c3c69f87110daa2eaa01ec01d03fe00f45de8187037623da021c30d11ad00f6044801d03fe002c0d2823d03b623d416782c90ec90076021801d007a06cc33c404380b6010c620801d00162e2c0378c4701b207941408d6510aa10c44908bbd161e30dc10983d51a2503665c58c0700de311c0c98043188200740058417044901be5c5801d00b616fc0058aa71556157c2bf806f03ca0a0442a84291a9e0c3433882c30d0a31fc6b78c6880df002c01e801d00b6301c06c8bbd030a105c2188c370e5a0f3403740d98afe157c2df81ab1b1235641608c7f067d01be0df8d8880b7010c620801d007a002c02d81e514b231446038417154e2aac5c58281086230dc00f855d0072311c0c983d500de0e8a01cc4291a9e0c344908021007209b402281290ce2348201cc55f12420124460803903b1016e0218c41180e314400e803d0016016c2088c4705422f942dd84310cf230dc0c1819f07aa154406c8bbc8543016c00e803d004a226a02dc04318820074603800b082e2e2c02d8c47032608962188ecd186d016e5c58c0718a2016c5878225163a2ef2112cb8b00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x105c21685d51d562fea00dc00b00022b64022802118022d9c2ab8e7317f61e1437d86d5006d000600e81270cea010c0128007001619d40008b85158200845c385b71702006c57b843719ea21044238b49083231e40248e6f16fd006e0fe8b49023e15f40e788108003001c012803100aa00046248c3d161a1ffc4208419186a1fb46228851034e2eea000c007004a00c402a81fd00022ee4585857d109d000613d85b70aae006c04087ed044a03bc5c8800104fa1c6438a86d10ede21e42f5843715f502062db8081176633d4582401b8aae09ec5da8b07007e03bc3c28b911862006c3f680a0817f1b543c040558cea02240228055189230f40fe8bbb015630d43f68c4502560f3419c8213017e39340a7c5050d0d04ae01081ae815710644204055804219d40fe80550fda047c0558c4317720ce41e681ae823f08845da8531018b14a442940ab8aae16dc3f68225008a02240778b910002006c050881104ae02ac05e84350bd61e7c3b786d10e2a21e45d38bb0815702e40858c9916422cfc1e68338814330e45da8b3d1ca6126c3228c3e80ab01546198bb90f0a0884198405581022ecc110805504ae2042040c5570b6e0202018c02500162b9c5758aed00622ae4113843704fa1c6438a8cad0dbe2e440008003015500c6005802515ce2bac57680a11596201c33a816915d202ec572808901ae013c04e80150246094c02782a3059e1b940c089f1006102ee1ea84ca8143155c2db82210395009600e8127000e002c33a80a118922e1c0958aed0aae008405d8b0d018a31140128bbb076615ec37f86f5048100960248e73186a1e1437d86f50ee21c5c08f8213044630b40cf83cd0b3215cc012411f9aae30b412881a711f503161f68ef1186a2eec3c2821f066102ee00580a115da19d4010812b100e2a7c5c380c5177606941e683f907de311461a80bb029d028600586750142201c6968021158207d457540a1801607940508b85158216dc0b08af705062e0c0fe8b4910fa047c37f4283844e3bc41fc8b4917a210d42398dd3037e01f20b0c0a1170a16dc0058ac1144a289c0f280070cea03145a4857d044205840e7c25716fa1a3c5d385e903631dcc38f40a183ca001c0058675014206c40e7822505062c2c4278bb8850708942ab80ef048109ee110822715f509063c2824104f60fbc723864108f509ee582884f176509065658ae910a22ae2112c5750afa2eda0e7c675039e2bac0fec1a70ffd073e04e81e50112155c0e7825101de1e140fe81d9009239ca0ecc1d915c507f661281d987120e6c41941cf8aae079407787851722006c408822715722c14579804907de27c472341b187da06c40e781d9161630cc0edc87d1a4a1e120ecc57d07da155c0778785109e2c120e7cbb315f61e1411386f50e2e0e4413d41b187da3bc457287850dea1c5c5d38ae302b7094448440a183ca001c005867502b6028454e8aeb03622ee4110816104ae30ac3478ba70e321c5465686d10ede21e46a982d682c301140448161113106c60228a9d0cea0224129816101ad028600386750016056c04e81e50b6e155c06280a10426095c02a839d0362072e0778b9100021b3443c40558aae015205dc2b90f09028633a815b018a027404480bb014206c411088fb03822264441804502c106c65d98acb07de06be1d78e1a8177155c2db809d03ca0fb404080ba834b01140cfce5700ed031604480c504a6035c0278161817e11140b0419b8d4616340c041618236236c097830d0215056e77389f680ab01540778785172230940008ba7199e21e2077c5b70ded01565d98055176102ee572889907f201146d18e1a8143155c2db81e501031bdc3c2400b8016028c08040638102313c473401d83ca0402005c00b0201005e2ba887f0a9e0f341ed80bb1809002e077800703ca0284005801d189230f46228b870aae3b641ee80170df21bec37a8c950c2e1b6c3b8871707122eec031859904fa30b401a8573042600961678180803b001c0f28025170a2e0c5c0854d07ba21fc3b8871f003900960f280251876310c1ee8553036e18ba012c1e5004a001a06bc25312a5002e07781e501420164005816103821ffa05dc56d17f5002e0f280ef000e02ec0058c49188a2e1c2a680d68017002c5c28b0b1886119c66f862e8017002c5c18af708ce1c5c08fc7770f01002e76c86f50e2e119c00540bb800e079405d8c49004a2e1a06bc01701ad02ee00381e501de02ec0ad8c430aa615d431786fb0ee221fc2a783cd07b6312c2b68c328177001c33a80891692094c027891f01761114513867502360e4441983590b9a1ffc76f804081df19d408f80ef00ce0794050803b0336312461e8b87002e3b6437c87450db62dcc0318c35079a3a620cdc42b0442336c38a827c82d31614041415b83ca21a2095cc4903ea2e1a08fc0ef000e19d403383ed03ca02840f2811f18922e1421580171a4a1d6208fc1e5023e2dfc5c385550b6e1b3421541298eee174a08fc1e5004903be077810180ce19d2077c0ef0ffd02860508b6681df03bc0d48b4881df0794003801703522e945dc855701af0e4464a40a1980221a460140838742101a040cb0103ea2c2a02ac78519be2e9a01ec65b0d1500de6008d0d1805009676c86f50e2e00761c8828280172c344348b0a800f0074003800b035a) (q (ReplayFast.packedGroup 6 0x22945378a7102a60134263804105b612641c2415397f208a40ce8ba4802f047c33a801700c5050e0c38ad88283359c63484a280c72584031412b92c2300463881411789018e33a85cb1005007e0008007003e018c01b82e900c635d400f868b00c600dc095861f0ade1a1c2e385010f66258420386330b1217e40158cc30146025c4c3847705c61974393881902c232640c8837f184d04ae00f868b00c600dc34385c70a0a13ec28087b30bfe15fc2c385890c06187c6ba80a18056330c0518097130e06cc32e87dd02c2131c770845080c7007c01b87b300c63a6c0774063803e1a2c3d986870cda028200fc6870b8e258433a880304b20e6c345801f12c219d434385c710060954031865b03621ffa031c01f0c86258433a8a67013a028c34385c71006096404486050f661a2c4ae865b028604aa00fc6870b8e2584401867504aa09643d9868b003e0e6c4f381b70362240448986b11229007e4b0867514ce02740f286870b8e200c12a8259011218143d9868b12ba060c03183a10fa618840a18041118a2df45d88c2918562c0c612801f02a5018e4b086750d0e171c40182590cda1ecc345839b00c5054e2ab81531a4a0eca0dbc57f0bfa2d3463441b1836206140c68b8283632d240c98bb680e701cc0a341af9206248a0d5c7ff04ee20ca0d2cbb508322eca0cfc2ed028d065e2fd8a030a6106461c4834111bd05f660a8b8105562cf2095c1830cea095412c825b038200840eb88c5025505862908e0082b713cc648415584061f2a0a1c4f3028504ae5be8b03185230ac5d885570d21034e1f483f7098d00ce0198afd042a2bea019c21914b5005e12c839a800304ac01980070002034c01b8bff1802300c0c1854d12c205045e281b3033a2b645d28e91002d05061018a6681a7034c000412b82560002019c001006604ae0518b22825312e428086a2823f1ecc4f341019546279a07ac4b108ad00ce0198001036600da050c56f00c70284311405580f201f4276879a8067015400080070066018c05f8ae9031a2b2a05fc19703162eda031c00700020154031803380562d84019801b04d22042019c02b16c2021405281e501a602fc01987fe817f2b4c5758aed15d22b2c11685b90aea02fc6d5403380663a6c17486870cd603be42986b710b100ce0158085014a055406981e50d161a1c335866d0cde00cc6ba864107a500ce4f3861f0cba194c0198a310fba15242c883c5193230e461d8c3d1862035e1ed8e0c81a700ac18f40bb95422a442478a148157168448240a18c82279a031c02b030633a202ac001033a00de01588a50d15006e4bd821b04322c32000c6750002060c00d8b6700aa02840558ba50f722ffc01b8bfd180629bc53881830112028c18b880700c60084044865104ae0f0a01bca6f14e2028c01b40a1803602845fe8055020207940108c01180616dc5b3855714de29c4000818301562e943dc857d17fe1fb46048e8117f6110400f84190baa1e443ca853b196a0e9c1d18613079a341c60240ab80aa008433a8089003629bc53880010306012403a8079002a32142758d7701a603d41648af88143015400d8001030602845d287b917fe0c3c02280ba8143006c02a8a6f14e200040c1808080ab006c56c8007003619d45b38001030e2e940ca8bff0306056c60e8a710b0a27ac580814117f20e6c099838b0fd100de0448021062e3a046048423061e0fe40258045098e09b432b830d128900c66bb8e3e803b07d4621401b803a201c05188070002060c00d8031170a00dc5a487b917061fb45bf80a101760152050c7ed16fe2e14022830f00ab02ac5c04037800e201c00d8031170e2e142db8a25144e00040c1867500aa2e0c2ba8081170200dc57b8227086e17ac3b78715072209fa01bc049004202241298e0300ea035c6ad8dcf03c500c600081830cea064c0c2803101422edc5dc87ed176600dc05dc30f07f2012c03e8dd3022211cc3738456814319d40008031032600840c1804900aa311458484651532020461c843700f231e44234081809200840ee40558092001c00081830cea23042c28d5903a209444b8802100ea374c16e890513cd00c60c281930042060c04480450ca201d40188bb717721fb41fc8bb3006f02ac5da40319c06035c1678df88037000400d8b8703222bb200dc001001600942c28183000e19d460e88dd003600c45128b8517022b0457b846316fe27ac2b18e990b6a16b2018c183183a064455c8ae7044e10dc0ad8ae30d1e0e242f681b104fd00960128ac1032e2e0a012c19303222ba200dc0010016001c33a801b00622e145608af70b6e065c1138b8307da056c5bf8b7d0aaa0092018c0070002002c33a819303222ba40ad81d8804b0e2413f81290e2d006e000800b030619d4044825301ae380c027817d0206150c0f1836918c5002e75d8191030a2b2a000c01d0002001c0058ad9100e006c5fe80a31802300c2db8b67004a2c0467a8ba500622ffc3f681ab17f6106448340319802300c2ab857501762fec01887890a9e21fc60283cd0ad900c660085570eee00da012c0ab17f61fb40958bff079a383200dc00b00022b640108c01180616dc5b3802500362c040188bff00aa01245d2823917a20ce421a83cd08e901562ab8e73033e2fec1e681b70f0900c61f68ef117f6076c5d240258aae) (ReplayFast.packedGroup 6 0xec01e8078808f3a146f6807d04de012c27480471bc100ee0c7822b00c60624113803b1ca5036603a8395000101d600f8001000e047c05181a5029e10b4343866f0cda201c14a8183082e169406c8074829f1a1c282868b0c3e028c40380630522084c14a81830c8610cc72285a9031e08ac729803b00eb06e4113401f8002007c104802b126a321400b868a803f075c00f818703ae00040a7807503220a2c34382030a0a2d120c8c1d70002053c23b851d08f601d400f828f012e02740e58b4509fe06446c28a570c6a13420ebc001029e11dc23d83bf00ea007c1438249048e2d144cf81d8829f000400f8075029e061c000801f034201e4000801f00ea053c1478097013a07fc0e581d705d626120ebc001051e079434586870c3e18740b48505076a114c2008c9903b630c20c8c001051e025c0e58191130a073e16e88a6839722c41ae8e348323001c00087b3124a05a476b83950395053e1438249047a091c40380a110a60f9463c838280eb007c000807503220924123814f168901d600f8075000206460d08292830f162c0eb4075800e047c00f8001049208f4123868b0d0e187c30e8505130e101c229858502e601d464c8c3b0142253c6188191039e00fe0108a16803f061c01f8001003e0a2c03c868b12ba0bac30f812f03fb01746f641d78f661a1c2e385fe830f00fc000801f00f227b401e8188803f000400f828f00f20ba401f40d78706214a00fc001007e0a1c49a828900f21a2c343866f05d6187c6b789871bda007c23d859f0fb9007e3438067100e084c3218187003e093c0c480d6830f1a2c32d81fc8257061c57340798f6603bc003403f800200fc14980790522027423d8007023e16a4000868b0c3e18741da81b90fb9035e09580a081072ed45ed822d187901e6000803f052207fc04e8097000e01e408f82930f661a2c343866f0c3e140427d8505130e020c30185ff078a161c228865d0157058469d408380020a440f281b901ad01e60eb8001007e0a4c343866f015500fe00380010426069403c847b08ee0f340418183050a201c031803f044a063c115857b10ed08961df85a30b52169c4f382bb0bf6364c12586a31af236c2041c00100f211ec23b808303ae361414a809d0d161a1c30f861d0a0214144c387dd044a08dc5a24225937a043c3298de68107020c23d41d7823e001a03cc001000e0694109807903060a144038063007e075c0c7811f045608c20ebc0070f661a1c337866d0b4a279a01fc03b007e089c72a81d680f3000400381a500f2089403ac7b30d1625744f384e90c3e261c20083fd0042012c6da8074844b00040d280790107001c3d989e70b3e020a0d2c1ff00cd01e61198225013a079400389610f661a2c343866f13ce15b428084fb0c3a08d40d2818900fa01e408a86530f35069600389e70c86084c0d282378bf2101a0d2c5fd193215cc5da8c3b129e30e45ed81a50b7236aa11ac0d700fa194417282299c6e08a2119c03d0b6508a61bf826e844b0a5400040478b0e32bc0238a6d00e9054e207886281b3063c0318153045615ec1ed80d8844731540a341fd900e019c34589b90446054a0c3cb81030e2ed20f7cb8703de2f820e5c1cb188a2c2411d8c2883b7073c0fe81db1892310c5c28bdf16160f6c0ca823311f1076e2aa8190839f1e443ca870b195a073c0ed8b5517ba06543c241db83b618bc5c38d3f15ed076e6228d3f1611073e0e78aec81af062406b81db186630d44348ae483b706243c2855d0df61b540fe819118860f6c0ed4191832231c45f04223831e018c11181db07b62baa111c875044a2b020a9c1531865086611482228257018c0c7822b03ae086409542318c86394a115c54d0aa62e120c7c18f1885086603181d71c260864115855315a60f74568422f98722e040ca8ae6834b1b543b885970af6069429a4229845e2bec1148afc845f08d41178ba2844f2b04575822583de2b4a111cb03176208ac5eb421996aa2d241158af6840724d40428cff014a00a425540a1814230ea0fecaeb15da1e0457440d7970a2e1c5c18ac101ae2dfa0eecbd716fa07bc61541cb839606545768ab904762b8a0e5cb8715ee08ec5be41898312156a031c0631771063e5c181ef17b906260e58189031e2b020edcc4918862e145ef8aeb1772154c68c41d98a0e360c05241d79616074657b81ef15f9073e5698d3f157101fe03f82c483972e0c5748187176d06de0e581b7177608a45f041cb97ae30b41168bb0836f08dc1188ba2832316dc2e987810aae2e0a0aac15517762e8c1198afa82ab05542cd822d161905565f0823915f9054e5bf81ef17b102865ed81ef1701018e5a481ef1745007e33683a11291005e66c812e80030284000801f002e054c5ff8c010a9a084c03186430d16187420380370b16060c5d28e53007606cc56c41538002007c00b80630afe159420340a18002007c00b806314de29c43d9860312ba1a2c30f86870b9200dc28285ff0afe161c2c480a0825700fc72940638c86300433a8b670aae018c109825504b62e94580803f025600f45ff412b8f72394a00bc01f000e000400b8037002e054c3458213180206d40ce8bff174a15345df8ad919861cf40f286ff0eee04aa0a9c017023e29bc538895d0d161ecc2e485ff0b16161c2c4892502aa2f14754802b010a))) (q (ReplayFast.packedGroup 6 0x7e000867900ce007c039c03b0ffd019e07780278002002c2df857f0abe041200fc00b000216fc00f824f0bfe180c1e28e2500e603bc149828f00ee0bac013818913d9009e03e89bd09d2009c1fe401f800203bc039819100ee019c0418201072a0a1c00f4083800203bc0398191001601dc033828f05d63acc3e7406783120bac6dd820d00420294218842f00cd01ce000800b0b7e157c527857f1b1217f4610820d1c61019e03e8ded09d2012c1fe405b82363b2a01cc1e717b1002e01c800100161e9c0e786370c76319c03340398002002c103803900b6000400585c500e6248449c826c80e7023c06c40679a9e171405e40398002002c2e2803900b6279c03382ed00e6020c04a82070001025604780011b02025465f40838016000449089e7001600e402d800100ce0bb41368d4f06da051a033c001034a00ec0338205147901ce262807280b7018c000800b018e016c14485c500dd016e000800b0402031c01c85c51a9e02f42ee842f1b2e03bc04186331ade0cac02d40c78002002c100829513ce00e41768291047e21842e28d4f017a177431980730e9a051a05ec5e30ace365a04ac98d028d01ce25a84c30362198a02cc445012900e6000815f0002002c02c89650071016601c80730016000410085c50abe201c0de8271038617446a7893903f619c46cb871302421c2418c86090a9201642cf805a80b306f413880590b263b5c0a881988073000401c8207001500e64f380730002157c00580bd0b42069406388ad0abe17142f1878f14de00e2063c9e70002002c2af80bd0b420a5205fc0891b7901ce03980010016353c3388194817b17142f1822d18cd020e11587fe80e7279c04180730001020e000800b040217146a889e7124210bc144822b1dad01ce4b2800a80cf019c0398ba480ef082c395407380ce02fc565406382be0002005c00102be018c71e80630016000405e87a68017018c3d3863b0c6e020c039800b000201044ee8c6500ed01ce03180010f4e01cc05ec5d90bba36c2039c0630f4e130433589a10f7a020c10480850016031c0e081df025602f4094850700e6208a094c129038104ae09b8129825e044417940c7801606fc00080630f4e130426284b30f7a020c1048129018e11dc22287b50d3e04b47248146818f1e9c31d85ab0c6e130425983ff18ca0762031c00b00c60ba40774077814a24d447589f1005a00840a081c080c7020c00580010412279c042813902aa01dc2ed85df128606dc0eb804d018e18cc1c88063025504e64f380830412002c00085d90bba08b431985490b4a16440e083c100a20bb471640778106099c104808513ce002c00081550bb6177c1768139037e077c010888300ee3a9c274814713ce000405c8137082a142c34086330cc504e617681c10cc216a42d0865708f6051c29080b9016604e464c83cb1526131a0aac0a5045a00840e0865b1b321692041c21f000208341488083072a1ef2041c00b043e08a4000815505d20a2c041842f0405020e49280c501050556005821f04520554174892484533bac000421f843e092c3de821f00160a241258695033e279a112cb45045e089210fc21f002e08a2117c5051a6108a6005821f0512067c005821f051206ec137836d06e608a4648811b096a131407e8e2f0cc508b630c8da0843f09bc005828913ce0de410f42258bc6170c5a242219066216435a8852843f0a244f380010f4e1314259866b0252147c14482211a4204b410f4221850a0a247088029043f37f40a341d98dd210c401689dd014906c62c88d6e8017002c3ff412b810611dc44f847a818f29041108a9e80eb27b403a828e80ab10bc3ee400b818e002c010803b115a087c0008e81044a04ac0ec805514820614512412b8076002c4568d55150604ac2c181b11dce281c5378a9f08aa2032112c8cb061e0892095cd550b660fec22040c780020834117822d018e00042af820d0cb60314095842f1b32178a117c0c7031108b610689db085e031c1154031813200c2115c0c502550896010826904ce0d8446580850ca226f405e83eb0f76141c6da421f843e069471e81ca843f064401d8101043338f40ed4209806609a44a141df808a232c019894283b7332c42941d98076002c4568a6f00a9075e5d28bc5045a300a0d8cbfd168e2ed201dc1b1174a1ee45ff400b8076002c5d241cf8bbe2f8a082cd6f0209072e480890f0d6a244a0d2c901121e1acc48a41958cb61a120c8c0010317083414a410f8092043c16e811515f1061e2c2876c8037006c5e341698092073c6f64025804a2d9c56c819517fd053e31e817a828714a4117411f9022211c2f3885a81b3077c1cd4079843e33441d9403380663aa203aced706c6265202ac6570cc23a046f2805480cf15e40c6818b15d1018e29488308077002c0a18b66803f086447d40179c7a09346e24001803e028c000868b12ba005a000c01f0146019c000803b00c609240c340638076007c04c809f0002018c4c280490061018e01d801f0002018c0518807044e01d43d98007051209140ee8169031e1ffc42d81950d1e2e1a03ac1a1051d018e01d801f01460004023c1a1052900f63048c97025d00ee00f80a3000200ec147807505d201e201dc01f0146201c03386870d1601d404c809f0002084c14480790c860bac30e80d9008e) (q (ReplayFast.packedGroup 6 0x30418d81ff006903061ad8355072e0e144b08d03129900d61cd86710272048418c86951a16182418d81d502020d6c08782fb03ca0e1c3628c5f014603345d48c59013a0af416e87bf059a0b240e98ea70c42126401a85490ae60ee41e480c10c0611dc2638887028205b437f87030e621ccc1948a8f115a12a41a94141948e28fc525880d140104e6090867114a104de09c813716722d3a09cc137158e0614567413795be2ce45b8412b8196241a094cb7d05563042087c1210ce20b6c62f8a491a062942082c3c70c0104063388e82816f02dc1e389c881b3197c3b040cf86c20eea01bc15f006d03163b084411aaa16b429f8962817f14844588b6d14ad02f65338280814b21744148ddb1035024e28883e280f3063403c4091890e024a046c43106a10206336860e80fb12f4048407b86420cd203ac9a50d5e268a000c001180d01ce356800080ab1184416404d84f20e4a024c1490fe1011e1bb8df8804f135c013404584960a4201fc0a51c22021425d8c9080772364135403989e6316a013c027111a2552019c7511069009e24888911179006e012801b10c900960a287de803f1364252401b828a1fc2005cdff0a59001e00380018036000400f800b048e24f400f81a10015007e005801f00360b0401c803b004a009c01989e680730094005801b003e0b0412e8027007e00ce48682e5121a3b9c4418038804b002c00f801b008a013c45180330582000401d8679004a0692022c00b0036007c160825d006602fc01f40338016006c00f8027887e0e6a00fc033004e002c00d804f19fe007c4f3866b1aba011200fc00b004e006c0278cff05b606042c6858f0082120c29082c5010a00041b2801f0dde011c23d844f139a0e6c0268d63093212aa023c7b109ba125c279404598d6066a019c00b004e006c027800100661a5467f403385d20b8c6358e3d009e06042a2891706fa04dc4908e9f19ed009e00581a70036002c130825d006600fc00d800b04a6067404281a902e6013c00084a10dd201542008045100e08b435c802718ce0e0c4df40458bbe01ca019c00b0066006a01fc7bd13cd00ce12e839a8037002c00d803f034600cc49e8000807f002c00d80330002011c01f8d590b1600ec0b48045035d011e005801b009200cc01f808d114d00fe00581a7003700cc0008047127a0004019803f008e002c0c3801b018a22ec76b835f0395011e00581a1007e006c0238220803700cc000892100362042023c0330002002c2df858b0c0217fc1af8e67075a011c49a842f02a5011e03d8c64808b248400d403f807e002c00081db1c7a19ac2df858b110100fe019800105d224f4000800b00660ba420180bc80670004019820d007e011c005403f80660114143828900ea002c01f898509d6000403e8431085e0ff425b84bd021d01f616e807c80eb00cc1448045000219e4040807501b200cc0228001051219e40408075050e002c1248225019d02060008033051219e4143800b008a020416f807d01b310bc067c14310a5020601982890ffd01f6475893502fd01ee5308040806700cc110803313f603ba019c00b008a01f405f8033009200040108ded142e01ec1728d0502fe1634331861f0dd20ff43c9842f010213fc5a240338092023446a402780661f441ed8026818b19e401240bf800201f402280bd8cf200943ff407d85d20864005825f05d237140ed40738bb60412031c3e510a501160008073001616146aa855f008a018c03e408d85ca37b2031c5851aaa157c2d784e90b7e3be443d825f058618cc4f58de6808b0004039800b0b0a35542af85af05be341446080630ff2378402240638016000403985851aaa0b7c466842f00c624d203ecb7903b500ce0198ad880e706a40054067885e11ea031c5db0bbe161408281868077053c3d34039809213b46f7403395a6079c560402796fe00e45fd401980320e9200fc5bf1a99002e0058063000219e400f81010396062c01d401f8002002c33c8063003e00cc0138072808b1e8c3744033841a005c146400b8002007c031800b041a0a4400b82208017007c0318001001601142bf85f50bee248403e80331a36019a03ec837126624ec176807c808b0114000800b0b7e018c2ee810504410116000800b003e19ac0af851f008a248404681c1017a2b0c08d8ee7089902f600f866b00c6000400585bf00660312046c063004e0882022c0010016007c335815f0a3e17ec05e81c1017e098c04280450d4a21bc04687d4817f00040e080bf0042018c00f80cf04c902fe10380be819f07041bc814700d6031e0888e3e817b002c00f85fb000216fc031866b02be02f42af8d8b03ca081c06382631b621a92063c183018e16a411040c79d3232645da8c3117022c1c2998bda818b220441b40bd803e0004005842f017a17d423b40bd800210bc031801f001616fc23b852708f617ec4908033106e18c46c285a9100a377204ac84b137e272c22d89d481270474285406380c6007c047c3951ccd020e06286b880c70004047800b00c6260c03980010cf2018e041801f0a3e0004335836506b6018c04a81c10082120c0498ac30066204204ac00b011e00042df857f0b5601045308e68811f007c00082e90cf201cc32d8e64810727ec00f407d829621c203bc0cf0535007e077801f05d2076a033c15f0381) (ReplayFast.packedGroup 6 0x2d9c01a87cf017e0d7425580fd03322d9434082a916dd06160c98a1d143e00d40c2866b0332064c5898e6506be2d9c097811d1a560a9c5b241859dae064c5b8867f0d06064c50e8a1f006a06140ccc029025a348470841958ce200d43978e92832700d4663419198762e040fa8bfc831b1ab44b0807580ea26720c5c18b173207b45f6418b83f207c45ad401d83162e0c00e8bfe8317062c0f981f9181d062e5cc81f716d506260f48abc830f00d45314185856a2d9a0a1c0350286201a01cc099013e00e20c1ca7719da2842068c47d01a10606192878281eb28b4517850a81a7376407a80d282ff1ac41908de312dd05ee4b4852c82630844098417980e61d520bbcb93172a1a0c5cb41758d9605d204bc097100d05d66d484b50a4a00d408d8695192227bc1b08d1108d633320b9c53d0da505b64f18806809b0c8c39b804c82d705ac35784d314361ea46bf8ddb18be12ac3f3416b81ca134c3578a1b0f56167406a83450f5235fc6ed862901ba038c47487c71c6e3a94371834d1c16263a0b4c3971bf1059e1e9800482cb0e3c039415592f225d41cf8976827319dc090851f1cbe0c741b78dd6826f0cbc01840d98cd61aec3d1409b8c3e208408d8521090631d4338842480f3189c6df406581b204da018c09f006100de64f842d12fd00166c68005173a07c45b1400583da07e45f8400385ba00dc00280030752083447540378906138407d8005173e0b9403c400585ba0b84001829502a20012001c00314a618fc07d84e109060b7417080651ac605dc2c282cf059213ec27e8319061628ac01b892f155a064c47b406585c20b9416e800314a613840328079013604e445c889d02220fcc24f41398006294c16e82e505c2019428f851b11ee23fc36489308137147c28d8a53013623dc47f8931011a04e204dc5b31139019603280031326294c04d86710cfa299c098c131100d026e0a8848309c203ec5cf863f098e0f244c980871142005406f849f084e0242032c1510906138407d8b9f0c7e131c1e489930d0202340438dc9093d000e31f853d01f61384241800300ca36b4743868901be13ec6578b9f0792026c3d2406580ca187c01a800300f313ec731868680cb054424184e101f62e7c002c0a313a5000e10785e1006a054407d84e10906081c0018e8702aa2ca2001c5e102a203ec27081070906187c3418003173e274a001c207006a07942b982bd0a36147c4f38aab14762a245358079156e086c2dd81650b0a29340c2816719f21bfc3828a0d0dea1c3436d88830f0a07344fe8ab10006001459483cd00c9059655b84bd0c7e05d42c88ab502ee064c4444079951228ec2b988a910f6162c1098ab5113a29342a9816b02ca27f40e48883141a0c8403c4155973e13ec34282e51cc5054607d80e6829f07c457a41439a8204c20a0c131011235040f08a7b0be62bfa09cc6831d0d03f66808da10539034e5018524818b138438086e1114a3a1a05fc2df0e750296090831a812702744d84081827235ea01bca7514e634ca01ac0c50126025c04e82eb1d4e00d4175811b0c3e1974329861d13de033c0ad8161199a31dc03e4035818a0ba4049835d0d861a2c106839b06c202fc2ef8685006a043c040803705d63a9c04e80a30ffe034c26f80a51041034e17482eb023612ac29089ef03fa03f46f087610cc21102062c09309560d94051835d006a0314020828b0d96043c069839b1d7a0d84070809701de050c0a088528287027404b811b0a42176c10781c70d023b7c279815b024a10520a0c68b0d0e126c24c866f03c6258c0da819d036628c41c1847b17d6303410a8bc081a7024c1cb8694818b024c1ae82f501a6024c1b284ab06ba148401a8df91b4e25cc71b80f7022604440878397072a0d841e988b1018a03043b0890e81a7024c1ae82f50a46024c08d83650956028c1ae8521006a37e46d38e3701ee044c088810f072e0e541b083d311620314054849b0182258c51887610bbe1a041c1847b1dae188c03e8ab30c0e131a062c685038e14040628ed681271fc40a18092814b0ec42ed8c650c663392049c0d3014a00d4049804105b6028c36581410fce1fd43e680ef1cee1f92049c7f1014a053c3658da90a4a028c42684e308b21ffc42c87df0c2a024a0a7c0d3014a028c0a0ce9d0281034e3f880d30287029436389f481a7399c1af80a505ea36cc4fc40a581a6027401a80a305d625cc052814193ca03bc082ce070fdd029617582e705ba25cc413810501aa039440c8297014a03bc08aceb710990416087812f020a184440c8297022a0296077885d014a1fcc31683431575045626980ef14361ea43928d7f0902376c3fa41059bbe339c58a40d3813a025c01a82eb0d7e27ec49f8e65146a177c2ed8141020a27ec0f182dd021e25cc42982dd01a62062082c5db0bbe147c06e811301ca04343118545090a181c0e78015020a131a069c2e71cca229417586bf154604bc58f85030a52399c1ca86bf13f60b9c16e817b0cd6147c4b982eb0fe2034c4008761169636c44d381151b8e11ea069c2970a3e1b5c40887ff191636c44d3876101a611ea0a0c035104d04e607283ab0271024e420883b0b2a017c0494139865e3212087cd3909e20a6a05fc1791162014c09d80bf0cba3672080c073183d03066f58edc806b19c409081010272)))) (q (q (ReplayFast.packedGroup 6 0x2b620e7c5610b61065617882f3022207020b0c63d05b102ae28f81cf0bf602aa02ac055106103a6074848313e2056c028816081fb052c3ef4019803200d2079c5910a91032e0398aa681031a3401b404d809a25cc0c680ad019621ac62f80d501020b7440c40cb815a01344b9818d019601f407e881901e6216c24a885881fb0b7402640cb809a0b74026801f12e6063405680fd103225cc01a82e703262c7c06a80e5000e0c944d18eb7132d02e63118485033102b6175804d90660134027c523006d0136026804f0292214a026cdd3000e01340c688530172032c0ca8d97015a25820cac0b9032a0c844d14195832a0c844c441958a1e06546d384ab01aa0c844d28acd132d06560a4832111a5032e4d580cb136502e60938327106501360c6819501720b9402641e5864e0c944be404d904e216c4198819065a049c02682ed0ffd02e64198195104e214c0c682e5103224dc42d8321052e376c0a487c5057e1fc4426877d102238dc18280b900c506564198d9712c2214c056c1490fe235cc056418d83ca06340b289b4831b1ab401a82eb00e607fc192818d00ea04846cb80a90ace2cdc31180990c1206520ffc03510d607ee1928074815b048475a80ad0955079642981e50d6620ca0f2c8530d5e0bac42c419983ca06620f1c1e519b900fe0f2803e8273079409c409b83ca026a0a0c1e50281024e0498806806b00d440341e183ca388205ec1e5017901160f2804483bf079449a41cf839e201a0ecc1e51b01075e0f28a6683ab079447541d383ca330a0e6c1e51955072e0f28d40839307943c741c383ca32fa0dec1e5179d06de0f28e30836b079468841b383ca32020d8c1e519ad06be0f288aa8357079453f41a583ca352a0d1c1e51a45066e0f28d2c830b22544034175912e201a0b4c1e519b1059e0f28c8c82b3176c403414d841a201a09ac207100d027604e8806824b07940ac411f83ca0a3a08cc1e5052103b60f281e081a7177c40340c383ca0c5a051c285100d01a62f08806806f007c42980251066216c3588d7510b100964298d75003e214c419885b10b20094413896f0f821dd4051803700d22132051c83310b6209c4b787c30eae1f0439487750666189c3ef84d918ba051430887f10956042c0148ea100f2206442688c70206327c07089671922116421681251082211c1be811f02063ae421e4025803e20cc42d885910a600943f880a31ae60bca051c07d1ba100964298c5f005219c4090851b067a11b4420846f014620ec40384d5004a1c8401b8c81085e39f44268327144a2a6c03c81f50e71007e42986c710b2214c3628da90a3600d425680c3104e214c00f80d30d8e1b1436585251b5212d428d8035095a030c08c84c912e6216c3ef884d0fe211fc0764119806a201c6888a67085e059a076c6270a2e214c23680ed029a21043e0846b1ad61d22069c6c50a5e20ea00fc01f10a5030e6e58e1c803f05a42928da9099212b4362852f0d9625cc36380350a36216c3ef8859109a20ec31380ed08fe05d470e8841104e144433481190692030c3ae801e8187146436280c31afe1dac09a86970812029c2f280d282eb11fc07686270a32116428d846b1b96211c41383b7083e19a408c83490e921b3c3a586ed0f8204d434b84390ed205d41848109091a0f820bac48b07bd05ae4ae84931b3905a64b981750fe1054e1ba87b6816707946a08bc4815b340c4908cf68157142c669841480fb01f40558169106501f605588df00fa1b14476407d8156237c35f86c311e623c416e881902d6184430a807c81571ab402789470d761fc46fc8da706ee206425580d50103214c08a885880fb264c474404f90b6013c3f88e37095602b4037c0b31aed00de4c987d701ca020401b856c809f1fc434683870a42046c6fc8e3701560df462f867101c6037403e8085002a013c36486590caa31d4436892100b331f467b404f9c6e038c04280dd002a013c3718d1b1b4e03dc08d85210e42139c36082f100de257c263842300b2182c67b406f98fa33dc4908c7519e602a477b806f038102ae6e783870d1a38dc6fc852102a612ac39084e701c603740428e250dc6005402882e105a20a4c0d580ab150229bc190892b0bce26420a9c2e50d9104ae44589a9028a238a08ec061023a07a40f38a24823b29bc0f68a1c803306b40da81b3033a0794173804105b6321c650848916f600ec1cb811d00320bf440c82970f0500665f98c1118262b845d68c17003208745a8873e823b0b9c020803b072e0bf419281e516f61e0a01dc1e516450006341812d0002255c02086791629000601a8c971a46325c35f85470a8a04b408e8399072e027c2178e3f007610c40968399006a201c30486c30946010433c8deb0fa200043ff8273102100060908399006a201c000810f0592297201dc12b0bfa00ec02782668257054c095400187321b14000412b81620992000c1850326066c000868312c900060c280350256000434282a5056629145fb412b830a00d433f812b05620acc5968a87150a0662095c6c30d5a0e1c5388a6f1a9e257c214812b1225066e01a88071236066c1cd86830cfe068c5378c05056e0ab45958bf3025a0c6c6908d231951068e0f682b31799066e01a8807072e00040f689e9054a0acc5e18bcd0c1237520c2c18503261b0c1758a1d143e) (q (ReplayFast.packedGroup 6 0xb7463e40e780ea037c1cc8035123604740cb40df806a0004060c50909fa140c18881cc8173325c09780cd13dd02c61cc81310112370c01a40ab896e1214079407f89d238a403f404b81f6120c07287d709c2256c07382e1022e012c1f340a38372202a049c48318ad01ae0dd880a80d3129c6e08a0480af052c429402380462cd41588b7680470a9c1528b1a803b38ac00e82f30f5e02fa00ec01d004606b4715866b05c200e407280e31a0602a40178027047e331427a402f8ace1a0c15d8db11cb5008e00e8e2b0cd60be4178810d0c7a2bfc1ba89d70486058406681dc803b38ac335851f00462ea417c82f10222043408981530c7a080c57f83750d06030409880ab04aa00a4044876102c2015c3cc8311019a256c0b68bd51a2a00740ff8baf0ff60f740c840239c5619ac28f80690d061af4011813102d215bc099819d005e04b40518087024e02e4049850b015218e434c841501ba111405840239c5619ac035802304ae096c57f867305e6039431184490ac20652011ce2b00d619ac28f80230ac23bdc0df80290112024c179810d022635dc4e18af081270dd446180ff0c120582011ce2b00d6037c179820306ea107404981c10052008c07f80cd02c1024e1ba8169193a024c0b040df80d6044467981c080d706a40d3806b02e205bc0448d76817309a434e82648157095c12d86aa814738ac10182f301be188430d8d8709061af428f8cf313ba099c13480150d3621b2034ce2b0cd6054c179851f0f6603942b38623090a028c0348097025a02aa051c5670171000e310861b00061522035c19d175100fe599850a8073251c02640278146009c2908eb3007200fc4d7813f0a0a072a01cc0a3013200e4125815a804f028c144814701ba009c01880b700d607140f98479014220cc0dd801307ba1fc40a4883883e700c4035809909d634540dd8404804f0a240518147135e04fc20981cb049a17ec17080268323064410081f703e62e4a102c6c90d0907e6435814683e31ecc2df8d6e83df04bc24b8c8483d71af43d941e79d9e051a058c0b10cc907561b789e0831f063c0ea81f103f22d7a0eeccb3058e34ba0e2c227038a07e40f68ad480bf017c3ef4027834a009c09083bc83b73a4c11f8cf683ab07bc0c741b7836e14c421787b2836f14c409e81d5036e01142978dd908ea12c425986a083ab04f408c85fb1405061e0c3839a827b28d4077c075085e149205fcde9028d01e64dd807881031a3405f81db0a46020205fc0ef0d8e01cc01a8325017e209a077c68d009e03ba099c501090a120c2b786230cb21a1a06dc4830dd207aa063c0970029022e51c8a3b0a1501d604583950732057c01a80c700ea12b424284ff0a02140c6ec813d041a04bc00380a500c200a465481ed03c2288451489ff060204cc3f340c7806a057c27d84fd041a077203ac08b006a01d4014800d073227cc03a8035033219c401489af040a04b46698035166e15a404583950216031c0f389f9022628c203ac035001a022c1ca839902be399c62f80db03aa3a6c174800719660c9403a8b1e83ab022c1ca8e67003e022c1cc80db006a0754108812f03be32140168c5f09560822108c65b1aa9082606381e7146213ac4fc41e781160e6400380351a9e057c06b806703ce2fac0f68b9683cf0e6400383951cce00d40dac32500ea0bac3c140c7811600d40dc802103be031c10441a3833219c40c0418982be0002045c18901161b140148035001a27ca045c1890052057c01a819b0002057c0c48029006a066c08e89af1236021c0458281000e0c940d182eb12be19ac03a41a3806a0624014819b02be047448d89af0116257c0c48035001a04b44f7815f0052066c003811d1236334c0c081b5096a2c9459b41898312062e62f8d4e831306240af84ab006a047448d868116a600b462f818b006a159c000800703020bac76481a30c4506260af800101b504260f38213042204240c48abe83cf08540f3810914d1079e54b81e715a5085658b81091581084e0f981ed07a1084658981e91621083e0c0800683bb147427e84f90a36018c3c98a9501ea07b452f41978cfe3482000c399006a077448d811d006a065c000812e83bb0e6409841cb810a0264509413f88ee072a01cc13f007207820e8c6c50d7e01344fc4057897612dc2438056834b06940ee414f93be07440fc814e8397018c050c0a1039607c40fc8b5883972fa40f68b92838b2af40f88ac4829f053c4ef41978cfe066208fc6c50c82062c01a83950082007c0db8197023d007e291801e836f0c0c354418b8d8a376425984b1073614c429780350a4611d40c58131003e39943d38567036d062e01a818b030e096412b8d78831f2fbc62481ed1735062e10781ca8027062c0c7400d802600344d741a5834a07c40f68b8c834b2d5c0fc8be6828700d40d281428087010c01a40b384ea0c8c0e280b2841f0484106c12f0052066a105c66b0d7638ac342420983be37b203cc6b100f105fe199817e82eb00d40ba4207859a182a102c099042d080e3358ba083d701840f581e903e229f20f5ca6f03d62a6a02bc057002907d60fa8a1d146607dc51241f583ea07cc0fc8a7c83eb2a6c0fa8a6e82df05bc17942018402302a0ffc203040a07fc55f420583ea07dc560420395ba2b140f98aea840307e45b441ff83f2) (ReplayFast.packedGroup 6 0x1a005c02f009a004c093800b0cfe246c214811d0a16000408d803e8027002c33f8683003e000401781271016046421484310026009c17088c7007d009e6ba872105e5004e009880b0d9202c41718027005203ac0668a230121009e58a8c5f021d004e41089670d91002e00081270262002c03580128017007c000802f024e009c02686950fbe04c4022800b00ae20ca013c02f004e01340178131024e000408c8c21003e02843ef804b118a0694022824d029e063c21b8066809719c409080a518ea032467b4027824e000400f80a1005e013409880a3018204aa00fc02f009e000401781270d9210bc09881191016027c01384ab033d000600f804b024e04c41cc8005000219c401780830096049c00f813107320014039868b00021424338861f05d627bc0c083950245012e0008671003e049c33f804b00a602f2025c0010a1219c433f86810cda13ec280801f005e049c1ca812f0d2a32a40258783034605e2025c01f05d6020c0e34001800204c41cc86868003007c01781270852012c29084fd00021a14044808b036a01ca045c4fd124e022a044c0a519ee0d5c1aa8d030709012e04c842900960e640478089014a04844af835706aa324a047c3950d29022602583990d0a10a404885dd005e049c04489591d4e0bac049408999660e6400f80890162083a044c399003e2c7c041c1fb00e5012e214801f005e049c08e802312be12ac0088281000e06340c0402f824e00bc35f813d146a012c1408053885e020a025c08f005f049c01781310cd6008c025842f0852047428f895f1d82043c58a86831066059405e404b80a6049c0178131085e19ac0118ec1028e0b9402584ef109a20cc30a8165064e0a043418b271711014e0178131024e047428f866b1b9900be09380e701e6028c40581a10376046406f866b0a3e0754018810f01ea02242ec85dd005e2c546c88bcb19e2044c0558052811300c405b800f001219ac3448027026e02240978479019d03d601880090c6e18ec7248c67004d03ce07381270232027c11140e7824e1af40db40df8cd6049c08c880b06ea2f243d782e103cd035e06b81291675000e00182f081af035c58c82a716e9035e158843a819f390c63040538792131c02985908193196464d40c38d92035c03186551c51019e03389ac812b05240a5807d0fbd019e0a288e480b7159c02d8021166d016e340868302d2159c2ec842f0a62008c0f189211832061c016836d009a051a016c10b198a051c0fc8d030c12343a011c91b023a0662010c05b012a140c27e85c102b217645a9802d00560084096811b0046170c2df85c50a8e325c03381090186032401c87de819300ac06740c383be01d46ba8b45028e1f7467f82ed05ca23341334067812a140c27e85c102b217645a9802d0042008c03a880b018635d403385a90fb9030e2a38095192e140c27e85c102b217645a9802d005604b401180cf0a8e325c061405b812a140c27e85c102b217645a9802d005604b401180750b8616fc2a38c9700b601145a28d75018725fc064405b812a176408d80750b7e030c6ba8e3d028e0b9402d40c38b8a025428184fd0b8205642ec8b53004200ac09681090a8e325c01180750b7e030c48580cf80ce0eac064c0a91629030e02d87df02a200e40548204812b04bc01485c10b86008c2ec81590b7e00343c981e11dbe2d14030c03913dd008e2e185c100c202340af8022811b04b40bd4023804601842df85c30eb6176470f8c98804717042e180610a360564046812101a2008a030c5d90b8605642df85470a7e01847268ceb00c602340968c970047008c0be408d8b8617142e080f518da24a4669406182be17642e085c30a7e05642e2809501ae151c030807318822a4c3418cd312b230fc64b8b3d055e3052030c5c10b8614fc2e28159012a16fc2a380c9011a01846698959192e008a046c0750a8e17042df81590b86032404685d103da03d4061811b025a3b244bf81468193035c3ad8c98818707b407a8b8f024204b464b8b1b16ee0bfc1578155071e05da04ac51b0a3a11c404a8ceb125903061ee81c481770b7414f40b185d60bb44054089890639244e288cf09c2273c263406d89e625aa020c02115ad007e09e801e807f006c419401187320744020803f0022022403683610d2901b601a814302ce032201fc03f006a06f4020806d024900fe01f80350032074c63a4041873200fc098802b006a0104090801902ad01061cc803f02620e5c0978035025a06f402082db0032038418a403f8312062c6a7803f025a2922036c53f18be078a01fc15f002100f603080bb03d2060a008c001011200443048399006a1a0c48c81f500da325c01e80cd0f32340c0148dd506260b7416580c317a600fc05c8207078e1dfa01ec03d002101b61cc80350022000434181f5123200f404f80350112030c0678609019a1e64681812d1baa005418982dd05960b246be805d175e081c16d8499193e290c3d087cf039e1d82008c001006a02c4060806d002227bc01a80b101823472036c0b100ea00d42418001018201b424e84af1a9e0c4c690406d886201d2008c0b101be1b1403a8399006a10c42178e8701ce24e46a780891bee0c4c0798d211846147c497891d05ba00c4097809f0082004462c811100da1b0c2a088bf0ff60d3c22f87fc81e7))) (q (q (ReplayFast.packedGroup 6 0x25400240078006048409780290ce2002400380830112076c0668d0306ce34bc4158bd304860dac171800b00be1f24016400b8a3600e402e8ea7175e327a003c003024204bc014800900b605a448c867103ea2d4c5d7808712c2001c00580cd002a196400e805f0072327c02e400b80060484004812f00b6258432c800300120484097805b02d207d409c8961009e017a004c00b000631d46cb8121025e19c404781990972120c242884d001a017c00785dd0132320c0ec80830011003e0018021024204bc0148671166e066c63d856b0106008a006c00b000604840978c750ce2365c04781990906121c030400b800631d4090812f0ce2002c2908695013606641b6884d01062484004400b800631d40028d7500160bb44fc400b800619c4090812f036602440448023041a10a41938a6f14e2142a004c11d01b606ac01e4007923204c40fa81ae8007002400b80130fbe00440068003000e01ac0338adb025e002c4268033107601540b586ad0a55001e00987df0012006400688590022002400987df000612ac003832100e6041400b81490fd6193441d800b825e0cbc0388c8480070014006885900261f7c072884d0c2a00240088007000619ac28f83210016046c01f847700c630fc54980a91315002e0088007064201cc0068859001201240824009801a000c00987df0012006c0024009806219ac0128127001e002400f800b09b606c4344401f838603b405486888037004c3ef80310012006c0938003000e19ac28f815701120244191800b028229bc0e6401b801a022a00bc0030cd6004c3ef89a701c60044006885901ee03ec00b80f90062041403b801b000a025458f401b8006004c3ef866b0056269a009c0050296214c008c0130005003600280031c7a1aec335868503e2162430c820b0c6235b406c8dc5000e147c19080cb001a1f7c04980b90296058c080400d89da02342634007800e1f7c03a800300260132003c075000600e4412800d1026011c003400d80ea00e4412800d10b21ad40a487e70956369c06a8114801b00e40018e3d12820b94008820b02e6009c7768017001a0bb4255858b0fee04440ae8064800f05243f34003800621640278005015a015c3ef4003904e001c0018041000a052c3ef84d3004a01e4426401995b62132003c04f104a000c020800500321f7c01280068033013c08389f9023604bc01486950a4201040408005104a0ccc39184d90f861d5c03c817f00a22134138810300360384648880f014e1b8c04280b3108a049c2f382d1107e10f43258034800701040278005008621640018019109a369c3ef801f104a01440bf801b1b1d007e0018019109a369c07e80048033000c08d804310b204bc06a84cf0082189c040804f000a01e430a84cd1049000e0278005003e01040218859000a000c003c0191099000e04e804310b2013c4fc80071af6264c07280c500a613f428385090006034406b40438086012c022800500d205243f387e5021e01ea034c005009e012c0218041102e1fbc18388248097010c002804b0fbe052c028c005103a0104040804f102e03c4412404b9bf201bc71b404385ca014402580431099012e08186350236012c09d4043800a1f7c02881030236148431a804f0912052c00d86951d4e04bc09d88250ffa363c03f81fd0642010c5978ad880a3013c03e401f803e1f9a026c14b10490106027800510ae03f404f87f5009e005c42b8da71bf238dc255803f109a035406e80e3109201040428e41002a013402882e510b2224c034845908be164c65b883a813f013c04f88568097046c26f812f010a03a2012c0e509c2392c0f74007800e00144fc8adb064e049a003c0070096009430889f913261d42025c0070c22266c02740378a4600da012c6950c8600941b9804a804b001c6d38750800f190c0508025007227440034025804a20643ef80a10d2a0de41b6885b104e02044cc40a1800a1fc40a48853006f004c01b407d90a601240024025804a148c01b87af004b00143218073004a001c31e80930f5a01f4429809f82920012003c05f000d00961b983750092009200dc8c713f1004e00280390026006a037c4ab010a01bc02640018002030a001c001000500b6000802c803b000400e409d80022312049c001017d01560008054812300040e44033800200ca047c0011cc502360008bf48117000417840898002202a041c001023101d6000881e80d700044184067800220ba02fc0010d91014e0008380809b00041be404b80020bda022c00106fd010e02f883a802707ac33580130cf500fe0578e3680770274063403590862322017ca95071a29e2008c6bb0021009e0008dc504160dea00cc4cf00f1005e0b28004802338f433587b30d0a159c30c85f0801b000400b82ed052500164198001802200040068961000a2482006c1d700690016338896118be365c3e38357198a033430480ef017627e2000c043005e010c0058961023e0064000803f1a9e009c01f4001806a0e6401d8399006a011451a868b0d0e257433781e300020014041861f05d600344f7404580ea353c0004043802200ec01a403f826200be0058074804f004402140198032064a00fc1491049004e255842f08520232005c001024e002c0098687085e14c44198327000d004e0058001005e049c338804f03ca) (ReplayFast.packedGroup 3 0xec3388159024e003c4c583c7001a034c31984c701f227e2007c0070006002c63a8121026a0162006c00700060484097800b18ea04d467b80cd0076025c09380291ae601b405a86250c19002e0038097000604840068185146e19640038097000604840068185146e216400580098d5a001c093800880172164005800d000e000c0908e9302ea025c0c28a370d5a33dc3088127025e00a406a837100da3a3c007884d1be6133441f400f89060384371844a8017001c04b8003024200340c2800b146d00360018121025e340c1638003024204bc68180071a5e04d44b0865900171ab40018d73000e049c42c8009820a)) (q (ReplayFast.packedGroup 1 0x365a000c0070006002c63a814d1b2e049c00286bb001e004c00884bf0f2600040174013801a13b44fc4011800e000c090812f001631d409a8cf7019a) (ReplayFast.packedGroup 0 0xdc00180070242002c63a813519ee34bc163800110b20034001800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23725 : (runProg 6 (evenMask 217) (s23725,get4 s23725 0) p23725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h72 h78 h81 h90 h92 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u26 := (R (R (R (R (R Z4834 u8 8) u56 56) u72 72) u90 90) u120 120)
  have good : Claims4 f s23725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4796 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1125,Z6116,Z1125,Z1125⟩,⟨Z1886,(R Z7656 u94 94),Z1886,Z1886⟩,(R Z2836 u120 120)⟩,⟨⟨Z194,Z5006,Z194,Z194⟩,⟨(R (R Z1226 u8 8) u56 56),Z6482,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u45 (R u43 Z2115 43) 45),(R u126 Z3189 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z5378 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z7109 u94 94),Z1477,Z1477⟩,(R u109 Z2323 109),Z3501⟩,⟨⟨(R Z988 u81 81),(R (R Z5721 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1622,(R Z7455 u94 94),Z1622,Z1622⟩,(R u113 Z2603 113),Z3765⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4850 u8 8) u72 72),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1155,Z6306,Z1155,Z1155⟩,⟨Z1970,Z7716,Z1970,Z1970⟩,(R u126 Z2989 126)⟩,⟨⟨(R u70 Z292 70),Z5048,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z6594 u94 94),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,(R Z2204 u110 110),Z3252⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5521,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1520 26),(R Z7206 u94 94),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3564⟩,⟨⟨(R u92 Z1020 92),Z5746,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1749,Z7488,Z1749,Z1749⟩,Z2663,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1177,(R Z6366 u94 94),Z1177,Z1177⟩,⟨Z2023,(R Z7786 u94 94),Z2023,Z2023⟩,Z3047⟩,⟨⟨(R Z350 u72 72),Z5253,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1382 u28 28),(R Z6784 u94 94),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u107 Z2238 107),(R u126 Z3302 126)⟩,⟨⟨(R Z775 u80 80),(R (R Z5581 u56 56) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1584,(R Z7263 u94 94),Z1584,Z1584⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨Z1038,Z5808,Z1038,Z1038⟩,⟨(R u107 Z1818 107),Z7556,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2712 113),Z3883⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4926,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1193,Z6430,Z1193,Z1193⟩,Z2060,(R u92 Z3098 92)⟩,⟨⟨(R u78 Z492 78),Z5276,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u92 Z1447 92),(R Z6830 u94 94),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u107 Z2272 107),Z3403⟩,⟨⟨Z936,Z5693,Z936,Z936⟩,⟨Z1606,Z7421,Z1606,Z1606⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨(R Z1093 u81 81),(R (R Z5859 u56 56) u120 120),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1859,(R Z7602 u94 94),Z1859,Z1859⟩,(R u126 Z2780 126),(R (R Z4748 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4817 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u70 Z1133 70),Z6140,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1890,Z7673,Z1890,Z1890⟩,(R u113 Z2928 113)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z5011,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1232,Z6492,Z1232,Z1232⟩,Z2155,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u16 Z576 16),(R (R Z5399 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1492,(R Z7140 u94 94),Z1492,Z1492⟩,(R u109 Z2327 109),Z3510⟩,⟨⟨Z993,(R (R Z5728 u56 56) u120 120),Z993,Z993⟩,⟨Z1634,(R Z7459 u94 94),Z1634,Z1634⟩,(R u113 Z2613 113),Z3794⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4856 u8 8) u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1159,Z6318,Z1159,Z1159⟩,⟨(R u70 Z1979 70),(R Z7771 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u43 Z3009 43)⟩,⟨⟨Z315,Z5201,Z315,Z315⟩,⟨(R u26 Z1314 26),(R Z6599 u94 94),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u43 Z2224 43),Z3262⟩,⟨⟨(R u109 Z663 109),Z5532,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1543 u14 14) u62 62),Z7227,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,(R u16 Z2455 16),Z3575⟩,⟨⟨(R u92 Z1024 92),(R (R Z5757 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1768,Z7507,Z1768,Z1768⟩,Z2674,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4888 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z6384,Z1181,Z1181⟩,⟨Z2034,(R Z7791 u94 94),Z2034,Z2034⟩,(R Z3074 u28 28)⟩,⟨⟨Z429,Z5258,Z429,Z429⟩,⟨(R u92 Z1388 92),Z6794,(R u92 Z1388 92),(R u92 Z1388 92)⟩,Z2242,(R Z3315 u120 120)⟩,⟨⟨(R u16 Z787 16),Z5657,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1588,(R Z7402 u94 94),Z1588,Z1588⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3642⟩,⟨⟨(R Z1063 u17 17),(R (R Z5824 u56 56) u120 120),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u107 Z1830 107),Z7573,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2719 113),Z3889⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4936,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1197,Z6446,Z1197,Z1197⟩,Z2076,(R u45 Z3121 45)⟩,⟨⟨(R u78 Z503 78),(R (R Z5299 u56 56) u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u92 Z1457 92),(R Z6851 u94 94),(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u107 Z2276 107),Z3439⟩,⟨⟨(R Z959 u17 17),(R (R Z5698 u56 56) u120 120),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1610,Z7428,Z1610,Z1610⟩,(R u113 Z2554 113),Z3718⟩,⟨⟨Z1097,Z5867,Z1097,Z1097⟩,⟨Z1870,Z7619,Z1870,Z1870⟩,(R Z2809 u56 56),(R (R Z4774 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u94 94),Z6186,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1930 109),(R Z7697 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2946⟩,⟨⟨(R u65 Z233 65),Z5033,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6574 u94 94),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2176,Z3229⟩,⟨⟨(R u92 Z605 92),Z5411,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1509,Z7189,Z1509,Z1509⟩,(R u45 Z2334 45),Z3525⟩,⟨⟨Z1001,(R (R Z5734 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u16 Z1645 16),Z7474,(R u16 Z1645 16),(R u16 Z1645 16)⟩,Z2626,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4863 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1163,Z6332,Z1163,Z1163⟩,⟨(R u70 Z1988 70),(R Z7776 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u107 Z3031 107)⟩,⟨⟨Z342,Z5223,Z342,Z342⟩,⟨(R u26 Z1324 26),Z6652,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u107 Z2228 107),Z3271⟩,⟨⟨Z724,Z5546,Z724,Z724⟩,⟨Z1575,Z7240,Z1575,Z1575⟩,(R (R Z2485 u80 80) u110 110),Z3599⟩,⟨⟨Z1028,Z5782,Z1028,Z1028⟩,⟨(R Z1780 u97 97),(R Z7531 u94 94),(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2678,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4893 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1185,Z6404,Z1185,Z1185⟩,⟨Z2044,(R Z7795 u94 94),Z2044,Z2044⟩,(R Z3078 u28 28)⟩,⟨⟨(R u65 Z449 65),Z5263,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1393 92),Z6806,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u43 Z2246 43),Z3322⟩,⟨⟨(R u26 Z894 26),Z5662,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1592,Z7411,Z1592,Z1592⟩,(R u49 Z2525 49),Z3674⟩,⟨⟨Z1072,(R (R Z5832 u56 56) u120 120),Z1072,Z1072⟩,⟨Z1841,(R Z7579 u94 94),Z1841,Z1841⟩,Z2734,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z4975 u56 56) u120 120),Z182,Z182⟩,⟨Z1201,(R Z6460 u94 94),Z1201,Z1201⟩,(R Z2096 u120 120),(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u43 Z522 43),(R (R Z5307 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 (R Z1461 u90 90) 92),Z6877,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,(R u45 Z2300 45),Z3472⟩,⟨⟨Z968,(R (R Z5704 u56 56) u120 120),Z968,Z968⟩,⟨Z1614,Z7433,Z1614,Z1614⟩,(R u113 Z2558 113),Z3733⟩,⟨⟨Z1104,Z5976,Z1104,Z1104⟩,⟨Z1877,Z7629,Z1877,Z1877⟩,Z2827,(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1151,Z6298,Z1151,Z1151⟩,⟨Z1955,(R Z7701 u94 94),Z1955,Z1955⟩,(R u126 Z2973 126)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5043 u56 56) u120 120),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1293,(R Z6584 u94 94),Z1293,Z1293⟩,Z2197,Z3239⟩,⟨⟨(R u45 Z634 45),(R (R Z5499 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1515 u94 94),Z7194,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3547⟩,⟨⟨(R Z1015 u28 28),Z5740,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u92 Z1669 92),Z7479,(R u92 Z1669 92),(R u92 Z1669 92)⟩,(R Z2651 u56 56),Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4871 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z6346,Z1167,Z1167⟩,⟨Z2012,(R Z7782 u94 94),Z2012,Z2012⟩,(R u107 Z3041 107)⟩,⟨⟨Z346,Z5234,Z346,Z346⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z6739 u94 94),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,(R u107 Z2233 107),(R (R Z3290 u56 56) u62 62)⟩,⟨⟨Z767,Z5563,Z767,Z767⟩,⟨Z1580,Z7247,Z1580,Z1580⟩,(R u49 Z2495 49),Z3616⟩,⟨⟨(R u92 Z1032 92),Z5795,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u43 Z1792 43),(R Z7535 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2688 49),Z3875⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),Z141,Z141⟩,⟨Z1189,Z6418,Z1189,Z1189⟩,Z2049,(R u92 Z3091 92)⟩,⟨⟨(R u26 Z475 26),Z5268,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1412,(R Z6820 u94 94),Z1412,Z1412⟩,(R u43 Z2252 43),Z3351⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5683 u56 56) u120 120),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1601,Z7417,Z1601,Z1601⟩,(R u49 Z2530 49),Z3691⟩,⟨⟨Z1083,(R (R Z5853 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1851,(R Z7598 u94 94),Z1851,Z1851⟩,(R u126 Z2768 126),(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4999,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,Z6472,Z1212,Z1212⟩,(R (R Z2100 u72 72) u120 120),(R u109 Z3150 109)⟩,⟨⟨(R u107 Z547 107),Z5331,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 (R Z1465 u90 90) 92),Z7078,(R u92 (R Z1465 u90 90) 92),(R u92 (R Z1465 u90 90) 92)⟩,(R u109 Z2319 109),Z3495⟩,⟨⟨(R Z983 u81 81),Z5711,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1618,Z7442,Z1618,Z1618⟩,(R u49 Z2578 49),Z3758⟩,⟨⟨Z1113,(R Z5996 u94 94),Z1113,Z1113⟩,⟨Z1882,(R Z7652 u94 94),Z1882,Z1882⟩,Z2832,(R (R Z4789 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4804 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u70 Z1127 70),Z6118,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1887,(R Z7657 u94 94),Z1887,Z1887⟩,(R Z2837 u120 120)⟩,⟨⟨(R u1 Z206 1),Z5007,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6484,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u109 (R u107 Z2129 107) 109),(R u126 Z3195 126)⟩,⟨⟨(R u107 Z557 107),Z5379,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1487,(R Z7137 u94 94),Z1487,Z1487⟩,(R u109 Z2324 109),Z3503⟩,⟨⟨Z989,Z5722,Z989,Z989⟩,⟨Z1623,(R Z7456 u94 94),Z1623,Z1623⟩,(R u113 Z2604 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4853 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1156,Z6308,Z1156,Z1156⟩,⟨(R u70 Z1973 70),Z7732,(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z5051 u56 56) u120 120),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1306 u81 81),(R Z6596 u94 94),(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R Z2206 u110 110),Z3258⟩,⟨⟨(R u109 Z657 109),Z5522,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1521,Z7215,Z1521,Z1521⟩,Z2435,Z3570⟩,⟨⟨Z1021,(R (R Z5747 u56 56) u120 120),Z1021,Z1021⟩,⟨(R Z1754 u33 33),(R Z7492 u94 94),(R Z1754 u33 33),(R Z1754 u33 33)⟩,Z2664,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4880 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1178,(R Z6368 u94 94),Z1178,Z1178⟩,⟨Z2025,(R Z7787 u94 94),Z2025,Z2025⟩,Z3052⟩,⟨⟨(R Z351 u72 72),(R (R Z5254 u56 56) u120 120),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R Z1383 u28 28),Z6788,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2239 107),(R u126 Z3303 126)⟩,⟨⟨Z776,(R (R Z5583 u56 56) u120 120),Z776,Z776⟩,⟨Z1585,(R Z7264 u94 94),Z1585,Z1585⟩,(R u113 Z2511 113),Z3635⟩,⟨⟨Z1042,(R (R Z5811 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u107 Z1819 107),Z7567,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2713 113),Z3884⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4931,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1194,Z6434,Z1194,Z1194⟩,(R (R Z2072 u8 8) u56 56),Z3099⟩,⟨⟨(R u78 Z496 78),(R (R Z5281 u56 56) u120 120),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u92 Z1448 92),(R Z6848 u94 94),(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u107 Z2273 107),Z3432⟩,⟨⟨Z953,(R (R Z5694 u56 56) u120 120),Z953,Z953⟩,⟨Z1607,Z7422,Z1607,Z1607⟩,(R u113 Z2551 113),Z3712⟩,⟨⟨(R Z1094 u81 81),Z5861,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1863,(R Z7603 u94 94),Z1863,Z1863⟩,(R Z2783 u120 120),(R (R Z4768 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4818 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,Z6160,Z1134,Z1134⟩,⟨(R u45 Z1892 45),Z7674,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5025 u56 56) u120 120),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1238,(R Z6500 u94 94),Z1238,Z1238⟩,Z2172,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R Z589 u28 28),Z5402,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1503,(R Z7141 u94 94),Z1503,Z1503⟩,(R (R u109 Z2328 109) u110 110),Z3517⟩,⟨⟨Z995,Z5729,Z995,Z995⟩,⟨(R u16 Z1635 16),(R Z7460 u94 94),(R u16 Z1635 16),(R u16 Z1635 16)⟩,(R u113 Z2614 113),Z3795⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4858 u8 8) u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1160,Z6320,Z1160,Z1160⟩,⟨Z1981,(R Z7772 u94 94),Z1981,Z1981⟩,(R u43 Z3015 43)⟩,⟨⟨(R Z323 u8 8),(R (R Z5204 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1315 26),(R Z6600 u94 94),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u43 Z2225 43),Z3263⟩,⟨⟨(R u109 Z664 109),(R (R Z5538 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,(R Z7229 u94 94),Z1572,Z1572⟩,Z2456,Z3578⟩,⟨⟨Z1025,(R (R Z5764 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1772,Z7511,Z1772,Z1772⟩,(R Z2675 u120 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4889 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1182,Z6392,Z1182,Z1182⟩,⟨Z2035,(R Z7792 u94 94),Z2035,Z2035⟩,(R Z3075 u28 28)⟩,⟨⟨(R u65 Z434 65),Z5259,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1389 92),(R Z6797 u94 94),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u43 Z2243 43),Z3317⟩,⟨⟨(R u16 Z796 16),Z5658,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1589,Z7405,Z1589,Z1589⟩,Z2522,Z3652⟩,⟨⟨(R Z1064 u17 17),(R (R Z5828 u56 56) u120 120),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1833 u97 97),Z7574,(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2720 113),Z3892⟩⟩,⟨⟨⟨Z175,(R (R Z4948 u56 56) u120 120),Z175,Z175⟩,⟨Z1198,Z6448,Z1198,Z1198⟩,Z2077,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z509 u90 90),Z5302,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u92 Z1458 92),(R Z6852 u94 94),(R u92 Z1458 92),(R u92 Z1458 92)⟩,(R u107 Z2277 107),Z3460⟩,⟨⟨(R Z960 u17 17),Z5699,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1611,Z7429,Z1611,Z1611⟩,(R u113 Z2555 113),Z3719⟩,⟨⟨Z1099,(R (R Z5870 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1873,Z7622,Z1873,Z1873⟩,(R Z2810 u56 56),(R (R Z4776 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4838 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z6191,Z1148,Z1148⟩,⟨(R u109 Z1931 109),(R Z7698 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u26 Z2956 26)⟩,⟨⟨(R u65 Z237 65),(R (R Z5038 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6578 u94 94),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2177,Z3234⟩,⟨⟨(R u92 Z607 92),(R (R Z5412 u56 56) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1510,Z7190,Z1510,Z1510⟩,(R u45 (R u43 Z2383 43) 45),Z3530⟩,⟨⟨Z1002,Z5735,Z1002,Z1002⟩,⟨(R Z1647 u28 28),Z7475,(R Z1647 u28 28),(R Z1647 u28 28)⟩,Z2628,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,Z6334,Z1164,Z1164⟩,⟨(R Z1990 u110 110),(R Z7778 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u107 Z3033 107)⟩,⟨⟨Z343,Z5224,Z343,Z343⟩,⟨(R u26 Z1325 26),Z6670,(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u107 Z2229 107),Z3274⟩,⟨⟨(R u16 Z732 16),(R (R Z5547 u56 56) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1576,Z7241,Z1576,Z1576⟩,(R Z2486 u80 80),Z3610⟩,⟨⟨(R u92 Z1029 92),(R (R Z5783 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1781 u97 97),(R Z7532 u94 94),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R Z2679 u120 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z6406,Z1186,Z1186⟩,⟨Z2046,(R Z7796 u94 94),Z2046,Z2046⟩,(R u92 Z3082 92)⟩,⟨⟨Z455,(R (R Z5264 u56 56) u120 120),Z455,Z455⟩,⟨(R u92 Z1394 92),(R Z6809 u94 94),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u43 Z2248 43),Z3325⟩,⟨⟨(R Z906 u17 17),(R (R Z5668 u56 56) u120 120),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1593,Z7412,Z1593,Z1593⟩,(R u49 Z2526 49),Z3675⟩,⟨⟨Z1076,(R (R Z5839 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1847,Z7582,Z1847,Z1847⟩,(R (R Z2756 u56 56) u62 62),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4991,Z187,Z187⟩,⟨Z1202,Z6462,Z1202,Z1202⟩,(R Z2097 u72 72),(R u109 Z3143 109)⟩,⟨⟨(R u43 Z531 43),(R (R Z5309 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 (R Z1462 u90 90) 92),(R Z7044 u94 94),(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,(R u45 Z2303 45),Z3488⟩,⟨⟨Z969,Z5706,Z969,Z969⟩,⟨Z1615,(R Z7435 u94 94),Z1615,Z1615⟩,Z2575,Z3735⟩,⟨⟨Z1106,Z5978,Z1106,Z1106⟩,⟨Z1879,(R Z7634 u94 94),Z1879,Z1879⟩,Z2828,(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4846 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1152,Z6300,Z1152,Z1152⟩,⟨(R Z1967 u6 6),(R Z7702 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u70 Z283 70),Z5044,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z6586 u94 94),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,Z2201,Z3244⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5500,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u94 94),Z7196,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3548⟩,⟨⟨Z1016,Z5742,Z1016,Z1016⟩,⟨(R (R Z1675 u80 80) u94 94),Z7483,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R Z2653 u56 56),Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,Z6348,Z1168,Z1168⟩,⟨Z2015,(R Z7783 u94 94),Z2015,Z2015⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z347 u72 72),Z5247,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R u26 Z1331 26) u28 28),Z6779,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,(R u107 Z2234 107),(R u126 Z3291 126)⟩,⟨⟨(R Z772 u80 80),(R (R Z5577 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1581,(R Z7257 u94 94),Z1581,Z1581⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3619⟩,⟨⟨(R u92 Z1033 92),(R (R Z5798 u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u43 Z1793 43),(R Z7536 u94 94),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2694 49),Z3880⟩⟩,⟨⟨⟨Z150,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),Z150,Z150⟩,⟨Z1190,Z6422,Z1190,Z1190⟩,Z2050,(R u92 Z3093 92)⟩,⟨⟨(R u26 Z479 26),Z5269,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u92 Z1444 92),Z6824,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u107 Z2269 107),Z3357⟩,⟨⟨(R Z932 u81 81),Z5684,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1602,Z7418,Z1602,Z1602⟩,(R u49 Z2531 49),Z3694⟩,⟨⟨(R Z1089 u81 81),Z5854,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1853,(R Z7599 u94 94),Z1853,Z1853⟩,(R u126 Z2769 126),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5001,Z191,Z191⟩,⟨(R Z1223 u56 56),Z6476,(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R (R Z2101 u72 72) u120 120),(R u109 Z3151 109)⟩,⟨⟨(R u107 Z548 107),(R (R Z5336 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,(R Z7086 u94 94),Z1466,Z1466⟩,(R u109 Z2320 109),Z3496⟩,⟨⟨(R Z984 u81 81),Z5712,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1619,Z7443,Z1619,Z1619⟩,(R u49 Z2579 49),Z3759⟩,⟨⟨(R Z1119 u6 6),Z6012,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1883,(R Z7653 u94 94),Z1883,Z1883⟩,Z2833,(R (R Z4790 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4807 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,Z6124,Z1128,Z1128⟩,⟨Z1888,(R Z7658 u94 94),Z1888,Z1888⟩,(R Z2838 u120 120)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5008 u56 56) u120 120),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1228,Z6486,Z1228,Z1228⟩,(R u109 (R u107 Z2140 107) 109),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z558 107),Z5381,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1488,(R Z7138 u94 94),Z1488,Z1488⟩,(R u109 Z2325 109),Z3505⟩,⟨⟨Z990,Z5724,Z990,Z990⟩,⟨Z1624,(R Z7457 u94 94),Z1624,Z1624⟩,(R u113 Z2605 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4854 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1157,(R Z6314 u94 94),Z1157,Z1157⟩,⟨Z1975,(R Z7769 u94 94),Z1975,Z1975⟩,Z2999⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z5053 u56 56) u120 120),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1312 26),(R Z6597 u94 94),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u43 Z2211 43),Z3260⟩,⟨⟨(R u109 Z659 109),(R (R Z5528 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1524 26),Z7216,(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u16 Z2451 16),Z3572⟩,⟨⟨Z1022,(R (R Z5749 u56 56) u120 120),Z1022,Z1022⟩,⟨(R Z1755 u33 33),(R Z7503 u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2669,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4884 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1179,Z6372,Z1179,Z1179⟩,⟨Z2026,(R Z7788 u94 94),Z2026,Z2026⟩,Z3063⟩,⟨⟨Z352,Z5255,Z352,Z352⟩,⟨(R Z1385 u28 28),Z6789,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2240 107),(R u126 Z3306 126)⟩,⟨⟨(R u16 Z783 16),Z5585,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1586,Z7398,Z1586,Z1586⟩,(R u113 Z2512 113),Z3639⟩,⟨⟨Z1044,Z5815,Z1044,Z1044⟩,⟨(R u107 Z1827 107),(R Z7569 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2714 113),Z3885⟩⟩,⟨⟨⟨Z165,(R (R Z4933 u56 56) u120 120),Z165,Z165⟩,⟨Z1195,Z6438,Z1195,Z1195⟩,(R (R Z2074 u8 8) u56 56),Z3105⟩,⟨⟨(R u78 Z498 78),(R (R Z5294 u56 56) u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 Z1449 92),(R Z6849 u94 94),(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R u107 Z2274 107),Z3434⟩,⟨⟨(R Z957 u17 17),Z5695,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1608,Z7423,Z1608,Z1608⟩,(R u113 Z2552 113),Z3715⟩,⟨⟨Z1095,(R (R Z5863 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1866,(R Z7604 u94 94),Z1866,Z1866⟩,Z2787,(R (R Z4772 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4819 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1137 70),Z6168,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 Z1899 45),Z7677,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z231 65),Z5026,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1249 u120 120),Z6528,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2173,Z3211⟩,⟨⟨(R u92 Z594 92),(R (R Z5404 u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1506,(R Z7142 u94 94),Z1506,Z1506⟩,(R u45 Z2330 45),Z3519⟩,⟨⟨Z996,Z5731,Z996,Z996⟩,⟨(R u16 Z1639 16),Z7464,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u113 Z2616 113),Z3799⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4859 u8 8) u72 72),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1161,Z6326,Z1161,Z1161⟩,⟨(R u70 Z1982 70),(R Z7773 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u43 Z3018 43)⟩,⟨⟨Z340,Z5219,Z340,Z340⟩,⟨(R u26 Z1316 26),Z6612,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u107 Z2226 107),Z3264⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5539,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1573,Z7236,Z1573,Z1573⟩,(R (R Z2483 u80 80) u110 110),Z3579⟩,⟨⟨(R u92 Z1026 92),(R (R Z5770 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1778 u97 97),(R Z7513 u94 94),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R Z2676 u120 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1183,Z6400,Z1183,Z1183⟩,⟨Z2038,(R Z7793 u94 94),Z2038,Z2038⟩,(R Z3076 u28 28)⟩,⟨⟨(R u65 Z440 65),Z5260,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1390 92),Z6801,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u43 Z2244 43),Z3318⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z5659 u56 56) u120 120),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1590,Z7406,Z1590,Z1590⟩,(R u49 Z2523 49),Z3653⟩,⟨⟨(R Z1065 u17 17),Z5829,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1837,Z7576,Z1837,Z1837⟩,(R u113 Z2725 113),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4963,Z176,Z176⟩,⟨Z1199,Z6449,Z1199,Z1199⟩,Z2080,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u43 Z519 43),(R (R Z5303 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1459 92),(R Z6853 u94 94),(R u92 Z1459 92),(R u92 Z1459 92)⟩,(R u107 Z2278 107),Z3463⟩,⟨⟨(R Z962 u17 17),Z5701,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1612,Z7430,Z1612,Z1612⟩,(R u113 Z2556 113),Z3722⟩,⟨⟨Z1100,Z5903,Z1100,Z1100⟩,⟨Z1875,Z7623,Z1875,Z1875⟩,(R Z2811 u56 56),(R (R Z4778 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4843 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1149,(R Z6198 u94 94),Z1149,Z1149⟩,⟨(R Z1939 u97 97),(R Z7699 u94 94),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u65 Z239 65),Z5039,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6580 u94 94),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2178,Z3236⟩,⟨⟨(R u92 Z611 92),(R (R Z5414 u56 56) u120 120),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1513 u94 94),Z7191,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3545⟩,⟨⟨Z1005,Z5738,Z1005,Z1005⟩,⟨(R u92 Z1656 92),Z7477,(R u92 Z1656 92),(R u92 Z1656 92)⟩,Z2648,Z3813⟩⟩,⟨⟨⟨Z88,(R (R Z4865 u8 8) u72 72),Z88,Z88⟩,⟨Z1165,Z6336,Z1165,Z1165⟩,⟨Z1996,(R Z7779 u94 94),Z1996,Z1996⟩,(R u107 Z3035 107)⟩,⟨⟨Z344,Z5225,Z344,Z344⟩,⟨(R u26 Z1326 26),Z6688,(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u107 Z2230 107),Z3283⟩,⟨⟨Z750,Z5548,Z750,Z750⟩,⟨Z1578,Z7242,Z1578,Z1578⟩,(R u49 Z2490 49),Z3613⟩,⟨⟨(R u92 Z1030 92),(R (R Z5785 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1782 u97 97),(R Z7533 u94 94),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R Z2680 u120 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4895 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R Z6414 u94 94),Z1187,Z1187⟩,⟨Z2047,Z7819,Z2047,Z2047⟩,(R u92 Z3085 92)⟩,⟨⟨Z459,Z5265,Z459,Z459⟩,⟨(R u92 Z1395 92),Z6814,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u43 Z2250 43),Z3328⟩,⟨⟨Z922,Z5671,Z922,Z922⟩,⟨Z1599,(R Z7414 u94 94),Z1599,Z1599⟩,(R u49 Z2528 49),Z3683⟩,⟨⟨Z1077,(R (R Z5843 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1849,Z7586,Z1849,Z1849⟩,(R Z2757 u56 56),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4996,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1203,Z6464,Z1203,Z1203⟩,(R (R Z2098 u72 72) u120 120),(R u109 Z3145 109)⟩,⟨⟨(R u107 Z542 107),Z5311,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 (R Z1463 u90 90) 92),Z7069,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,(R u45 Z2311 45),Z3489⟩,⟨⟨Z971,Z5708,Z971,Z971⟩,⟨Z1616,Z7436,Z1616,Z1616⟩,(R u49 Z2576 49),Z3739⟩,⟨⟨Z1108,Z5984,Z1108,Z1108⟩,⟨Z1880,Z7637,Z1880,Z1880⟩,Z2830,(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4848 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1153,Z6302,Z1153,Z1153⟩,⟨(R Z1968 u6 6),(R Z7703 u94 94),(R Z1968 u6 6),(R Z1968 u6 6)⟩,(R u126 Z2983 126)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z5046,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z6588 u94 94),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,(R Z2202 u110 110),Z3246⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5502,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),Z7200,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3550⟩,⟨⟨(R u92 Z1017 92),(R (R Z5743 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1731,Z7485,Z1731,Z1731⟩,(R Z2654 u56 56),Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4873 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1175,Z6350,Z1175,Z1175⟩,⟨Z2020,(R Z7784 u94 94),Z2020,Z2020⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z348 u72 72),Z5248,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1360,Z6780,Z1360,Z1360⟩,(R u107 Z2235 107),(R u126 Z3293 126)⟩,⟨⟨(R Z773 u80 80),Z5578,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1582,(R Z7259 u94 94),Z1582,Z1582⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨Z1034,(R (R Z5803 u56 56) u120 120),Z1034,Z1034⟩,⟨(R Z1807 u33 33),(R Z7538 u94 94),(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u49 Z2700 49),Z3881⟩⟩,⟨⟨⟨Z156,(R (R Z4902 u8 8) u72 72),Z156,Z156⟩,⟨Z1191,Z6426,Z1191,Z1191⟩,Z2051,(R u92 Z3094 92)⟩,⟨⟨(R u78 Z486 78),Z5271,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u92 Z1445 92),Z6825,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u107 Z2270 107),Z3359⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z5686,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1604,Z7419,Z1604,Z1604⟩,(R u49 Z2532 49),Z3707⟩,⟨⟨(R Z1090 u81 81),Z5856,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1856,(R Z7600 u94 94),Z1856,Z1856⟩,(R u126 Z2777 126),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5003,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6478,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2102,(R u126 Z3185 126)⟩,⟨⟨(R u107 Z551 107),Z5356,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,(R Z7098 u94 94),Z1468,Z1468⟩,(R u109 Z2321 109),Z3498⟩,⟨⟨(R Z985 u81 81),(R (R Z5713 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1620,(R Z7453 u94 94),Z1620,Z1620⟩,(R u49 Z2588 49),Z3762⟩,⟨⟨Z1122,Z6028,Z1122,Z1122⟩,⟨Z1884,(R Z7654 u94 94),Z1884,Z1884⟩,(R Z2834 u120 120),(R (R Z4794 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u70 Z1131 70),(R Z6134 u94 94),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1889,(R Z7659 u94 94),Z1889,Z1889⟩,(R u113 Z2921 113)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z5009,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1229,Z6488,Z1229,Z1229⟩,(R u109 (R u107 Z2141 107) 109),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨Z565,(R (R Z5393 u56 56) u120 120),Z565,Z565⟩,⟨Z1489,(R Z7139 u94 94),Z1489,Z1489⟩,(R u109 Z2326 109),Z3506⟩,⟨⟨Z992,Z5727,Z992,Z992⟩,⟨Z1625,(R Z7458 u94 94),Z1625,Z1625⟩,(R u113 Z2612 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,(R Z6316 u94 94),Z1158,Z1158⟩,⟨(R u70 Z1976 70),(R Z7770 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u43 Z3005 43)⟩,⟨⟨Z300,Z5055,Z300,Z300⟩,⟨(R u26 Z1313 26),(R Z6598 u94 94),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u43 Z2213 43),Z3261⟩,⟨⟨(R u109 Z660 109),Z5529,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1530 26),(R Z7218 u94 94),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u16 Z2454 16),Z3574⟩,⟨⟨(R u92 Z1023 92),Z5751,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1756 u33 33),Z7506,(R Z1756 u33 33),(R Z1756 u33 33)⟩,Z2670,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,Z6380,Z1180,Z1180⟩,⟨Z2032,(R Z7790 u94 94),Z2032,Z2032⟩,Z3073⟩,⟨⟨Z406,Z5257,Z406,Z406⟩,⟨(R u92 Z1387 92),Z6792,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u107 Z2241 107),Z3309⟩,⟨⟨(R u16 Z784 16),Z5653,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1587,Z7399,Z1587,Z1587⟩,(R u113 Z2515 113),Z3641⟩,⟨⟨Z1057,(R (R Z5819 u56 56) u120 120),Z1057,Z1057⟩,⟨(R u107 Z1828 107),Z7572,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2718 113),Z3886⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4934,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1196,Z6442,Z1196,Z1196⟩,(R (R Z2075 u8 8) u56 56),(R u45 Z3117 45)⟩,⟨⟨Z500,Z5295,Z500,Z500⟩,⟨(R u92 Z1456 92),(R Z6850 u94 94),(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u107 Z2275 107),Z3437⟩,⟨⟨(R Z958 u17 17),Z5697,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1609,(R Z7425 u94 94),Z1609,Z1609⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨Z1096,(R (R Z5865 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1867,Z7608,Z1867,Z1867⟩,Z2807,(R (R Z4773 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4821 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1140 70),Z6182,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1918 109),Z7678,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2942⟩,⟨⟨(R u65 Z232 65),(R (R Z5032 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6572 u94 94),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2175,Z3220⟩,⟨⟨(R u92 Z599 92),(R (R Z5408 u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1507,(R Z7144 u94 94),Z1507,Z1507⟩,(R u45 Z2331 45),Z3521⟩,⟨⟨Z999,Z5732,Z999,Z999⟩,⟨(R u16 Z1641 16),Z7468,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u113 Z2617 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4860 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1162,Z6328,Z1162,Z1162⟩,⟨(R u70 Z1985 70),(R Z7775 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u107 Z3028 107)⟩,⟨⟨Z341,Z5221,Z341,Z341⟩,⟨(R u26 Z1317 26),Z6620,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u107 Z2227 107),Z3270⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z5541,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1574,(R Z7239 u94 94),Z1574,Z1574⟩,(R (R Z2484 u80 80) u110 110),Z3591⟩,⟨⟨Z1027,(R (R Z5779 u56 56) u120 120),Z1027,Z1027⟩,⟨(R Z1779 u97 97),Z7516,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R Z2677 u120 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4891 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,Z6402,Z1184,Z1184⟩,⟨Z2043,(R Z7794 u94 94),Z2043,Z2043⟩,(R Z3077 u28 28)⟩,⟨⟨(R u65 Z446 65),Z5262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1391 92),Z6805,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u43 Z2245 43),Z3321⟩,⟨⟨Z883,Z5660,Z883,Z883⟩,⟨Z1591,Z7410,Z1591,Z1591⟩,(R u49 Z2524 49),Z3672⟩,⟨⟨Z1070,Z5831,Z1070,Z1070⟩,⟨Z1840,Z7577,Z1840,Z1840⟩,(R u113 Z2726 113),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z4968,Z177,Z177⟩,⟨Z1200,(R Z6458 u94 94),Z1200,Z1200⟩,Z2086,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u43 Z521 43),Z5306,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 (R Z1460 u90 90) 92),(R Z6855 u94 94),(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,(R u45 Z2297 45),Z3465⟩,⟨⟨Z967,(R (R Z5702 u56 56) u120 120),Z967,Z967⟩,⟨Z1613,Z7432,Z1613,Z1613⟩,(R u113 Z2557 113),Z3724⟩,⟨⟨Z1102,Z5972,Z1102,Z1102⟩,⟨Z1876,Z7627,Z1876,Z1876⟩,(R Z2812 u56 56),(R (R Z4779 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4844 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1150,Z6296,Z1150,Z1150⟩,⟨Z1943,(R Z7700 u94 94),Z1943,Z1943⟩,(R u26 Z2966 26)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5042,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1255 26),(R Z6582 u94 94),(R u26 Z1255 26),(R u26 Z1255 26)⟩,Z2179,Z3237⟩,⟨⟨(R Z613 u80 80),Z5480,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1514 u94 94),(R Z7193 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3546⟩,⟨⟨Z1008,(R (R Z5739 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u92 Z1658 92),Z7478,(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R Z2650 u56 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4868 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1166,Z6344,Z1166,Z1166⟩,⟨Z2006,(R Z7781 u94 94),Z2006,Z2006⟩,(R u107 Z3037 107)⟩,⟨⟨Z345,Z5232,Z345,Z345⟩,⟨(R u26 Z1327 26),Z6708,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u107 Z2232 107),(R Z3287 u62 62)⟩,⟨⟨Z764,Z5550,Z764,Z764⟩,⟨Z1579,Z7246,Z1579,Z1579⟩,(R u49 Z2491 49),Z3614⟩,⟨⟨Z1031,(R (R Z5792 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u43 Z1789 43),(R Z7534 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2682 49),Z3868⟩⟩,⟨⟨⟨Z139,(R (R Z4897 u8 8) u72 72),Z139,Z139⟩,⟨Z1188,(R Z6416 u94 94),Z1188,Z1188⟩,⟨Z2048,Z7826,Z2048,Z2048⟩,(R u92 Z3087 92)⟩,⟨⟨(R u26 Z469 26),Z5267,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1397,Z6818,Z1397,Z1397⟩,(R u43 Z2251 43),Z3339⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5676 u56 56) u120 120),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1600,Z7415,Z1600,Z1600⟩,(R u49 Z2529 49),Z3684⟩,⟨⟨Z1082,Z5851,Z1082,Z1082⟩,⟨Z1850,(R Z7597 u94 94),Z1850,Z1850⟩,(R Z2759 u62 62),(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4998 u56 56) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1206,Z6466,Z1206,Z1206⟩,(R (R Z2099 u72 72) u120 120),(R u109 Z3147 109)⟩,⟨⟨(R u107 Z545 107),(R (R Z5323 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1464 92),(R Z7073 u94 94),(R u92 Z1464 92),(R u92 Z1464 92)⟩,(R u45 Z2312 45),Z3491⟩,⟨⟨Z980,Z5709,Z980,Z980⟩,⟨Z1617,Z7438,Z1617,Z1617⟩,(R u49 Z2577 49),Z3756⟩,⟨⟨Z1110,(R Z5994 u94 94),Z1110,Z1110⟩,⟨Z1881,Z7641,Z1881,Z1881⟩,Z2831,(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4849 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z6304,Z1154,Z1154⟩,⟨(R Z1969 u6 6),(R Z7704 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u126 Z2984 126)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z5047 u56 56) u120 120),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z6590 u94 94),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,(R Z2203 u110 110),Z3250⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5505 u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1518,Z7201,Z1518,Z1518⟩,(R u109 (R u107 Z2420 107) 109),Z3551⟩,⟨⟨Z1018,Z5744,Z1018,Z1018⟩,⟨Z1742,Z7486,Z1742,Z1742⟩,Z2662,Z3821⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4878 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1176,Z6356,Z1176,Z1176⟩,⟨Z2022,(R Z7785 u94 94),Z2022,Z2022⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z349 u72 72),Z5252,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1381 u28 28),Z6781,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u107 Z2237 107),(R u126 Z3294 126)⟩,⟨⟨(R Z774 u80 80),Z5580,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1583,(R Z7260 u94 94),Z1583,Z1583⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨(R u92 Z1035 92),(R (R Z5807 u56 56) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u107 Z1815 107),Z7552,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2708 113),Z3882⟩⟩,⟨⟨⟨Z161,Z4925,Z161,Z161⟩,⟨Z1192,Z6428,Z1192,Z1192⟩,Z2054,(R u92 Z3096 92)⟩,⟨⟨Z489,(R (R Z5273 u56 56) u120 120),Z489,Z489⟩,⟨(R u92 Z1446 92),Z6828,(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u107 Z2271 107),Z3382⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5689 u56 56) u120 120),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1605,Z7420,Z1605,Z1605⟩,(R u113 Z2549 113),Z3708⟩,⟨⟨(R Z1091 u81 81),(R (R Z5857 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1858,(R Z7601 u94 94),Z1858,Z1858⟩,(R u126 Z2778 126),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5004,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6480,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u45 (R u43 Z2103 43) 45),(R u126 Z3186 126)⟩,⟨⟨(R u107 Z554 107),Z5377,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,Z7103,Z1471,Z1471⟩,(R u109 Z2322 109),Z3500⟩,⟨⟨(R Z986 u81 81),Z5716,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1621,(R Z7454 u94 94),Z1621,Z1621⟩,(R u113 Z2602 113),Z3763⟩,⟨⟨(R u70 Z1124 70),Z6110,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1885,(R Z7655 u94 94),Z1885,Z1885⟩,(R Z2835 u120 120),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23725 ok23725)
