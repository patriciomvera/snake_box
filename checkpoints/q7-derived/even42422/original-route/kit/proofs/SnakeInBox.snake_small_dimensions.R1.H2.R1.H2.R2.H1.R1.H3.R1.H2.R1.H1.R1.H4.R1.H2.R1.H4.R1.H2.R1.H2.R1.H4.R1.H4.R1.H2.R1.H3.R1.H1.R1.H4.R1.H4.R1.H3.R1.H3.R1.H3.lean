import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s35130 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199017) (lf 17618542561342) (lf 3589)) (node (lf 61174439) (lf 17070915889168) (lf 61174439) (lf 61174439)) (node (lf 54368971) (lf 8742245438120020) (lf 54368971) (lf 54368971)) (node (lf 12886153900119142) (lf 6907838048785420) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 40178309) (lf 14182424550424) (lf 40178309) (lf 40178309)) (node (lf 16380783056014) (lf 12528166399006) (lf 16380783056014) (lf 16380783056014)) (node (lf 32940337861) (lf 31193907304) (lf 32940337861) (lf 32940337861)) (node (lf 127733) (lf 11289874155540) (lf 127733) (lf 127733))) (node (node (lf 18977855382532) (lf 14182024780864) (lf 18977855382532) (lf 18977855382532)) (node (lf 94903) (lf 8739492632498230) (lf 94903) (lf 94903)) (node (lf 17209720673434) (lf 34415141938) (lf 17209720673434) (lf 17209720673434)) (node (lf 34560931575) (lf 16386415975528) (lf 34560931575) (lf 34560931575))) (node (node (lf 42281613) (lf 14176633761808) (lf 42281613) (lf 42281613)) (node (lf 34544647841) (lf 8739768852584512) (lf 34544647841) (lf 34544647841)) (node (lf 27577895) (lf 6203737748031496) (lf 27577895) (lf 27577895)) (node (lf 215327) (lf 16790399776810) (lf 215327) (lf 215327)))) (node (node (node (lf 99987) (lf 213369) (lf 99987) (lf 99987)) (node (lf 87595) (lf 12527361092632) (lf 87595) (lf 87595)) (node (lf 31863442061) (lf 14526151952392) (lf 31863442061) (lf 31863442061)) (node (lf 66969319) (lf 12663189958668) (lf 66969319) (lf 66969319))) (node (node (lf 44906123) (lf 14594742986782) (lf 44906123) (lf 44906123)) (node (lf 15450531347) (lf 7050089782607902) (lf 15450531347) (lf 15450531347)) (node (lf 111255) (lf 34415134756) (lf 111255) (lf 111255)) (node (lf 66973415) (lf 13078754262052) (lf 66973415) (lf 66973415))) (node (node (lf 6565383) (lf 14183106911304) (lf 6565383) (lf 6565383)) (node (lf 65372857) (lf 8952248134058038) (lf 65372857) (lf 65372857)) (node (lf 30257295520) (lf 31703744060) (lf 30257295520) (lf 30257295520)) (node (lf 34560926433) (lf 6697147352768548) (lf 34560926433) (lf 34560926433))) (node (node (lf 7821947101064334) (lf 17475986537488) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 100933) (lf 8953898743689280) (lf 100933) (lf 100933)) (node (lf 12674635349150820) (lf 17615844040712) (lf 12674635349150820) (lf 12674635349150820)) (node (lf 211245) (lf 13080339183664) (lf 211245) (lf 211245)))) (node (node (node (lf 43326085) (lf 21918923792) (lf 43326085) (lf 43326085)) (node (lf 28598821) (lf 7050088977301528) (lf 28598821) (lf 28598821)) (node (lf 20748873) (lf 14524542382092) (lf 20748873) (lf 20748873)) (node (lf 34557255405) (lf 12116139991054) (lf 34557255405) (lf 34557255405))) (node (node (lf 9505144613903882) (lf 14592999467062) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 64320149) (lf 8739764289181726) (lf 64320149) (lf 64320149)) (node (lf 25473609) (lf 28364535850) (lf 25473609) (lf 25473609)) (node (lf 34559355609) (lf 16790411339818) (lf 34559355609) (lf 34559355609))) (node (node (lf 78361) (lf 15420594372684) (lf 78361) (lf 78361)) (node (lf 17062723127) (lf 17069305270330) (lf 17062723127) (lf 17062723127)) (node (lf 124647) (lf 16795923703876) (lf 124647) (lf 124647)) (node (lf 203659) (lf 8176265381054500) (lf 203659) (lf 203659))) (node (node (lf 20003) (lf 30089966608) (lf 20003) (lf 20003)) (node (lf 7473132551373956) (lf 8741144315871304) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 63296201) (lf 17618528405512) (lf 63296201) (lf 63296201)) (node (lf 211265) (lf 17623370747952) (lf 211265) (lf 211265)))) (node (node (node (lf 52240007) (lf 30115938320) (lf 52240007) (lf 52240007)) (node (lf 50160271) (lf 8458288505067544) (lf 50160271) (lf 50160271)) (node (lf 29672009) (lf 14526155098132) (lf 29672009) (lf 29672009)) (node (lf 64875251) (lf 12663458394126) (lf 64875251) (lf 64875251))) (node (node (lf 12853775) (lf 30089966627) (lf 12853775) (lf 12853775)) (node (lf 33201942195) (lf 15417615610934) (lf 33201942195) (lf 33201942195)) (node (lf 8741146621743256) (lf 14525357128752) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 66975467) (lf 13493755480120) (lf 66975467) (lf 66975467))) (node (node (lf 7612490269928596) (lf 16522790363232) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 17480567057566) (lf 16522768597050) (lf 17480567057566) (lf 17480567057566)) (node (lf 30722629) (lf 6905775927597064) (lf 30722629) (lf 30722629)) (node (lf 203023) (lf 6486041923969066) (lf 203023) (lf 203023))) (node (node (lf 93863) (lf 16519547359248) (lf 93863) (lf 93863)) (node (lf 19172873) (lf 8952251086848076) (lf 19172873) (lf 19172873)) (node (lf 8812479994762410) (lf 16239308101644) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 210263) (lf 15968447265852) (lf 210263) (lf 210263))))) (node (node (node (node (lf 69253) (lf 209257) (lf 8390123883911230) (lf 69253)) (node (lf 48581257) (lf 17484844941328) (lf 48581257) (lf 48581257)) (node (lf 54367883) (lf 8953903038656608) (lf 54367883) (lf 54367883)) (node (lf 34288819947) (lf 8596687921632268) (lf 34288819947) (lf 34288819947))) (node (node (lf 13764332424324) (lf 16514591809560) (lf 13764332424324) (lf 13764332424324)) (node (lf 17064465) (lf 7471615056047134) (lf 17064465) (lf 17064465)) (node (lf 16796599297172) (lf 67223200) (lf 16796599297172) (lf 16796599297172)) (node (lf 125653) (lf 17615041877012) (lf 125653) (lf 125653))) (node (node (lf 76435) (lf 15418957791267) (lf 76435) (lf 76435)) (node (lf 25952611993) (lf 8458292531599414) (lf 25952611993) (lf 25952611993)) (node (lf 49759) (lf 14526164535352) (lf 49759) (lf 49759)) (node (lf 34560925375) (lf 5992772710976548) (lf 34560925375) (lf 34560925375))) (node (node (lf 40446092) (lf 17062862794768) (lf 40446092) (lf 40446092)) (node (lf 34544640673) (lf 8458431312731200) (lf 34544640673) (lf 34544640673)) (node (lf 64869095) (lf 8314800089090056) (lf 64869095) (lf 64869095)) (node (lf 199973) (lf 17618537318442) (lf 199973) (lf 199973)))) (node (node (node (lf 9703941) (lf 221561) (lf 9703941) (lf 9703941)) (node (lf 12867109) (lf 7471614250740760) (lf 12867109) (lf 12867109)) (node (lf 16245364197516) (lf 34415120392) (lf 16245364197516) (lf 16245364197516)) (node (lf 123505) (lf 13487825778700) (lf 123505) (lf 123505))) (node (node (lf 20193805) (lf 16518888349726) (lf 20193805) (lf 20193805)) (node (lf 10774259677545490) (lf 8738939655454750) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 114375) (lf 14524549197862) (lf 114375) (lf 114375)) (node (lf 127609) (lf 12116950016038) (lf 127609) (lf 127609))) (node (node (lf 14433815) (lf 15420049113160) (lf 14433815) (lf 14433815)) (node (lf 8202774059) (lf 14044563013690) (lf 8202774059) (lf 8202774059)) (node (lf 54885) (lf 32804497468) (lf 54885) (lf 54885)) (node (lf 67498721) (lf 12254094320676) (lf 67498721) (lf 67498721))) (node (node (lf 7824008685366414) (lf 14043220831248) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5839625836689654788) (lf 8458294947518536) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 12674635349149768) (lf 8175436989231112) (lf 12674635349149768) (lf 12674635349149768)) (node (lf 197939) (lf 16378886649904) (lf 197939) (lf 197939)))) (node (node (node (lf 51726981) (lf 15222288) (lf 51726981) (lf 51726981)) (node (lf 16009741) (lf 8457463871340568) (lf 16009741) (lf 16009741)) (node (lf 25468489) (lf 15349981412364) (lf 25468489) (lf 25468489)) (node (lf 34557255345) (lf 16239308625934) (lf 34557255345) (lf 34557255345))) (node (node (lf 27824823947) (lf 16517144830006) (lf 27824823947) (lf 27824823947)) (node (lf 32797451412) (lf 8458839066191902) (lf 32797451412) (lf 32797451412)) (node (lf 23368217) (lf 14526160865322) (lf 23368217) (lf 23368217)) (node (lf 9024343486083256) (lf 23664293936) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 9857679021583380) (lf 15420854419534) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 17062196767) (lf 15420568410170) (lf 17062196767) (lf 17062196767)) (node (lf 120515) (lf 34420663912) (lf 120515) (lf 120515)) (node (lf 208131) (lf 17623904475172) (lf 208131) (lf 208131))) (node (node (lf 85667) (lf 13769684058128) (lf 85667) (lf 85667)) (node (lf 101959) (lf 8953899817431112) (lf 101959) (lf 101959)) (node (lf 29153899) (lf 6202226456402956) (lf 29153899) (lf 29153899)) (node (lf 222127) (lf 17624176057392) (lf 222127) (lf 222127)))) (node (node (node (lf 9802355207) (lf 33337176080) (lf 9802355207) (lf 9802355207)) (node (lf 44912271) (lf 8458425944022040) (lf 44912271) (lf 44912271)) (node (lf 11829656092184592) (lf 28363014180) (lf 11829656092184592) (lf 11829656092184592)) (node (lf 65922739) (lf 16236883769358) (lf 65922739) (lf 65922739))) (node (node (lf 12853769) (lf 32241644579) (lf 12853769) (lf 12853769)) (node (lf 8668024526163094) (lf 7050093003833398) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 63059) (lf 15972895346736) (lf 63059) (lf 63059)) (node (lf 67496685) (lf 26348652604) (lf 67496685) (lf 67496685))) (node (node (lf 79387) (lf 17074693664880) (lf 79387) (lf 79387)) (node (lf 8740696625) (lf 17486992433210) (lf 8740696625) (lf 8740696625)) (node (lf 64344805) (lf 6202225919532040) (lf 64344805) (lf 64344805)) (node (lf 199957) (lf 8174891796815914) (lf 199957) (lf 199957))) (node (node (lf 60649127) (lf 14595931543568) (lf 60649127) (lf 60649127)) (node (lf 27562505) (lf 7895895551027278) (lf 27562505) (lf 27562505)) (node (lf 63298283) (lf 11288800413708) (lf 63298283) (lf 63298283)) (node (lf 218459) (lf 16244131530812) (lf 218459) (lf 218459))))) (node (node (node (node (lf 99973) (lf 205711) (lf 99973) (lf 99973)) (node (lf 61174449) (lf 10878093638680) (lf 61174449) (lf 61174449)) (node (lf 24418885) (lf 14522125405192) (lf 24418885) (lf 24418885)) (node (lf 63299303) (lf 6697144131543052) (lf 63299303) (lf 63299303))) (node (node (lf 11279883) (lf 17480959458328) (lf 11279883) (lf 11279883)) (node (lf 20905770115600) (lf 8949358694788126) (lf 20905770115600) (lf 20905770115600)) (node (lf 42519) (lf 15348108648484) (lf 42519) (lf 42519)) (node (lf 33353331) (lf 17616920932372) (lf 33353331) (lf 33353331))) (node (node (lf 55915157) (lf 16518487007296) (lf 55915157) (lf 55915157)) (node (lf 33468804761) (lf 8458429970553910) (lf 33468804761) (lf 33468804761)) (node (lf 115423) (lf 34415145016) (lf 115423) (lf 115423)) (node (lf 9024755801373886) (lf 6485628801799204) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 10069198377858070) (lf 13215362726928) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17618139963552) (lf 8458843629594688) (lf 17618139963552) (lf 17618139963552)) (node (lf 62770887) (lf 6485625043702792) (lf 62770887) (lf 62770887)) (node (lf 208165) (lf 8601227433662506) (lf 208165) (lf 208165)))) (node (node (node (lf 9710085) (lf 210303) (lf 9710085) (lf 9710085)) (node (lf 16012837) (lf 8949357889481752) (lf 16012837) (lf 16012837)) (node (lf 29138447) (lf 14522126453772) (lf 29138447) (lf 29138447)) (node (lf 29679209) (lf 16786373244940) (lf 29679209) (lf 29679209))) (node (node (lf 27417449604) (lf 24470385718) (lf 27417449604) (lf 27417449604)) (node (lf 16654588003474) (lf 7895064474849310) (lf 16654588003474) (lf 16654588003474)) (node (lf 102039) (lf 16246160021542) (lf 102039) (lf 102039)) (node (lf 13237654830239800) (lf 12117486886954) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 40185479) (lf 16519569137736) (lf 40185479) (lf 40185479)) (node (lf 5660817894048289818) (lf 16518473613370) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58987) (lf 67223100) (lf 58987) (lf 58987)) (node (lf 67486401) (lf 13491047004196) (lf 67486401) (lf 67486401))) (node (node (lf 30241275545) (lf 16517131430928) (lf 30241275545) (lf 30241275545)) (node (lf 28642218693) (lf 7895482428857416) (lf 28642218693) (lf 28642218693)) (node (lf 33481412297) (lf 15961199507464) (lf 33481412297) (lf 33481412297)) (node (lf 219447) (lf 8316592164207664) (lf 219447) (lf 219447)))) (node (node (node (lf 10231303) (lf 26222821392) (lf 10231303) (lf 10231303)) (node (lf 10562741394229260) (lf 7472851201331224) (lf 10562741394229260) (lf 10562741394229260)) (node (lf 25468433) (lf 28357195790) (lf 25468433) (lf 25468433)) (node (lf 17624595028200) (lf 11426507803662) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 54337159) (lf 26222821434) (lf 54337159) (lf 54337159)) (node (lf 8470687283) (lf 8952244912832542) (lf 8470687283) (lf 8470687283)) (node (lf 65385173) (lf 16795916888106) (lf 65385173) (lf 65385173)) (node (lf 128635) (lf 16241460828208) (lf 128635) (lf 128635))) (node (node (lf 21649239689) (lf 17482447125582) (lf 21649239689) (lf 21649239689)) (node (lf 34276212407) (lf 14596199980090) (lf 34276212407) (lf 34276212407)) (node (lf 8530729332999330) (lf 34422242926) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 200969) (lf 6274935152992294) (lf 200969) (lf 200969))) (node (node (lf 20079518696452) (lf 15418957791248) (lf 20079518696452) (lf 20079518696452)) (node (lf 60658375) (lf 8739907902151756) (lf 60658375) (lf 60658375)) (node (lf 65919723) (lf 17611281669132) (lf 65919723) (lf 65919723)) (node (lf 204101) (lf 17623371272242) (lf 204101) (lf 204101)))) (node (node (node (lf 9290325648739332) (lf 34142485520) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 62740111) (lf 8740313239693336) (lf 62740111) (lf 62740111)) (node (lf 108227) (lf 28366159920) (lf 108227) (lf 108227)) (node (lf 25579782202468) (lf 8389842563551246) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 40708755) (lf 33328787514) (lf 40708755) (lf 40708755)) (node (lf 8739122713) (lf 7894517940256822) (lf 8739122713) (lf 8739122713)) (node (lf 128735) (lf 16795918460976) (lf 128735) (lf 128735)) (node (lf 65661164) (lf 32791128124) (lf 65661164) (lf 65661164))) (node (node (lf 81563) (lf 17488075881592) (lf 81563) (lf 81563)) (node (lf 21998972991544) (lf 7895069038252096) (lf 21998972991544) (lf 21998972991544)) (node (lf 62245573) (lf 11703821554696) (lf 62245573) (lf 62245573)) (node (lf 205079) (lf 12667216490538) (lf 205079) (lf 205079))) (node (node (lf 31052353159) (lf 17482160576528) (lf 31052353159) (lf 31052353159)) (node (lf 15971962424516) (lf 8459670142369870) (lf 15971962424516) (lf 15971962424516)) (node (lf 32408718029) (lf 8314800625960972) (lf 32408718029) (lf 32408718029)) (node (lf 215393) (lf 16386402865212) (lf 215393) (lf 215393))))) (node (node (node (node (lf 99975) (lf 205173) (lf 99975) (lf 99975)) (node (lf 15966584522888) (lf 7469964983286808) (lf 15966584522888) (lf 15966584522888)) (node (lf 14649952781) (lf 14524541333512) (lf 14649952781) (lf 14649952781)) (node (lf 34288293583) (lf 8385994004389900) (lf 34288293583) (lf 34288293583))) (node (node (lf 53287563) (lf 13426109218846) (lf 53287563) (lf 53287563)) (node (lf 63275697) (lf 14589757518878) (lf 63275697) (lf 63275697)) (node (lf 111315) (lf 14525353983012) (lf 111315) (lf 111315)) (node (lf 65400551) (lf 11704364717092) (lf 65400551) (lf 65400551))) (node (node (lf 109205) (lf 17480559688768) (lf 109205) (lf 109205)) (node (lf 94873) (lf 8740317266225206) (lf 94873) (lf 94873)) (node (lf 115297) (lf 28371355708) (lf 115297) (lf 115297)) (node (lf 67501793) (lf 8315216164049956) (lf 67501793) (lf 67501793))) (node (node (lf 21650814607) (lf 14589757504528) (lf 21650814607) (lf 21650814607)) (node (lf 36419) (lf 8741143242129472) (lf 36419) (lf 36419)) (node (lf 16270021223) (lf 12112897269768) (lf 16270021223) (lf 16270021223)) (node (lf 204071) (lf 12668021796912) (lf 204071) (lf 204071)))) (node (node (node (lf 39129733) (lf 219519) (lf 39129733) (lf 39129733)) (node (lf 28604971) (lf 15413589079064) (lf 28604971) (lf 28604971)) (node (lf 15283559959694) (lf 14523468636172) (lf 15283559959694) (lf 15283559959694)) (node (lf 15195230769) (lf 17618529454092) (lf 15195230769) (lf 15195230769))) (node (node (lf 10611335695) (lf 13770115551286) (lf 10611335695) (lf 10611335695)) (node (lf 64317093) (lf 7262020650440734) (lf 64317093) (lf 64317093)) (node (lf 25473621) (lf 15348110221354) (lf 25473621) (lf 25473621)) (node (lf 13237654558650424) (lf 13491876431914) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 41758343) (lf 17481641819208) (lf 41758343) (lf 41758343)) (node (lf 8740697655) (lf 14183076237370) (lf 8740697655) (lf 8740697655)) (node (lf 124645) (lf 16385215880254) (lf 124645) (lf 124645)) (node (lf 34557248193) (lf 16789594470436) (lf 34557248193) (lf 34557248193))) (node (node (lf 59081377) (lf 26862449680) (lf 59081377) (lf 59081377)) (node (lf 28641168005) (lf 7895894745720904) (lf 28641168005) (lf 28641168005)) (node (lf 65393381) (lf 34395420680) (lf 65393381) (lf 65393381)) (node (lf 210235) (lf 8317004481071152) (lf 210235) (lf 210235)))) (node (node (node (lf 43848327) (lf 27700010000) (lf 43848327) (lf 43848327)) (node (lf 62743211) (lf 8950594840072216) (lf 62743211) (lf 62743211)) (node (lf 20222481) (lf 14522665423892) (lf 20222481) (lf 20222481)) (node (lf 17624595026096) (lf 6486038165872654) (lf 17624595026096) (lf 17624595026096))) (node (node (lf 6581132813) (lf 26894700602) (lf 6581132813) (lf 6581132813)) (node (lf 5588619149531696150) (lf 13768341877814) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 59093657) (lf 14524551819312) (lf 59093657) (lf 59093657)) (node (lf 130811) (lf 23932729394) (lf 130811) (lf 130811))) (node (node (lf 29167530633) (lf 17070935568468) (lf 29167530633) (lf 29167530633)) (node (lf 50163359) (lf 17482429013050) (lf 50163359) (lf 50163359)) (node (lf 27576869) (lf 5990982246471688) (lf 27576869) (lf 27576869)) (node (lf 198925) (lf 16377544472614) (lf 198925) (lf 198925))) (node (node (lf 20210784158726) (lf 14045636759568) (lf 20210784158726) (lf 20210784158726)) (node (lf 60657287) (lf 8740320219015244) (lf 60657287) (lf 60657287)) (node (lf 62772939) (lf 11291505739788) (lf 62772939) (lf 62772939)) (node (lf 203089) (lf 34408003640) (lf 203089) (lf 203089)))) (node (node (node (lf 9293625259201028) (lf 26212332568) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 62750351) (lf 8952244107526168) (lf 62750351) (lf 62750351)) (node (lf 15725791765) (lf 55394364) (lf 15725791765) (lf 15725791765)) (node (lf 64349909) (lf 12116141563924) (lf 64349909) (lf 64349909))) (node (node (lf 76309) (lf 13769707917376) (lf 76309) (lf 76309)) (node (lf 21449081646104) (lf 7261748993757238) (lf 21449081646104) (lf 21449081646104)) (node (lf 108187) (lf 28366633010) (lf 108187) (lf 108187)) (node (lf 13449173917023294) (lf 16380778830910) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 41760395) (lf 20416311312) (lf 41760395) (lf 41760395)) (node (lf 25954185889) (lf 7262025213843520) (lf 25954185889) (lf 25954185889)) (node (lf 60132005) (lf 16239307053064) (lf 60132005) (lf 60132005)) (node (lf 218393) (lf 13491852310570) (lf 218393) (lf 218393))) (node (node (lf 61165221) (lf 17070110579728) (lf 61165221) (lf 61165221)) (node (lf 15971962424456) (lf 8953900622737486) (lf 15971962424456) (lf 15971962424456)) (node (lf 122479) (lf 6204150601765900) (lf 122479) (lf 122479)) (node (lf 197987) (lf 34421659708) (lf 197987) (lf 197987)))))) (node (node (node (node (node (lf 5637) (lf 201065) (lf 8319480261300286) (lf 5637)) (node (lf 48587429) (lf 17483234322448) (lf 48587429) (lf 48587429)) (node (lf 61709003) (lf 8953351672225876) (lf 61709003) (lf 61709003)) (node (lf 12885191691914318) (lf 8174475453420556) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 27017941637) (lf 15415080173592) (lf 27017941637) (lf 27017941637)) (node (lf 16380783053966) (lf 6767927609027614) (lf 16380783053966) (lf 16380783053966)) (node (lf 32939281045) (lf 31730778220) (lf 32939281045) (lf 32939281045)) (node (lf 65399525) (lf 6204151675507732) (lf 65399525) (lf 65399525))) (node (node (lf 18977856170500) (lf 14182435036224) (lf 18977856170500) (lf 18977856170500)) (node (lf 48590489) (lf 8950598866604086) (lf 48590489) (lf 48590489)) (node (lf 25475669) (lf 28368205880) (lf 25475669) (lf 25475669)) (node (lf 34560931567) (lf 34420637800) (lf 34560931567) (lf 34560931567))) (node (node (lf 21515282572) (lf 14588952195088) (lf 21515282572) (lf 21515282572)) (node (lf 25952608929) (lf 8950875086690368) (lf 25952608929) (lf 25952608929)) (node (lf 29150759) (lf 11288263542792) (lf 29150759) (lf 29150759)) (node (lf 218399) (lf 34404333610) (lf 218399) (lf 218399)))) (node (node (node (lf 6836920372497540) (lf 214393) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15488523) (lf 7049401782529048) (lf 15488523) (lf 15488523)) (node (lf 31729226948) (lf 15971274248200) (lf 31729226948) (lf 31729226948)) (node (lf 62770895) (lf 8316175015505932) (lf 62770895) (lf 62770895))) (node (node (lf 53302923) (lf 15415081746462) (lf 53302923) (lf 53302923)) (node (lf 10770410849977362) (lf 7190827272011806) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 108231) (lf 34418280484) (lf 108231) (lf 108231)) (node (lf 66973367) (lf 16239850215460) (lf 66973367) (lf 66973367))) (node (node (lf 14430743) (lf 14595415386184) (lf 14430743) (lf 14430743)) (node (lf 33470902937) (lf 8742241411588150) (lf 33470902937) (lf 33470902937)) (node (lf 17622443339936) (lf 31733897276) (lf 17622443339936) (lf 17622443339936)) (node (lf 34560926401) (lf 8174890991509540) (lf 34560926401) (lf 34560926401))) (node (node (lf 7824008820896918) (lf 24442858512) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 11428729413) (lf 7262026287585352) (lf 11428729413) (lf 11428729413)) (node (lf 12674084653025352) (lf 12250336224264) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 198961) (lf 13492657616944) (lf 198961) (lf 198961)))) (node (node (node (lf 51714693) (lf 26213891088) (lf 51714693) (lf 51714693)) (node (lf 16015885) (lf 7190826466705432) (lf 16015885) (lf 16015885)) (node (lf 25468493) (lf 28356671500) (lf 25468493) (lf 25468493)) (node (lf 32409246385) (lf 12665895809038) (lf 32409246385) (lf 32409246385))) (node (node (lf 9505144613903878) (lf 14594749278262) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 64309909) (lf 8950870523287582) (lf 64309909) (lf 64309909)) (node (lf 31769177) (lf 29975148586) (lf 31769177) (lf 31769177)) (node (lf 34559355577) (lf 34404384810) (lf 34559355577) (lf 34559355577))) (node (node (lf 7656975893) (lf 17069861826636) (lf 7656975893) (lf 7656975893)) (node (lf 17062723103) (lf 17481623703610) (lf 17062723103) (lf 17062723103)) (node (lf 118467) (lf 34415151172) (lf 118467) (lf 118467)) (node (lf 204035) (lf 17618535745572) (lf 204035) (lf 204035))) (node (node (lf 22051) (lf 32241644560) (lf 22051) (lf 22051)) (node (lf 8036082504795268) (lf 8952250549977160) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65393353) (lf 17623360262152) (lf 65393353) (lf 65393353)) (node (lf 215361) (lf 8390122004863024) (lf 215361) (lf 215361)))) (node (node (node (lf 52252295) (lf 32255041552) (lf 52252295) (lf 52252295)) (node (lf 62750385) (lf 8739763483875352) (lf 62750385) (lf 62750385)) (node (lf 25465361) (lf 15971277393940) (lf 25465361) (lf 25465361)) (node (lf 65923827) (lf 13075775780878) (lf 65923827) (lf 65923827))) (node (node (lf 6581131785) (lf 30107549754) (lf 6581131785) (lf 6581131785)) (node (lf 6697699689188502) (lf 16517131433014) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 47699) (lf 15349990849584) (lf 47699) (lf 47699)) (node (lf 67499765) (lf 16242534570040) (lf 67499765) (lf 67499765))) (node (node (lf 7612489329617032) (lf 17072546181216) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 98881) (lf 17072526508090) (lf 98881) (lf 98881)) (node (lf 30722597) (lf 8313150821636104) (lf 30722597) (lf 30722597)) (node (lf 206095) (lf 12117460672554) (lf 206095) (lf 206095))) (node (node (lf 85639) (lf 17069305270288) (lf 85639) (lf 85639)) (node (lf 27562565) (lf 8742244364378188) (lf 27562565) (lf 27562565)) (node (lf 121453) (lf 5992632050796556) (lf 121453) (lf 121453)) (node (lf 214359) (lf 16243326221372) (lf 214359) (lf 214359))))) (node (node (node (node (lf 71301) (lf 200045) (lf 17623911290942) (lf 71301)) (node (lf 61174437) (lf 17074673999888) (lf 61174437) (lf 61174437)) (node (lf 8247326714725514) (lf 8953905186140272) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 63299307) (lf 17615039779852) (lf 63299307) (lf 63299307))) (node (node (lf 71179) (lf 16513104905752) (lf 71179) (lf 71179)) (node (lf 29655601) (lf 7893827524258846) (lf 29655601) (lf 29655601)) (node (lf 16796195850388) (lf 14522669618212) (lf 16796195850388) (lf 16796195850388)) (node (lf 126583) (lf 12114507882516) (lf 126583) (lf 126583))) (node (node (lf 55913107) (lf 15418975371328) (lf 55913107) (lf 55913107)) (node (lf 33470902967) (lf 8950873744513078) (lf 33470902967) (lf 33470902967)) (node (lf 48719) (lf 15971286831160) (lf 48719) (lf 48719)) (node (lf 9024756340350174) (lf 11429460593700) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 42018956) (lf 17475181228048) (lf 42018956) (lf 42018956)) (node (lf 13288408703136) (lf 8739906291539008) (lf 13288408703136) (lf 13288408703136)) (node (lf 61198023) (lf 17614233421832) (lf 61198023) (lf 61198023)) (node (lf 202021) (lf 8319477576945706) (lf 202021) (lf 202021)))) (node (node (node (lf 18092549) (lf 199555) (lf 18092549) (lf 18092549)) (node (lf 16015915) (lf 7893826718952472) (lf 16015915) (lf 16015915)) (node (lf 31729223820) (lf 29972568076) (lf 31729223820) (lf 31729223820)) (node (lf 15195757161) (lf 15961736378380) (lf 15195757161) (lf 15195757161))) (node (node (lf 9434636550935556) (lf 17064349200414) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 48064147) (lf 8950045889560606) (lf 48064147) (lf 48064147)) (node (lf 126687) (lf 28363487270) (lf 126687) (lf 126687)) (node (lf 16271069753) (lf 22322116646) (lf 16271069753) (lf 16271069753))) (node (node (lf 5009904806540354566) (lf 15420031537219) (lf 5009904806540354566) (lf 5009904806540354566)) (node (lf 8202774043) (lf 14182002491450) (lf 8202774043) (lf 8202774043)) (node (lf 58981) (lf 67151420) (lf 58981) (lf 58981)) (node (lf 67498689) (lf 12666411184164) (lf 67498689) (lf 67498689))) (node (node (lf 42286745) (lf 14180660309008) (lf 42286745) (lf 42286745)) (node (lf 5840188786643076100) (lf 8739769926326344) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 33483510503) (lf 8316174478635016) (lf 33483510503) (lf 33483510503)) (node (lf 199987) (lf 16791205083184) (lf 199987) (lf 199987)))) (node (node (node (lf 69127) (lf 42759184) (lf 69127) (lf 69127)) (node (lf 28604965) (lf 8738938850148376) (lf 28604965) (lf 28604965)) (node (lf 29662793) (lf 16246153205772) (lf 29662793) (lf 29662793)) (node (lf 34557254377) (lf 5992632319232014) (lf 34557254377) (lf 34557254377))) (node (node (lf 54337163) (lf 16518894641206) (lf 54337163) (lf 54337163)) (node (lf 32795871380) (lf 8740314044999710) (lf 32795871380) (lf 32795871380)) (node (lf 31765017) (lf 15971283161130) (lf 31765017) (lf 31765017)) (node (lf 8777846451450040) (lf 13080364874800) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 5047131659050690568) (lf 15420862808142) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17062194719) (lf 16520084232250) (lf 17062194719) (lf 17062194719)) (node (lf 120483) (lf 34420670056) (lf 120483) (lf 120483)) (node (lf 209815) (lf 6204154091426854) (lf 209815) (lf 209815))) (node (node (lf 87715) (lf 14044563013648) (lf 87715) (lf 87715)) (node (lf 20746823) (lf 7473270497516620) (lf 20746823) (lf 20746823)) (node (lf 28628523) (lf 6483701435210764) (lf 28628523) (lf 28628523)) (node (lf 198981) (lf 17624981366832) (lf 198981) (lf 198981)))) (node (node (node (lf 3359904261) (lf 34124350992) (lf 3359904261) (lf 3359904261)) (node (lf 62740135) (lf 8739900922829848) (lf 62740135) (lf 62740135)) (node (lf 11829658508103696) (lf 29973626916) (lf 11829658508103696) (lf 11829658508103696)) (node (lf 8813030826419378) (lf 16374323247118) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 75283) (lf 32255041594) (lf 75283) (lf 75283)) (node (lf 8668436978551958) (lf 7190830493237302) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 42523) (lf 16246162642992) (lf 42523) (lf 42523)) (node (lf 34425399532) (lf 31180509244) (lf 34425399532) (lf 34425399532))) (node (node (lf 8140307) (lf 17486992433187) (lf 8140307) (lf 8140307)) (node (lf 8740172337) (lf 7191381591232576) (lf 8740172337) (lf 8740172337)) (node (lf 61196997) (lf 9776435043336) (lf 61196997) (lf 61196997)) (node (lf 205077) (lf 8315629286219818) (lf 205077) (lf 205077))) (node (node (lf 60640903) (lf 15420568410128) (lf 60640903) (lf 60640903)) (node (lf 27030030985) (lf 8458845508642894) (lf 27030030985) (lf 27030030985)) (node (lf 32408721101) (lf 6696319497816076) (lf 32408721101) (lf 32408721101)) (node (lf 207763) (lf 16381571008572) (lf 207763) (lf 207763))))) (node (node (node (node (lf 71303) (lf 209263) (lf 71303) (lf 71303)) (node (lf 61170313) (lf 6766277536267288) (lf 61170313) (lf 61170313)) (node (lf 28613189) (lf 14522662278152) (lf 28613189) (lf 28613189)) (node (lf 34288819919) (lf 6908250365648908) (lf 34288819919) (lf 34288819919))) (node (node (lf 37558923) (lf 12528863702046) (lf 37558923) (lf 37558923)) (node (lf 98993) (lf 13215362741278) (lf 98993) (lf 98993)) (node (lf 48663) (lf 15349182394404) (lf 48663) (lf 48663)) (node (lf 33353271) (lf 16237689075732) (lf 33353271) (lf 33353271))) (node (node (lf 40184453) (lf 16518897262656) (lf 40184453) (lf 40184453)) (node (lf 99001) (lf 8951011183467574) (lf 99001) (lf 99001)) (node (lf 114383) (lf 34418290744) (lf 114383) (lf 114383)) (node (lf 8989227831901374) (lf 11704338502692) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 10069198377858062) (lf 13765120637968) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 9020487663444128) (lf 8740318608402496) (lf 9020487663444128) (lf 9020487663444128)) (node (lf 62770855) (lf 11700580406280) (lf 62770855) (lf 62770855)) (node (lf 197927) (lf 17623906048042) (lf 197927) (lf 197927)))) (node (node (node (lf 18098693) (lf 211867) (lf 18098693) (lf 18098693)) (node (lf 11291149) (lf 13764315345944) (lf 11291149) (lf 11291149)) (node (lf 27836386959) (lf 14522663326732) (lf 27836386959) (lf 27836386959)) (node (lf 15195755057) (lf 34396469260) (lf 15195755057) (lf 15195755057))) (node (node (lf 73231) (lf 26220196918) (lf 73231) (lf 73231)) (node (lf 48588453) (lf 8458014432464926) (lf 48588453) (lf 48588453)) (node (lf 126615) (lf 16795915839526) (lf 126615) (lf 126615)) (node (lf 13237654830231608) (lf 12254925841450) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 48050839) (lf 17069316567112) (lf 48050839) (lf 48050839)) (node (lf 5660817893911712794) (lf 17068231524410) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 6381115388755739682) (lf 15972899016766) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34559353569) (lf 15964957603876) (lf 34559353569) (lf 34559353569))) (node (node (lf 30249665183) (lf 17066889341968) (lf 30249665183) (lf 30249665183)) (node (lf 30789702341) (lf 8458432386473032) (lf 30789702341) (lf 30789702341)) (node (lf 65393383) (lf 16236078462984) (lf 65393383) (lf 65393383)) (node (lf 198969) (lf 8386960908909616) (lf 198969) (lf 198969)))) (node (node (node (lf 18632199) (lf 26894700560) (lf 18632199) (lf 18632199)) (node (lf 46487207) (lf 7895063669542936) (lf 46487207) (lf 46487207)) (node (lf 29662737) (lf 29967808526) (lf 29662737) (lf 29662737)) (node (lf 9023792654438576) (lf 6204150870201358) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 54345359) (lf 26862449699) (lf 54345359) (lf 54345359)) (node (lf 7664854567) (lf 8742238190362654) (lf 7664854567) (lf 7664854567)) (node (lf 56994457) (lf 34415137834) (lf 56994457) (lf 56994457)) (node (lf 33355379) (lf 16378899782704) (lf 33355379) (lf 33355379))) (node (node (lf 21649238665) (lf 15421668114516) (lf 21649238665) (lf 21649238665)) (node (lf 50691743) (lf 15420836846650) (lf 50691743) (lf 50691743)) (node (lf 28627557) (lf 34423809652) (lf 28627557) (lf 28627557)) (node (lf 201993) (lf 12116923801638) (lf 201993) (lf 201993))) (node (node (lf 84613) (lf 16518473613328) (lf 84613) (lf 84613)) (node (lf 52792967) (lf 8951014136257612) (lf 52792967) (lf 52792967)) (node (lf 62248651) (lf 5991532539160588) (lf 62248651) (lf 62248651)) (node (lf 206149) (lf 13081412925496) (lf 206149) (lf 206149)))) (node (node (node (lf 9293624183622660) (lf 13421544225816) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 50155151) (lf 8951419473799192) (lf 50155151) (lf 50155151)) (node (lf 124627) (lf 29976772656) (lf 124627) (lf 124627)) (node (lf 25579378755668) (lf 17623361835022) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 47000211) (lf 33337176122) (lf 47000211) (lf 47000211)) (node (lf 16257413687) (lf 8457467897872438) (lf 16257413687) (lf 16257413687)) (node (lf 114331) (lf 34415140912) (lf 114331) (lf 114331)) (node (lf 67234028) (lf 67190844) (lf 67234028) (lf 67234028))) (node (node (lf 79507) (lf 17488084270200) (lf 79507) (lf 79507)) (node (lf 21998972991536) (lf 8458018995867712) (lf 21998972991536) (lf 21998972991536)) (node (lf 62245541) (lf 12116138418184) (lf 62245541) (lf 62245541)) (node (lf 211225) (lf 8316179042037802) (lf 211225) (lf 211225))) (node (node (lf 46485157) (lf 14596199980048) (lf 46485157) (lf 46485157)) (node (lf 14870436743304) (lf 8741145121177678) (lf 14870436743304) (lf 14870436743304)) (node (lf 63298253) (lf 8385169370662924) (lf 63298253) (lf 63298253)) (node (lf 218465) (lf 34420609084) (lf 218465) (lf 218465))))) (node (node (node (node (lf 75403) (lf 207221) (lf 75403) (lf 75403)) (node (lf 15967658264712) (lf 7892177451498520) (lf 15967658264712) (lf 15967658264712)) (node (lf 31863445189) (lf 28355622920) (lf 31863445189) (lf 31863445189)) (node (lf 66969323) (lf 8597100238495756) (lf 66969323) (lf 66969323))) (node (node (lf 40705675) (lf 13765814292510) (lf 40705675) (lf 40705675)) (node (lf 91699) (lf 15414394385438) (lf 91699) (lf 91699)) (node (lf 114393) (lf 15349987703844) (lf 114393) (lf 114393)) (node (lf 65400503) (lf 12116681580580) (lf 65400503) (lf 65400503))) (node (node (lf 55913093) (lf 17480969944128) (lf 55913093) (lf 55913093)) (node (lf 127673) (lf 8951423500331062) (lf 127673) (lf 127673)) (node (lf 24202299619416) (lf 31193878588) (lf 24202299619416) (lf 24202299619416)) (node (lf 67501761) (lf 8385584908751908) (lf 67501761) (lf 67501761))) (node (node (lf 25677872791) (lf 15414394371088) (lf 25677872791) (lf 25677872791)) (node (lf 101059) (lf 8952249476235328) (lf 101059) (lf 101059)) (node (lf 16270021221) (lf 6908249828777992) (lf 16270021221) (lf 16270021221)) (node (lf 207143) (lf 6908804953305136) (lf 207143) (lf 207143)))) (node (node (node (lf 43324037) (lf 221567) (lf 43324037) (lf 43324037)) (node (lf 28595725) (lf 16513104901144) (lf 28595725) (lf 28595725)) (node (lf 16385086166158) (lf 12113443315724) (lf 16385086166158) (lf 16385086166158)) (node (lf 29678129) (lf 17623361310732) (lf 29678129) (lf 29678129))) (node (node (lf 10611334667) (lf 14180660309027) (lf 10611334667) (lf 10611334667)) (node (lf 64317077) (lf 7473126884546590) (lf 64317077) (lf 64317077)) (node (lf 23374409) (lf 14523744937002) (lf 23374409) (lf 23374409)) (node (lf 34559356661) (lf 15965777612842) (lf 34559356661) (lf 34559356661))) (node (node (lf 48053911) (lf 14183643782220) (lf 48053911) (lf 48053911)) (node (lf 8740697631) (lf 14595394670650) (lf 8740697631) (lf 8740697631)) (node (lf 117443) (lf 34418293822) (lf 117443) (lf 117443)) (node (lf 9059871722946752) (lf 34402760740) (lf 9059871722946752) (lf 9059871722946752))) (node (node (lf 30249665177) (lf 27400369168) (lf 30249665177) (lf 30249665177)) (node (lf 30791801541) (lf 8458844703336520) (lf 30791801541) (lf 30791801541)) (node (lf 61197001) (lf 6909211901459464) (lf 61197001) (lf 61197001)) (node (lf 212283) (lf 17618538891312) (lf 212283) (lf 212283)))) (node (node (node (lf 52236935) (lf 28496930832) (lf 52236935) (lf 52236935)) (node (lf 50160295) (lf 7262019845134360) (lf 50160295) (lf 50160295)) (node (lf 29672013) (lf 14523470733332) (lf 29672013) (lf 29672013)) (node (lf 17624594501808) (lf 12113702576142) (lf 17624594501808) (lf 17624594501808))) (node (node (lf 4464141) (lf 27669328931) (lf 4464141) (lf 4464141)) (node (lf 5588619561984085014) (lf 14043220833334) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 65385161) (lf 15349185540144) (lf 65385161) (lf 65385161)) (node (lf 128755) (lf 16379168218162) (lf 128755) (lf 128755))) (node (node (lf 29173826201) (lf 17483244043348) (lf 29173826201) (lf 29173826201)) (node (lf 66944695) (lf 15421642156090) (lf 66944695) (lf 66944695)) (node (lf 30726757) (lf 6202088480577544) (lf 30726757) (lf 30726757)) (node (lf 199949) (lf 34403285030) (lf 199949) (lf 199949))) (node (node (lf 20217230544418) (lf 14183076237328) (lf 20217230544418) (lf 20217230544418)) (node (lf 8106588688450694) (lf 8951426453121100) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772907) (lf 11703822603276) (lf 62772907) (lf 62772907)) (node (lf 206161) (lf 17618540988472) (lf 206161) (lf 206161)))) (node (node (node (lf 40178311) (lf 13426107645976) (lf 40178311) (lf 40178311)) (node (lf 13080367549582) (lf 8742237385056280) (lf 13080367549582) (lf 13080367549582)) (node (lf 6128983214411523140) (lf 58540092) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 125683) (lf 21513664532) (lf 125683) (lf 125683))) (node (node (lf 11415071251) (lf 13770118172736) (lf 11415071251) (lf 11415071251)) (node (lf 21456599675446) (lf 7472855227863094) (lf 21456599675446) (lf 21456599675446)) (node (lf 128715) (lf 15971285258290) (lf 128715) (lf 128715)) (node (lf 13449173914926142) (lf 34409627710) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 42284693) (lf 13214557417488) (lf 42284693) (lf 42284693)) (node (lf 34544647865) (lf 7473131447949376) (lf 34544647865) (lf 34544647865)) (node (lf 118375) (lf 16789062871048) (lf 118375) (lf 118375)) (node (lf 220441) (lf 15965762910250) (lf 220441) (lf 220441))) (node (node (lf 48587431) (lf 17482429013008) (lf 48587431) (lf 48587431)) (node (lf 15971962423432) (lf 8459670947676244) (lf 15971962423432) (lf 15971962423432)) (node (lf 17075330667) (lf 6485625580573708) (lf 17075330667) (lf 17075330667)) (node (lf 200035) (lf 34422185020) (lf 200035) (lf 200035)))))) (node (node (node (node (node (lf 5639) (lf 202089) (lf 8389849006002238) (lf 5639)) (node (lf 46484105) (lf 16522768597008) (lf 46484105) (lf 46484105)) (node (lf 53843595) (lf 8742247048732768) (lf 53843595) (lf 53843595)) (node (lf 12886153900119118) (lf 8315212942824460) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 52761221) (lf 15419375140888) (lf 52761221) (lf 52761221)) (node (lf 16380781481102) (lf 7049402587835422) (lf 16380781481102) (lf 16380781481102)) (node (lf 16796599297220) (lf 31733923948) (lf 16796599297220) (lf 16796599297220)) (node (lf 64342741) (lf 11702191019028) (lf 64342741) (lf 64342741))) (node (node (lf 40184467) (lf 14594341644352) (lf 40184467) (lf 40184467)) (node (lf 65368759) (lf 7473130105772086) (lf 65368759) (lf 65368759)) (node (lf 25475661) (lf 29978818616) (lf 25475661) (lf 25475661)) (node (lf 34560931519) (lf 16386952846444) (lf 34560931519) (lf 34560931519))) (node (node (lf 42022036) (lf 15413589061648) (lf 42022036) (lf 42022036)) (node (lf 34544644785) (lf 7473268886903872) (lf 34544644785) (lf 34544644785)) (node (lf 27037223) (lf 6907425195051016) (lf 27037223) (lf 27037223)) (node (lf 220447) (lf 8316591358901290) (lf 220447) (lf 220447)))) (node (node (node (lf 3412485) (lf 215971) (lf 3412485) (lf 3412485)) (node (lf 10492234942923786) (lf 7190139271932952) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 27567687820) (lf 16246152157192) (lf 27567687820) (lf 27567687820)) (node (lf 66969295) (lf 17616918835212) (lf 66969295) (lf 66969295))) (node (node (lf 7118946179815563) (lf 15419376713758) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 10774259678340642) (lf 7894514719031326) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 126675) (lf 14522670142502) (lf 126675) (lf 126675)) (node (lf 64868023) (lf 34402811940) (lf 64868023) (lf 64868023))) (node (node (lf 8138259) (lf 14595423774792) (lf 8138259) (lf 8138259)) (node (lf 65368729) (lf 8953347645694006) (lf 65368729) (lf 65368729)) (node (lf 34418834592) (lf 31999188028) (lf 34418834592) (lf 34418834592)) (node (lf 34560918209) (lf 8315628480913444) (lf 34560918209) (lf 34560918209))) (node (node (lf 7824008820896910) (lf 13218583964688) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 13578310213) (lf 7473132521691208) (lf 13578310213) (lf 13578310213)) (node (lf 12674634408839240) (lf 12662653087752) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 203057) (lf 15966568216624) (lf 203057) (lf 203057)))) (node (node (node (lf 43330181) (lf 24470383632) (lf 43330181) (lf 43330181)) (node (lf 28604977) (lf 7472301445513240) (lf 28604977) (lf 28604977)) (node (lf 29662797) (lf 29967284236) (lf 29662797) (lf 29662797)) (node (lf 34557255401) (lf 21512091662) (lf 34557255401) (lf 34557255401))) (node (node (lf 9505144613639174) (lf 15417633194038) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 24742807700) (lf 8458426749328414) (lf 24742807700) (lf 24742807700)) (node (lf 25473561) (lf 14525355555882) (lf 25473561) (lf 25473561)) (node (lf 9024343486091480) (lf 12255731147824) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 7656974857) (lf 14596220692558) (lf 7656974857) (lf 7656974857)) (node (lf 8471211551) (lf 14183613110330) (lf 8471211551) (lf 8471211551)) (node (lf 118435) (lf 16248990390376) (lf 118435) (lf 118435)) (node (lf 206083) (lf 17623367602212) (lf 206083) (lf 206083))) (node (node (lf 26147) (lf 33317483536) (lf 26147) (lf 26147)) (node (lf 8036632260609156) (lf 8742243827507272) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8742248285587656) (lf 5780013988191244) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 219457) (lf 8601228238968880) (lf 219457) (lf 219457)))) (node (node (node (lf 6977933276680327) (lf 32263430160) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 62743183) (lf 8950869717981208) (lf 62743183) (lf 62743183)) (node (lf 29659665) (lf 16246155302932) (lf 29659665) (lf 29659665)) (node (lf 64349875) (lf 13488094214158) (lf 64349875) (lf 64349875))) (node (node (lf 4463113) (lf 30089971258) (lf 4463113) (lf 4463113)) (node (lf 8668436978558118) (lf 17066889344054) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 63069) (lf 14526162438192) (lf 63069) (lf 63069)) (node (lf 67499757) (lf 16792290388024) (lf 67499757) (lf 67499757))) (node (node (lf 7612490269928584) (lf 17484854656096) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 8740698681) (lf 17484844941370) (lf 8740698681) (lf 8740698681)) (node (lf 26511909) (lf 17611012184072) (lf 26511909) (lf 26511909)) (node (lf 208143) (lf 6697148158074922) (lf 208143) (lf 208143))) (node (node (lf 118439) (lf 17481623703568) (lf 118439) (lf 118439)) (node (lf 19171849) (lf 8953350598484044) (lf 19171849) (lf 19171849)) (node (lf 29678157) (lf 6203738284902412) (lf 29678157) (lf 29678157)) (node (lf 218455) (lf 34409577532) (lf 218455) (lf 218455))))) (node (node (node (node (lf 75397) (lf 197999) (lf 8390129521055848) (lf 75397)) (node (lf 61164169) (lf 17486992433168) (lf 61164169) (lf 61164169)) (node (lf 105037) (lf 14519709476872) (lf 105037) (lf 105037)) (node (lf 34288819943) (lf 6486037897437196) (lf 34288819943) (lf 34288819943))) (node (node (lf 3938827) (lf 16518886776856) (lf 3938827) (lf 3938827)) (node (lf 29647377) (lf 8456777481874462) (lf 29647377) (lf 29647377)) (node (lf 61017) (lf 15347303339044) (lf 61017) (lf 61017)) (node (lf 33354359) (lf 8315626333429780) (lf 33354359) (lf 33354359))) (node (node (lf 40184453) (lf 15418957792832) (lf 40184453) (lf 40184453)) (node (lf 48590489) (lf 7473267544726582) (lf 48590489) (lf 48590489)) (node (lf 65119) (lf 16246164740152) (lf 65119) (lf 65119)) (node (lf 9024756340341950) (lf 17614509198372) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 81439) (lf 12528165338128) (lf 81439) (lf 81439)) (node (lf 17618139967664) (lf 8951012525644864) (lf 17618139967664) (lf 17618139967664)) (node (lf 61197991) (lf 11425702497288) (lf 61197991) (lf 61197991)) (node (lf 204069) (lf 17623369175082) (lf 204069) (lf 204069)))) (node (node (node (lf 9705989) (lf 201607) (lf 9705989) (lf 9705989)) (node (lf 12867085) (lf 8456776676568088) (lf 12867085) (lf 12867085)) (node (lf 106063) (lf 14521858017292) (lf 106063) (lf 106063)) (node (lf 29679213) (lf 16236615333900) (lf 29679213) (lf 29679213))) (node (node (lf 53811851) (lf 17068644167710) (lf 53811851) (lf 53811851)) (node (lf 63794867) (lf 7261745772531742) (lf 63794867) (lf 63794867)) (node (lf 114327) (lf 15349988228134) (lf 114327) (lf 114327)) (node (lf 16267915833) (lf 16240118650918) (lf 16267915833) (lf 16267915833))) (node (node (lf 40185491) (lf 15420057501768) (lf 40185491) (lf 40185491)) (node (lf 8471209515) (lf 14594320924730) (lf 8471209515) (lf 8471209515)) (node (lf 54887) (lf 67216956) (lf 54887) (lf 54887)) (node (lf 67494625) (lf 8316178236731428) (lf 67494625) (lf 67494625))) (node (node (lf 50676383) (lf 14592978742288) (lf 50676383) (lf 50676383)) (node (lf 5840189336398889988) (lf 8950876160432200) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 32407670473) (lf 13074970474504) (lf 32407670473) (lf 32407670473)) (node (lf 210231) (lf 34405906480) (lf 210231) (lf 210231)))) (node (node (node (lf 3936775) (lf 51147792) (lf 3936775) (lf 3936775)) (node (lf 28592653) (lf 7191376222523416) (lf 28592653) (lf 28592653)) (node (lf 20746769) (lf 34415122444) (lf 20746769) (lf 20746769)) (node (lf 32408720049) (lf 11289068849166) (lf 32408720049) (lf 32408720049))) (node (node (lf 41754247) (lf 17480967322678) (lf 41754247) (lf 41754247)) (node (lf 32797444244) (lf 8459663699918878) (lf 32797444244) (lf 32797444244)) (node (lf 59093717) (lf 16246161070122) (lf 59093717) (lf 59093717)) (node (lf 9024343482937528) (lf 13492681738288) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 9857679021583368) (lf 17070130262094) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50691767) (lf 17069842143290) (lf 50691767) (lf 50691767)) (node (lf 124611) (lf 16386966215788) (lf 124611) (lf 124611)) (node (lf 222127) (lf 11704606938150) (lf 222127) (lf 222127))) (node (node (lf 91811) (lf 14182002491408) (lf 91811) (lf 91811)) (node (lf 5876288089845695494) (lf 7895482965728332) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 29152811) (lf 9776971914252) (lf 29152811) (lf 29152811)) (node (lf 200005) (lf 16241715607602) (lf 200005) (lf 200005)))) (node (node (node (lf 9802355205) (lf 34134096912) (lf 9802355205) (lf 9802355205)) (node (lf 50157199) (lf 7895888303269912) (lf 50157199) (lf 50157199)) (node (lf 43603) (lf 28364587050) (lf 43603) (lf 43603)) (node (lf 125557) (lf 34396993550) (lf 125557) (lf 125557))) (node (node (lf 13380115) (lf 32241649210) (lf 13380115) (lf 13380115)) (node (lf 8668436843023510) (lf 7261199237939254) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 63003) (lf 16247773255728) (lf 63003) (lf 63003)) (node (lf 67237108) (lf 31717382204) (lf 67237108) (lf 67237108))) (node (node (lf 8140299) (lf 17487002139760) (lf 8140299) (lf 8140299)) (node (lf 11263474171670576) (lf 7261750335934528) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 61196965) (lf 17611280620552) (lf 61196965) (lf 61196965)) (node (lf 206101) (lf 8597104265027626) (lf 206101) (lf 206101))) (node (node (lf 48057991) (lf 16520084232208) (lf 48057991) (lf 48057991)) (node (lf 29178038921) (lf 8740320487450702) (lf 29178038921) (lf 29178038921)) (node (lf 62248653) (lf 6907425731921932) (lf 62248653) (lf 62248653)) (node (lf 211297) (lf 34411153468) (lf 211297) (lf 211297))))) (node (node (node (node (lf 75399) (lf 199029) (lf 75399) (lf 75399)) (node (lf 12668049639560) (lf 7047752515075096) (lf 12668049639560) (lf 12668049639560)) (node (lf 20220429) (lf 14523467587592) (lf 20220429) (lf 20220429)) (node (lf 66970351) (lf 8174887770284044) (lf 66970351) (lf 66970351))) (node (node (lf 40704651) (lf 13424767036446) (lf 40704651) (lf 40704651)) (node (lf 123569) (lf 13765120652318) (lf 123569) (lf 123569)) (node (lf 60951) (lf 28362962980) (lf 60951) (lf 60951)) (node (lf 65400563) (lf 34398566420) (lf 65400563) (lf 65400563))) (node (node (lf 76421) (lf 17068242825280) (lf 76421) (lf 76421)) (node (lf 50688665) (lf 7895892329801782) (lf 50688665) (lf 50688665)) (node (lf 130783) (lf 28369779772) (lf 130783) (lf 130783)) (node (lf 67501817) (lf 6696735035905060) (lf 67501817) (lf 67501817))) (node (node (lf 10069198377856014) (lf 14039999593488) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17618138390688) (lf 8951424842508352) (lf 17618138390688) (lf 17618138390688)) (node (lf 8671741968485542) (lf 8315212405953544) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 200999) (lf 12255704933424) (lf 200999) (lf 200999)))) (node (node (node (lf 18106885) (lf 213375) (lf 18106885) (lf 18106885)) (node (lf 28595749) (lf 14039194301464) (lf 28595749) (lf 28595749)) (node (lf 32132404879) (lf 15347297047564) (lf 32132404879) (lf 32132404879)) (node (lf 29679153) (lf 8316587332369420) (lf 29679153) (lf 29679153))) (node (node (lf 4165213707) (lf 13426115510326) (lf 4165213707) (lf 4165213707)) (node (lf 64320179) (lf 8739489411272734) (lf 64320179) (lf 64320179)) (node (lf 8670640303869078) (lf 34415135782) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6777679273082794040) (lf 12667242704938) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 41758355) (lf 17069324955720) (lf 41758355) (lf 41758355)) (node (lf 17070651) (lf 17480549957690) (lf 17070651) (lf 17070651)) (node (lf 118501) (lf 16246166313022) (lf 118501) (lf 118501)) (node (lf 34559353537) (lf 16239836559396) (lf 34559353537) (lf 34559353537))) (node (node (lf 50676377) (lf 17479207775248) (lf 50676377) (lf 50676377)) (node (lf 27567426181) (lf 8739907365280840) (lf 27567426181) (lf 27567426181)) (node (lf 61198025) (lf 16373517940744) (lf 61198025) (lf 61198025)) (node (lf 201017) (lf 17617733581872) (lf 201017) (lf 201017)))) (node (node (node (lf 37556871) (lf 27423184912) (lf 37556871) (lf 37556871)) (node (lf 50160299) (lf 8458013627158552) (lf 50160299) (lf 50160299)) (node (lf 25467465) (lf 15349981936654) (lf 25467465) (lf 25467465)) (node (lf 16593399697584) (lf 11701385712654) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 14177456166022) (lf 26886311994) (lf 14177456166022) (lf 14177456166022)) (node (lf 8470687271) (lf 8953344424468510) (lf 8470687271) (lf 8470687271)) (node (lf 59093705) (lf 34418283562) (lf 59093705) (lf 59093705)) (node (lf 33355371) (lf 16791216646192) (lf 33355371) (lf 33355371))) (node (node (lf 24872563349) (lf 16521179750484) (lf 24872563349) (lf 24872563349)) (node (lf 66945727) (lf 16520352668730) (lf 66945727) (lf 66945727)) (node (lf 30724709) (lf 34423815796) (lf 30724709) (lf 30724709)) (node (lf 206089) (lf 13078997006374) (lf 206089) (lf 206089))) (node (node (lf 117413) (lf 17068231524368) (lf 117413) (lf 117413)) (node (lf 60661447) (lf 7895895282591820) (lf 60661447) (lf 60661447)) (node (lf 62248619) (lf 6202638773266444) (lf 62248619) (lf 62248619)) (node (lf 209221) (lf 13493731358776) (lf 209221) (lf 209221)))) (node (node (node (lf 9293625257364484) (lf 12528862129176) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 62750375) (lf 8459662894612504) (lf 62750375) (lf 62750375)) (node (lf 108179) (lf 28368257080) (lf 108179) (lf 108179)) (node (lf 25579782195284) (lf 17624972453902) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 47003283) (lf 34134096954) (lf 47003283) (lf 47003283)) (node (lf 16255315481) (lf 8738942876680246) (lf 16255315481) (lf 16255315481)) (node (lf 108235) (lf 34418286640) (lf 108235) (lf 108235)) (node (lf 130687) (lf 15968461967422) (lf 130687) (lf 130687))) (node (node (lf 79499) (lf 10878086295568) (lf 79499) (lf 79499)) (node (lf 21998972989488) (lf 8739493974675520) (lf 21998972989488) (lf 21998972989488)) (node (lf 64342725) (lf 21510518792) (lf 64342725) (lf 64342725)) (node (lf 213273) (lf 17616926699562) (lf 213273) (lf 213273))) (node (node (lf 48582309) (lf 15420836846608) (lf 48582309) (lf 48582309)) (node (lf 15969948371080) (lf 8742244632813646) (lf 15969948371080) (lf 15969948371080)) (node (lf 62245581) (lf 17614234470412) (lf 62245581) (lf 62245581)) (node (lf 220075) (lf 16386939738172) (lf 220075) (lf 220075))))) (node (node (node (node (lf 83595) (lf 203659) (lf 83595) (lf 83595)) (node (lf 15967660887176) (lf 8455127409114136) (lf 15967660887176) (lf 15967660887176)) (node (lf 27567950477) (lf 29966235656) (lf 27567950477) (lf 27567950477)) (node (lf 62772943) (lf 17615845089292) (lf 62772943) (lf 62772943))) (node (node (lf 44899979) (lf 13770109259806) (lf 44899979) (lf 44899979)) (node (lf 7933290003) (lf 16513910207518) (lf 7933290003) (lf 7933290003)) (node (lf 111303) (lf 16246159497252) (lf 111303) (lf 111303)) (node (lf 66973427) (lf 12666437398564) (lf 66973427) (lf 66973427))) (node (node (lf 77335) (lf 14045667956808) (lf 77335) (lf 77335)) (node (lf 65368729) (lf 8459666921144374) (lf 65368729) (lf 65368729)) (node (lf 34553049761) (lf 31703737916) (lf 34553049761) (lf 34553049761)) (node (lf 34560930545) (lf 17615046071332) (lf 34560930545) (lf 34560930545))) (node (node (lf 25677872783) (lf 16513910193168) (lf 25677872783) (lf 25677872783)) (node (lf 102083) (lf 8742242753765440) (lf 102083) (lf 102083)) (node (lf 16267921993) (lf 8174887233413128) (lf 16267921993) (lf 16267921993)) (node (lf 208167) (lf 8316179847344176) (lf 208167) (lf 208167)))) (node (node (node (lf 51712645) (lf 21917347856) (lf 51712645) (lf 51712645)) (node (lf 16015909) (lf 17062862812184) (lf 16015909) (lf 16015909)) (node (lf 16385086164110) (lf 15348102357004) (lf 16385086164110) (lf 16385086164110)) (node (lf 29676081) (lf 17623898183692) (lf 29676081) (lf 29676081))) (node (node (lf 9501844199707654) (lf 14180660315702) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 48581269) (lf 7895339352758302) (lf 48581269) (lf 48581269)) (node (lf 31765077) (lf 14524550246442) (lf 31765077) (lf 31765077)) (node (lf 33485089465) (lf 16240655521834) (lf 33485089465) (lf 33485089465))) (node (node (lf 48049799) (lf 14595952257100) (lf 48049799) (lf 48049799)) (node (lf 17062723131) (lf 15420031537210) (lf 17062723131) (lf 17062723131)) (node (lf 117411) (lf 15971289976900) (lf 117411) (lf 117411)) (node (lf 197891) (lf 8316590553594916) (lf 197891) (lf 197891))) (node (node (lf 15418974878872) (lf 27669328912) (lf 15418974878872) (lf 15418974878872)) (node (lf 28642216581) (lf 8740319682144328) (lf 28642216581) (lf 28642216581)) (node (lf 33483510473) (lf 8175849306094600) (lf 33483510473) (lf 33483510473)) (node (lf 219451) (lf 8319478382252080) (lf 219451) (lf 219451)))) (node (node (node (lf 39657095) (lf 28505319440) (lf 39657095) (lf 39657095)) (node (lf 46485135) (lf 7473126079240216) (lf 46485135) (lf 46485135)) (node (lf 25467409) (lf 28358768660) (lf 25467409) (lf 25467409)) (node (lf 30729779) (lf 8315625528123406) (lf 30729779) (lf 30729779))) (node (node (lf 6581132809) (lf 27691621434) (lf 6581132809) (lf 6581132809)) (node (lf 25683650215) (lf 14180660311094) (lf 25683650215) (lf 25683650215)) (node (lf 56988313) (lf 28366108720) (lf 56988313) (lf 56988313)) (node (lf 128747) (lf 24738035768) (lf 128747) (lf 128747))) (node (node (lf 6484940155332744) (lf 17483252431956) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 34275683999) (lf 16521157978170) (lf 34275683999) (lf 34275683999)) (node (lf 28625477) (lf 6483563459385352) (lf 28625477) (lf 28625477)) (node (lf 203021) (lf 17617730960422) (lf 203021) (lf 203021))) (node (node (lf 20217226609670) (lf 14595394670608) (lf 20217226609670) (lf 20217226609670)) (node (lf 102985) (lf 8459669873934412) (lf 102985) (lf 102985)) (node (lf 65918635) (lf 12116139466764) (lf 65918635) (lf 65918635)) (node (lf 211285) (lf 17623372845112) (lf 211285) (lf 211285)))) (node (node (node (lf 27017941639) (lf 13765812719640) (lf 27017941639) (lf 27017941639)) (node (lf 16380783056038) (lf 8953343619162136) (lf 16380783056038) (lf 16380783056038)) (node (lf 6128138514200037396) (lf 29980442686) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65399525) (lf 16239310198804) (lf 65399525) (lf 65399525))) (node (node (lf 18969802318852) (lf 14044585826368) (lf 18969802318852) (lf 18969802318852)) (node (lf 21456597838872) (lf 7895067696074806) (lf 21456597838872) (lf 21456597838872)) (node (lf 104091) (lf 16246163167282) (lf 104091) (lf 104091)) (node (lf 13449173378055230) (lf 34411200580) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 42284685) (lf 13764315328528) (lf 42284685) (lf 42284685)) (node (lf 25954181793) (lf 7895343916161088) (lf 25954181793) (lf 25954181793)) (node (lf 29151847) (lf 34401751048) (lf 29151847) (lf 29151847)) (node (lf 210207) (lf 16240641865770) (lf 210207) (lf 210207))) (node (node (lf 46485129) (lf 15421642156048) (lf 46485129) (lf 46485129)) (node (lf 104011) (lf 8741145926484052) (lf 104011) (lf 104011)) (node (lf 17075330663) (lf 11701117277196) (lf 17075330663) (lf 17075330663)) (node (lf 207203) (lf 34423760956) (lf 207203) (lf 207203)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 207209) (lf 17623374417982) (lf 4650039322884967428)) (node (lf 61170341) (lf 17072526508048) (lf 61170341) (lf 61170341)) (node (lf 61710027) (lf 8953353282838624) (lf 61710027) (lf 61710027)) (node (lf 12886153900117070) (lf 8385581687526412) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 52769417) (lf 16513104889368) (lf 52769417) (lf 52769417)) (node (lf 90673) (lf 7190140077239326) (lf 90673) (lf 90673)) (node (lf 14872050501780) (lf 31999213678) (lf 14872050501780) (lf 14872050501780)) (node (lf 125669) (lf 8315214016566292) (lf 125669) (lf 125669))) (node (node (lf 40184467) (lf 14594751899712) (lf 40184467) (lf 40184467)) (node (lf 50688695) (lf 7895342573983798) (lf 50688695) (lf 50688695)) (node (lf 24422989) (lf 15349992946744) (lf 24422989) (lf 24422989)) (node (lf 34560929519) (lf 34422210670) (lf 34560929519) (lf 34560929519))) (node (node (lf 42022028) (lf 16513104883728) (lf 42022028) (lf 42022028)) (node (lf 34544644769) (lf 7895481355115584) (lf 34544644769) (lf 34544644769)) (node (lf 62771943) (lf 8174062599686152) (lf 62771943) (lf 62771943)) (node (lf 198949) (lf 17617732009002) (lf 198949) (lf 198949)))) (node (node (node (lf 5509637) (lf 219513) (lf 5509637) (lf 5509637)) (node (lf 31451858058) (lf 7260508016634904) (lf 31451858058) (lf 31451858058)) (node (lf 31729226892) (lf 16795907975176) (lf 31729226892) (lf 31729226892)) (node (lf 8953355324476622) (lf 13075507345420) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 4463115) (lf 16514593382430) (lf 4463115) (lf 4463115)) (node (lf 10774259140674578) (lf 8457464676646942) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108183) (lf 14523475451942) (lf 108183) (lf 108183)) (node (lf 8953906156129462) (lf 11704633152550) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 8138247) (lf 15420031537187) (lf 8138247) (lf 8138247)) (node (lf 8471737907) (lf 13769684058170) (lf 8471737907) (lf 8471737907)) (node (lf 52837) (lf 32002333756) (lf 52837) (lf 52837)) (node (lf 67498737) (lf 17615851380772) (lf 67498737) (lf 67498737))) (node (node (lf 7824008820894862) (lf 13768341875728) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 11428727301) (lf 7895344989902920) (lf 11428727301) (lf 11428727301)) (node (lf 12674635349150792) (lf 6908799584595976) (lf 12674635349150792) (lf 12674635349150792)) (node (lf 207153) (lf 16241447172144) (lf 207153) (lf 207153)))) (node (node (node (lf 51718789) (lf 26220194832) (lf 51718789) (lf 51718789)) (node (lf 28598797) (lf 7894513913724952) (lf 28598797) (lf 28598797)) (node (lf 20748817) (lf 14525347691532) (lf 20748817) (lf 20748817)) (node (lf 32409244337) (lf 15964430716942) (lf 32409244337) (lf 32409244337))) (node (node (lf 41754251) (lf 15419383005238) (lf 41754251) (lf 41754251)) (node (lf 32797451428) (lf 7895889108576286) (lf 32797451428) (lf 32797451428)) (node (lf 31765065) (lf 15349989276714) (lf 31765065) (lf 31765065)) (node (lf 9024343486091448) (lf 12668048011312) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 9857674860046344) (lf 14596229081166) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17062196791) (lf 14595931543610) (lf 17062196791) (lf 17062196791)) (node (lf 124651) (lf 16798746208360) (lf 124651) (lf 124651)) (node (lf 207763) (lf 8390120394250276) (lf 207763) (lf 207763))) (node (node (lf 84643) (lf 34124362768) (lf 84643) (lf 84643)) (node (lf 8036632797480068) (lf 8953350061613128) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120427) (lf 5991120222297100) (lf 120427) (lf 120427)) (node (lf 220481) (lf 17623907620912) (lf 220481) (lf 220481)))) (node (node (node (lf 70153) (lf 33328787472) (lf 70153) (lf 70153)) (node (lf 50157223) (lf 7895475986406424) (lf 50157223) (lf 50157223)) (node (lf 29671953) (lf 34415126548) (lf 29671953) (lf 29671953)) (node (lf 64874163) (lf 15962004813838) (lf 64874163) (lf 64874163))) (node (node (lf 12853773) (lf 30115938362) (lf 12853773) (lf 12853773)) (node (lf 8668436978558102) (lf 17479207777334) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 47643) (lf 15971284734000) (lf 47643) (lf 47643)) (node (lf 65923821) (lf 25543343164) (lf 65923821) (lf 65923821))) (node (node (lf 7612490269927560) (lf 17484863044704) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 8740698673) (lf 17074673999930) (lf 8740698673) (lf 8740698673)) (node (lf 62247653) (lf 11014210853896) (lf 62247653) (lf 62247653)) (node (lf 198933) (lf 6908254392180778) (lf 198933) (lf 198933))) (node (node (lf 48057991) (lf 14183613110288) (lf 48057991) (lf 48057991)) (node (lf 14112033289) (lf 8953900354302028) (lf 14112033289) (lf 14112033289)) (node (lf 12814822679300172) (lf 6485213263710220) (lf 12814822679300172) (lf 12814822679300172)) (node (lf 212315) (lf 15969252575292) (lf 212315) (lf 212315))))) (node (node (node (node (lf 83589) (lf 201071) (lf 17624190737512) (lf 83589)) (node (lf 48587401) (lf 17488066179088) (lf 48587401) (lf 48587401)) (node (lf 20223557) (lf 28361953288) (lf 20223557) (lf 20223557)) (node (lf 32409243343) (lf 12113434140684) (lf 32409243343) (lf 32409243343))) (node (node (lf 11278859) (lf 17068642594840) (lf 11278859) (lf 11278859)) (node (lf 15183667729) (lf 8738252460682270) (lf 15183667729) (lf 15183667729)) (node (lf 45591) (lf 14523474927652) (lf 45591) (lf 45591)) (node (lf 31780407) (lf 17615847186452) (lf 31780407) (lf 31780407))) (node (node (lf 78485) (lf 15419385626688) (lf 78485) (lf 78485)) (node (lf 65368759) (lf 7895480012938294) (lf 65368759) (lf 65368759)) (node (lf 48671) (lf 16795920558136) (lf 48671) (lf 48671)) (node (lf 9024756338244798) (lf 6204153822991396) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 10069194215795726) (lf 21221620752) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17618139967648) (lf 7895893671979072) (lf 17618139967648) (lf 17618139967648)) (node (lf 64872167) (lf 6204150064894984) (lf 64872167) (lf 64872167)) (node (lf 207141) (lf 8390121199556650) (lf 207141) (lf 207141)))) (node (node (node (lf 18094597) (lf 213919) (lf 18094597) (lf 18094597)) (node (lf 28598827) (lf 8738251655375896) (lf 28598827) (lf 28598827)) (node (lf 20745743) (lf 15346491738124) (lf 20745743) (lf 20745743)) (node (lf 15195757105) (lf 16374054811660) (lf 15195757105) (lf 15195757105))) (node (node (lf 53811845) (lf 17480961031198) (lf 53811845) (lf 53811845)) (node (lf 63792787) (lf 7472852006637598) (lf 63792787) (lf 63792787)) (node (lf 126663) (lf 15971282112550) (lf 126663) (lf 126663)) (node (lf 13237654830239832) (lf 34403336230) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 41759383) (lf 16519560749128) (lf 41759383) (lf 41759383)) (node (lf 5660817894048293914) (lf 15418957791290) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 58983) (lf 67157564) (lf 58983) (lf 58983)) (node (lf 67494593) (lf 13078728570916) (lf 67494593) (lf 67494593))) (node (node (lf 59064991) (lf 15417615608848) (lf 59064991) (lf 59064991)) (node (lf 5840189336935760900) (lf 7473269960645704) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 63296231) (lf 13487288907784) (lf 63296231) (lf 63296231)) (node (lf 214327) (lf 8175854674803760) (lf 214327) (lf 214327)))) (node (node (node (lf 10228231) (lf 25812566032) (lf 10228231) (lf 10228231)) (node (lf 28604941) (lf 7261744967225368) (lf 28604941) (lf 28604941)) (node (lf 29672015) (lf 14522663851022) (lf 29672015) (lf 29672015)) (node (lf 34557254321) (lf 8314800894396430) (lf 34557254321) (lf 34557254321))) (node (node (lf 27824823943) (lf 25812566074) (lf 27824823943) (lf 27824823943)) (node (lf 93751) (lf 8741138678726686) (lf 93751) (lf 93751)) (node (lf 56994505) (lf 16383600024618) (lf 56994505) (lf 56994505)) (node (lf 9024343214502072) (lf 15966582919216) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 21649239701) (lf 17482429013027) (lf 21649239701) (lf 21649239701)) (node (lf 25954184863) (lf 17482160576570) (lf 25954184863) (lf 25954184863)) (node (lf 100003) (lf 34421712492) (lf 100003) (lf 100003)) (node (lf 198921) (lf 17615046595622) (lf 198921) (lf 198921))) (node (node (lf 84517) (lf 14594320924688) (lf 84517) (lf 84517)) (node (lf 54366919) (lf 8458432923343948) (lf 54366919) (lf 54366919)) (node (lf 62773995) (lf 8313288797461516) (lf 62773995) (lf 62773995)) (node (lf 202053) (lf 34406430770) (lf 202053) (lf 202053)))) (node (node (node (lf 9804456457) (lf 34124367376) (lf 9804456457) (lf 9804456457)) (node (lf 62750379) (lf 8458838260885528) (lf 62750379) (lf 62750379)) (node (lf 109267) (lf 29975199786) (lf 109267) (lf 109267)) (node (lf 16271074901) (lf 17617724668942) (lf 16271074901) (lf 16271074901))) (node (node (lf 39660179) (lf 32263430202) (lf 39660179) (lf 39660179)) (node (lf 94777) (lf 7472305472045110) (lf 94777) (lf 94777)) (node (lf 6237280849675981850) (lf 16383601597488) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 67237100) (lf 31985818684) (lf 67237100) (lf 67237100))) (node (node (lf 15482395) (lf 17487010528368) (lf 15482395) (lf 15482395)) (node (lf 11263474171670576) (lf 7472856570040384) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 64346853) (lf 10188751906824) (lf 64346853) (lf 64346853)) (node (lf 208149) (lf 17615852953642) (lf 208149) (lf 208149))) (node (node (lf 60649127) (lf 17069842143248) (lf 60649127) (lf 60649127)) (node (lf 31325522569) (lf 8951426721556558) (lf 31325522569) (lf 31325522569)) (node (lf 63298277) (lf 8174063136557068) (lf 63298277) (lf 63298277)) (node (lf 213345) (lf 16248963387452) (lf 213345) (lf 213345))))) (node (node (node (node (lf 83591) (lf 200053) (lf 83591) (lf 83591)) (node (lf 15967660887204) (lf 7188490004479000) (lf 15967660887204) (lf 15967660887204)) (node (lf 28613133) (lf 15348101308424) (lf 28613133) (lf 28613133)) (node (lf 63299279) (lf 8315625259687948) (lf 63299279) (lf 63299279))) (node (node (lf 44898955) (lf 26213905438) (lf 44898955) (lf 44898955)) (node (lf 63275697) (lf 14039999607838) (lf 63275697) (lf 63275697)) (node (lf 6165082517612825622) (lf 29973575716) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66974455) (lf 17617726241812) (lf 66974455) (lf 66974455))) (node (node (lf 55913093) (lf 17068653080640) (lf 55913093) (lf 55913093)) (node (lf 65372857) (lf 8458842287417398) (lf 65372857) (lf 65372857)) (node (lf 114335) (lf 29980392508) (lf 114335) (lf 114335)) (node (lf 67501809) (lf 8174478674646052) (lf 67501809) (lf 67501809))) (node (node (lf 5155429569463331854) (lf 14177439071248) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 35395) (lf 8459668263321664) (lf 35395) (lf 35395)) (node (lf 119401) (lf 17615038731272) (lf 119401) (lf 119401)) (node (lf 202023) (lf 17616122962992) (lf 202023) (lf 202023)))) (node (node (node (lf 37032581) (lf 215423) (lf 37032581) (lf 37032581)) (node (lf 16012813) (lf 14588952212504) (lf 16012813) (lf 16012813)) (node (lf 16385086166214) (lf 12113440169996) (lf 16385086166214) (lf 16385086166214)) (node (lf 29678185) (lf 8316999649232908) (lf 29678185) (lf 29678185))) (node (node (lf 4165213703) (lf 13768365740086) (lf 4165213703) (lf 4165213703)) (node (lf 47008405) (lf 8950595645378590) (lf 47008405) (lf 47008405)) (node (lf 111193) (lf 14523476500522) (lf 111193) (lf 111193)) (node (lf 13237654827085880) (lf 22858987562) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 48049811) (lf 17481633430600) (lf 48049811) (lf 48049811)) (node (lf 97855) (lf 14045636759610) (lf 97855) (lf 97855)) (node (lf 120549) (lf 16247776925758) (lf 120549) (lf 120549)) (node (lf 34559345345) (lf 16377276037156) (lf 34559345345) (lf 34559345345))) (node (node (lf 59064985) (lf 25786610704) (lf 59064985) (lf 59064985)) (node (lf 30791799493) (lf 8951013599386696) (lf 30791799493) (lf 30791799493)) (node (lf 33483510501) (lf 16785836374024) (lf 33483510501) (lf 33483510501)) (node (lf 205113) (lf 8176266991667248) (lf 205113) (lf 205113)))) (node (node (node (lf 39654023) (lf 27431573520) (lf 39654023) (lf 39654023)) (node (lf 46487183) (lf 8739488605966360) (lf 46487183) (lf 46487183)) (node (lf 29661769) (lf 14522128550932) (lf 29661769) (lf 29661769)) (node (lf 17624595028144) (lf 8315213211259918) (lf 17624595028144) (lf 17624595028144))) (node (node (lf 2285640201) (lf 26862454330) (lf 2285640201) (lf 2285640201)) (node (lf 5588619561984091158) (lf 13218583966774) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65389273) (lf 14523746509872) (lf 65389273) (lf 65389273)) (node (lf 33355323) (lf 34405957680) (lf 33355323) (lf 33355323))) (node (node (lf 24872563337) (lf 17070927179860) (lf 24872563337) (lf 24872563337)) (node (lf 34276212383) (lf 17070110579770) (lf 34276212383) (lf 34276212383)) (node (lf 27576901) (lf 5005819820644360) (lf 27576901) (lf 27576901)) (node (lf 208137) (lf 16240104994854) (lf 208137) (lf 208137))) (node (node (lf 85543) (lf 17480549957648) (lf 85543) (lf 85543)) (node (lf 54365831) (lf 8458845240207436) (lf 54365831) (lf 54365831)) (node (lf 65920747) (lf 10189288777740) (lf 65920747) (lf 65920747)) (node (lf 201031) (lf 16242520913976) (lf 201031) (lf 201031)))) (node (node (node (lf 9293625259201030) (lf 13424765463576) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 62738063) (lf 8741137873420312) (lf 62738063) (lf 62738063)) (node (lf 109141) (lf 29978869816) (lf 109141) (lf 109141)) (node (lf 65399539) (lf 11703824700436) (lf 65399539) (lf 65399539))) (node (node (lf 7400970914441363) (lf 34142485562) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16257413657) (lf 8950049110786102) (lf 16257413657) (lf 16257413657)) (node (lf 128723) (lf 14524552343602) (lf 128723) (lf 128723)) (node (lf 13449173917031518) (lf 16243339876414) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 41760403) (lf 12527360028688) (lf 41760403) (lf 41760403)) (node (lf 21998972465200) (lf 8950600208781376) (lf 21998972465200) (lf 21998972465200)) (node (lf 64342693) (lf 13490527963144) (lf 64342693) (lf 64342693)) (node (lf 214297) (lf 13079533877290) (lf 214297) (lf 214297))) (node (node (lf 43862665) (lf 16520352668688) (lf 43862665) (lf 43862665)) (node (lf 8177644761352328) (lf 8953350866919502) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16524545476812) (lf 11426239368204) (lf 16524545476812) (lf 16524545476812)) (node (lf 221537) (lf 16799258171452) (lf 221537) (lf 221537))))) (node (node (node (node (lf 99979) (lf 211321) (lf 99979) (lf 99979)) (node (lf 15967660886152) (lf 8947708622027800) (lf 15967660886152) (lf 15967660886152)) (node (lf 31863445133) (lf 15349980363784) (lf 31863445133) (lf 31863445133)) (node (lf 34288291535) (lf 17616113525772) (lf 34288291535) (lf 34288291535))) (node (node (lf 53288587) (lf 14182426123294) (lf 53288587) (lf 53288587)) (node (lf 15450533427) (lf 17475986551838) (lf 15450533427) (lf 15450533427)) (node (lf 126681) (lf 16247770109988) (lf 126681) (lf 126681)) (node (lf 64874167) (lf 22053681188) (lf 64874167) (lf 64874167))) (node (node (lf 8139287) (lf 14183098522696) (lf 8139287) (lf 8139287)) (node (lf 50688665) (lf 8741141899952182) (lf 50688665) (lf 50688665)) (node (lf 34418834648) (lf 31730751548) (lf 34418834648) (lf 34418834648)) (node (lf 34560930497) (lf 12116655366180) (lf 34560930497) (lf 34560930497))) (node (node (lf 25677344399) (lf 17063668104208) (lf 25677344399) (lf 25677344399)) (node (lf 104131) (lf 8953348987871296) (lf 104131) (lf 104131)) (node (lf 16270021193) (lf 8315624722817032) (lf 16270021193) (lf 16270021193)) (node (lf 199979) (lf 17616928272432) (lf 199979) (lf 199979)))) (node (node (node (lf 39131781) (lf 26212315152) (lf 39131781) (lf 39131781)) (node (lf 12864013) (lf 17475181245464) (lf 12864013) (lf 12864013)) (node (lf 8389164117101710) (lf 14523737072652) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409246441) (lf 17624971929612) (lf 32409246441) (lf 32409246441))) (node (node (lf 9505142734590982) (lf 14182432414774) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 64320165) (lf 8458289310373918) (lf 64320165) (lf 64320165)) (node (lf 23374361) (lf 15349183967274) (lf 23374361) (lf 23374361)) (node (lf 34559355625) (lf 16378094476330) (lf 34559355625) (lf 34559355625))) (node (node (lf 6414433838244998) (lf 14595960645708) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8740695583) (lf 16519547359290) (lf 8740695583) (lf 8740695583)) (node (lf 120551) (lf 16246167885892) (lf 120551) (lf 120551)) (node (lf 199939) (lf 17617730436132) (lf 199939) (lf 199939))) (node (node (lf 18979) (lf 28476208144) (lf 18979) (lf 18979)) (node (lf 8036632798268098) (lf 8459669337063496) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 65397481) (lf 17617723096072) (lf 65397481) (lf 65397481)) (node (lf 209815) (lf 8389847126954032) (lf 209815) (lf 209815)))) (node (node (node (lf 43851399) (lf 30107549712) (lf 43851399) (lf 43851399)) (node (lf 62743207) (lf 7895338547451928) (lf 62743207) (lf 62743207)) (node (lf 29661713) (lf 15349983509524) (lf 29661713) (lf 29661713)) (node (lf 31254067) (lf 17615845613582) (lf 31254067) (lf 31254067))) (node (node (lf 4464137) (lf 27700010042) (lf 4464137) (lf 4464137)) (node (lf 25683650199) (lf 14592978744374) (lf 25683650199) (lf 25683650199)) (node (lf 65385113) (lf 29976721456) (lf 65385113) (lf 65385113)) (node (lf 66975475) (lf 13081438616632) (lf 66975475) (lf 66975475))) (node (node (lf 7610840062175368) (lf 16522781974624) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 66944671) (lf 17483234322490) (lf 66944671) (lf 66944671)) (node (lf 28625445) (lf 9638996088840) (lf 28625445) (lf 28625445)) (node (lf 197903) (lf 17623368126502) (lf 197903) (lf 197903))) (node (node (lf 10351222038742022) (lf 15420031537168) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 27562567) (lf 8741144852742220) (lf 27562567) (lf 27562567)) (node (lf 61707947) (lf 21511567372) (lf 61707947) (lf 61707947)) (node (lf 212309) (lf 17624983463992) (lf 212309) (lf 212309)))) (node (node (node (lf 52761223) (lf 13770107686936) (lf 52761223) (lf 52761223)) (node (lf 16378902432910) (lf 8953893374980120) (lf 16378902432910) (lf 16378902432910)) (node (lf 6128983214411523092) (lf 28371402820) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65399509) (lf 5992633124538388) (lf 65399509) (lf 65399509))) (node (node (lf 9716662359303172) (lf 14044996081728) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 50688695) (lf 8458017653690422) (lf 50688695) (lf 50688695)) (node (lf 128667) (lf 16795918985266) (lf 128667) (lf 128667)) (node (lf 6885977045520137278) (lf 16248977021032) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 40708749) (lf 14039194284048) (lf 40708749) (lf 40708749)) (node (lf 34544647857) (lf 8458293873776704) (lf 34544647857) (lf 34544647857)) (node (lf 27577927) (lf 5992631513925640) (lf 27577927) (lf 27577927)) (node (lf 213279) (lf 16378081343530) (lf 213279) (lf 213279))) (node (node (lf 61170343) (lf 16521157978128) (lf 61170343) (lf 61170343)) (node (lf 20748875) (lf 8952252160589908) (lf 20748875) (lf 20748875)) (node (lf 17075330639) (lf 6696731814679564) (lf 17075330639) (lf 17075330639)) (node (lf 209251) (lf 8176268870715454) (lf 209251) (lf 209251)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5783118c0c5fe1c745cb0a48ef235945c71718966172605781583218aecd4628a8e368ae62ff34489118bec9b28a1c266181a2858bdcd1a19ea1d98bcc3228bbe1a21ba62eb2868d1a19e8dae1478df28b9e19e1b962e32d490418b7c8de83b4f774178f758b6c8da1d188f58b5c06e0584f5b4198f59887c2e228b825e26ca02a82b8a461bd830e88783098b4cc368b162cf16083098b2e1fe40f4fc34198fc224b62c734e8d422a862c32b78bed8afc9da8784f932378222269891128fca2226a8a3d3becefa336906640f8d653e3cf923e361f33b9a1f20a462bb36c8e198adc0de0a662b33448dd98abc62a0ae62ab18a87298a9ca123478dae1a38df28808a358a8ce62291629f38c8a458a6c98e2cf8d6d8a4ca220d7a291885c2e2885629780880458a4c2761aca0298a3c69a1c762372d5a2368a2cdb6376628708782c18a0cd3636462372db8aa22f48dba3754fe73e08f8a4198fea3be8fe688d8321877e1de08f8fee0c88f0b3e48f093d7d04a3d7627f3f8a27b4128eed89dcd3234a8aa1085c21601161a7869832189ccf823e290663fa8efa3f983222738a35875c682875a1f5867e19e418626f309886d89aca2a1ab834627f8e19886e21a3be62672398dbe33562633c1a20a1b9625f2378911896c7622425dbf0948fbd765ddbe1b59d95895c8de24262533fa8fe5893c222244624b1828d91891cb9e31fa17d890e05e0a4623f08f8fbd88eca2a1af8e1988dc91e28d623330d8c422a8622f30a8e1588ace3a34b8a2a33b8cfa36ca2293baca06236823e2628a1e3ba622b385a2273048c1a2a8622326f82c1887c2ca04980aa87461bf286a1bd886d0663f6621728b869e09d834586fca363f690663be906286f621326fa1b5883e02e1b88fe6882cfea3e261ab288836e86a620726d8b7a3664e6f28889ae39b62033f6a1ff419906187ecbe637761f72868d261a08df187cc1f20c261ef3f6a02d87ac21e0c261e70888309878ca1a349869637c4e6f0dc8e6d877c98a28d61db37ca1d741890663e086e1874c21a0828045873ca2286a61cb2888a45871c79e1fc4fbf28786760b783213bac8fe3ef905e3bf8eea0c781be0a34e6f39b8a45870c8da25c88fe823a02d86fc32224a8df186ac9ae86a61bb2c38e1586dc2660b061b333b8cfa2a861af3fa8f0586ace5229161a71b8a1a33bea19f4198f81866c26635185cd865c67e1799dbd838ca228386193267890d863c762243618b17b89960a64f270398f264158e9d861cd463864ef34138fea3bc617f2b38bed0e8c39685f437f0df83a1860c07e011617f04b844d0edc5aa2c183b585ec142280617702e896982cc93a24fa0b185cced64088f1985bcd3685ac9b62e18d950edc37e0ed4fa73f58fa5859cf2e3c3616320f8a01857c7a21fc615b20e8a01855cb022d261531e98045853c72e23c8759367c99e25a4d8f363893e367500b3d2903a4024eb74168eb539ece7a003614b0e085a61524e7f39f800d842c12e84261471cf8a01850cc662d0613f2ee8a0184ed02e4169005847e11e148478f1cd88421e361371cb8ac223c875d84cc8362804f534158f513bdc29a3a6ce9a3bd503727d884d3a3cce60808e8e40d612f030896984ac7361e361271cb875e40ccce63ffcfa240890313cbd0563c94e833a08f2d3a5ca663a58ffd848cba22e98a01847cf264158f450f8caa201183e22a88046352a11b09e85d53cfd05a3cf45470768545845c7360248af21e161133848e75843c7360248af21e2610b2ea844d3b6c3820ed4e8f3a38ed9841cbaa2fb61033ca8f574168f5583fc94217560fb202884d83dc9ba1fc60f3825831183bc99e24460eb3ae8f9f40e8f9d3c5d03a3c560e72ef814611360e32668a41837c38602883b9836d0663be60d7837a0da83588ae22093ed837e0de83593c222293b5837e0de5d4888e5d960df22f88a65d160db23288b2226979d835d3ce4f688964ec60d30278b020ee60cf24d89320ba814628060cb0dca0c71898729830caa23078bed82fcd1a35ba0bb1baa0b7411904a3e160b32888a3a38589f621b6077288a07582bc2e20d060ab289a06d784c3820df8386784588f623989225a60a78288c4d813e04e0d487f70bc80451fac7f624e87e9828cbb22eb8a01827c80e2808bae21f609b26e82c5825c2e60ba8045824c9ba0b2608f3f78b534178fbd2d3cb522938b4d822c81221f60870e3839210d608328a896a3808a0181fc6be5a1492724a892637c607b289879e81dc80221c6073288a06f1e7887981ac79e2888871819ca2228f60632008845817cefa4198ee5816ca1e0b78dae0c9a05737c82cf3c18fea41c42bb0b389420ae60532be8b9a301604f09a82ee0d44ad32b48b89812cbda2fa8aa1811c10e1fb604326585ea359603f19fa02580ecc623169fdd80dc96624f810e087a03318c82c580bca1225c8a0628d602b0b88345809c2520c8602304a81322805bdb6f6805a0149ac16f6dbda0129b09) (ReplayFast.packedGroup 6 0x858830d92dc0861e164b3415843d92bc19e82b64ab0498161929c2e209d86b20d164a30f48d4a2ca649f01e8111926c3a6058623b36ca2398dbc2de8db649702a8111924e392280648f24a8d65922c60288764872cb87ed920c07a01b885591fcbe687ea3b291ec9f62138846021878991dc8062a864731aca21d91bcd3e1568cd591ac9da37c646780881618afe0da87fa0278afa025918c99a8bf645f38c8db2916cd461ad8e19915c99a81964533468ded913e4163bca369912c07204463f301b884909bc26e8fc6447056a419910e4163bca04190fc06e0588026044643b36ba4373468df190ce0a221a88158dac5ea8da642f3368dd590ac79e21c6427267a2fd242c90a908e392376641f0568045906c80a212641709185ea0a664132bc8599411c27a411640f26b8e66819640b26b8e5281964073f68a35900cc2e21d608f80ba08e23d63ff8808a35277c9de41c63fb09a80458fdc6be8c963f315581ed8fbcaea1e162e38b888f58fac80221b636f36b868a81562a709a81ed89cc916845859988dcdb23874fc73a28fc5827ce32827621f0f085d5846c3ce84661c30f0843905dc176849ce7a3b360c32ed844d827cd46816cdb2386604f36c8e15419c08e1e1505f0f085c5416c3aa0e9a12907dc04e07d80e639f8ea1415c07201e890d412c0b625a504709b804540ecb9e830502f393a235409ca1289c4fe72848fe5408cac2849501b28ba04d405c2de8db5013281a1c13fec9868a94ff70daa21d3faca2682745471a4a0590e2c38a151432728783250ecc3820ec454f0e2854d152c38a15245530e285510eec3820ee444b0e184491d5c72e1d5475b1cb87591d4c72e1d4475f1cb875d23fc8da23f48f723688f537cca1a37c432f287832d0c7ca1e0c7432b287832937dca1a37d4def2868ded37fca1a37f49df3fa89dd3a4cfea3a44ea740e8ea53ebd05a3eb4e7f4168e7d3fcd05a40b4f9b4168f993b4d05a3b44f134168f113f5d05a405492f412892d3f4d04a4114ee34178ee13dcd0663dc4f7f3df90253f3cf7e4044fab3df8fa93edcfd63ed4ec73f58ec53aacfd63aa425740882553dbd0223db4ed74088ed5299d0562994e7b4158e793f2d0564064ebf4158ebd299cff22994fc73fe8a653ebcff629949df3f489dd3b8cfce277492f3f1892d3a4cfca24b479b3eb8799095cee2095400f3a4800d3a1ce8600363e7346a31736b82de8c563e32c083bf0e083bd8f7c2520c8ca1e0c8625b267a2598f6c2e20d5825e0d14dfb2868df9810cd1e810603f287a03d86eca2a86e637726fa3758cbcdb28cb62fb0dba2f9884c6228846193237a1918a7ca2a8a762a3288a2a184dc06684d616f187a16d82bca2e82b608b289a0891dfc7361df478b1cd8789335c8e633541ef23a81ed292ca2229249172378915243c8de24348171cf88151e0c7361e047871cd878521cca2621c47b71ce87b5113c3961134877289887521bca2621b487b289887921fca2621f4e2728a8e25385ca2a3854e1f28a8e1d158c39a158434f28b834d80aca2e80a434328b83410d1ca2e0d1434b28b8349386ca2a3864e2328a8e218f5c9aa29062170d6a2158c9cdb28c962bb1a8a2b9899cd3a899610b0e5a109839c39683963d31da88498f3c2761ac835328b835188dcd0288d8d8d8f2ccfe364491326888de08c89113bdc98a80b8ef63fb63c73938d022428dda8eca391342c24616d476f2378d0a1db61bb350a1b98f0cdb286163bf8eca3b637763bb33da2258bfc8de08ca2fd8edcbd28b163b32f78d0e37963af289879e25a63ab23c99e1290ca222904a372848a358e9ca1e08f83218e8e0b61b7639f3408d918e6e19e1ba63973e086e58e4cdba36d8aa18e3c9fe378620b2f7a38d3bbceee4128f861b84f073c1a20a1b6638f2f48aa18e2cc2e81b62f7286a2f588bce2e36ca22d8e1cdb21afa32d8bdcdae8bd4a472888e5a291638335b903e418d066286906237c622f28aa22d8dfce4e36c8a2a34ba22d892cd36340a2498decdae286868e3498df186fe1be247891a815637734d86223666373340863a363636f2618dae1a4a1bd8dacd1e35b63672cb8d698d5c9a68d5618728b86ba861606f28b81a681b48fb23688f98d8ca2e26c836229163438d086ed8bcca1e8bc633b268a3398d7c38e163635b38a8d2e3644e8b0038fd63a261df287a1dd8d5cd12893635308f8291809ca1e1a5a02589bc79e89b634f3408dd98d2ccda35a63473968a3d8cbca2a8cb63430a4a33f89e8f858cec8de244625b237a259863c8de86363373fba3333e386ed8cbce2e30a8e1d8cac9422598d91362cbe6375490b34c8b56362476f1db89098c9ca2a38a8d2e38660ef2378d1283b491333f89118c8cf821ba624f237a24d8c7ce4e87e61a7287a1a5866c606866631b19d823e1b8a1a23ef6073312a0718c5c692815ca1a81545cb26585c98c4e2e235961db286a1d908dccda376421708d82158c3ce5e14b87198c2c8022806307)) (q (ReplayFast.packedGroup 6 0x9fac0b201167e702883b19f8cb0e2898a2a2e78c7e31367df2c183b99f6c12606a67d7180a5a19f4c0a22c083b99f3c5fe17567cb27983119f1c5860c467c3049a7ad9efc2c60de4f4b3a98f499eec3ba9edcb469eccfce3ce67af02a81a99eac9b287267a726f8d9983ac05e1d5a0ea05540c703180be21c67a3397a7719e7c0e69e6cfaa3ab67970da83159e4ce568e7678f2688cfe8954c1f30787aa21b678b2008be29e1c77621167831f78ad601e87899dfdc1e78f849a7d3677b2dc8d95852ccba852677701e8ad61f787859dccbaa9dbcae62fb676b7829da631c9e019d9c22224367633218bed9d7cdb238da2b19d6cae22ba8de59d5e7567d69e4e1249c399d5e75679d847e719675711e84866fa5e477919ef679984527d25e47791845611e9e2d791de461189ed19d4cbea377674f9d39e3a70584927c1674f9c7846e1189be99c7e71e79d674b166a74707985619c6e7469c69bfa11a9bd19c6c4769c667477169e6a1199ef99d0e74211b849278c674370284626f8673f38da5819ced162459a2c5960c62696067377f99e8b7c684627a2673338da72f36c8ddd9cac3aa343858d9c9d2c62cf9259790deca79084627d067234b0925a22592959c7dc661199f050ddc3768a85bb36ed84626ec671b1269e259c5c1029c4c0f6011670f266a1c99c2e70a22e88ce530670b4c388b64bf67070d6a6c99c0c98628d66ff25086a680a66fb134843198fc08a024890d977c25234789861a5a63e849e5de28d4203013a3a60ca89d60b682d6026892e080873284966f72f98cb5863c99e896a18e33681f298e66f31e987e59bbc9960a4663b347a6399bacb821fc66e72d7a6e30f28b299b7c99e86366db26787f19b5cb2e35b66d329f8b899b3c07e021890d9b2c2e20c366c730884fd84fc44e839a13d1fde6aa0d3834a09c87f58b4e2c63884e1b386a2d238766c32628a359afc37e2d18fce3c866bb7629d921949d619adc9f621163df25089621fb621b886a3dd9acce5e87e66af0d6a6a58a9c2ee8a966ab09aa0299a9c2e20c266a32d180e69a7ceaa403669b27d8e1d8fec2728fe626b25e898e5284e4b392a1ca24f894289a657395c8d6d9a5c1a60d2669303387e59a3ca8e2fb6243094a2428f7668b11384e23708e2599fe67e9a3a68a7b184926fc668f114847e11e9bf99a2c4621199c1d99fe67e78f9bca11b9e1d99fe67e6f184867896687114848211e9ef99a0c46211a9f4d99fc45a1159bd199ec1de09f66777d59c3611b9ed9985e6160a46667261a66599cc23e890a3a599bc08e84a666b2728a35999c97a26594d9998ca0e23f4b172c58b1225a665b9968871997d4e226297f9996c4f221b6657118847a7b766532f98161993cd1a3479369992c2460a466471d188f9990cd1a347964198fc9ce272a05598ec246172663726aa1c998ce042864e2ca8de6093043861a099a0911dcc5c615b842908bc77208ba19198bc87a98ac93a819647b8d18be691ea1f9989cbe6818661f3768de627d8db62f9a61d964c61634da591988cbe6211661f40e886d986c1a681e661789e8fe280b661326d8b7a1f8660f183a581982cdda3778bda2b7a2c5981c0160446283185a28133ece6226b8cf9870c526870660304e804597fc802069887d97ec52616c65f730b8cb197ccd4697565ef17fa5eb1a6a30d979ccda3f4a041978e02e977e2be3f663bb8ee8e15889e3b68898e15976c0ce1fa65d730a8e21974c74221265cf185852e95f659339aa205886e21a80b4cfb36c8d2e8c98e161bca35a3668dde33e8cee2c3a591972cb668e465c71aaa325970c6aa3128e2196fe0da93c65bb259835196dc59216685560e9a58a01165b380b868a0b78fda836a3dd96bcf623d7a1ae809d06e80965ab0b7869236ba1bd969cd1a35965a30f0842d967c0fe0428045966c3aa10b4b772da8b762a8659738d8db237665932e78aa1963c016962c15a83c658705c831d16ccfe289e8fda3d682460a4829a07c80ce164843a14d83ae16c6583149871992fc2de92f657f1a6871995edf7623c9d1d30fcb7e3634c3330f8c322a865772b887850bcc2f206483418dbc2528db65733a4904d95bcd2624b906d95ac7ae068a075959cf0a414656325681ed957d04e956e25228d655718c82b9954cfd2359654f92d8311952c95e1fc65470f08435950c79e21b653f03d82620af63b72f7a3b594ec9660b0653727e884d94cc08694bcaea1e2652b05c8325949c9be2df864a36665231e28ae2213651f0d4818f063819a011651b8e38309945c166944c802900650f8258309942ce3a34b8d99941c3c6032650338a8db293fcd2e38564fb2dc8aa1907c15e90764f726f864a0b160fb2f9815a83e64e3087a4e193cc68a0b7a3dd93bc94a28064eb3108c3686c64e72e78bed938c63a0ae64df02c842d8f0ce328f064db257887d935cdb238ba459934c6ba0d164cf2f9a4cb211a4c727d8de1930c17215163138c488fd92fc6928e964bb) (ReplayFast.packedGroup 6 0x1cd873a9845a6726fa249689c9be238873a34d9a0f0998969682cd0226f863a8d659db47f874648359c717ba6ed204c81221c59b738ea4fd241c9061e24b672d9a4f92ebcb0e2eb8aa1663cb2e9f5597f27289da8775947265a1928da593f0f0a7cd648c78a211583f60f985e64ba10a646d92264f998611e991964fc456a00592366f9922118997164dc012009816164be8ae64b847a12599d964bd922122993d1e3c0862b8878d16ed83e16e985e64b99be6488462125997284299d964bd83e16e985e64d992e115848a646a10a64f593760f85ba617847a114a8ae842998563ed3a25be985722c96e116eca2228b9856a249936615997e60f85ba63ea82e68b998e11599c563ec956288895a28b893617583ee9ef45bb64d9946a0e8572615997e9f283a60ea838e62f983e27989e22558a2a28b89361b099b616e826e91ba866011812613f8c1663e8d92a188d95305cc223058aa164dd85665fa7ca0e989e628a8a2e04b99361b099b609ba80564dd97e9f2a10a60fa87664d59b7288895a28b89360de80f60b1597fa089855651c956256994665f85cea0b9a2ea10998d65fc95628a895a28b86c2656c3c2174594760f895628a895a28b993665185d21b0590b68ba89a624585760f98e663d9856115848a637a10a642594760f8a2a28b99360f086c164dc95625685cea0b99c6a209a2d649d8e663d848a642585763998f6121985563ec9e228a8a22a2a583f60f84aa149852a64d98fa651a81e166a822a2c58fb64d852a149983e1318a2a288840e6568e766a88a2228a852614a9936103995a39d992663e99b614398be2899a766a58d566aa8572a03595b2558936366a81e365592764d852614a983e12a895628a8a2224d997e68284626499a26103a81ea215937149983e12aa896101a8b160fd9b669b9a0e0fd8406108841e6569936699a71260f5a6f14a98bea0f98fa66d8a262889a6e69ca86e2ff970e2339399a1be83e62f8a265c48a225cb88a24e95a775ce8bfe5c55a6f1779a2e12c998e11c9a6e9f8a86e69d683f66da83da10c46e62458fb66da8baa1098fa1c49a7563ed9b663ea843a10a8bb62f8a2a289971a288973622893ada2dd38e1a2936966dc66e255895a14999b5a2ace7637658ef63b98f5635d8f6642849663568a33748599834d8e663d847a63543830e0a0d1a0ac952256a505a09c1da0138cba3a367130e080522aca0d267ae1660df591340986e962fc6c628a8a2228b98be1b0a712181837a64459ab69899ea11599a9a01c3961138a9201159139c4a82a27989e2644830a8b3857a378a10aa286803114992d644e712644a80227989e2327a2ce378680328b8a2a1b198be1b0a712181860a2888e761b18a2228b837a64467131b1a712a00852aa099912a01a8aa103a8b363d98de11898d5a09c6c6288895a28b8936a08837a0b1840a1669946a07cdd2a0168039c4895a2558a2e28a86c662f86c20f085d22888936a09a81ea08837a0b1a80213fa862a1ba7d6a1dc572a1d671328b8a2a1b198be1b0895a25583c217485560e6a82a04b84aa113a81e2a4a82a1b18a222568a2e24da8220de82c601ba711a2bda4666f848264b686f2558a2a2888936320a86d651da6266a846265168ab2558a2a2888936327a86d62fc6c6255895a62f9a2e66de82e66da21d62fd8bea2a98ef63b98f9a2ad8be1b199b663e58bf1b18a2228ba89262f68a7a2099c5a27c40232a68831228456a2759b7180a82d62fc6c62558a222568a2e24d99b60dea8220a082c662fa82e85cc3fa17558bf66d895625683fa10985d6699840a62f9936166858a0188cca1588ab2075837e85c81f966dd9b6a2068a363598e611498dda03da76a0399e98cde33680b689f69ba10a663689b12199c5a25ca2228ba89318c8379617e89261e988a11e985da24e892648848664b689311f849266f688f0b7a3a5a22e7d61b068873658e75a1bce763748d95a0ae82aa1b680f2558a2a2568a2ea0368836719a0e1b59a2da0ac6c6a0a687f3b48ea1a1eca7e2fb68772788de1a1cc57e376686f279830da1ac4f62c98c4da19ca2a2888a2e46892364879132a06920da00e802a0a68639f88c8aa01685f02c80aa13f6827a099a61a16d342a14c6764e3682f28a8a2ea0ba852549a857a049555a14e82e28a8a2e54195eea13c69256b684b295854da11ca0640568431be86fe64467cf255895a9f3683f69d871263e6053218a0519e4c62e9e4636f349a36da0ec93615b857289767fb859a7ed66de7fa66f86ca66d58ef1b298eda0dccba338682f28ba82ea0cc6861a0867a540682f28a8a2ea0b95ce19d9521a0bca2a28b867219f953da0ac9e6a088311a09da261b599e9a08ca2228b821e0de681f63d98e61b598eda06ca0696a55271a5868e5496817027a7dda04c68a59a680f1b084b6174680b02783bda01c9e228a8a2239d8d0237868032898a2e9f067ff3cb8ed99fec6ce1b49a099fdcc669fccafa2d167ef028a7dd))) (q (q (ReplayFast.packedGroup 6 0x4c6908e4bb908a4d58e5ea57936aa5086924d1695f3098db28ef8e15a19c6aaa19695b39190ea43ba63b9658db28eca22733da226377630f177a30d37bcdee98ea9570d5a9370b8a1e998ecdee98e972e22e93a598ee21698ea93653a963a5df899617aa6ae07ca21658e8d1e08c97f6283a6468c48fba336a1fe965980e8de96c1a4ecd1a592693722a88ba4f0663b98e92be4b0835a9ab822a9c186a6077663b98ea6ae08c88ba4ff663b98e8cda282a6aea4da59622e81f2261930e50685ea09193868de906a41b8b523f4a27a23ea36a0a587422cba5d9a4dc8baa4d41df0b881de80a663ba4ea639077c34a04981dd98ee2160d682e20c281f208c94de58b85ea98e693b2618a0a9ab81f223f8b5241088baa4da0424c36937885936137bcdee5cba93622a96e5a4dcdee5cb954ea4ea936a54c21ea53c9ba099860604382c5a4dd5e62618a0aa4d8a35a52c61a0b1693b37b972e5539492a4e95e6a4f8fda282a94a5cf8db2351a0da598a88e19b8e2631288865c4694b4059661a4ecdee524954e5cba93ea4dcfda836a92f93c9661a34e4261e387e98abc36a087a2ad99bcae299b617385c87151dcc3c21dc6273897899e89c65fb2cba5f996fc6269f562d7845891537bd14e37b61c30e385894b6c8aa4f0514f206836a087a1ea18aa7960baa2d5183c60e8704def4b6943a5668a0a206a92e2658a3654ea5be546a2ba56a8d1a3f6a1fe36b8dee2fc8df219b9152453a42617f85260f084fa14185c604e8556a4a904601185d603f893e1e9a8d1a4ac10a0e9842996fc99628d8fe23f4a0423fe8cda96595a94b6d2daa4a94ea282a5bda4cc7fa21c65bf53a89865168a363f6a5be51d692ba4e92dba4ba92a08fa2baa4da2ba282a93e3f6a0da4b6901622e93859f5c9960a68d6e0338b2e10e52db17f823e5b492da4b782dea23831e19b816650681725fb85260f085c614184f61568bb63118aa22dd83aa9f5692b8aea929a4be92e56688aa559692fa4ba932a4ee93a5b0963a8dba4f26038f02a51e5e6965693b282a93e3f6a0daa51a94a965a73e336866ea4e694b5b4a4f25926947405a5de571692fa4c823e8aea92e22aa935a50d97e37c693f282a6c1a4ecfda3f8a0da3f4a88e81095c5a4dd80e8f996c1a4cd4ea22a94a9a4bd78e8f9967da4ad4ea53e94762829015a49c5161ba683308fa31554fc67e19d95cd548e832548953da45c686418891e82f6443836a1fea45624319f823e17ba442810903e414a0da3e3a241a48c68686989da87662430ca81ba1ba61e309182928908ee6276a1fe878691f19aa319a46c2de19da2f1418cd1a1a186ea8bc8f822769061a45c686a44e436276a3a5a43c67a8e6a611a42c67608fa88e817a189a41e0da87f8326276a435a40c99617b8d6da3fc2de19d866aa1d605b38ca059a3ec8ae22f9391a3dde4a9979ed5a3cc22a0c55caf7349c9e1189cada3bdee63559f21a3ac73a23889698f7e3de416843d893da96269a3ee8935c3770d88f26ea68e709681ed94ec93e94e68e309880c9941c7a694168df0e6839217468db27f830d7efdf467d588f27455d237ef9d2223c9fb5a35c7a6032552319d9521a34c7f21f98ad684a47870879a96269a24e2ba87869b38315a33c2ea08786328b5e2d60ae68cb0b9839a1588a9a8254d7322f88b622293e903cc8da2838ee103bc0ee00080f1358cd622468d71a31cc2e95062e3283897a2cf87468b88d71a30c6b63518266186a21da2fc59a1628cca158512b065a089449d12644a8045a2ec67619f93450afc26203e82bda2ce1ca24fa239860c30a084a1820c368af08c8309a2ac66a14586dda26c93a290689708ca25da18e8624e386824d16893144866a1b76887286a1fe3f089d290d4273283a645077c2720778045a18c67219e9369548c67219e95219cecd469ce668b04ea68991ece5a91e6443265a441913c9969136683265a86164fc69a64f55271a09525997c4529a06417999a65d8dac9968da479b265a4151ccc7321e65d9728a9d95241caea241626b265a269934c276934626f28aa26da20c99a24367ab0dba7a90ddc9b20dd4e4b0d98e491dbc99e1db661336b867a90d4cfb33ea1cd3dec65e3de8f7686b906a98468778988325a1bc2e20d58309a19c5323918719367c8de3676433280813e90c47d725889429ba47b702d87d61ed686334785ea35a68431cd82322435d97238873a26f8d2e25a46cf76586ca1b39d8da0fc6aa9cf683b395a82f3408de5a08d2ce8db918da07c98a25f92a5a03c21e88468031cd873e2116257266a2559f2c64634b8e3e9e967bf08c8d1294667670878315738cbfe05c9ce19c9d11e2cf90fd9c4e7264b066130b7a52b1a4a4fb37ca35b24a8321877c5321ca61930e7a71a125a741811c9ba1cd873a2e0a045683ca2a238873a3519a0d6aac69294a527769b9aa249d888622a924149dd27622492396a8c7361cfa6216a5c9a69d95a7736c8a2a69cc73e23882e22805a6f) (ReplayFast.packedGroup 6 0x34691064428fbe8bd85461b9823a1778166143851653a83c29ca85d213f8d3e305420317b8fd289e8f5e8daa042671a18a16b85b632e81da48441f72cc921a96b85ee199a1e2a6d81f6a4788be5b041f796b85ee08f8996287a32e57091ca47096c234785168bc86ea0b68f823e1a0da3f4a27a0caa29a671a18a02681f608069e70e0809e3c969b736c899638ba22e3768d163368d6640fa0daa2391ce471a9fd96bc676a7961e317b823e265a9ea990a91e57096caa44a9b696ba1e240f8ee607685b63598d6e8628cba48467d78eda3b9486cb32199921a36c86b69358d463898c4a8cb8d725b0632f17ba91d486c5ee08fa9eaa4796ca3469062a44850e40f8ee618083c29f55213154a1020e04b3308f86662cc85ea578965e4e8a3e65cda4d622f8ded2ccc666487921a484921608f8996206965e8cba3e6a2397363c08db2a7f8fd289e8f5e37b82920a681f2a7e95e2347a5668da85b616b8cda2cc8b3602783ba14d853e3788f2a16583aa3eb8b8e2fb69fb485921ea7f8dee36c86b6a7e69ff36ca3bf38ba3be88b63bb36c8e2e8eca3ba376632f199965e19ba9ea1a2a32e36c95e237ba9fb3518e26312888a5c369f73438cf688c4e8b3a28f35a44e0da87fa911a7ccdae277a611a51e9463a769ef0ba8a01a7ae9ea59786865b269eb19d86925cd69e719f95c1a78d48e19d9471a77c9fe0c469db8368321a75cb2610e69d327c8969a73ca862a68d4ea3a4a7b29e8a8a2e2631329d8a862e2514f2c58b89199d14e199478325ea311199e9ca199443f1e0877e845807a2b5843da72c526a71c626a6f69c39d6877da6fc3723988729199c62619969bb3468dae1a4a381a6bc07e8d44667149a9aea0f94f251c86668db9455199c69236ba4360b7906a3dd8d1a1a6854605983c217184f614d844219969b796b869616b69b3359903e836a1fe91aa3a5a6be83e08fa9ae346a3161b1831a40588be4e069af1b1831a40588be50469ab0e985999d2c2e61585af70a29af5953e74a16362df245a2de889a54da69c9168b78316889a4b52a5ca7a2a58bed89cc23289c69a30ba844da20c99a897a3eea20699f0bf8a019a3ca729a3699b2ea844da65e1fe90d6993a6486921a29641a64d6ca1a595c1959e042959a4f1a5be2ca8a6695b1498729a51cf2e0ec6943189a93b1498715a2de8b61a486964d15af36bc9dc5991c97a26594dd73ecd1ea4e5af373e828a6bc663ba5d8d4641180460f685d5987c06e8d4658708fa58596fc5c216f8969957c57e8b56407146935d8c3c93628062272b78ae2245605f25e898e5dc547f1e987f1405cdee889901681781f251f8252a4f85ea89fa6ed817d0168898dee817825228781f251c868a0b7930aa0f94f236ba37a41a907208c8b5286ba666536832e28380f205ca6461fea996533605f40585ea265a22607ca4068c3a05d901c5ea0948d1e95785c9817c5ea09496ca93ca05e9bb630f1a5a1e1405e22637ba4068c3a5be2829442405a95a51865bf97b8ded8d4c12e058630f26181f2a4f8fe289ea3523f6a1fe836a5be8c3866e65fa88e90d86aa57365bfa4f898607c8fe289ea352177a5e9901e22637ba942515a96e51c91064428a1e07c82de1a48dae90d906a2d4823299994da28380f2998a6461ff8cda5298e5e8ec94ce1e7a61d889cdee901a94688994364529146397a63a54d8246568a37a1a3a99241b6227a51a4068898ded8b5e2de8b5622796f910a4418e5e8eca22651ca36e53c6997a3194a596fe5be47391c6397a3b2a65a2279658db2889699709496ca1a5a026a64c626a6360273c0a025a63c5ea3478fd23d7a04216b8cdaa62c53616469877c19ede11e9e3996fc68a17a8252347852e93c8f023f4a27a3d785b60eba5bda60c6aa7f2697f1eb887d1bcc6f277969479018deea51a5ee545598f6638d5da51e40637ba94697b9455a5bce4653c696b346a831a57d642990a315a51e406a50cdee97b8e5e08f935ea509642990a3165706943462918ea57888e587686704e8505976c1a20116407a50a406a5aa5da22a88ba4be65db976a93e3f6a0da93c8a0a261a1265a188c64e365dba4fa9463f8655f336a595901e94237ba406a5b8986282a55e8daa0422cb8cda8b78e5e3768de627f83121e38a363f8a27a9768799957ca0a9574733236a66223d8fc2076874e0298b0a07e8ed21cc6407a5f947f2618a0a9018cda965947d901e97e2618a0aa19947f901a0da849a4f251f68672618a0a28d8d1e2618fe23f4a866359697fa4f8fe23f4a36a810898634785ea2cb8cda14c862616c64df937843da5ec8a25136943a508ded83fc93e83f64df9378111a5dc2e609b69731aaa5d5a5bc8ba4ba696b22a88ba4c96867177a865a50e94297ba961a59c2de0c8696322a88ba4d3694397ba941a3be8ee7c565f31a4a439926c12e9264e471a88e4697c472314b8721a50e94234588ba221a64e4d58e46309a26e27d8e15a50ca0a2618a363f6a1fe22e8886)) (q (ReplayFast.packedGroup 6 0x415c222415521b5c7a95e22281f60a088b28178d1a493967a495977298485468c58a0e41a816e05a824a2d488f6998874e3a1443fa57888a5c781f64868cda3e486068f7843e86996b510fc88a5c7a916a5781f63368f922068746144a90e5b0852a10f9f358f7e1a659e521b346a95e5c781f6206a55259e898e359a3de41096b62d4921972fdc3a6d081ae72f695f222971e07da8aaa57aa265b296420948512a466a27222971e144a90e41882525706a230b7a2e336ba2e1a57c5de17995c2043a95e087a95308ea099a52e91a24aa0b9a2ae95207d66d73469062247a0b9991c252418640314a84395c7c1f69008666597971e5cda36ea5495e15c7c66607d85ba087921e485a4022068db25c78cda0438632826859a25382620e9a46683c571f199965e07da402a5495e2347a3565c78a0e25e810e93c8efe3c08b523f488f635787422cb87e91ccc5b616b81721cc640319996e2893c8b22225057269a24e41582c58f7c9a6088a24e4158235222c1f6199881a4e8888a900a6464d7821e4fe897a0438632826938209485e6347a4f2a468f021438fd29b5a3dd991c1f6a548889900e35607d488b2228db24ef90c242fa3be22b9409222c1f6504821e22293828dba94e4d7488b22281f68d593fa283821e50493be1d1938225e86860b78dae984a36e41a935e2d4860623d8cda8bbc59214da2e319a8f7981ce6123bee19ea2a488b19993a11fec6c277d4237099a94907dc66607d8e9a08d888a91887fa22caa223bea45e81c85e651060738b88e3236c946e510897a9008dd93bece323be85e69178a3e5114efba888e3236ca45e3be851e8bba91a0598172094944e81c94453bee6465168dda3478efa93c6a2336ca34643f90fa8ef6403347867e336a0b9248cd0e33d8aa11fee4622228e9a22c89221fe62e314794751fec7faa8949233a6888a91888b21fea34651947fb19d87fa9008d1a984854641d81723e38922147aa21248e3e624894aa53794d2283a2e1900c8be53e61a7144a90d1fee34652c94a234688da2838546869816605c87fa900949da89c8be51d69171478b3ea4569f31b5852a7dd64c3346a4c18b8cd1a28782de1a48dae151a436059906a81a8ee31fe8ee1222ce9a22288be524488b8d188b2520423719981f63a6aa2608d93028b8a9f2222930da7ccdb241f907a8ef62e33a682368b89315a4cce823ae62e34c087fe91893062368a0e4bca1a728782dea7c42373a6a9324c392f2a8a931636c8e329189306869823628f92f9869cdb241f907a17992ee3768d463778ade33da1a508dc2368b86a2b0b78a1e3468dae984906a1518166918930603c87fa81a88ae4be69333a68e5a82c9316915a0664c1893a2368a0e4bc8d1a28782de151a9f2059a931a89c66607d8e9a4bd62ef0b786768bb8325a88c66a1b96a1f14486e9a86c66a8bd6553346a6128c5906e247a55182ee0ba3596a173e3aa1314486e5a82cb3e8da6883266a25d9cec9aa1e787e5854c73a85466cf080a025890c6028464ef3266a6cea204e9b3a6aa0a9ce8ef226aa2429f5ce32819624322f85ee08fa7d64e34ef39ce85eea848e3236c8dda3368ef24dca2e2918937d3bcc5ee08f8ef2890a45e56c6a139ce85ee08faa123468686418a912147903e8a69371a84c8be4e367d714590619cee73a8d193869f596d238c8db29178dda5718cda89067d717b823e14490619cee462a848e3236c8dda3778cda343a7d6890aa168908bd29cea22d9f5d096426a7d64e16a1317b823e0c6881aa868d1a1a19062a44903e3b9a90286285124e1937239687cea709fb6a84a001a86d38e22c9685a85e45e5716a1318086c1a82e32e3a6521b283a2d93a6ce9a4db921a22f9661a3ecae22b387e1486d36e8d188b25934e9b3a685ea4868e32a3e8e3236c8dda33d8d0ea81aa0a223aa0f36c971248092068ef6a0b82c95e64899222351a1a53a6d21a38c8e9aa3eca3ea3e4e9b38c8db23768cda377823e265a566a818e9a0a680dea82a34691795e53a6c9963b98e9a8369052a238d6619b8d168166a0b47d91f29f596e5a81cdb242790a28ef93a5486c23ea8188be4866a0708faa068d1a3e65cf6a0708fa3e648688b25bb6a033ad8ea1a7ec5ee08f8d1e19fa9e3080a9b73e186e9a6ccd461ad8e25975cd461ada5d59cac5ee2658d1a1a1a9b1878c1726b6442b0f0860210a60b33908c26292a0b281961a730c8e15671cd46385521b4dba3e64eb4ef326580de2cf829a3bc8d61484cb8232a51cb1149e753a1ce863b581f9470cd1e1798d651b7cace2e241f707d94720b78666a78948e19a86de5158b33179825286946df07d86665239472a7886de19a831a1ad837a77346df19981f6523947253ca61241d8f8e41ca1ae41b8f5e41a8f7636b8d1a0b7a9e20c6866a19884422cc94561b085e609485b61b7832e0eb850e441c16613d4b3307d9472199948e53ca61241a82de3dd8daea78866a1988442197853641d8f8e41ca1ae) (ReplayFast.packedGroup 6 0x22897ee08fa02e3f6a0da0c7816681eaa93231978d976c0663e68755962c83e21b460f0da860e962a70989ccd1289c658b233a589974c196976658b08f860ea0f88b64dda3e64f8477307c828e0338771914e5aa4bc460fa0f836a183a452233a4ef4c5a5de4bb6453183a83e233836a4c592f296a8a061dd9305183e83e96288ce183593f836a912a2395cd183c23e183aacaa2d8d12ab0a1eeaaf460f08f860eaaf87773448775183c23e2618a0680b8fda3f78fe2836a1feab08b523f4866e23d88fe1d081f2914a60e3718dd2183910727e82fa214460fa5d8312057815a1838526441460f2618d1a8f98d5e42690962cb8b3e011860e03f9371441c5fe43890da441804664fa0e693ba119914e97617f85920e6a5d236889fe36ea4520c465d33768de2aa487122f682d20baa5d20c7658ba0f8cda96288ceab2c23e261a64ea2d997eab08fda28da02e23089ceaafa05689693c9ab0e0daa44a88e4e3658b336a58a1ddc2322458776897894224f85fe164839aab085d61c0a2b2ab1cde627f88420c46ac31cdaac20f4a391ab0c7360f4aa61974c44e05983c213d658b233823ea0faabe9628da227d89fe36e869a80b8fda836a1fe3f78b52281a97617f8cda08f8986ab081f20c0a5d223e6ac316483120e6a453057815a1138526441a3e69148bfe426937a2fc80460688501441d0e24e380460b783da441831d962e83e08faabe3368dda1c0a589aafd4068f9937d962c986281a02e3f78b523788bda9628de22f68bea376871291ba97617faabe164859aaa4839a27e82ea0be884a1cd80920f86abf0c0a67e15b905daa4cde22f68bea91ba97617f85920c4839a057815a0f8993e238a161962c396842a0e6113884a009801600faa929626abb2d18756aadcf9a40165fb189a5f9aacd0461756aaf1b1831a40594c1a5dc212a5d45b32cb85b1aaac8029506aa735183c2141a68a13e660f1a6a60daa8cbe6200a062307a1fa9d6a391aa7daa2aa78c1e924926e9b792b5aa7d76e9b797dd14cc8ba23197a65d685322e0a5f5aa6c7629b7830221262df34482328ac8de627fa2ddaa5d61297797c9821e08641a410318c81018a5c94e098a2950b3c2ce0cb692fa4b95e5aa4c74207c88f9aa3cdb247d91f28ef64133728846213874202188fa1e281f29046a8b36c8e2e87e6a875caa3e659660873dd866129eca7a821612b2b8a129a04cdee5bf653f493a81257b4dd711a9d6d243c9a694f890e1de80451b7e1ba1b78ad2375490717985ee515408f0238905aa0ce7677968ab19aa8a9a9fcfe61b96a7b38c8dd9a9dc93a21c652376b86d6779504f40fa5224136a733df8f39a9bc2661b063ef243a3ee8976a6b3fb8f8ea496a679568f898e0cd1a8e06a6391baa5f8128de1a65d03e272a995a96c9863e08f8a948e1fe894a521a95cf120df553f1a1953da94c6761a19685526c1f65266a4f2e08e75a92c6ca1b49d91a35c3cea356a47059a079a90c6ce7736a3f3448de1a8ec4627614d8b38b8db23626a372f9a7bda69c232344a9a69ef6a331308e25a8bc16621c657326585ea347a571a8aea2a23088925aa6a2b59c889e59f6a27a8988c222497d5a89d776227975da62c21e9e5617727080c285d695f594a3e65c1694b180a661a45c0aa011652399aa435089e522212410304082260ae62f319f82528bc4ce7339a13a2d1610319a86e1154c55284083b9862cee686268ab14586e5a26c51e1b961b7181a1b5a1dc2de6aa633f8cf86eda13c51e05ca8fd98ec6b698e66d78088815898e2620c8667388ca9b1998c3c235186b617564432618686346823e910997e893cfda893a05596bc7626a5648f17ba6718f7c5ee8c663bba26a3e98bbc51e05ca8753d8cd1e09485ae3d8a25286ba2ed8ccd1c240f904e836a2528bbe03e893c9ce28d605fa3095b5414e3324145f377cd88a6232949d7cdd2fa22593015dcd4aa534889a4c3491f247a48d5c7cc4aa6c525719f95c5493c696a13443f97c964d07dc43e07d836e087881a0c2a8ce0c5512b1a1a6d5410ce329ea488b2f18de1199c21e18c859110fc66610f888a22c925a4948db28ef88be5df466719981f65c7a8aa179a036462918e10f888a8ee88be58e473325e8a0e23d4667a2a843e222971e07d881a96b86661cc8d1e336851209486ea3e08f5a0878632a6285ad1ccccda463918a043821e80d863236ca3ba8268de2164825a9a38561199c66622285125c7466707d8282222971e1eea8aa96b92561cc8252347843e1baa2f21998f820b491c647396b6223a0da3d6810e08b82225a9832a16d85ae1e78c4a44a81660eb853649347330948d1e287897a2838d6640f90428368f5a2d487320ca52575708512199524fa38a8e6011521b91b859a3788ae688c4667199891ea46505736ca9b1199c676a52443fa57843e893978510fe95e222843e22c967a8db95f910fc88a22c881a07da95e099843e17790564868cda5c78666a7a967a0b78dae087a2ed)))) (q (q (q (ReplayFast.packedGroup 6 0x5f78802213815a05780461eb8512a8ba8fd003d19e8c280fa05b85322998d5228c8e761a18d1a261821e181800e3368dda379859236889f62fa839a37c9072894a1ae28da02ea5389cea8983260598b3a21c90ba1eaa391003c81a003a02e2ce93fe23091b52cec8ce231a94e5dd400f1a18d1a2618fda3f78fe2836a1fea418b523f4a4369848dfa35789da3698daa2be8322093824a58d8b3e2ce96ba4e191d24768e9640488f605a80660034a6703e919e8c2816e2f9821e1818a663368de216689f627f83120578846424caf2a538789299c21ea5d8be61a18d1a2618a6628da02e27389ca37c9aa241ca1ae0c98166424889223193e642d880221c884e1eba41d424d09246de94e4ee50930598172a53a5125d74a671a18d1a0a0881a2618fda3f78fe2836a1fea418b523f4a4369848dfa0598d5e2768da636a8bf21dd8afa0c8824a58d8b3a826901223d872e01981fa3b38a6646d8172424609b4df81725a856370a0a09a40488f60198aae58d609ba539675482e94e5a1519f8d5a309441d1064e74ce7339939245ec8ce5b9510722897093d8dfee7c0845e7d5461b099861a6564ce723188c24e94a1f2f9885510fc43e5bb40fb14ca30a03e8a1e80b88c62bf4a1f28780fa14c88c23f6a1fe97c88c63d84a1f03e88c23f78b528c2821e14c898628796628d58be6596831244189fe1d08de233688f5287cfde2d48fe203e816e8c286060878532056815e8d58a1e3394f63a8193ad339d1a2467a63a59a4a1f5968a0634687ba181a97626191a246796620118be60f68a1e3368de237989f69044a1f3f48d5e2cb80f690041070e6a1c103ec16e8c28606099821ea5d8532287a02e2bf88ce339a6de8269722482920e03e810683e8045339e3565b74aff8d5939d287c16e8c28606099821ea5d85323f6a1fe3d8a5f22878afe0c482ea45e8ce614c816e8c28fda3d8a1fe97c8a1e0878266181831227fa9762bf9392a6c8c4a80fc8a25b6517b1818266351a8de28a821ea5d917a26ea152a7483112bfc21e2bf923248d80269634a1f1818266087a976056815e2bf8d46a37917a26ea09a6838a1d45ed1f698e4f638c2816e14c821ea53964d2bfcafe5bb8ce7041a0992bfd6ee48c92368268a1f03e804505bd17a05b855315489c71798986094867e1efd026a494553261a332179867e3d88cba0948d1e287855228da02e27389c680f8f023f4892e35b87be2aa8afe3394553179867e34782523f68fe28368f5a3f4a4f280f832a16d8d6e0b580a22c0855105bd17a05b85328c2a4ee8d5a51680b88ce4e7651793b8fda836a4f2233936d93be3565c8a02e3f6a0daa4b630b14c8a320c6837956ee02ea09517b0c68a3214c837a05ba35645e95ba4d89346a2e935a0b7a08fa2a8a063f955bb8d5816e14488ce56e56371d581fa3e8ced63e848f728188f5573c8ea239856156ed5c658b95ba0b78676281aa7d56ec66a571517b14c934a05b88ce57950eb23388a258846670f1a8e105bc5322618a320c690ea05b85e619fa3323d88cda14d86660de416f43a853228c831a0dea356aa2953e05b936a58d95ce80b82de3f688a28369626945832505bc16e45dd346a06935905bea8a54faa5a2f9898645da02e3f6816e87f8cda90d8da2378517756f901f19aaa1105bcfda407816ea41501f3468c523f68fde3f8a0da87fa9062d48fd290d8dfa059817205a8d5e27689ca36a8bf22be8c060c8901e0928776586917645e88f623f806639f50eb43a853228c831a0dea5de094a356aa2966a96caa8543ac5320c68a320dea356577aa8a28195ee405e5aa56b460f043a09914cca320c686c60da860e314901614c8d1a97795ba43a92fe5128e5e51a8692151852e1a681c27da50eb823860e39795ba14ca5de37a836a93b90ee43aaaa2a5e55bb14ca5de28c836a1b1831a1838c52405823e8f995ba397a60e56d55bb183a5ee14c860e397823e8f9a5de45991624d1aaa222895b987ecd12379618f2e087e11ddc80221d4773289a30914cc60ea0f87761dc8e5e22885311dcc60e3978be6379a1fa40d83021dda83e261a3b2344877291f608f97b860d1dccbe63798cda87e89fe27d89e227b87ba21187422288772aa75cfb945831d1dde83e28c836a1b1831a1838c5240589864f890da4388e5e2f9a1faaa88de640d89f64fd8cda0c0889221193ca1d0a6de5018773281a08d183c772183836aa0f94fa977945a28caaae1dd94de663e81a51d477328c836a1b1831a1839016a0f823e1dcaa96663a5de8f995c5663dcfa261941a59288c617a978e863980680b8fe23f4a0428da8cda97e477308f8a320da86c60c6860e405aabe8f987721dd96951dccd1a08fa3e628c86c60c6901626185fe5a591de47596ba1a6a02e3f88fd289e83c214985c61dc855a663859a0e9a119663ccda15c998d846e976166a5b60ea802684683e23528dbaa986a9b200aa99aafe83e28c836a1b1831a18390165f2941a1dd98065b482de) (ReplayFast.packedGroup 6 0x3f691ea19b819613b85d6411815e8f4561b1d8a78d535c8ce22896a951bce56983524b49192494b8ce5633fa281492c8ce231967d491d1760c68a320de8e6a5358fda4b8924669b993e964a02e22891828db92b6aa897dd460d182aa89619491d4d63f688c680b831a28c837a45d8e6a244924649288a2aa8975d4b8d4d63f6a02e45d831a28c837a4b8993e96496be51b8f7256f52e34b89a0d535d1760c68a320dea0da535a0320b79aaa08f9cfa5895aab93c8e6a9739461589e4f20b78e6a08fa88e0c7866e05c962614b86161c654d745d94d62de831a28c837a39a852e9bd54d70c68a320de94d645d5a0f80b88c659d54d723194d564fc9a239a8b7a1d887e2257864236654d75a1a2be5355727185a57d535ce6a97395b14b8ce6a2f98cfe37952af22888c659c51770c68a320de816e64f92e23f6a02e4ab92b245d88a2397aaa25f652e305ba0da68392e2535aa465c952e305b92e28155a0f8369a0d4b8e0da0c68a320de816e3979aa22289aaa80c94d64b8aaa16aad1e2aa896ad683c8c6683593f05b9aaa231993eaa688ce22897e964fc8ce5e254d764f94d5815c8ce5b360330b7a1fe8368dae94a5aab0c68a320de8be6397a1f9535d7f292f94d5683d79252ba4be5a057270b783260c786925c9593f05c82de6aa831e5c9c23e53f56371a18bfe47a4da70948da5510e5ae5da53f7088a3394b5d72696b96e9276e02e23f432b0c9832a27689254a7c98225c975d486c7a21f8520b311887d47ecb7e36651eb836a1fe37d8dfa276a359476c6863e08f8a409a1fe894a66a24951d31239bd146dc3ca10e519f89f828d45de02e60088ce50048531cf873621451675fa88ce4fc4fc73b9a27a8368fe23f1516381e84caaaa504f200a97d405e25286b8fc79b089ce8e94f73262823e1a58d26849997e273a0553a5cac20158fc5369cd268154d5f268a25d2dbcaea21149c72db8d8d24ac986413443f65f823e2618d1aa44a24d05bc92a10f853205b8a320c6837a0878e96a538e968d5821e3dc89c6154935a80b8fda8368d5d271c6760b789c62829091183c63218349c726ea35608789c680b8fda8368da63ef4f7336c901615491664d191628ef88be5714e97a308e963dc516b19d90df3fb90d73e3901d3dce8c23dca35640589c628190d61549351271cdb2271927e49ea3bd435c2de424cfe6407501715495b53dcc67e19da05d24ac43e05b892a8c2821ea53a3562618f722828a363fb8f8e405909243588aa40793c9435c8aa5a1509322aaa51405ca0a96a88aa22e93713dccf724f888c65d64f733dc8a0696a9376231966d3dcd3d239ec8c65d24d5f3ef8632043a95124ac16e10f892a8d58d5e15488ba39e4d4f2c78d4d3a5c552a584e7b45d9369357cd5e2818552585a5aa56d492b54f8986154892a2828a363f6a1fe64f94429849461271d60a27197ad369c632043823a0b14d5f582a5de5ed492b585a442512443f14c816e10fa30a087892a3698e7a1818d46099a8de36c8d5e8ef8e8726e9a0d369c53205b843e8c2821e24a8da60c48e8639eca3239e4e8727e8c52357a26ea8188a2a834da714c898605b843e8c2821e24a8a0a28d8fda8368da628c8daa39ec8b6a044dab36c8e2e8ef8dde00e801e994492b8d58db247f91fa5bda02e3f6a0da24aa9b2a7d86064864da7468a4f245a4d5f22aaa8d10fc53205b843e8c24c43020a4a910fe3563108a0a357898628d8fda87f821ea53843d357c98628d8fda8368c36977901510fc8aa10f4c435949706a0696f530dd66a93c95ed299c932253a03124ad65293c95d523fc89e4f9424f2028149092ea6233d824d05bc16e003853228c831a0de86063518266a378db21ada9b230d824a8668c4227e82fa156824e1cd8849093caa2343aa61092c6063518266a37821e28a8312056815e98e8177238a14505ac46e7b740fb08f85eea46400f003919e8c280fa05b85323548a3205d8e7605a9406506938e28182de19d8fe6a2a416b181821e2068a6680b8fda3dc8da605a8cda376859236885363a196d2230920905ae02e3f88fd23f78b523f6a0da281828226188fe23d872e0198b3a0b78fbe0c9892a093824a05a8d5e07e8aae3b38ede39e8faa4b58b3e1d54da719d8b3b23396d1299c8ce601465f3e3a8a905dc16e8c280fa181821e003919e0a089862f98a66501938e80b82de19d8fda3f7a0da3dc8b523ef8326093824a05d8cda37885923688536197417728190d643788fe23d8742019a06207e81764fd4a672f9816e8c280fa181821ea5d800e4678986299a02e3f68fde3dc8b523698daa3368de2164859a36889fe14d831205790922ce8e870b7865f19a865d36ac98605b80fa003a30a0878606467a9762f98a6680b8fde2d48da63f6a0da281828223f88f61cb8742019a0622ce82de3ef88a20c9824e092929e05a8e85369cbe619b867647a91ee2ce874223d8cda378859a36d80928464b3b81888a25ac4a674ae92b65af88a2)) (q (ReplayFast.packedGroup 6 0x936940642e90b627f82e28c7a6b24df9332500939e9caa5524c185de2de65272f9a5360c365072ff86b284693e5936e4daa0f939d936e4da36c90ba42da5065008e2a945e4ea376650b09da949941e50a4cc924a94193f9492c35e492650b9368c2a4ff8c4a4f98a1694193fa38c8a3e9eaa45e4ee93064d687962cf824619fa36a95c903e275a9d9941e4da30a93fe93bcc4a23f64db36c90ba42da4da4e7a9b24d6a4ee38c8e2a4fe940294185524cc650736ca4ee38c93fa38b93fe0b886be90781a623f64ef36c90b642ea60a81364db36c8e369368bda37764db36c8e369d4a47b8b1a04d907e5ba3894c330b88db21dc880225188ea239886e21c8c3206781922fa8046057884d904e412501939e17baa1a4df64130a0a3d28e183792dbcbe63968dde379a47a27d8b6d900c5ee8bd63d30d7836e0dc93324e7a4024df93068f7a3d250064030dc939e19a937d8f4d0ba42d89ae8f163cb0dca061897e36e4cc4be32f88aa1341cd062b38d8d1b3ea421b3aa4a76e622788989168978842267a4b53ffcac23ff63bf2b587898ddc8261f287553ffc8f28538ffe33a48d33168862234635b32e81da3a35d4b752aa3a779633b776846275e63331259da18c2e7fa0df585761593a18c0d6e2226970d8adc44e13f4ccf9c6a74212784726f14cc33308cce165628307681fd89bccba153624f2b180620df622b2ac837d64fc5a664f61fba7d95d9870c5e2992619b264a2b5851c6a69a546af1aba73d0bbc2ee0d0611b09d81a6826c2e20d460633968a49817c6b28f6605736ca43238541fb07681f973edb721f39fd96aac03e008816169cc03a007816169bcaea92d5a0f203887d66dcc7a1f493c13d2cf4a03b593f3cb8f52a028a5e15357f32ab87ce03ba79a1d547271a987255f7df823559f955f6cc6a3189f815f5cdb238ba185077c3020775743026804a06b80e55cacaa62c087d231b8b455c6caae0e096bf1d596b33e68f295abcacaa9555df74f845275b51d357791d15a8e43296e566ba19844d599c2e2a2b565b2ee844d595ca2e69c49a726585ee359469f1a7a3011e1da9626982220da878618aa98a0c2877a0b089fe0b9a295271cd3234a8aa286c89c5309cc2636c99b5586c9ae81955eb26f8d910d2c2e20d255df57795ea11e847e71655eb5779c2e124a77d577c496126848270751d357791d26f2849e9df51d312291d1577de4a6f8848679a55db36caa79535cd2616d5443a778ddd4b5c35e8f552af3f6a1fe9848fe234682461a082014a2c37287251bb0d7a029459c7ce1d5510733996e2232972d38fc6469e94b7b05ba1ea08781020ae80f6825461ba4281d203e43270b786760c9432b1a18329065c16e2de861a0658e3e0da88c680b9106459a36e4fd95de5b7826634d862246051675bba5ae5ca5107593a5ae5964e3f0da88c680b92d5186cb7a38f861a413cdb238a8c4a93f4d8b068904d30ddaa2aa8461b3f6a0da1868d8a38f836a2dea03230d826634d862246088c65bb461b3628e3e0da861a4418d2e38ea525186cd8a0da966a38f8fda8af95ae1869165460e07aaaa84ee13c85d5459c36a441c8ce598461b1888d3626f8b7e186852a96885723654e3f362836a3f6a0da2de816e599a4f257a8e3e312905538fc16e599a0325d04d8b3f6a0da2de946205b8a320c6837a0658e3e93c8d8a1aa945e3518c4a9708712aa94e3f0658a320c6837a2de946205b947a362ce3e34ba5c12ded16651088a2233910680b8d8a441a02e459944222888c623391ba4fd928e5f797d65d7a36e3938b7a8dd918146ec8a24aba5ae80b96a145acb7a8dd5107459944222888c6233910645a88a251094d646e9165441c36a59596da5c4a5ae2de910687b89be836a4f257686229429619362d3f64a3928a5f5a22a362561b80c971946ed1ba46f953f26fa3c50cae1fe8368329548d5221a486765c6552359586865ac54e7393a205510d1660658a320c6a5c60de516705b9442228aa8a45954538b1a22d510c8a205b94520da952253982de5fc8dae86f8a065f688c6510552322896ad539c69219d9741514ca320c69451518ca320c68282514c37aa0f81954b8c0fe941524b38ca8b1491d53e54848f725c88f509cc97609c42bf26e82bd45dc10696d4e2334b8e3ea5c4b3b9368e210c7e9de37641970c68a320de917649181962ce89b6492831e24494e680b8fda836a4f24b894612f0c8062f0431f45d92460658b3a49282de08f8912233980680b8fda836831e059817281e97ed492c9b60c68a320dea36e96a8dae1a48a06228924a58694524b8ce56892524b40588ce41c8df62fcaaaa58697d52ced2460c68a320de91760658b3a233aa912cee36e96a8a062318b3a528944626892e12cec8c696a8a068db823e233a31657f977634586162688e568f24197491917649281962ce56271498e561c6419706588ce51d4197586831a28c837a3dc88ce53591de47595c65ae880281eaaaa1858d3680b8bf2) (ReplayFast.packedGroup 5 0x936cdae94a64bb0d7a1c991ac6be8f662e3097a223087863a88851db4fe8efa500800e17293d247688b64ff51db42e90b63f9c60a40b4efb261a3fe984465f3e091da3f9a1fe246a469172d3fa00393d2282935a17293062628a368b88fd9172d35a17283564cca36e4df45cb00393d2282937e96aa9364cc400f936940600393fe172939e145865e5008efa4c185eea43937d3becefa904c36e8f4c9b22904efb172a4da003865e50193fe4e794024fe937e19eaa5aa2a465f172939e19793063be935a178a4da501868200393fe14586ea3e0a2e387fa37a4df4efb1978efa846c9ae409ce528924efb4c1800e4ff85ca4e7a4da50193fa2628efa4cc868608f9026a2a937d3bec5ca936940600393fe4df939e36b867aa2a8f8287fa50637d4d931aca11923fcefa8de465f340863a26fa4da501800e4ff85ca4e788fe378937e3688dba36d867a3648d963458df21979075364d0ba42d8b6523fe1aa26f800e4ff85ca4e7a4da50190ba42d8bea2c48dca364a04a2398d2a335853623f83564cc8686a88937d23fe1aa4fea4da501800e4ff85ca4e793e64cc868623f830e0b4a2e24df48ff42e90b605788fe27982e60bfa29688848ff1dc88fd4f9ca2e0b8a4b9364d3fa26f8d323658b624f94b133768d8e3648b128e4516b1a9a3d9172c5ca0daa76617283764fe836a00393fe42e90b6057916a0bfa0960af93e723093b945ac5ca0daa1e9172d30645aa4da501937e1a38692172516b936940645a94024df899636b8c3690d8ee641ca1ae92f9332885a6ae4d681f20a4c24617a829145ac00e4ffa4da5018e6e4fe916a4ee937e36b889e4f9aaaa81e8bf237d907240581a64cc516b00388c24ff4c3787fa0328de85cb4cca2164d6400f9368be61728c364e7835a0dc93324fe800ea0e940130dc5ca42da41230d93e64dfa4da501a3d24fea5260d59332003a36e50088924d6916a4ee652793694064df866a36b9306949935a94ac5e28756527936940690485ca8f4937e19a867a1b1837a1ac9fc9904c5ca9368e5e3938e5a50093fa00393320d5a4124c1631f984937d172cbe693694061728de23798da227f937e3978e4e4e7940219e866a2dea1ea4c14b7b34685ee87645cb2f98cda949815a2de830a16185ca371965a4df8b6e19a939e160a1dd2dbdff279d892b11a9f05172ccda2de830a07c8b6e4fea4da501a31e9ac94024e78d1a87a930617ba72a26985ca4cc892a08e866e80a4b7b2db93fa))) (q (q (ReplayFast.packedGroup 4 0x3f6a93d205cdae0b786923de45cb260903e20585ca501481742e90b636c88165008e2a945a4fd205c81627693fe36c89824d6903e4fe85524cc86be93b8e25205cdb2260935a4b5903e4fe893e259894a2578d2e500898628d8fe23f491c233685524cc86be4608e0e00382e2378a082907813e2e981a62055183260935a34b940227693fe40f93fa4b5898628d8fe23f491c233688c24ee895e24f8db242e90b61af8e1aa3e8de5276cdb2260935a4b5903e4fe90ba42d8e2e88b8d2e8ed94022618a363f88fd290b91c1260c9824ff89da9359405260c9822769405260d37e460898219da50a4cc5183460940217ba8c24c14983a9a8981460c9823f6a0da276940636c8e2a8c99a0a861866e4df9306a239331276d2d640f91da4df49834b5903e4fe8a36261898a26094024c193ba34d862209994e64ff89da22d91824f452d740f93fa28292d5815ea661b9491b246a55940fd37e40f933228ca056501a36e4d6800e4f481f68469401815ce3236c903e4cc8a3200393d207da34e50052d700393d140fd2d64ee800e94194028a4935a0d7a5264ff85e6347a29a40fa1fe8c794060b88a228a78e3224c893e250a05682b65270d7a061941c9ae394a4b9) (ReplayFast.packedGroup 3 0x36c82e228b835e8a78e3224c893e2508e1690ca0ad172c6a61c8400f26093fa172939e0038e6e500400f26093fa172939e0dc89824fe85ca4e7800e25ba2a1003c98200393d23de81f64cc4f7b26093fa172939e398a6364ee83764c1937e1ab869e501935a36b868e17aa3822cfa3ca4ff41df08a86a60774983172939e26094069cf898250185ca1aa939d383c2e20c2a70630dc22a077498326093fe00388b64f44983172939e18985ca4e7852e4df89824d6a25e276c6a60d68715260c98209985ca4e785fe0da821e8aba53a1a6a171260d37e4c185ca4e7800e30d93d2)) (ReplayFast.packedGroup 0 0x3dec96688849830138aaa1f388f21d6aab62d24723))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,55617552),(35,32935873173),(49,27836108423),(59,18151611834377),(60,7516303142908367898),(62,4261783720181273),(64,42021509),(65,48318100),(90,9019316715675661),(91,21640823327),(93,33612727962),(99,6836922119429764),(101,4582881094558301713),(119,6839052829272717),(123,12252775786643),(125,16265550367),(126,18973426985476),(128,1989234445294856774103574),(133,7507624615810182),(137,7473201540044932),(139,55939717),(141,14868009003144),(146,4511848603484516002),(147,7224499296082059),(149,7189647026187674630),(155,24602290323),(156,23376050819604),(164,9859951067148820),(174,12665898739848),(175,13834129844359),(179,13479879285156878),(187,11016496293518),(188,14246448278667),(199,34423777420),(200,19662099985430),(201,19662509981198),(202,28398206598670),(203,10066995192540174),(208,11016497343630),(209,13078217176214),(210,25543392910),(211,13078217174158),(212,13078081645710),(221,59081369),(223,39217809924),(224,39487557129),(226,21035958691349),(232,61429389),(236,39474187782),(237,10351841726713381),(238,39486770694),(239,20217230544390),(248,300148345282963164646997562500),(266,24608065672),(271,4476743347355161),(274,20492646372874),(275,61429386),(332,13284499833375),(337,8743226719758),(338,21043475934259),(339,21043474884114),(340,8328092872223),(344,32528492178),(364,854655586344896292999687705),(366,114368),(369,13081444705446),(370,17624583192735),(387,27017948308),(390,4261783715721745),(407,5787097014953344031),(409,13627029000327),(423,17618138120351),(427,66945695),(435,13081442861121),(439,4620675246528254664),(444,17618140230204),(456,34284607647),(457,9020486856032415),(460,11971017158466116),(468,11405519212284420),(469,11406618723912196),(470,11406619797654020),(471,11406619798702596),(475,60140233),(476,17208109275802),(477,31998188174),(479,15696548434117),(480,2183901959383445524),(481,4006704510344184985),(482,15696547383940),(483,31865277069),(486,19257708261896),(493,15833180768905),(495,1043991537519855418902),(501,32399240840),(506,31191304328),(509,3501489495608204420),(510,4620636067547135038),(516,27835047051),(517,8735442101279),(532,31729223308),(539,31998186694),(540,27836124302),(541,31998186638),(542,31998184590),(543,16383071587470),(546,65661037),(564,6056750865130201103),(573,23380216818244),(574,11969020535539732),(575,2291808919853232183),(577,4041639283470139961),(578,2365677428242525553826),(579,1007758352622984467915914),(580,127701),(581,32805062804),(582,57610650204),(583,25854794035223),(584,16867739141282),(585,26267917777943),(586,17615031662629),(587,7588219999861902358),(608,2165851621925595657),(617,13237654830219801),(625,2365677533796441354402),(630,25952346271),(631,6903813594526815258),(647,32400312460),(653,47270115416),(655,67224265),(656,59093152),(657,32405565600),(658,67224224),(665,28360124552),(670,8742243844310664),(677,32274487459),(692,8742592823282888),(703,13214696898576),(708,2365677427347555971234),(709,8213862748890262),(716,2182033472508149274),(718,4620674416381623438),(723,24755147166280),(724,213845),(729,8777570231616674),(731,17623906076732),(733,8530729728574626),(734,2292129427896170521),(747,4530145099213014178),(752,8812479994763946),(760,2236405857767107429538),(773,8531211577296034),(775,32407133898),(777,34290918095),(780,8986267379909791),(781,6838846670842509),(783,17625670345400),(784,27423743629),(816,33215563924),(819,16240656586788),(821,17212950832818),(825,16519568343616),(830,8989156282303138),(833,17625668504248),(834,5588619561984085017),(851,8953906156134070),(855,33484286612),(856,25854794059832),(860,30118830669),(866,31998188167),(867,17625670340792),(868,54357663),(871,8670639898856598),(873,4476807367376410),(874,34288796813),(885,11703814486053),(891,8459658733853248),(892,26267917806654),(893,26267917802558),(894,26267916753982),(895,13449173917031486),(899,6839056588161183),(901,17626477227246),(902,4620675243831819426),(903,17626477223102),(904,34290918081),(905,17557085609150),(911,9024343482925721),(913,34288796343),(914,34284602015),(923,65389249),(926,3826243852852828177),(927,7081983121665035268),(928,203559),(929,17550495542937),(930,5316572067735800836),(931,2111702527254995972),(932,7732335187937758230),(933,145115121196138077561203200518),(934,7929694120066585),(937,203529),(938,207625),(941,201485),(943,199439),(945,207631),(948,201493),(949,204565),(950,39486778407),(952,7519155002404807706),(954,1071661545736001300497),(955,19318913398840),(956,7931148401453197),(957,3418732770896904),(958,4476743355236923),(961,10102389892739120),(962,221983),(964,201509),(965,203557),(969,10384339718376452),(971,199463),(975,201515),(978,20969110380553),(980,199475),(981,201523),(982,211767),(983,215863),(984,8601228253128764),(987,204601),(988,8740407098905),(989,213819),(990,33485045913),(991,208751),(995,222017),(996,64072345),(998,201541),(999,203589),(1000,166677),(1001,207685),(1002,208709),(1003,7083676930625537058),(1005,207697),(1007,19662509981206),(1008,7444104811786046486),(1009,19323208351257),(1010,199535),(1011,208745),(1012,215929),(1013,201581),(1017,17143547129506),(1018,8282786366043278),(1020,201589),(1021,7929841245044377),(1022,4476743355233847),(1023,4230174511213060),(1026,185137),(1028,15594727956),(1029,29493690908185),(1030,1792762621681473227908),(1031,21998972990993),(1032,4124416848988676),(1033,33479307447),(1035,17143547130018),(1036,22349563349076),(1037,33750620812),(1038,2236369828554684335266),(1040,66962073),(1041,6838365632402564),(1042,4439367835568378503),(1043,66974415),(1044,25915982639152),(1045,66968759),(1046,28507736741),(1047,25549696690),(1048,2292090394021740054),(1049,15695473642133),(1060,896326703490505913361),(1077,29764273862161),(1079,24266715723281),(1082,8458429966609425),(1089,8459669358018577),(1097,1681505132091699915806),(1098,2292093899925119007),(1107,1173364702432691474763926),(1112,27836912305),(1113,5840366358307803652),(1114,50675353),(1117,4402739388914411654),(1118,4330505723871002641),(1127,12426134022531080),(1133,15973971222664),(1134,30248877718),(1136,13237654554444343),(1138,17614213505579),(1140,31721605260),(1146,28398218411039),(1150,9024343485296824),(1154,15902035250318),(1156,16593399681712),(1158,15973979624132),(1169,17479216169535),(1170,66962079),(1171,6767923448282655),(1173,4329866903317935135),(1181,17143550281313),(1186,34418831553),(1191,7473269964059214),(1195,12428826978315801),(1206,8458008254519824),(1208,27017157767),(1273,8812407777738911),(1277,65383065),(1296,34421680268),(1300,8988607743362210),(1304,7223873141223953),(1307,65372855),(1311,15971962392711),(1318,1885176131572788641304),(1333,5588936221332884502),(1352,8951012513054239),(1353,13215379258935),(1359,17143547118745),(1390,6345191731852225033),(1395,55405747),(1398,66971873),(1399,11704364726321),(1402,9024343486066841),(1414,67236577),(1417,33470905528),(1421,14539888233579039),(1429,65635999),(1430,65885834),(1433,55918751),(1434,8389986462291622),(1448,1182874106877147323383450),(1451,52765673988),(1452,166695),(1455,10386271933336068),(1478,1894190812847936004),(1479,34291162807),(1481,17625656946352),(1482,24753668902409),(1488,18151609473545),(1500,8458432396976152),(1525,34288791199),(1526,17623370752623),(1527,4620286971789734448),(1532,1894190600643678724),(1551,114340),(1557,7895069038254656),(1559,29976774796),(1571,2272847610726866517004),(1583,114241),(1589,31733926048),(1595,15349992996929),(1598,7895345015078976),(1602,15349990889534),(1604,896254645896069791254),(1606,29976777892),(1608,4259434681170759812),(1609,31733932192),(1611,31733932196),(1613,53549703),(1615,13690644608066569),(1617,4476744286105113),(1622,16929735402646),(1631,8465531026969),(1635,2216351953543465549336),(1642,34418286762),(1645,8458007302381577),(1649,17626477223095),(1654,3826243522003241536),(1658,39620463108),(1666,66974361),(1667,16386830994574),(1673,17140997254809),(1689,34425106073),(1691,16863704746637),(1692,53560973),(1693,66946719),(1701,55937177),(1704,63281859),(1706,53577357),(1724,4257882987718301721),(1725,4401152097280864789),(1772,5992634760854028),(1782,6907425749764101),(1805,2253678528049456635916),(1835,8315216172996622),(1839,4617888244906876945),(1848,1126065607756308750810641),(1854,9020686553354812),(1864,4620284498969406008),(1874,34404386976),(1893,17556937978518),(1903,19662509993503),(1924,22860613667),(1936,6697148184820784),(1937,15966585571432),(1954,9023165033402429),(1997,14183095656984),(2031,4402421487757457456),(2056,17209720642187),(2057,56404766239),(2058,25543392918),(2059,92324437),(2060,55465244191),(2061,64852633),(2062,16248964701756),(2063,3718016174548615185),(2064,25854794034713),(2065,32399263385),(2066,8530935485400226),(2067,34426711278),(2068,12885191691621903),(2069,1750639673706313776),(2070,34290123454),(2071,48053913),(2072,63292064),(2073,67224280),(2074,15489718391438),(2075,31998186143),(2076,2292093693768267320),(2077,15489719176334),(2078,27836912270),(2079,7050021211508794),(2081,6903811391202546714),(2082,16383070510219),(2083,1043991431966739938842),(2084,27025817753),(2085,13353362459780),(2086,25543126158),(2087,34284600503),(2088,16455554409626),(2089,2347068377903649103002),(2090,31998186126),(2091,21516594318),(2092,34288812751),(2093,193345),(2094,1118157802926763438128),(2095,1173551656130955472944),(2096,62740106),(2097,34410422432),(2098,34418819760),(2099,33611404939),(2100,29976774816),(2101,32266361032),(2102,211743),(2103,20217227660815),(2104,59091616),(2105,104107),(2106,1804118820294498826),(2107,55939732),(2108,6836920641457284),(2109,15969948349064),(2110,63281803),(2111,14937676148390),(2112,21998972991032),(2113,16524543891627),(2114,62215821),(2115,28506688165),(2116,4638442666026172607),(2117,27432946341),(2118,65389239),(2119,20287294824976),(2120,16318115456154),(2121,4475093415652895),(2122,16315023723140),(2123,4439367835568381575),(2124,4511953607518947994),(2125,22280833894933),(2126,191337),(2127,15283954463882),(2128,6489413230045743153),(2129,14250877730458),(2130,10774465837557287),(2131,5840788570236004868),(2132,7085755747341444),(2133,12674634408300583),(2134,4511425016630686861),(2135,15973979624072),(2136,4511953607518925965),(2137,151333),(2138,17144231334584),(2139,33484280503),(2140,2272432997678289333385),(2141,600790978725648272808025735),(2142,8811376984807051),(2143,16524545479372),(2144,6836922255742086),(2146,14504285088001032),(2147,16590437715140),(2148,31720020005),(2149,3429220652639612447),(2150,9856648229432337),(2151,196417),(2152,164639),(2153,4476739051614225),(2154,65389209),(2155,219935),(2156,8777776389260450),(2157,14868010840724),(2158,17626477220583),(2159,2292127782252592666),(2160,9857680237408788),(2161,15971963998856),(2162,34418831520),(2163,65389216),(2164,6836921314907270),(2165,4476807771353143),(2166,2292129221737740344),(2167,17624583205024),(2168,4616691555724173832),(2169,28630398105),(2170,42022041),(2171,108053077),(2172,7427572280066060822),(2173,26267917779511),(2174,17555603686562),(2175,211839),(2176,196449),(2177,9024343485289144),(2178,8531211309384866),(2179,3418733988575288),(2180,17135753573012),(2181,50687647),(2182,3418733584072218),(2183,16930540973718),(2184,33462235798),(2185,16799417837709),(2186,39219120644),(2188,8988677133927586),(2189,34426707134),(2190,34426711199),(2191,19662509981209),(2192,33067462279),(2193,32140284620),(2194,34425122999),(2195,39222266389),(2196,220001),(2197,32808217284),(2198,32805067465),(2200,1173121463805031446),(2201,34289608370),(2202,14595412521561),(2203,21043877537298),(2204,55941304),(2205,8777913827689634),(2206,215833),(2207,181017),(2208,9716665983969796),(2209,29039083673),(2210,67234035),(2211,17618138394272),(2212,59076255),(2213,1182642709813306566711940),(2215,34284613792),(2216,30255710880),(2217,23932512403),(2218,17618136285337),(2219,50672264),(2220,67237077),(2221,8389984580607114),(2222,66945719),(2223,55465242143),(2224,16868546303180),(2225,8989020060222626),(2226,196473),(2227,32931922074),(2228,2365785303046307806370),(2229,16796194261652),(2230,6128983214411520585),(2231,67218124),(2232,33462238873),(2233,26328300025904),(2234,2292093693767742993),(2235,1043666468899693278225),(2236,2290839871045146),(2237,4476739051877944),(2238,59076249),(2239,110805),(2240,4042487016464613393),(2241,27555080325),(2242,3912342493732356),(2243,17209049584794),(2244,17074703667395),(2245,8743226719766),(2246,2291115287920153),(2248,28321164849200),(2249,66974398),(2250,17625670316183),(2251,8323796319769),(2252,8315627931721765),(2253,3418733988048944),(2254,16240655521829),(2255,19318912872496),(2256,812829790063401643028),(2257,63292105),(2258,6782042341648674872),(2260,27425315460),(2261,109209),(2262,4123454769736196),(2263,32797451427),(2264,34418802329),(2265,6781620129186754616),(2266,25854790888985),(2267,17061146143),(2268,34425131161),(2269,11407240419611140),(2270,51304494647),(2271,66974449),(2272,2292129433137478712),(2273,66970271),(2274,32400839327),(2275,64084123),(2276,17279518606498),(2277,28321164851248),(2278,26328300023856),(2279,17625670856888),(2280,13268983380734000),(2281,19662099985433),(2282,4402949244878872597),(2283,8670227180917398),(2284,67232485),(2285,8989021002106018),(2286,16385488820896),(2287,16040144767620),(2288,34284596895),(2289,17143552902306),(2290,63292097),(2291,24603604110),(2292,59064473),(2293,59085472),(2294,49888921),(2295,4261783857282585),(2296,20217633197574),(2297,8743629372950),(2298,31998188230),(2299,7614489052653700),(2300,14114656162437),(2301,66974367),(2302,6836922120737924),(2303,51430864984),(2304,4476739051877913),(2305,7893821484461105),(2306,127713),(2307,65397473),(2308,115353),(2309,8741145934869076),(2310,27566086283),(2311,4602484093718705294),(2312,9023997737010338),(2313,109257),(2314,27836125838),(2317,26267917808190),(2318,26267917515835),(2319,14045656717961),(2320,4476743348141593),(2321,53840011),(2322,13764335571590),(2323,8329029759496),(2324,2742663666841956368),(2325,67224277),(2326,34426713271),(2327,66962103),(2328,115413),(2329,8811376985315972),(2330,66928281),(2331,33618519735),(2332,16929735392918),(2333,4367592540483716258),(2334,4620674420012319906),(2335,17624588196552),(2336,31729193605),(2337,7613663612571753),(2338,33067462294),(2339,1117615574777223197204),(2340,2125490676725617083546),(2341,13764333998724),(2342,27425327757),(2343,13770376155782),(2344,16386434632887),(2345,48054431),(2346,27417975428),(2347,14246448278663),(2348,4186954940561836165),(2349,15695473642125),(2350,34418831519),(2351,19670831480345),(2352,4476740930649617),(2353,64084171),(2354,32811096772),(2355,32812407492),(2356,17548070436506),(2357,66970295),(2358,4472890089827865),(2359,4186389996666695812),(2360,33462235784),(2361,16524814698700),(2362,8989158978454690),(2364,38401764895),(2365,17131724417160),(2366,6891571704803900954),(2368,66974446),(2369,65389215),(2370,66940575),(2371,6836922254167172),(2372,32400841358),(2374,32811073684),(2375,1792762621682012202116),(2376,17615850340921),(2377,63292063),(2378,4476807771352601),(2379,16864778488452),(2380,16864778488461),(2381,31729202828),(2382,16998448837268),(2383,8950049094532639),(2384,31998186697),(2385,15967662721160),(2386,17004905992840),(2387,16800081341604),(2389,21515020424),(2391,14664677542548),(2392,15348374513811),(2393,4265288415329817),(2394,30253357703),(2395,3534842632115397881366),(2396,1117904826879797113366),(2397,16313948932740),(2398,4618594269879642672),(2400,67207870),(2401,10068163423646225),(2402,8390194910039181),(2403,7226149638837894),(2405,66971841),(2406,15973702787238),(2407,7085412149957769),(2409,13238067549745208),(2410,8740416812575),(2411,28642218649),(2415,4006810751191576243),(2418,8848419876603042),(2420,7296518382493316),(2421,34426708663),(2422,13834340398041621),(2423,8743639346719),(2424,8740414975519),(2425,28963814796825),(2426,32397160631),(2427,63275703),(2428,26267917514271),(2429,17624593440432),(2431,16383072373919),(2432,3500820990655270020),(2433,13764332950150),(2435,67207863),(2436,26267917517371),(2437,1750498728841849876),(2438,27836912287),(2439,27425315465),(2440,32400315588),(2441,32400841412),(2442,67224263),(2443,17624188952206),(2444,4476745896717849),(2445,34418823840),(2447,29046950533),(2448,8952248132759136),(2449,2292090394023583775),(2451,17479206497808),(2452,16593240528004),(2453,17615852960293),(2454,27836124351),(2455,31721543205),(2456,34273848982),(2457,15421656855129),(2458,47276933720),(2459,16315023723157),(2460,4602484373706075810),(2461,8597104271353904),(2462,6414433838246534),(2463,23666968716),(2464,13237654558633497),(2465,31719973413),(2466,17556534023823),(2467,32677944012),(2468,14870436743177),(2470,17626474059454),(2471,185097),(2472,529875341137305143610372),(2473,42024596),(2474,25543392915),(2475,50675348),(2477,33750620868),(2478,6274935718704688),(2479,2021314014958602756),(2480,47270115353),(2481,8495331539504270),(2482,42024588),(2483,307639654057564713615372822),(2484,8742248554809544),(2485,2310066203854309004941),(2486,15971559771272),(2487,28642218644),(2488,16936996032198),(2489,16937400258246),(2490,16590437715080),(2491,9859946764315668),(2492,14870436188295),(2494,8174891946811016),(2495,29175922847),(2496,47276409436),(2497,50675340),(2498,16520094728728),(2499,34418829984),(2500,4476030499710358112),(2501,6836921314120841),(2503,17615046121532),(2504,8459670165489248),(2505,4474621125498032664),(2506,4476745898278425),(2507,67239660),(2508,66967745),(2509,17623369205864),(2510,15489718126728),(2511,66945726),(2513,32528492181),(2514,32528492187),(2515,34404386956),(2516,34425391821),(2517,34405959820),(2518,67226309),(2519,66955969),(2520,8425382912039089),(2521,42021516),(2522,4295746323652600430),(2523,16524545464485),(2524,16524537583269),(2525,31326309001),(2526,8777846450663608),(2528,31328406153),(2529,16248588311242),(2530,16592185695949),(2531,65383108),(2532,33484812481),(2533,25944205452),(2535,11439870881041412),(2536,9058697573914277),(2538,67224217),(2539,14177456166025),(2540,185127),(2541,10387100467251272),(2542,2021314014958603782),(2543,61975200),(2544,14177456167561),(2545,32926676108),(2546,17556947698329),(2547,15350397234854),(2548,39487557135),(2549,66962136),(2550,14177456167558),(2551,39489129990),(2552,32140284639),(2553,39474187791),(2554,3500680253165605508),(2555,39489129999),(2556,12674085459118152),(2557,12674015933009969),(2559,52237462567),(2560,61971139),(2561,11770662554756),(2562,20217230544393),(2563,33468268697),(2565,39489129993),(2566,8740414977567),(2567,15421668110873),(2568,4583551945507108383),(2570,29967847559),(2571,67236588),(2572,8743226719769),(2573,25579782195251),(2574,65394881),(2575,130753),(2576,56732355),(2577,4476743353398815),(2578,21041730053650),(2579,3981271624334865),(2580,8945497905315344),(2581,4582423495455047223),(2582,8947705116392976),(2583,16378902418055),(2584,17479191789072),(2586,1201699009626303625254030),(2587,41759380),(2588,34425369253),(2589,10071468409634321),(2590,16524544690380),(2591,142089),(2592,32808217236),(2593,3811544745261477166102),(2594,4583833215554373790),(2595,19662107328025),(2596,11263474171408401),(2597,64073941),(2598,11266773109733393),(2599,8495820632842407),(2600,17692763441300),(2601,7859195335703613),(2602,22005416229947),(2605,17479191248400),(2606,12515685449232),(2607,12668854413458),(2608,66940569),(2609,32400839881),(2610,12531010440324),(2611,14040288801421),(2612,16317707262600),(2613,7084654624051335),(2614,65880204),(2615,16929735394966),(2617,12252776573075),(2618,16934844335766),(2619,2254762350482360162346),(2620,42014853),(2621,8315629300930608),(2622,16317308572358),(2623,4474697432590),(2624,13237654827074073),(2626,4261783715721736),(2627,4476739051614256),(2628,14539889302847001),(2629,3500503231390880388),(2630,2291046163693078),(2631,4474699529753),(2632,2291984841444441622),(2634,13837357108357),(2636,151309),(2638,25953923232),(2640,50691232),(2641,35581873670),(2645,81561),(2646,34410426528),(2647,2346418198381762461206),(2649,19662107328022),(2650,8743629372953),(2651,13483945434059320),(2653,93843),(2655,16383071558791),(2656,17626462190652),(2657,17615853013034),(2658,50672268),(2659,3886359492452067062294),(2660,8952248126176799),(2661,25924320148030),(2662,62215818),(2663,8811376984795789),(2664,61429403),(2665,55941280),(2666,32797436037),(2667,27425319565),(2668,34291178679),(2669,28870920663088),(2670,2292093078379196447),(2671,30249676976),(2672,17620693782725),(2673,59081392),(2674,115393),(2675,4584398230452530326),(2677,8425038900453512),(2679,65874060),(2680,293117888229838530828841494),(2681,3699312110342660),(2682,8952249468354079),(2683,17209720673419),(2684,4620178930262112825),(2685,17556412662946),(2686,2182033196957318681),(2687,34288796834),(2688,137993),(2690,13237654147853849),(2693,29764273862673),(2694,8743630960184),(2695,21998972989457),(2698,16520375747130),(2700,8989227831878287),(2701,32402414240),(2703,65657045),(2707,4638654321209217728),(2710,22076029452862),(2711,4512201275197457570),(2712,4512200447205404322),(2713,43109365848),(2715,8950050327179927),(2716,188199),(2717,29179614350),(2720,4584399468476055612),(2722,66970317),(2730,31998188233),(2732,1163494918183321801921668),(2733,185157),(2734,1034912775659350690308),(2737,9024480646367892)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35130,get4 s35130 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35130 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a98d562608b4a73b900615b8ff2a0d9d658c5e3168c7dd621229d6d8c5cdd61029d313e8e13601988f23e862df67a83b98a3cb02028a7b9897cb02028a28d887dd32751847274f61a32888a2a39d617f131a04d75ee33a375c496375594f326a17d5abd6ae40158f701ea575637c04a20a91655f2cb02a0257a75e99d321249d6d5e9c46e1199d3d592cb4a9a780e9591e7b22d2563b3cb838158bc2328b555ff20a93b1577d5de57f962212196271169d6d588dbbe1159bb557fd5de7589bba11b9d91577d5fe588a25e11595dd3e8cfa2081562357f9d6274c847a75b56132fb8dba80855ff57f808205895e663698de8088dca76155ff020816257995fe11598e6638a0223729dad57fd8f263da0223729de5579d5e657f9d7a1159dd957fc48a1179d6d579dd627688472764558723c80668d654cb57995864f8851258495fe53280fa5a7561358897c258497ca4f8a3d62329759588d6125f288ce4f856134f88512579958658497c25a7a8fe22881665e98c2e231a0aa5d656134f88e5a9ea94ca584969d585c0f64f45613579861a5614203347820157fc16e0db97c1579d3e2579835e5f088ce23188a25f2975a8e297a5579d69e9299616a5594ca4f882e226585ee19c830a07ca1c289e8f86a24501b0639019571cd3688751eb1a191e9249d06a3bf8dae2498fbd546c5eea43545b912811201b83053c1c6761798f0693c53632818ef9495ca2e929a9cd465d9b266b85a6653519336da46d45acd1208c89168acaac68b7424302682420a34b3b9a68b39350cb868c74d3b0d9a2a130ce4ea94047874f98786410963a45a951a8d5a43258b47874f98c3224f925654687860d7a29d1e1cc324f98d2e5918786579963a516936217b899634e8d4236c8d1624f9192465a2fe58ba02e3f88fd23598cda378a04a22e9611495c786579945a4d88c324f98d2e59185ee14495c6495866a1b6c6da868a23d4f9d64a45a951a57f96224f99645588c78657995fe90ca44292b962d57fd5fe059963a30c895e4d88172588a0765848d1607d964686a945a08fa31657155ff30c8d1615195c545acc32259919246582e245a963a0d7a0ae0c2822a084818d45ad36223188ba43a95fe986961130cc7865799362144a4ee589951a45a963a464919622e8c3193bc786579a4ee591a55251685ee592a90e5716553589a9565464c3343a8c3258464ff0d5a2e193bc91258ba4fe3fb8f8e93b4d073408de63768d069728d8d945cd0236c8e2a37664ff45aa02e58e64ef4d88786579a4ee38a964a87e95c593bd36234087865798dda5718db2592a1fb19e901d589e1fa93b962e589964a36ca2b1589d16a58ea4ee58ba3565168786579a442589964593bd16a90c963987ed16a58ea1fa5928e2a591a43258b87864d895e6571861a92be35651664331e19362579a02e3fb8f8e571925640761fb45a878637a962639d58eb0fc84fd589d16a58e93e7244962e281a5aa571516b1e195e645a8d0259193e6516904259295c619ea61241d8f8e40793614f9d16a34096461e195e617ba43287e951a0b8a2ce63a93e6592962657153e736c872238c93e637761fb45a8d025918cda1e195e6464919687e643345a8d025918cda1e195e646491960d7951a87ee72a5928db238ca1fa385634f08f85ee418516b576964a1e195e6571916a27f82e2376951a3949646984907286ba4be904945945ad5da592878657995c619e916a51696260d7936254682de08f851219aa261589e46258b916a516897e1e195e646491960c3830a873807e084964698485ee41ca1fe86ba4be546818e82b823a87c516b0dba1e93fde27aa6d4e0f28daa163fb47874d88e0e5468786516916a592a34e3c0a27a5898ff639896398d3e4be57156271e1945a3fd963a0dca63657f8e0e546823e86685dea564ff73fd88ba58488c657f90eaaaa84f281e516b1aa8ff7383951a1b1a9420dc963a05b96468d39625383c6a60d691924658e0d1e1d1924658786584916a58ea4323fd951945ac78658488ba4d84787464919645a878692b96391e1e5ae288878592bd16a96b95fe231936145ad62e45a951a0dd963a80b8fda571a032a0f964990cd63a39b81f6591642f25787e58d3c61e19095e58c7c9b61fc629b0e6839217151672ab91658a5c35682b628f0eea7b22d04dfb3468df96f6c0566f6625f7589d921189d3588bc16e07d61871d8884521fc6be0698e2627d89fe21f89620d4617b098a4ad85cce628a360838398baa85e844d7f8cd027d9c63630f51830da91817d7c5e687555cb19f867657254e714490c9501d6fe553940307d97394ffc0be13e53fb4c881f64e553d3087a555495c67649553bb7d79f663159f614e7c1360b881a94dfc476787535b0e4839613f5333096a2954c1c0dea4252d780e9fe231b9fe9476d1da9a1a65e7b151db78f9e6a1179e252c4c9a22c45183099862a8a1a2ae24fa17142ec21e8ab840a16250b7006856140fdffa3559fe5) (ReplayFast.packedGroup 6 0x14ca50644f90763fba37a37d918646e918e49689b690d51bb1cda78e481518714c8892941928944fcf8e45f867a461913e46e901e42951bb224853144fd17e46187369e38532941a81e285913e49688da1e591ba4a2d35a46351bb091a56e8de51873e3a50619e89b690d918646385e284051871cda78e19e853294592764619072894a02e22792a9461e37a37d93e545fd0b2945915e46ea5064b3a02e3fb8f8e45f901e438517f19c935a46650b314ca51619da23e8368f0a3f69076244917e42c8df64b3a02e4ae4df736b8bfe37d50b3945867688fa0da3f6891245f90b2461920780b92764aa51874b08d021828e4e30f50b30b791be8db90b246151bf4b392ba886919945fc6760c6853294586c600f803226b917e39481aa438a24a05c86c2737517f26b8a2288f8f0a41d831a0a08dae8db917e409827d46ec7369e392b944fc73644f517f3458d36466867a37c513f9e392a5440c6ba8c950b380b918d303c66a883453314c90b24a845334a2910214c913e08f8c0e4a6a3e646f4c0f46f928e39489ae14c913e8dba24a45f45334a38532941929914cd28a4408532481928e46e917e178824630389960d782e287c51bb8a4928d303d28e14c920687f91ba44f91be36b867a984a37a37c929a45f8d1626b8c0d4a3c53248191be4a590b24a89ac24a38a063be929a96a913e80b8fda87fa37a45f935b18293596b0c53248190b24a891be19e8dae4a291021cda78e4a698bf19a8b7942cda76945929a44f928a440853248191be18690b1599c0de6b0528b4a2917e62f913e59992a28db91bd4a2d28a8be929562fd6664a2929626c8a220d8825ea3a98be45f8d3649558bf599928a4a5836226c825e288859e8b8a9cd599d28a41092954a2c53248187366a5928e4a292a228a9a7636c913e05d91be0b48676886a8c245f528b1cd9a964a38a06a55913e96a91bd490d8be68951bb80c91bd14cc532a0f92a114cdfa245f91be14c9296398928a25091ba8db913d14cdfa245f91be490929a85c92a29778ffa44f8a064a3853259961737e8917e46f86ae9cf8db238d913e19ba2b20b7a21a4a35fa37e8910246f92424a6a21644f823e8f9a2ba4a85fa37e8929646fa3568ae928e4a88a06885a5aa44f5fa317f837285c5243244928e2a6804218b8e6e4a5a5164a8924245f8562978913e0d69fa1490ce5642c8e6e4a5a24a26d88c64905d7b75ea21d90dcd36303ca2e09da8e914cc5320d6913d302c9ee2788969296cc0a2968c0d8c7c6765b44d4734d8d4639d4ecb2e48ec989fc1b2736620309185ea9bba27e9c05fbb36ba436880a701242c90a1cda78d242c9a22425fa33958d02363a31e1ca5ebf7e89fba1699ebd93ccdae2de63832cfa38193bc94246ec6a646e6473091a471866c682091a19aa218ee591fce5a8d1a066266a47d92bcd1e19f825292b64eb38c8a3d080c2023e164af8dba6cd91cc0de26485e23fdcff60a6646f17a82463478682a43a9e11b7cdb21b761ef1fc87ea1daa15147ec1a6944519333d9191187cd3618791f9366cd362df861e3664dfb34685eea5b8df947ad1ea87b643326c8e724a263231a0a2be178a32147ec9ae39991f98e5e0328e546a31a891818a5c25e8a5638b13284c60d2635b8b98df5859e1660e0633b1a983494d6c27634da47110bc3920e3842d34cc02e00e81aa4d64b5734c8b56366472714b87258c7c40e1635167015916509fc032010827ea3a5ea308781057a5de967a986527a8490b9e38cfe9d6890942dcd1283b89168b5a57642d85958c5c07e0c26283033a9093a2ce8a9f76157028a0de05e8ec63cd4dd72e7a7612adcdd62ad8bc688760a72808db28294ad72b5a4b56bbc28a6bb4ab78558ab611784727649dba102840e0f99aea7759d562c0809e1f4972a400900e3cb8eaa0ef85a676c856e73da15b0a2804e03a61572ad845e11c8dd62f1a21e1019d91853cafa2d1963b58e9001760cb022d1a7b28374ecb3168b06218817e3018f7e3b25647021a15a9194fff3cb900e3aba80a2d285ea03a4bcb2c087ce0158aba5c683822f2a7b5019c0663ff4d5f019a14d2adcdd674c8ab66b8840a8c74ab75919d6a3759d3235787ba2ad9d82161857273b9d6e759804e0a2848a0769d620f99d4e027a359591cdd674c84068c74ab73759d322ad9d4e0f9a31d2adcab63759d3235787ba027964673b804e0a280ea3ab8fce75b848a758840e75d8d56855593f076993d591cab63759d3235787ba15b9d6e759848a1699d621039d763558b02591a3e1357cdd674ca3166b8a31e10383e61019d767539d6a2a98b028ce9d722bc80921e288ee8a09d823558d5e15b9d661698ceaa02902b3cb9029357c0922bca2827608d561e28f9273b8d5e0a287d252b62830248af21e288ee023857273b9d66013828a076a28264f8ecd8cee31e3759d321039d760f99d4e2c0a3166b8809e1019d6a01587ce8ce9d82161857273b9d660a281da8d6c0ea64f8e9d8cec7ce)) (q (ReplayFast.packedGroup 6 0x1fb865640980f226686464b0914a147a4a60d5910a17ba90e45c47ef1959026266888219187ee430a29242147ef1cd873a43089aa8f5836e1f9a28241f465740980f22668882191853219587ee430908e8dba4ea43847ef1cd873a05c83263c08f0a3f49076984a84e1e192c24b78d1e17989aa410911a38c8db2265a90a37680ce336a3661fb465740980f22668882191823a008804200f80322858786449918e26a865642390ee14785eea4390ad285d02603c899a220864608e85e644e91524b082e226a835e195911a265824687ca1fe9848a1544ec64626680f244e88a614c513b432908644e8f8287fa61269d90e145cda764b3513b19ca8a9447c51e1ba50ff14785e61ba50af008804200f80324499a76466502703c85322289025285d13a45446ef19a86ed03cc882811853228580f2228907d03cc532191888226680f228590fe1cd873e5f5a62242b88a243850ff191899a8cb8a1614c88a242150af3be8886281a42649f4a17266864643f888242c910a17b8a16a8692cd285c88243f90b203c97d61ffc64644290c226685ee14c803e00c914a0de81aa05c860272140f32668882191853242ba04603c465728b825e8f686bea7340f342c918e442890628587361cfa6224a087fe091867234781f64529a7659592ce368a6128bd906a41b8f5e90985ae4a9865603c50af14c87361cf88a2221a62242b50ff8118881291c0ce921499b08e864629192c6220899a4aca02e3fb8f8e43f92e619e901e43450ff08e864629192c614c888245c911e26692b280b8fda836a23e43f517345ca0464b4517322792c543fda764564a4708e88828d190d214c88a64b448832208a4614c90fe496889e49850ff14c889243f513b69d92dd43fca46220a72137ec24695c4a47220864629190fe47d8dfa08e913a14c4dfb47d823a14c917247f867a37e88a641f4dfb2ff8dfa22990a547fd27223290e145cc35e45c51f708e92624b492de346898e14c87960d7a4a64328786179a19a446917326c917143fca46220864608e853243f91524b492de984907286ba87643250ff08e853243f913b225926943fc53243f88a642150ff1918a922208a862918c4e08ea31214c90fe2638b3e44e85ee226a9ba438513b2cf853200f803206a913a4489ce241f513b2cf836e7809c8e2ff817243850ff49ca61241ca1ae92fa41243f4a47191823a4108a4649a90fe17b9a76a479139291c88269d904200c823a14c803e06a802200c81128c48e32291907e439911a05ca7267394a4729191f622590c947dc0de8784a47456908645480de2cf9b85220ca466a88532220889a42b51bf0d78a4945cc25e4954a47291864608e926a28c917244e81f66a8923945cc23a49a835e929917219c91be39086be77d51bf5958da249c866a7d74a4714c8a4649688a242951bb09da099291c5322248a45461df067d6845e7fc517f08c8915291c53222690c1266c99ea104647428864614c88a6489464708e922e14c864648d917e42ca4c247d8736008803e00c91320d78a463969aa28d8899a47f816243d81126768152599517f228921d42cc7361ce90b1191c27e191921d42cc9aa8634647390853228f889a47d423b08e864609fc8a214c423b14c823a09f8646487a83a42c888e4a050b314c8be622992c137dc2de961464737d8646a0f90e137dc64608ea51648d464708e86464284727423a216421464719190860d68df639a862e1c94df737d8532409c89e4324e3f244800d37dc27e4304647191827e43086920b7a3a68368f0a3f6907614c8df646e4647191907d333e192333464742c902638f821e0da86460108a9a16785620ae841a1624e3f42c86460108a9a409859e1588a9200f8a8600ca7ca38f8c4e45f825e06aa2ae087858a42e8a9200f83ee8ad517f42c836a8884f7b0b7859e8db91bd38fc36a39a8f7a38f50b309f823a42c8531409c27e08e853240990b348788a2428502709f90261a690b144fc8a222793c142cd0b214c502709f853240990b346388a2423502719182665714d2f1e188a6423427f86a823a09f8e6e941913109fc23a09f8e6e428427f0c6823a14c803e00c81aa394802200c8a3e044827e05c8e5239b91f60379ad909fce6e43d423b42c823a26b827e34b902643b4d2f86a823909fc23a45f913e42ca1aa16789ae288827e34ba36e448423b08e90b2442917e44f9242682a82145fc23a42ca4fe941910944fc23a45290b290490e508ec532461917e1cd823a9e3914280b8fda87f913e4549206682915d481c67a37d513f008804200f8032393a37e457a37a699912508ec53245f913e4819d9608e8fbe8368fda228a02e1cd9a96003513f14ca5aa2279276281913d481c2de19d8a321cda78e49091bd45fd0b245f518742ca4fe45fc5322279276446513f1cda78e4aa50b345f867a42c85321cda78e44f9142461914a80b8fda87f8df649d9151461cdae008804200f80328469126178866a875513f45f867a) (ReplayFast.packedGroup 6 0x103994a65e99960278b0249699921f38a163a78f2e0ef85a615c9975496c09e152991616198b201388de84387ba15c8a164969975260d2b21529916237894624c99a226083e6101840e652997a6658aaa35592c61fca10d4b1d9962c09826027854a64599921f38b4a4008f2e0ef85a615b9975260c54a64589821019979260d2b260998b2013854a64588de0a283e6103994a665809e2c08aaa3558982664a10e1ee96494acc54a10299154aac07a84a52a72ac92872c08b45357e13622c8d5d2b1c4c60d4454b152997a4ac83f6652842266592a660992862b18052859837d4a9d2b2152841e65e50e71f390e54a1d9a24a192a337499a54a5c932327a0654a1d2866604f1f27c8311152d98215292a5168c702669454b1529296636454b660854a65284b623988ea16883c215845a366286ca177894a2539976173864e16895ad3c4c09a06e80e5152c54a23792a23c78eaa3c48aca2af8ac62ac999266699a2665878e9e09866609805a02792aa03980e21ee828a02398b13c4c54a3c484c24acd2a66604f136608f124a9c47a65b4f134a88f12664806a627a30a66784c61524f134a98f114aac1ae071989e130996d4a9cf223f38f1e3aa88de02192aa665a7828ef98261ee80520278a164a952ab237878e66680862c08c6e2d18b421ee8d5694b99a14a9d29a62c52a34a888de4a9454b237854a4a9caca2af9992666878e3c4d8661249981152c54a3ca8f124a8c37e018805a62c98664a6c302636454b66285aa237854a3d48f0e4a6a3e20ef9996293837e01a8052664a782609529b2378002027837e88a98262b299969e09991152d98266285aa25285de25383ae17588e623a856265d8eda1938a5e15252971c499a54a3c06e23888ea049a9154a2d28664e847264552871258462666528362e828a60d5277608828a62b527324ca30d49aceb60554ecb06d8ec9498cb069fbaa72301525b64f8e9d495c0a2218924f9fb92433cd8ec605f523b1369207481923a490848a1179bf9490dc0a1159c5948ed206123845a1219ef9481d20648e9bf211c9c1d48ec49e11d9ec5481dc2e7b5846e7d351ff47f847e123845a78c51ff47f9be21149c0947fc45e1209bc547dc58633351b345c970539ec8ba39e519b23188ce5d4518f2378a0125dc9768b6518326e810e871517745d88be22d93bd45dd3b2233974d219ca262518866280517353297cd454e0be532513b7449b2e0a29ee9449c04a07280e53b2c0a20468ec9446ce7635f8de1442dc36709475b1f38759197c68619750ef07499b5439c0565c650bb01597f10a4c9960a4490b393890942ccac2561466703d86652aecaba8dd403b00f803918ac62a7a850af0339bd9423c35685e4d5f2b08d5d37dc27a37d5027091a98d3dec60245d43e38a683e13c2c2faa334e87265a48d380df365dc403b00ea58d37dc0fea354d2f1a1924d2cec2329574a170a280e9266c0861e388429b6a575220e57a7e5487f31687850d1ca2e280894e0d147ff22193ed1fbe70a4c294ea22f94bd1a8c94e28046579da86563178c6677f46577688c567674533312887d0cfc6be31281a62ce887e380a41d03cc0f214c909a0cf88a2473433f426889a46c90b222991dd0c9c35e0cf427f34782463f0423b23c9d2503cc23a09f80f20c9a9ca4b1432708e827e0c992d222785310c9c27e08e85320c992c62219aa24a143278f280f109fc6a2195827e0c980f207da3ca4429282aa2832608f80f219586a20c68a9200f80324b38dae346869292f8f023c28f5e41d8dfe2fc852e06a844e13f85020eb869a46385ea53546a3195832603c816e3979de62a4803e1139d86115852e76b4657195827e0c980f214c86a2227910a08f90c28f98df64b38f02965a2ba3f48cda810918d1a8d11a08fa3e6a0f92dd195c0f2398a83e03c83260dc823a98da312781827e14c8a922a18c4e78386564b78b3e49c46573468bfea0c911909fc27e0c980f214c86561a69181195c6560108a9a158836a1cd9a9618a837642e871619b8f7a34b46570da80421a8821e8ab8e368aa840a18aa8bd09fc0f21fb827e19590e109fc7ee03ca43209f86564b347ef03ca4321cd9a960c9831a14c803e00c81aa1fb88a205ca4320da8a9200f888e4a0844e2f98ab672447ef430a846003465700888e228aaa8a36ca466a624327195832603c85321fb9086a7188a245247ef14b80f1195c32603c8e5e172c35a172464739ca4ee92e433f93ba2a10c9c0f2a728326452915223390850c9da7603c8626885823a28b8326a73835a191833ea4e46470d6a3390c9c0f20d6a6fd03cd02603c899a220864614c86561fb8a160c681720c98f0a41da61242387fe3a192cd423c7361ce89aa8f5836e423911a9a4a909423c1720c98f0a41da61214780fa93a9121285c7ee19580f226688821918a1626a908e9299152147a29e457a90e17ba286439508f28587ee19580f226686460d7836e45490e614785eea43a45e4574a17))) (q (q (ReplayFast.packedGroup 6 0x76443671a0898a1b8864694a41df5a381de0d94363262a1f61789972091906e89e81d20a641df0d895760d6836255d82e249f927a9ab81de0c343631a7837658286120d897aa00388ce97a97ad0ddd68e0dda36e5ed469f5a383765ed86920d897aa52e843e5ec8e5649f927a1898d05191c9caa9943770dd9576586a83e5bd461b0da9de50ddd68e1ab83675bd866a66243630d9957666196f60d894ba1c897b66608e6e5ec436765e836252e87225ed899634683660dd97ae396a346003974a037861a5bd9976582a44e1a0a19a2cba4721e5850e97d9795186c37619197ad0d9c36252e85ee17a96f65828e620d9869d0ddc00e1c897b60d894ba232974a26a8d3a5bd9976147a46e58243631c897b60dd96f6186997655d960a8d883621a08e5239697b25eb85e6003851e8f5974a2638b3e454472338c87229ea94b91c8d27e49e87223928cfa8ae95765ec960a5a3a566665ccda57647235bd861a1c89575662c00e66297b618695760b8833e5e599961869576662924a5ed598b662968d664c356779598b36b800e6649796662960a65d999722897a9664cdae18695766628d92582598b18695767d7a52a5eca4fe52e461b66197aa18697ae39ec8ce003461b662960a66197aa49f927a3f997b2186816e52ea28600389ba39e598b66197aa58697b649f927a3dca5de52e97b226fa3c666197aa58697b697797b23dc94ba5eb88c25d2864a80d8d0285a561b58694ba186a5165ec561b003961aa309609661d98690297b1661d9865eb998a5ed9992390a5d6582598766597b2666998652e599b66597b266297b6664a2fa582599766597b6003961a9179609665d97658286868af8f8286a94ba00385e24475993003961b66494ba586861a5ec561b66697ae58699965ea561b38e9619666d99252e85e2094851ea46968d664d04266497a9665cc262289795664d27e49e88cea7f97ad662d98252e800e8be960a14485e69915987003851e03e968d186d68e186800d65dd976003598308fa3e65a359778a49576144997565ee5065ec597784697b28d3a2fa52e597387d85e28e6596f98fa4b105dc0f22898175652c09e2c0a6a1645db321189b1d636c93a24f8b2962cdbaa6ad828a70658af5f79f3d05ad4d67d6816a70e589f7d19c2611b9ecd402d00a148587b31f84fd535d4d67c18486705586b30584f9609d826619d866118847a758586774d845674c582774f982375b845276451cba6198224729f59608e6561159e4d5fcc73a1cf886e03c51db47697f260884561229e31608de4a11c9e1d5fcd1da9a18496a3d57d75f597f2706848a71157f312784867ce57d77cc9c421239fad5f3c12e84297735968ddd5c6e99254595361a395a125dca0e25d56a30e58c15329cc16329566784785a1592e11e3b64c1730b80f230555eb99d95ea718845a7c055eb121845670454d71168456719537f4df99be61e846e65c537f4df998612198694dfc45a1159889271c9be2d5a1b227195e91fdc18e1fd51ff47f94d6592849a4df564b6f2846a6fc55c75968a0156bc58aa2f830a00aa8c937fcd1ea4042cf21b88722fc81660b38dfd561cdb238a8ddd18fc63e9c582b9535d1fe7929ed61199c2d409e27a40981f20a454cb3168c6a768548b25296a14f9c2761aca51d4b4c92290850678959066a204e8707c8e854b1c9be18ea39d4acd2b207081d26b352b36b981be72052a310292a149ad26a3a852a3843840e1fc529b119846e64a525b29aa87942cc04aa79502b26887893dac9a225a4f6702783821f4804e3c94f53905a66625c897e53b4edf27da785370db5a6c9865a6d14dbf36f8dc288ca2d1246cdae19e86e2876891a3e24ceb31d8c6a6a64a5f1698785285c48665549831239a3d1b5c39623988e22ea8ae62a8464f2be8aaa355a141168cb063b64567aad8b45152c54a4a6864d152d982260996e49698b2193854a64588de1e39992168856615f997642c99a1168d2a2660898265b997a1b5864e237878e66485a262c894e24c99a228588f22b0948a33a82c5168d8b21529916260996e27b88de2538932189997a16885726688a16297999223c8ac233a82c63768e5e537851a0034ceb193854a645838e4a3841a0fb989e665994a355a7d240a8ce9297c64e660898265b88de1e39259285d97a19389ee2378a16664878e3784a17668898265b854a645838e193828a609928e62788de23c81c200345a362c9976285862665e864e660854a645838e0a29826636928e0fb841a627994a66585a69f48f2a3d585a20e24a1762c9976076862665e86c6285994a16985f23d98f6a3cb8f523b4854e07e8a5e00083bd285d97662c8626152991627c88de252894e24c83ee0fc98260b18a16665804e1f4a10e07e99923b7a7920c2835a2ab8faa52b942a88b8755496c48a666464f260996e660848661945a319385a266242cb25389320b183020b24a1725189321fc49834ac98261529916260858662c804e0f98406) (ReplayFast.packedGroup 6 0x36b8da67b546f31869536568959e779836a50da60e545868e1bc461b05d8e2276b8176186953252f9bc639195522f8963d554c1f6792553318694365678e46667951551bd40e500c1f64f541775ef946e765a40a05d522b1b0a53e7f241775ef946e765817648a940254c9552555981650596ce14497ad555d55655e938a14597ad555c23e14783ce22f96990f3c2de0f3555354c942e51e94f638694fd54cc1f645c8d1a54c823e17ba92154cd42e5308e1a51a5403525940208f943e5c088be4ea543f07da95d48ad22a50f970656a943a54ea4f2569543f50f933e22f958150fd98650f85ee1809fb150fd42250f867a984a19e783552f560968e565545f54b953148ad4265539322146954e5549f5a28f95422cf80de7f991e31099b71455d5561b095065499fc905dd7be51b9d96455945e08f922a77981766b68d664e282de89885165054d678f7a22e4dd4177779817635996ce8c685e26b34d678f7a22e5a54177779823e36c8dde5768ade3369a5a698851e7d6a45e35995ca7f2a26213182d20b7a04e8488176478a2c5359e3de88b899635995b548ad7be51b945e7659156779940248a93aa88b939548acdb237795da2b78cda91795d648a851a7d6522b48b922a36f84c6130a04e736895e8b181726839715575e22e594a566575540350096fd517dd964559de650b9496917945e14794c207d94f5517df36517947a0b7927d7cde22e51a8f06512549752181f6525542f4c481f64bf51575768cda50b9fa29179fe2455953a1e19f365695fe34cf931e4c69f3717b86723479ac1455dde67e88db237795da2b78cda6969a62939a04e3878d1619b9e0e3e18fd22699582455915a7cda2c57e8d54e55188be4c85e334c9933e2cf933950bcdb237795da2b79a5a698942e78c92ea2fb9f37054a1220be9c6578ce70e98da9c278c5d873e0a8a96f1d69207d96c552fdd8652f546f76b946d682c466719557b50781f64f8546fa0f97be6f1946e55e980e5b0959a8db878555edbc655e92ca68291ce4718d05682e36e58388be4d752cb4b292ce341557b68295796f1dde66f19eea60496c68db86927b55eeb88b97c25a4a96a52f5bc750d959e667a60e545599f17a86267ec57bf9ea97be186999e26f9bc6a7a9fca89286c1667dde67ba999e88b96fa5f096927cd97ad667d73266798097cdd6fa5ee851e4f55eeb552953656695a2567a2ea4cd5bc755e959a682c8be4cd57bf9ea9a0a1868db26969a623778dda3368ade2fba4e68488e1e671866e6f19de60be9c667ba97be054940d7bae22e5be96925ee960e1458f056f1d54a566959e545851645a9bc625e958d7b5dfca1a6963d792de4a5835e4f4f588a65e6574f4f588ca5d35e4b1a286f317a86f178cdfda787d42e50c874650a5e0f1b886e6147933e17b92e9780c67a4c75de31a1a8515c1de0e780a31e5cf569f778970619d969d783d54e56a867a54e5e031a186925985dff4f787464f15de31a186925945daf0dc9de5765c37a7795d8707d94ed74cd05e1e15d13378965a4764ab72ad9dd9739dc4279584667b85ce32e9a541723de6e71784667bf5c878488bed1bcdc861a7c69e1bd86f1721ddba7ec87027e946971a58da5711c802861469f1a79fc970dc70a1c19de5705d6ca5ea820309185ee08086e1704cd1e1798d6d702cb9a0279bfb2c183baa9c8c016fccd567d25bab0059ba96f8c51214594196f6cd1e179a0b96f2cc160f284fd61ac3ca61a5bc7179a3a24705bab20282256e1cb76967a1ed414c6122114d6734785e64148d656b6c66e827a8b96b3e45e1e15ac31b8a0b62694c072c18c051d6caae1d64c27318a051306c4da9a24abb0158ab900ec02600e4c139408c123068c2603ca1b12c4ccfe2c456af01896ad341c6363415333256933109fc99609f5aa3048a1556a6cab28a349271a4892569dc3d217159db218926166dc1b26b659a71af8dbd668c1f28fb599f60496c6567940e386c51e5eb4dbf36f8e190f3c676898427b09e83ce174599b31294d1662c42e30584ea96659871b092467f259731a09971660cf8ea26597b3939fe165dcd361828d955edc87203c45cf18285cd5ecc4da7f157af1a1a3955eac68219e95c103bcb4e9a780ed406d35a1e145cf1ac85ce17585560f690195e5c67aa2a552f54a874654b43671788365215c856213876691d574b89d8d955c2c1a61dd56f712b9f055a3c74655a561b36ca7523778dda2f6a9f691e49677f286d27ec4533178a33e870434f1af834e9aa80f21fd434f1af853206989660d3560b73d9dd223c9de155dd4d67d654bb36c8e254aecc4a03ca2314ade8c21e1527f19f82528984eefa8a96c2a8a967aa8a88965a942f31788eee870419f0bc819e011527b2269709454cdae8d64e4b10ca87210e4d3b22d88aa5dd4cfb27d8dd90b3c2de36b86920b346471919f5a1be9fc9191c7021914be31a2a9811c8d2ba4ad80451a7c70e77346471c49f41184cbd62f843777d6870e)) (q (ReplayFast.packedGroup 6 0x3698cb22e78c224b44da7020a35205881260fc9879328c0562ab8f129a7a7f524ae10a472461b1b8861a328840a79d9ff201ba35224a4cb77fc9f5a1209e7530fcc3e2c2c8ba466461b1b8861a3289b727fc8b0a1ee840e7f98aa6020a3520589f060499cda0f99eb631b9d812c2c0820588126736809a06f8b09328c6e2301d7ce4614b0b8458b0a7f680569e78ab91ffc7fe4f64907a5d80451fbe816a9c8c05186dff21b89e761fb861920bc4d27ad47ef7fc9e7611a9f066dc87ee1ee846a7c184b27fd805212b9cda02681be0398e9e3cba7ee1299eb51fbc4b21fb9fda021a3511fbcb0a7fd9ff231688262ae97523ea8ca23aba3521fb807e74a482b315a7f11fbc3fe1089eb67ec809e85646e3241882a7f686e21fba4264aa47ef20a9fda24187ee90990591fbc82a7f686e2241a7567198ae21ee9e766dc84663759f067fd8baa12ba1066539cda3149fe62ac8afa5d0a69e2d146e320a9fda7199ff21b8a77620b9fe631b87ee1029f5a32d81ce4f647ef7fc87ee71946e37fc9c661b8848e7d646e3241882a7f69c661fb905a2679b7201283e6101a89608c86e27ad9fb215c9d2a3b3993e7e746e323b8b3a08c9fb21b89d2920adc6620a8e223ee9f5a1239ff27d69c660739576106a7727f98cb236984e20469cd93eece221028829388e75671987ee7fc9e7620584667c18baa12b994e7369fe606d8da520ac7422419c6620a9f5a9d5848e7fc95769dc8baa2b9838e1fa8b5a31f97f24b4482b241882a1d08d7b10387e920adb7271989061ee9e762b28816072882a83a4d6712e9cd9241cd663888d7a3598fba1069fe64358906719515704ea999451c11a9f480a2490490724187c64ec50d77d681ce719502f15c9f9d3fac7c61d54fbb359a75535ecd6635e9b713b9c4d27364d7b7d69c660718d7a388dfda845a75530fcc3e22d92d935ec7ca57f4d673598ee663d9fda3599c663888ee63269fe62058da606d9cda12b840a35e9f053b9cd667199ff210287ed369c7c63694e471329cd9388cd667198176241919a30f4d6714a8d65369c82a2aba0e9359dc6635988163699fe66dc817607287d238888b64f04e231f481ca01297520558c623ae9ff63e798de7f68ae29394817047811a2054da72b3a1067c184661039e7535ec46679d4d676dc9c6605d9ff2072882e30fd3da23093b12f8cae292d4b0b1f487ca7f98ad67f6490720b882a7fc98f67f648175bd9cd91fbc49a79d46e30a282051a7c5aa9f9461b1209f59172c4b224a442f102840e10b43373699429029cb0a02983b909fc06e0c4417705d833605d827e18686b21728d921a7852a7d68602259469f5be93a2223970d186c61a05d827e1b8869e1fb93824d7941293693091fbc52a7d685121a7c52a7d685ca5cd965e57893a21a387ee7f2869e73647ef06e9de60d69736485921e59795e2523a37a41ba27a1e688151b8d99205d469f0ce9de5186c1768e1827d10bdcfa7f9427f05d827e0cdc35e779427f186817610b86f209f972e5b0980e19e9fca1ac96c26038dae5cb87861a7a1d509fc336364827d0cdc6e25d3427f1bc842e3918e227f281a68a5827e77983361fb9a5a81b89b6131a3ae7d68d7a14793811b8c8ae45d427f1bc842e3918e22069a2961fb82e26959a5e30f89063598be21b8a2f61e48f8209f964139bc8ae4f54e475be88be4e84d7b3458d7a36ba52a37c935e660907535edfca5909412178851e7ec9f5a35e84c633e8875388d7aa5b286725904c3f5b1963e93698112f8cbe22418c3e359dc165704c3f1b88f8689e8f823d6a6426b08cda696a2f659082460a485ae37981f214d8fea9db85952f8d47253b94f2241a2f5205cd065cc46f30b8833d1a7c5e6178980a93f94e9186c61a5ee940a22397e1186cd72793442f0d69de50a3cdee602417705d828e10b869e1879de610b869e18686f22f8a7aa30f942e359938a507a31a205a8321778536345995a250a065369d49a52b4be31878a3e9ea949608f943e5c093aa22c96e91bcca3e9ea86f2187a7aa2f88c3f14a85127d64be34ba933e4c7a4024d046f3509932255195420379b72054a43e719469f186998648a9155186c61a10b420319f8201186e0b2185cc2a14a8d3282c80f2a7f442f765861626fa37e366842d185dd96185842e099869ea7a9bc651b861a1bc97ae205a03214d8f821b885de6568d1607085451bcd7c207d98111a7c61655295a256795364cd867a90e90d641d46171859bc651b82de975861a1a7851249f469f58381f658f461b5be81f65cc4617451914aa7f442f661922a552428f18681761bc861614b9de60da972639ba9921a78b7e10b8c3e3368be20a396ca5a495c259ea2be3ee897624496b50a3d2ca80ca36e3b98fba58395fa4d7945625d8992037823e58a828e268996e6684be38818d162f891ce40b4be34b2a36ea0c9455185ce6e452914654d95a240b86161a7868e54546f376b861a1bc9bc60b79de60da9eea6048692) (ReplayFast.packedGroup 6 0x71584667bd527f7979eee1199c4d49ad7a66ef5243056a1d29434ee70c482e20de4e473918ee66cc51e34789ae948acb926fe5217847a815478dbbe06b9c89412c0ae412519b37a9bf9268c9a226da10d45de502131a325459db266d984766af4b3b12c84aa2ce51574a09a05451dee27eb846a79551272329175031c80203150d70c09d7942ede6e11a9efd40bd02e7f387d26d7502f1f187ca6d8500f6c19b6611a9b253ffdeee797846a7f14feb24fa42d3eadcd26e6849a7264f133c49ead3e9dc9a11a9ca93dac8de3da4f13785846a7a64ef30bea0a23a94ee706f9cb53b3c2b20a88969205c1d2205482f0e3882d3aec37a2ad42ab0aa83793ade3fa82b4eaf8fe83513a9e6d60554e4707481c26b54e1f9c383023bc4ca341185d1309e62a8fa4c0706a861a84b4b3b5968e1d2b5d4e6489492b2528155241cb3a41648170739abd186c0ba06a45cb0ce8379159da5268c88f262e43db0f6890510bdd3e1209dd907ec7ce32841771ee87ca2b59fd1055c2fa28040a70a281f9012c0a615985ca186840e7f9840a6dc8176206842e719881601284be7ad809e07287d2055aa02039442f1029b7220688421039fda7f983e6101842e2ab80564599eb67ec8f963e98faa0278b023ff461b79d85ca15980a605d861a6dc8c067c19a0a12f9eb679d84ca73684267f98b0230996b2837461b79d856602985ca05d861a7ad8c067c19a0a027805220688427f68aca1f287563ea8eae03981be39145cb02985667fc892a1729fe5369c49a71945cb1729e76369840a6dc4da71729e7612f9eb636984067ec4da70278b025ca87d2400900e3cb8eaaa02a15a1699d2a15b9f9d24ac56624a80a5301c0a612c856524adff210385ca79d461b15984be029456702981762069ff624a861a1029b723019fe63699eb61599c66205804aa058f2a3ad81ca05545672be9b7220688427f69cfa3188aae1599165369c0a60f98619301c0a6103861b24a9ff6029817679d8c067f9861a7ad8da673684ae7c1846671988423099fda3e98c621f1900e4a94da779d8c067f9861a7ad8ab224a9ff605da7ee3ca8f9a3099c66016a309309cab220688427f6806a3fa461b7fd8c067f99e762ac892a0298176206861a7c1846671988427f6806a1f187563e58fca3094c0779d892a7fd80a605d881a0ff9eb63019f061199c662109fda4788d672b2806a02787ca5afa7dd301c1760299e760ff9eb67fd881a12b9cda3019c66205805a35981ae4784c07842892b7fd80a67fc892a3019f0611a8ecd32dccb69f74c077fc84a67ad8b923168c0524adff67fc80a66dc892a1039fe62a98c561039fe60f99eb6259c7d2853492b6dc9e7624a89667ad4c0712b8da5259dff67fc846a7c180522af89668c29cd9259c4ae029492b7fc9e7611a9f06186c4a6029c1762069f5a0298c063a9892a1869fe631e83ee1049eb63ae9fda2109c6653581ce1389cda9f48f2e3d1852213789653aecb0231e8aae1f18b4640090063cb8f9a0ee8eb30008755186c61a24ac92a3014ea730180a67d681762069ff65fc8c6a24a838e01d841a7f983ee7ad8ea67c195762e688426769fda7368aae1f180aa049a7f60118212401a5da74a4ea70fb9eb61069fe68429c6607391567368862451492b24aa755359e7eea4c8155301dff27d68c06359482f2bb8c15186c41a029df5a05d881a6dc882e18681d23b99c6653580a67f987d237e9cda13490b27ad4dfb012811a49a9741029db7205d9f5a20b861a3b99c6601294d6074881a6959a5e2cb83f27ad809e3c49ff631f84e2736811a0558eba3ac8e823a98ebe02983b244980e205f8dfa22588923eed41690294093c4c1763b99c6601281d22068c6aa058f2a3cb8eb63d18156148811a73684da10589653b9c1d220688427f680561f28ee67f98c7a4598aae42e994a3e99eb640383ea2d39fb240f828a1619d293b9c05610583f27ec9eb602780e63a78ea23cb8f9a1d58a4e2b0a80a7fe85a640b461b7d69ff21868d671239c65186dff220b9f5a461812e8309b720748c7605d881a7fd8b923599fe62a987d220a90024038f2e3eda8162348619359c1d210583f27ada8161fb8f2e2188f467368522136896532dcf2a3f58bcd20bdb7205d8cb69d59f5a79d805220688427f681d22b287ca1d591ca3ea8eae3c480e6736809e20b4c273098d65266e2b241646e321887ed186cee67ad417705d86e226686193b3c40a79d499b6989a5a3b3899a01b81623ee9fe604c81260baa3527c190d63218c3e496a42a82950d77369ff631888622e692620fe9eb53eecc9a2b396113b3c99a3b3841a7f983ee7ad84122b9838e7d6806e6969a626aa816204996127368c529f48f2e3d18cb20708b9e14889664b48a826624ecf266806e388e3524724da76769cd9266ce223699a5a6989aaa69c8ece1fa80862b8899a91987a28e44ecf14a8c3d388cda66969a62653a1220be9de5369c92a2b980820e39a5a6989aaa0589612)))) (q (q (q (ReplayFast.packedGroup 6 0xca8062a181622e2a6ca0d691ce39d8dca4818c925fc51cf00f80220588032010a8062a48a764738bee6978169473e6ca0d5835a2e28032010803e008a8063b991f63794b8b0b8835e0c34a875958a86a008dca46f4a8729d8a861cd80f29898a9a69b9aca2e2873a48991ce4b092ce9c4851a6948e764879f8219ea5fe131a00d694c2e269480f1489c0f20b89a521cd80f29898a9a69b8e766aa922619a80496b2e61a03c5aab1cd80f29899aa92a7c0f2008873e0108a9e063a0696b0cdd24815aab23391dd69bc0f231297f12a6d97a2a65a571f19b79689da2623c9aee7705a276bd9dc92a6c9126898a9a03c8a921ce8a766958bee6aaa58a523a40a2fc84ca4899ac2430904e69b5ac36898ad690292266b091ce19a9f5a4548e2a4b35ac36898ad6902922623391de19a9f5a4548e2a4b75aaf37281556aaca9229d9a564888bed69bcad6003907e438909a281897e19e9a6719aa055695da56a009aa9489d0a248988ce4875a633648379697cc865fc5a530d6a145689c0f21cf873a395852618ba65a1c64a9b03c8a266898a9a0109a51695d48e5fc84e21329205488c7361cf88492b5cad61468516428518748891867b784727e35a53158863a0878d021645a0f30b97f1467c806848884543fc67243f4ee369b83153a5c07e0d3424307c919e09090123a588f91acc60209d86b294783c20e9885f63784350b3cdae34982cd0cbe1ae09482de0cb885e3a442cf09482de3b882cd682cc468fa5977166841a65d4b7318d8b729664b131cd8e569d68b11555c692555a43966de48287b599f31e999d48cc48a1179ef67c08d567b8522346184561229f252dbcb6e4889e9211c9e39488c4621259f25480d2324808bfe48858ab229889a5b9589362a81b662457db5f69f9231ea01d668d9a27de8c5a7df59a331b8c627e1599f31a8c76806599307081ce6e5598b11c9c95661d9866e2849e727598712584926e757a71159ba623c9c015dfc48611b9d0623c9ecd1c2dd6a73b828a6b843771c2870e0dd93534d4847a8cc535374d848a751526b1279f8d10bc46e7b2437710b837539bd7a66ec926930fd35253d4b0b2c28c3e4ef8e6e50254ff8a2a54d51ed4fe8db9479449d33e4c693423fe931d2c2cb0a44956cb8a696c9449d1265df88b25ee56cb0f6aab108bc22e87941c772f96ca06e81c66e8598331b9f4965bdaa66a188f2633547f03f947d656c59a079858d16ccd1e3f8a5e616c58f72828a060775403500933508bc22208b98f564fc2320c558f70afa0954d4cdee53052c74c681f64d4519f262823e467a6c134ada6634092c634aa54e8ca841a93d58bb06898b9637c07601c859962ec7ae19954e723394e561ec8a25c457c30e6a35d1fdc6a61fd57bf47297ce9d5574b340863636d8dba9538b660ea974956ddc767128d5671f503f40f9fb10dddc360dd45b33f88fd217a85b28da550756d95055edc676407496731889654b2ce2e4b24dfb06b8df90d8c6820d84d0b17a8d0952fc8ea52f482b2a988292f8e7ce16e48572108be1214c85221549c739389c5522ca2e522418f06980f206349cb1a189c914cc98a14c57ab22a93915d4cd924e6574f5cd8785197c686197574389e8f5e89485ae56ee6ee56e87995cde3fe8de55a309d95a15cccc1632a557b09d8d1655e572b22896f139ace6a7d9430708a83055c9c51250249cf17b9581272c6e6197cf82197a0da87f89ce272a4f95c5c8f2766430705783051aec6ba8f657031448f055bdc8c622e96d546ec6ba46e4b3b04b8b391b6c6761b640a701380a55b2d9b66b252a79ec92a55afc5168d3524773a81b27e54d2f4918d2d454c67a45456b309d95795a3cc4a309565f927a3f1594c0b681d5643a37a7ea328466336b866158fe86a14043431458341516c2e258f8032516563f0b8945a515801200b80aa3ad5613a309349583c8be23296d557fe2924d255ef76a8d5676755e352485ea1e155d70a29ae5572ca6e9b453fb4fe93a9555cdae8214d2f34ba85657b55274eb9507555932134bcd2e541498f263a3811fde6aa1fd55075499505342cd1e3424b3319f8b3156dc686780434314493d9067c276a37819e0d055a387f86b237c8d16922420317ba31a08055979298785560c67a81c557b1aca489552c67a552557708f83cd555c6924db55538a49601552e2e69845547984a2ca269553707081ce6ab55330729b9150bd42e4ba55172a98965539c8b64e543df0f794e553cc7fe50254ef72a8466726547351c9abd1d6c0561d654e71b08501535c88e22e970d52fc2e6280549b7bc9d0a23c9f0151cdb261199b0551bdef61199e650bbd46e073947109ac26a0bb54970b886c1523c73a1cf97b551bd46e6e6547306d9cb551bc1c27075457009a60550fe9a20c3447f64a99ba11f98853b9cee60c554376eb9c5223c9c61205c8166cc81ca70754270d683154b6c94e0b1529b152929a6214cef33ba2894b2e3b681352abaaa81a94a0de66) (ReplayFast.packedGroup 6 0x50254eb0a3835e0db933a4c3a96a4e152bf1159ae14a9e9ca0a3432330da6ad0a3d2be4a983220a397ba1b18dee34198090a3c3225ee92a61b18e560a343234a983224af836a8aba98a03d92410c8d2a64af83221fdc2e20d683061fd43235b094ea4a9959a08f83223958e36602a3e660343234a9862653a959a08f96c20b797264a9871a19b83223c08fd289e8f5e5e9869a1e157a75c992a61c6866e53a916a5fd897e4af8d06602879a0a48d0a17a8d1e03381f20eb85ae10e85362cba34a164572f59a84f95c9c5264a9540b0638eb54a9d72e4a996c25c9959a5e994eaa30940a00f980d5e9d72e5b09726566823e5dc94095c9d2a65cb96c219a804a35196b14a9d6c21e1972e19a972653a85e219c97a6566940a144a472a248f8287fa37a60386be7e99f42108841e0fd84067f09b5a7aa9e5e4a983815c9d7a6566972e8f6a2965d384c25c99f595e9c786094972e50296c25dcc5120f3c66a0f3574fa55974d490c15e490574f5d3954e010c36a010574f5d2a46a4ce974a8d5959254e9042566a02e3fb8f8e40786724ad46ef14486ed5d2d74aa5595a9082c21a082818d5d2c6c637a974a9048e76a55959a08793f65648a0625ca2125d395395d2d74a3fb8f8e37a83564ce86c65dc9706407579b2d9977f4888d955dcc35654e574b37a86c60db83565668e7680b93f656456cb19a97ad595d4aa5e396e65e2a34e5595643550866a54a563f152963e115845264a563f66e8462647561b744812e476549b1ce8d2d08edfbe526845e08e9fd12a4c2e62a440c703193ff31393fe58f40c703192de13d55bb0bea161555c07e0bfa162919553f6ee848a6f0545351484861159ab153ce99a5dc548f70a846e7b454536ad846e6c754375fe88ce60053e760096ce605a81a56953d77eb8d567f753cf11c9ec9442d10a4f39f79442c4561229f1523cd5ea4429fbe50d845a74288f27bc510b5df97a6442403300c93d611c8f626fc9f314f5deda7b08d567b453cf11c9ed14d8cdee60053530b795554ccd3527769d3e1209d911accbb62a8402300886b108bc02208b52e700896c94b7c02297452d3008aa5d1fdc0221fd45cf00885cd4b3c0225d252cb0089641067c02206752c300892c9490c02249043db00883d9328c0223284eb70088eb53abc0223ab524700899a5414c02241452370089b8548bc02258646130088611271c022271522700892d1488c02289d463f008863d487c0224f9520f008a51d36fc02236f51f7008a209341c0223414923008892147bc0228fe51e70089451477c0224cc51c7008953d3f9c0223f951a3008a671092c0220924dab0088da9457c022a7d490f008890d456c022a98514b008a9fd30dc02230d5143008a181411c0224114baf0088bad2d9c0222d95133008a4913dec0223de4b770088b7530cc02230c512f008a50d448c0228e450f7008a1d1085c02208550f3008a2c540ec02240e43e300883e1438c02283c50d3008a095432c0228124aa30088aa1011c02201150c302f8439429c456a3b40337de80327ce50a31159afd426c4727b3509356381f65fe4ce733991064e8508726f8d9541fc94a255a1613a5d9ca8ea98b5386c0228fea029369de361249c0d35ccd7279d9bea1279e9135ccd723699ff135cc4961249c791ffcd721ff8e1a22388a25ee4e1b53c8d7335c8e1a22788a64f54e1b35c93ce23397991ffd7e21ff88ba5e74da37b49c061219ef52b5d2722904a9b0e5838e99f4a7742591c623391d5238c35e2e28e961cec35e9a94737008839698047271249e2d1c8c24617a95b903cce5e8774043008a1ea087862a0ba82e618f40230088736344917d00ccd567e2402303c9a0e00c80222389a6e2a680424b9923647b90e24b7851e03ea412448404300c80222388a9a010922e4688d1aa0ca41243d404300c80222a68042479909a477851e8d3a41243c404300c80220108a9a434a5f241ca1ae88fa41241f404300c803f80c8f825ed4033238872669b8a9a456913244b915e984867a41d8f8e421901e44b4023238872669b8a9a008915a44c914244b915e4d89149008c8e269b8022010803e00c873a4b3923647b872243882de19d8a06424473b238873a48391a2a06921d1cec8e269b86861ce473f19a8e191ceca9a03c873e1ce948e5fca65a30b84ca39d8ad67da48e3008804200f8032a018a76238a8012a1cb6e1c4d1da1c49d79238c8e22a14a9317f8561238c0f21cf873a9968a26238a5826aba9412a1c032010803e008a8064888a770088a9200f8a760588a862fb8a9f397852e05a4a8714992051c9c31a69b8a9a2a190d2438800e4268d1a47da43a41b90723f4a2521c98da2428a95641fa02ea4090c22a7835e81890a62cf90c9368c2e2008803e0d681620c347272a690d2438909a0c691f690e906e3f4897a5958da203c873698990ca6b290a68e0a95641f85eea82872547dc67a1a387271c990a1473d24671f4a875959a6e2a68022010803e)) (q (ReplayFast.packedGroup 6 0x23ba9c265e991662d8dea1b18a324ca933e1d185ee7ed86024b186821b0a00124bca1a349892e809591762da7aa91f8a32903942d508c66a50858bb144a3212c5cb168574eb730ba62d066c19a3ad58b71ce8b8a01f835e91fa1ca250a4aa82b589b00e8ca161ed9166c0401f005801d61ac54a61a845611c99d561ad9ba1179a3d007c01e00699b5214c39629f8a8e2ea8851615c08201d881560bca8229a852a61a56d35b49b35534c80253442171d882169b7582b9ff9001603c51265c527b49e96dd602c0ca01157f70e8a0e629b99215fcc84e8398ccd5f8c1be3d957d36d584726c8514745197d278884967b957d3118847279657bb120991e5ebd93a1229929120c48211e8496675448368f848266e528b4a2854a68f846a64a57ab83981555e9d65a591579b6649c1a06d9cb1537c1f645c54934d08e9a507548b52294925379ad1522c1be522427f912827e044574b08a821201156535948c2e396a62d5c9d74a5e697266c0579b120848a6c1574b6cf9b1211e9b655c9c4966cc570f396a5f55c0c47a7a056d311e9b095b0c21208a8735597cb5e928565312b8c2e04ea99a3968cad2b6cae62b6559b2e68122112553704980be01155330158a3553ec09e3c9cf26a0551b72d791b553dd82e60a8a0153ad9ce6748a014b6c9324b654df07495351accb0e1ac508734d9085493c0a249354d353480aa59454d35978111530dd661699d6952ac1de00388ba22397d1524c1c206d9ab5522c1d254c421791182152c6cb0e2c684f951dd85622e97a94f3d43a4f38ce550ed43a4e888be0a3543b22e88b64e953cf4f393daaaa94e65bf53db4ab987a4e953cf0a396faaaa92ad4c3d30e23388c6559530f4c988c24ce52af4ab970e22993a14abc8ce22793990d2c4ae12a83494a1c5121459339491c6be41a51d736c86be88e924688d8bea5224d9b3938d99424d092077506b0b88a2e8398a02253894a306a0990b3cd26094906a0b3906d445c1ee01151132a99285443d10e4449f621159f09444c48a4f3510f7f19eee1179f41363c6362d98d8d437d89a12199e5431c9322399799419d99e6684e8b29f880644c4adb2b68ca9383cb2a2a84def2488de130fcb5ea754a737d09c4e1169eed28dcaae1f18afaaae47f72b9838e0bea1229db912285847932ab87ce65244e77c49c721199e85111c4e650e844653e924a0a3844653e84e650e82e20cf930e22894d11abc4e650e844653e86ae524866a51d44e711194fa4448db2139949294594f61e48a6a29c8d0e4b495da530828e282898628d8dee4c347934c3911211194fa1e487f60a3915e57647f71e4844653e88a2666479311194fa139949236c87f638c828e4c38792a8f94de37ba02d1e4c7f611194fa38c828e4c38c3e2fb88a2534aaaa1e44def3fb94763e397b530fc28e4c38bda22e94c11fdc44653e84e694594f65248db2671878651d866a5c0930d139c446a0f94f9111d476034943a8dba0321e18fda37b8e0e80ba11a0a340d30349475036c22a0578ee5034c0d29c2828e8a4878637a828e09c835e1fd949219ea37a41d8f8ea2485e687394f5034cdea1fd949244491164438c3e0a382720d7873a2e2a3d630d807e05694aa516866a1448eb613684c27b19b3211180d2036818e13984f207581e67a58e8a7d44c3f28c87f637a8c3e18194dd30fd30e1fd949219e90de80b47f74a98c3e41990c61e194f61fda5de50e50c7419a2163839439419d1124194c3f4448c3e419ce563414c3f4a98a321b18c3d1fdd1121fd4e0f37b8e0e524998e4a94e0f4c394f6383a5f251d4e0f1a190763e3901e51d4def37a80425378e0e37b930d383e4620a34def37a804208ca0ee1e4c8c652a460745a891239d404301086051b9c6063958791181c606598a4120a386065cfa95655393a696a8a0628297225bfa5ae23196e5181c6e60dba1aa181974a0c6a2fa1e186c2383a36e37b96cd383d81637bc63286546e71818e7626f93f61b9828e5d2866a5b496ba0878d0218ea5e21e18cff65d82351b9c60639d974a0a3831a5c193f633f865e1b985120038d2b281a5aa4e14cff4fd980625c8a063839419181e7aa01287920a38cfe34a8cfe18198165b397c6282a5aaa5595a5181e956181866a54e46075c1816e77d86c219a8606475821e9d9a1eaa5d82ba64d82ea01b804534ad6fe37b973933fd16aa558cfe5cf9722553a81a5984cffa55866a47596ce54e816e4e1a766228924262e96a91e4c21e8dc863a34a42cf24b87920b34a0f4aba02d23ece52915429733fa78e9d6906509cc28e0a582711d3c39a0e3821e18e85890a5d41a4e1a5064cea36e846878509cd2a60a3941a50594ea8f493a65069386984906e3f48d1a4c3a9022698aaa4e9941a4e1a61241ca1ae4c3a23e4ce873a07c85ee265906e3d7a27a41a8b5219ea46200390c64f68a0e09c88fa1d3a2921e18d0a091994a0a550c74e9941a984907286b930e88f933a1ce82129b2807e431815a) (ReplayFast.packedGroup 6 0x5388d5605a8c96428543300383720a39592376816e39594351bfc52614ba67e58b905a23c83160778372509a9de1b194323768e561bf54330c5800e0549c1e5088372509a79657aa67e39a943262c841a5238d56538c8ba5fe5433536943205b94e1513d27e11b8ef14d8d362119846e7405363742849273f4a93627845a1219ef110bca9210b52c7627845670050a370192c671550931c3816940eca722a49c213bcd27e6ff84626f54da714ba75530fd87211e9859305cc1672341e307a81e21644c17369846e1189be5266d87a11e899914bc62614b499b4289b011bdda261bd9cf51bfc1de42488b64d846f773b845673c452f14b899a2b9a4e602086fea6fa4aa597452f1bfa10a14b86f647246ff305899a14b86fe5f0925a37691222b986fe1a694fd305c526266852e1c6871630586f62b9808293998fd305c52e0c0a7a2166499b842899a320852614b8c161c086f602098fd305c526577499b14b899a166830203c499b14b8dda36d808205880f200d8302164a5ee158452f2b78dd2373852e1caa9be0da835a0be993669ca10a5138bd26408c7e3058ef224d8952646808226692261f8811230f4c1769c88e63054ef36408ade3748dce14b872a69c8ef233d9039640cdd214ba10a1ca835a0be9a722b78dcea6f944e640990e9198082472590f2f48dd22b78956254a6e648959032528946239a6e647d544f64da4e6513965e9f6a4aa289808258f8a0114bcdd214b86fa960471f696854a118994114bcade1c7852e2fb471f374871e2b78dd62f484c2a72965d63fe4aa14058bb08caa3e344a2263b94a9312184566ff47131c48dd21bdc5261bd871299f963e6468a9216658b78488bee372a1611bdc52699f871258f991a1bd8a9337295551bdc70e149a67e577815e17f86f6397830a16582e62a4839aa328a822a38e36031545f74f9dde5179dd160bd906634849663c462b18a9281607c7e610987e1602d1920f8526b49a9c415f4d7d26d2577f607990263f990e54ccc6254c569b0c5a8da1618de1597c7fe82a8b092ffc8a62278bfe50456431eb81a221c55470c395370baa9994a9ca324a9552f02280820c5551f253894623a980953bc93a25080c93ffdd3a771849676e4f8b3e28ffd3e9dcae3e9849653b55136bf84726c454ef6629cad51ad4ee51a545f01a8a35512c462634528349094491c9d2821c9846e517550f7889bf61249ee1531df1e7fa84627a3547b30d873951adb8e6e284626e6545f1189bdd513cba68b08cf9512d0d20c354236fd9c1a1159c414ecd27281952c71159c2949adbf61189bcd1c9c7267014fab6618fa948dc0360068161431c7020c550631189f0d3e2cf8a11c846279e4f8b78a84967c24eb701b807e0ae4e8b7d6926a70e432f1a28a12349a37a0cb9071366d7ce4744b5718889c50cdcdda0cd8de51c8c2461ba9bda3e08f863e28f5a3f4a27a89485ae35b8aaa1c84a6f1a086ea3e08f8a87fa25299aa1f5271c9be39389c62d58a6e2a383cd33cc0aa09f4c1338e8db23048dd930cc30aa6b830d2c4cdb238a8c32376476f1d8a25a988876e33c88062a84a373188a35275ca6e3a249d35f090c5181e46218149af5f0977d25bcb129e3492f2a2982d1e4c0561e443230c8a7051f0c39254d46b30e586b11d1c39a3328aa11a5c856909878d187d0d2280454726a9235139dada77843db0e483d90cdcdb647d417305c8e5a28fa7aa62d833650a86c654a8dae19e997a55a96422de4337396916a05c8e5a9eaa47e62d8a3e0cda9c278794227f6433705c87c23968a3e62da7aa91f8a22037997a45aa9c20cd8dde376851233685466a19b827dda08290f840a13943373968a3e91f87c2037833645aa9c205c997a62da7aa27f8db618786966dc9b8219a945d1a5d45609fa43ea66802e02d816a47d8c86597461f27f89f6a7080de9ea8de633685466e0827e02d80aa21c889a22c9571151d52e5178d1a55143cf47d91223774337396916a1f0a47e39698b605c8336543997a54785ee0378a3ea7095121d19fda6e09fb6104841e7a1847a7dd43371a0851291c417305c823e1f08e5a28fa47e28ca40e14483ce0cd968207d966d0cdc0de0cd88b25a6433708f8686a44a18905cc6961f08e5a28f98b69eaa47e0cd817290388b25318d1a51a85460598eb50cde47e28c8336187944505cc92e91f8e5a9ea87c222c94c652d8d1a05c854651a492f1a587c2396a7aa91f89ae366944e22394491a5ce5a1a5896e819469765e82521f086968098fd23968a3e62da7aa37aa47e28c98ba0cd879624b81f6179906270494b61438b2e97d492f9ea94791a5c92e27589d21a547c33968a3e62da47e28c87c24c993b207d997a4f147c339687c2264d16a00347c365e8e5a6458a3e91f99221f0874677fa96a4dd47c3396991665e88da28fa47e23ba9c264887c262d8a327f6899217b92c61809fb5264d366180a9f27ed47c308f8992178a02624ba27a1f08299648ce5a28fa47e))) (q (q (ReplayFast.packedGroup 6 0x9ea10e0e388e60f98b2a41494a9052c93219486b20528302290414b252894e10186b20f9856e174808a102838e27b86d6152814a13084ca21f8e2622246b31d686b2101840a60c88de09ea10e68485d610383e668599521f4800e5dd88be439475b101840a4b685d6237827a5288446232800d1acc40a101838e27a88ea25191563c780821ac92de21c46b317588de00383e6020840a101827a0e3894a835927a178866a056951e13092e656f465319484061ac840e68546b31019a061029832237827a8439a1217587ce5b7866a59d4653297840a17588de09ea10e29986521ac828a63087ce1d696de3e583e61788f2e5f292751acc40610292da17588de09e94da52888c211146532978652102981a237827a84398422cb85d6101894a24c8dd2365984e1ac80662609801299c40a299840e6114a67101840a29792da19485d6237827a843840e69e8dd223798c66a3828a3e88d3a5364a5f10285d610188de09ea10e252894e161840e0f9856e1748a5e2998c9e69e995e6119a8e67d80561698cba4088d3a58a4c9f252894e10185d217588de09ea10e1ac8d5667f9a8265987ce16995f5299da1260c99ee6879a1632e8ac240c8759297c5d6237894a24c8406161840e365827a600977a260c8c25fe46531758406237894a25389821949a22161840e0f9856e6a99a9265a85d26808d561699631260c40625289328e74653101840a4b685d6237827a84398ce6149a8619487ca52845d714985d5194da220a29851175ca6619483e610389820e389f21758a5e33a830a0f98082101840a26092da3274ceb24c8dd28194c9f237827a843838e27a88ea251837a0638872547a4468354a5f23989462528c862ca91f5175c6521018982237827a84388e623a85921588a5e101894a0f9894e175840a26089ea25184c221c80ca3de8a15299c9823c74a5f327996d285c27a8354983194808a2608302252840e0f98ae609e838e23989462858dd62ca91f6251816292aa08a8354a17102838e056951e132881a10288de09ea10e5df498319483e6022840a0e386d605284ca0e38652102808a0f986d605284c225286520f9894e0e3808a1b5854a101856e17489ee389887e149888b27c88ea253920e34b487f251894a253893268a846e623414b27c89ea05246d70f9840e251894a1b584b22ca414b052951d194c65215c948d194d4e21948f1d1acd832355984d194d4e221f854a1038406237827a843840a4b6888a69f9a1a63299fa6a2984a1f3828a1ac8652519488b11c86b121fc0820e384a604b84ae102951d1acc40e10188de09ea10e252894e6819a3267c9a3610283e6299983645585d265587ce169944509ec27a222926a237a78215f8af2239858628585722e0840e26086b25128a5e21f99d5297c48a297488b09e926a02488de416838e161888909ec27a105926a024827a237905a0e3857a2224a1725188de24c926a4a889822da86d509ed26a237827a239905a0e389ee2da92d1260c8de152986a1e3942509ec27a15b926a02488de416838e222c8ea24c803a51f804509ec88a143926a024838e23a894a24c8a1661a8982297848a68199f2621812e0118c7609e947e2e083f21e185a66554a1749a894a222850e02488de416838e23a894625389321e3942615286d62da87f251f83ee0118736174a07a285919683e8cea16999f2121987d465da061219881285ca166184ceb1e1851614693564d2a9ca227a405297d26a14380922bc838e23988ea252893268699fa61a8982625812e011827a51f8b820fc86b26588cea297488b49a88de25189324a8926a22287ba23799e266c99ae6758cba1e3942615286d62bd8b6a6738d562aa8b4a84e8ce1222c9ee222487f49a8bc60248af20e388e623a894a24c986a260987204b804609e947e2e083f21ac919621f99dd538c586523c9ee3784983523898266e548f121849e675544f27c8309512d2da68f99ba4559a4a317844550cc54a509d426621845661c542711b845a66e526b25189321f9841a1f8509351298f140fd26a11b950d3bcc4626164e6b5139e2a1248ef11bfc5269d5452f14986fe2ea839614b8ae69e8a7724898a822d796a232c4da756d903e12198ad14bc52e9d586261bf8baa3698bee14b943e6178a9e0bd836a3728e6a1134c3f30f847d39ac016051a0ce28089462b3a8fa9374da73978da52a7e9de0c489f282046ff149852e1bf8dd205a46ff149852e99f8ae64df86fe2a78bee39a909211b845a66ea1220bd9d91508cafa2c19f4a0fc9ea5424ca9e149852e1bfa67e2b98bee4df909261ca1220bd9bb9424c52e149a67e1bf8ae62a78e6a2fb937e115988684882f66ef4e6b2a7852614b86fe99f8ae62fb937e152a1220bd9bb6149852e99f86fe2a78ae62fb937e152a1220bd9d621219d6d368cda211b845a7d24a9f14b8a9d1bfc52614b8316424852e14995ea99f962e41688f2077831600381520dc9426a7794221bf851a50c8e6a) (ReplayFast.packedGroup 2 0x19486b210380820e383021b5814a11c854a129812e12b951d052c6521ac8302103814a1758406237827a8439a7e6869a8a61298ca1f3828a52846d71758406237827a8439a3260d915668d87ce52846b305294e2513465327c8312538814b0528c9a252894627a8c8621b929617588de)) (ReplayFast.packedGroup 0 0x52c526102865210182ca))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(7,8319483776438917),(8,4403688608087487634),(12,2254762350483178320432),(14,53815435),(15,8736113180177),(16,34154295920),(17,11152187264132),(18,131132),(25,8262059592213),(41,18974239369737),(49,161289298703735716169954869448324),(52,8455196132565016),(54,15420727832709),(59,2165675696026820617),(60,32397160608),(82,55403173),(85,8811376984801933),(90,34405962892),(92,32405519937),(93,2180920342866303416329),(99,11153934196356),(102,5710884771532420),(103,1163614713896643995444356),(113,9019312978333713),(119,28507678796),(120,32797439635),(126,3912690120793609),(128,4261783856234009),(130,11153936034447),(133,14664815953030),(139,14664268857497),(142,1154437674647150711319100),(144,7594461782024988784716934145870908595873783306),(146,8812204303675042),(154,21516592782),(156,17486988754960),(158,55415461),(159,13764604793478),(163,32271032416),(164,19257708261908),(165,9024340659378376),(170,7894518359997589),(179,927015880751605125399473695),(187,12113723553809),(188,1587558321695240724),(193,27556656261),(200,25953911967),(201,59081375),(203,1173118747206335884831),(205,17624998464674),(207,34279866010),(208,16520074789425),(209,8809999899901594),(210,23801446559),(211,17545251864196),(216,2292127778626875921),(217,4475089784434201),(221,17692631593636),(243,9023861774993570),(246,24605693060),(247,1201680417287233941093518),(248,1144975071891638001931396),(267,3428939867407022605),(273,32252157976),(287,14523474974780),(288,31730786341),(313,15470622948880),(331,62232769),(332,1749687770168701460),(337,2236279332768307553418),(338,55399466),(345,8599512944781884),(360,39489137703),(364,6365568709202832921),(370,7894519165300879),(371,4494253181844139140),(385,34154326720),(388,8531211309390498),(389,17555872128158),(390,14177458265738),(391,4511425016218848388),(394,7226080652233860),(399,3482489796298876042),(401,13284484347952),(403,12674429056479793),(405,8390129538383985),(407,22076023144991),(408,5660993815908733978),(409,26615291015),(421,62229133),(423,20211996839439),(424,17209718551703),(427,16513104902680),(430,34273574553),(438,1173051027419577881),(439,9024756070339272),(440,3948291773177353),(441,17488230298224),(443,21998972203025),(444,66952863),(445,590883084079562764937374233),(447,34410416268),(450,3320641684015961113),(452,34544637092),(455,34415137956),(456,293118183846364774485745689),(457,15965778679912),(461,11770663865476),(462,59063956),(463,4476189295787537),(465,16867739158707),(467,65357465),(475,8495267795276450),(481,32260022326),(484,3947874490261513),(496,11495785962116),(507,3948291783413257),(509,2217886808981426750093),(511,32271080652),(517,12113454069777),(522,24753938420296),(523,16868815789733),(532,16176644445836),(533,31862131341),(535,8600954447939717),(537,17207704499343),(544,4620284497895664176),(568,34284586143),(572,4402421490726803541),(574,65389269),(577,27432153765),(578,33483500194),(579,1968276906428479906954),(582,2291247825728599608),(584,32944802978),(585,28604365043231),(586,8813096582333069),(587,32407125162),(601,7641981013513),(603,17139788771490),(605,23380213668425),(611,2292129434341506104),(612,67151888),(614,6204153846069768),(616,33477200549),(619,4494186327206637752),(625,17143544497305),(626,4475089784430623),(627,4476745495639577),(628,8777707669268152),(629,8283611404256410),(643,2292092596941778457),(645,16521048463525),(653,7641974737412),(657,7613663612555785),(662,25168269336142),(667,2291247550849642032),(668,6697148178529340),(669,32271058490),(673,31726064804),(676,6908254411065357),(678,46220940),(679,16316357224588),(680,16661580728482),(685,31720030268),(686,43515152905),(689,8421249657678990),(693,17210121207962),(694,16593397833893),(706,32271079624),(708,66974370),(709,4169151857939524744),(710,16042692272298),(716,4261783856234010),(718,17626458052237),(725,17143544235161),(729,17143691858594),(731,34421691556),(732,33480335526),(733,16661581501090),(738,59063948),(747,8847939646900386),(754,7504533933577),(760,29980454566),(767,17484841541199),(769,2272956331818531495562),(770,17281662946454),(771,3418733988574776),(772,34290918050),(773,16378095540334),(774,34290095759),(777,17624188952269),(780,27425325210),(781,13078485609101),(783,14523474974732),(808,2272270621386501330052),(809,2365551221556785537186),(813,1035021108756551323142),(819,31720032396),(825,16522791714880),(827,67236595),(828,13764604796553),(830,67233995),(831,4494185083801776788),(833,67236514),(834,10915478740159513),(842,4327931767153770000),(843,17480564685887),(844,16382930536094),(848,33473006728),(849,9059389608657079),(855,22280832035345),(857,3910697253358089),(860,34421688460),(862,13838967982728),(867,9024343217132706),(870,17623907653284),(872,8174891806281741),(873,4620286972877936761),(874,66970253),(879,17626471431330),(880,3429010235613804040),(885,16455824414897),(891,17211606027426),(893,27025808519),(894,5232347847177),(895,13237652937797145),(896,16520375775256),(899,1163938506494813476048034),(902,6696184768697476),(903,9022689778962573),(904,9021241693379204),(911,65316880),(913,12113722505233),(914,9024410308660360),(922,6696735056362557),(923,22860087436),(926,28483830356),(929,2688407162031191065),(930,17623907637296),(933,4402950631502948912),(937,2310066203854308983437),(939,3428446532183594116),(940,11406618723912199),(941,12665898736261),(942,4259292564583690300),(946,7642501881357),(947,4439367421643797129),(951,17280324184781),(952,8634216830288020),(953,15418972514444),(955,16522793291834),(956,7435191311422988),(961,2182033334934986783),(962,27421127309),(964,8315216447174694),(969,2002134191552334852),(980,17072550654041),(985,7220785061897),(986,8777843493670038),(990,16795115006086),(994,16243342526526),(1001,16240656587790),(1002,16239845513230),(1006,16508809953296),(1017,33483484834),(1018,33204570248),(1021,812829860432145820680),(1023,16242535645240),(1026,24822780289552),(1027,8315216171399176),(1030,17143403700278),(1033,14825281289743897),(1034,8776605868591748),(1035,15969260966460),(1038,6697148178529292),(1039,6485628823829048),(1041,12597447169156),(1042,8670640303837831),(1044,4367979706015385762),(1048,9020278788618789),(1049,16386971754609),(1050,17557070894751),(1055,8813098596381837),(1057,8777707389283993),(1059,27824829063),(1060,28363014187),(1062,3537026254304737840),(1064,8174891806281740),(1065,1154438323446968403130929),(1067,13491065852421),(1068,3699312110344713),(1069,8530933203430548),(1070,8385584908786236),(1072,8175442368204935),(1073,17686859688076),(1074,16661983369890),(1076,21783972996),(1077,16240656591501),(1079,17620552194109),(1080,11152456223876),(1081,7225763712521),(1083,16519545512457),(1084,17556679805090),(1085,11153129673862),(1087,5768872606097501713),(1088,34290888351),(1090,8319478398505021),(1091,16243344102462),(1092,12674085190668327),(1093,1644683983839809834116),(1094,2374991083310519009472),(1095,11266773109731345),(1096,33749059746),(1097,2347210482617905331216),(1099,11154068933764),(1100,4151348977979704474),(1102,4618171645102674969),(1103,16519543430728),(1104,11154070508678),(1105,16242537220152),(1106,66970274),(1108,4475983137633840),(1110,8812891498442402),(1111,34289868450),(1113,8315212950173704),(1114,131285),(1116,8953900354279489),(1117,66974385),(1119,64072388),(1120,31192879769),(1121,34421694634),(1123,17209721459866),(1124,124599),(1126,8979726390021638),(1127,8283611404273818),(1128,8989227292389026),(1132,8953900371606604),(1133,16592446513288),(1134,34273574542),(1135,67224223),(1137,33483474073),(1138,34405962916),(1139,4620283118940645393),(1141,9024754573459098),(1142,31721608356),(1143,8807246152407684),(1144,5639276526073873),(1145,17555874498722),(1146,4475987439157791),(1147,11153935504516),(1149,16662522088610),(1150,32400841375),(1151,16241463478412),(1152,4584115652734541376),(1153,31721608332),(1155,3428446532185695364),(1157,2021522502997254153),(1159,6449894028551300),(1160,17144362944674),(1161,17623653402786),(1162,4440942391348742),(1163,34426690210),(1164,4403688677870721585),(1165,53552781),(1166,16243478306444),(1168,7223950348458630),(1169,34291144351),(1171,3910830659739146),(1173,7633100611082),(1174,32274501324),(1176,3948291783413263),(1180,33611420826),(1183,6696735056362556),(1184,7223950348455044),(1185,16513897882142),(1186,31730783396),(1187,14521590422153),(1190,14522669668412),(1192,7614419527099045),(1193,32271336048),(1194,4294653475393705094),(1195,15420862030400),(1196,12116140036113),(1197,17555718987830),(1198,17556010027170),(1199,5992356641006088),(1200,17555875551906),(1201,3537026258465487372),(1202,1163402558148787021877892),(1203,17282065591458),(1204,8812893115620002),(1205,16386971722300),(1207,14246713302660),(1209,8668436978537604),(1217,2182315153502777873),(1219,16519559430686),(1228,31721605280),(1236,4476738380518431),(1238,65367711),(1240,11704361560077),(1247,29976777868),(1255,27689557638),(1260,17625799562394),(1262,2199422118674351553584),(1267,16524677054528),(1268,42021512),(1269,4259573483217147964),(1270,8459670163341888),(1273,2347212527030532890721),(1278,4474761657628786704),(1279,1201698919413573589488775),(1280,7895339359322128),(1281,2291726911609541541952),(1282,5710884773631108),(1288,6203803126495280),(1291,4474759320361250832),(1292,28366165132),(1293,4476030501301299217),(1294,16522789558848),(1295,31451857036),(1300,6204150624844296),(1301,26883462793),(1302,13765411942537),(1303,4294334273682708540),(1306,5992632344934414),(1307,8174478674655245),(1308,5992632075450376),(1309,15420056705600),(1310,15487426182797),(1311,31195239047),(1314,12113723592721),(1316,1201772542919968552137232),(1317,17480567057563),(1318,8952318210418751),(1326,34290130110),(1327,33612731539),(1328,3320923847776818215),(1329,8390121213713516),(1330,16241460830831),(1332,7930736218812553),(1333,7895481350127633),(1335,2347211254478290321951),(1337,14044572729920),(1338,4511776306692149296),(1339,14934443888775),(1340,67196554),(1341,4510718985865551880),(1342,3910418342875652),(1343,17624983497892),(1345,13215379258896),(1348,4257390679756654600),(1349,3948292193144329),(1350,4476739051610137),(1351,3806889842917838980),(1353,8950045873307152),(1355,43335813),(1356,7641974737417),(1357,62215835),(1359,8315627952437772),(1361,31854510220),(1362,4476739051877936),(1364,4475501079338979382),(1365,8812409389656717),(1373,2291115285823001),(1374,48053879),(1376,4476745495639608),(1377,66974444),(1381,16514190991414),(1382,20493317461519),(1384,14543742710903870),(1387,6486453462837380),(1390,4511953607518929549),(1393,7825388850721930),(1394,17074704208584),(1397,3176172990714884629),(1399,27426641056),(1400,2217074467376317104185),(1401,31721608352),(1403,4403688126772703792),(1407,7929699216944144),(1410,8598477320792636),(1411,7191381600927761),(1412,8985229574302736),(1413,42021511),(1414,16799273928845),(1416,11703822606860),(1417,11703801635341),(1419,32805066917),(1422,48480144905),(1423,28366165156),(1424,54367367),(1425,8811376983487629),(1426,2021205844322176528),(1428,32405561003),(1429,615307680470918117355196464),(1433,2021522503670976016),(1443,17626470653645),(1446,31718719628),(1447,8950875073576479),(1451,48470706709),(1452,64581279),(1455,4476745495625241),(1456,22990364294),(1458,8736113188895),(1460,3537025845611756040),(1469,7191381596733457),(1472,4186247875099916849),(1473,8953348996259903),(1474,31998188191),(1475,16592591494832),(1477,3537025568188162069),(1478,8952248142446655),(1481,16241461891080),(1482,3718156912038019089),(1483,16386692309158),(1484,4367980121962930338),(1485,4475093415654967),(1488,272432519623862882820968970727958),(1490,21782402182),(1491,17693157941278),(1492,6767996466397200),(1500,4474692971537),(1509,22007307862587),(1510,6486038187896849),(1513,4006598747972246154),(1514,8811376976675469),(1515,16246159467044),(1516,8315282064964668),(1517,21998972190225),(1518,31730786468),(1519,67199140),(1520,64057507),(1523,67196557),(1524,8316179049377800),(1525,16242538780728),(1526,17624190771313),(1528,7220785061385),(1532,31729207436),(1533,4258871249501756036),(1538,2162383037183860216964),(1539,4476807770026513),(1543,14870436743345),(1544,12117486893093),(1545,23666968736),(1546,48479366183),(1547,31730780320),(1557,12116808726545),(1561,12117487992893),(1562,31730786474),(1566,6204153846063112),(1572,7859190772038673),(1574,1163596267153808178096260),(1578,8458018987212817),(1581,2374738423508030272653),(1582,17209989890200),(1583,2292129427896170009),(1590,16386434642598),(1591,32797430405),(1594,8389915862190734),(1597,28507685469),(1615,55918732),(1618,1034912703361480397316),(1619,16317984118961),(1622,32797444243),(1628,4476807770038297),(1630,127729),(1632,8174884147722288),(1637,66962037),(1654,7711507369487),(1666,31058664134),(1685,4186034840561548296),(1688,7895550097441432),(1689,1750639673706313264),(1693,15899748822706),(1702,3947874892925455),(1704,3591766132924431),(1712,17693835089036),(1770,14596096202891),(1778,2236405646241301087374),(1782,2183829662864010800),(1784,17486992409137),(1790,4440942390562310),(1794,4440942374047241),(1796,13237652943831607),(1809,16246439254729),(1825,4331810036352915610),(1848,16387106774729),(1849,6485628823828536),(1868,8457330744680502),(1886,31720032416),(1889,28327608089659),(1912,17463487774224),(1932,4476028844782140432),(1960,48318105),(1967,4619861461070041143),(2007,4476815288858679),(2030,4476743355235387),(2080,17211737089195),(2134,9293629689696774),(2143,17626476150449),(2152,17694254546624),(2171,2143720649259030746248),(2174,22007295276561),(2176,4263987174453780),(2199,4229835351150095),(2207,9016965486354957),(2213,41759374),(2214,25549696675),(2231,3595683144928260),(2245,21515278981),(2248,4472889415843353),(2259,4476739048717849),(2274,32124518559),(2331,4476739050561561),(2335,63292109),(2347,4476739050552857),(2367,65355417),(2373,130809)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2538491263c52a329498702a80b213da0c2141490f180856123ece6a49f48db02a90d122ac46268a44971468516036436f0e38396476422f1b0949a3e242237739dee1259d41066d8aa5c488ca5b640db066800e244819a003909e4ea80da0dba1e6088822e0ba82e6243468f3788dda47d8e75066c19a08693a225c8a0630c936d0afc36e4ea421b1a388aa28c82be08648ab91f821a1a3e1aa23e88d90cbd2dea5f8045066c0da38f8c12036c32e00380da066432f0868f964e893aa4eb832e4e58986282934a3fe936d0cbc21a4ea88aa1a38a2e0b8918e2f98ede23782e228b909e0cb91311a3c21a3e589f662e432f2a0909e2f98b5e14a97310b3c8de200a78a3079131066d3aa066a4a622a42bf4e8a5264fe422f3e482226a5822e3b8421b4ea821a0db80da277421b4ea82be08682ce2bf42bf4e993ae03c843e8f593922cf832e4c8936e65195fd086d3a64ea909e0db868e90493a2086821e0af88c24e4421b490928208683151a3d3961a39439261d3aa26389864e5836e8249475263d3aa22a8f965d4939622193a1236cc12003468f28ca2924fea1ce23ea1aa036800d10fd3a610f93ae1a3934a03c85ea0918db24e898ba00388c24e488da3b9a02e3bd8fe20338fd28daa04225fcb2e336a8d237848db4e88db262e800e03c85ea091899607ca6151a3c43e4eb868e4648db242788da34391a1236cdb242792d229a91a11a3d3a253993a510fcd524e880f237a8e764db868e2369322549843d236e4a603689911a3cd1a4e893a64d2824617aa37a1a3994698c906e41c8b365d048ab03c93220cbd3ae346832d036d3ae30493aa34680f203693220cbe8324db40db03c897e4eb835e4e88a06036832e4d240db0d793a203c897e28180da4e59a622219399036d3a242788aa4d2a976036906122ad3ae0cbd7364db419b0b3832e4d2909e23693220b8a6ca0c2807e22a802606648ab23693220b8830a9b2807e427898e450815a04988a9263c8da4c8909e18b866e4ea80f217a93ae3e593a64db8dae263a3d64e448db4ea80f217a897a4eb8f724e88f968f593a64e48b3ea6e936d0b3c32e4ea897a4d288ee236909e0db96164dba9569d9932249093fa63d82cd0dbc3560db932205b93a10cbd36e304a1aa4e889722818c310b3d3ae8de8a120cb82ce4e64c334eb93a296a97364c8a05e4d24c134db8c32304835e94593224eba36e8469349304cc324db8c124e9a5164e88a0603c897e4eb973649a9349304d3a2281936e03c897e4278c124eb97363f9934930cd36e427a1ce4e88a0646593a63938c124eba5aa4c882e230ca82d465e1ce4e88a0694593a24db909e4eba5aa4c8a6ca4759196502815a539526b2279a624e648ab4e593a20c3816204c888622a939a90a939130ccbe630c852a57751d700d802a0b8909e4505197a3c82e28c5515738ca72d2a4ca924b150d73968de542ec57215b903d41edcd22099cc9418c2e2487503fa778de140cd4c629984721259e35408c9ba1fa87f22549645403d506a1695253ffddfa7819afa4399d5d3a9e1228588ea53e5e52691f8a323e54fa3403951212584626ca4f9703c93fa05c949245c4f1f0de8e6d3bec21e0c44d9769699421259a9d34eddde6fe9d5533acde234b86c236e83a23e24c9f69a9a2a1259931321de7e7f284968054c3f84286c234b9e7e4189fc930ddaba11b9b21299d0ba5314a5f4358599286d03e73949cb0de8ffd261ce5a9ea49835bd98f925be302222c8c680f449364c85da34b447f12c8ccd0cfc0f208f82464c6432730f847e1218492647432351e8b8903cc3224bd80f24c5832638b844638a931238c930a36c833e4ba85524bb971e22246434578de10cfc0f24c5832638b844638c930a0b8833e222462f0b8a6ca30d83090c9c3224bd80f24c58db241e83264c4862e4c2a45a4bb85524ba82e2475a72d18bc32603c931641e8a3248b924a50b432703c931641e8b110c8c0f2a0f931503cc3224ba907a0c992f626080f205b931218b896e0038a06914462f0c992f626083224ba80f205b862e4c440f30c992f6190862603c46434bc844626083264bd83224ba86424c488b64bf8526261a0c62728a5e4c08a1a4be46430c992f63958642a564a5f2308981286e25a3749c45272c9822278445261c69290e8986286800ea5088da281869a22792ee0b39301260c3264bda9ca4c243270c892ea4bc83264c2817211185165b243274bc866a1b183224ba8dea28ca5aa0c9837aaa08a0a28192fea8d800d0c9c6c628c89ca0de85167798e4e11143234bc83224c289820c992f50c8d07a29792f61a98321297ca5e0038a0625c8efa5cd93124d692ed297ca5e2449311297c66a36b9f5e4bba2fe24f96b1260d2f237a930a05c827226092ee94193121799581260c9828a49309277c6060034983364888b227930121fc0aa011475b27c904a43446d74f188924fc46b334097c234146530b78dae277a5f1175c0f643442cb3948d05) (ReplayFast.packedGroup 6 0x8884aa4cca0c21068caa236492f756848a75448db987806e04b8396060912e0c2a10a000822212a933203fa0c2106865627980b602b87861ad88da3518e763da97f5236e10a01ba0e25fd43bb763848a771422301b812e987839644b80b2261840a107852a10980fe04b83a22e3839644ba0c2362a10a025a6a65fda0e227282223bb93ce19e86ca4b58d39060e10a04b806e0e580020bf818212a8e1a109841e10284b298783ba272822214a965a60b98d620696464f386ca5179dd50eec12e01b8396000818212a8e1a10284b2288a3d6044a0e6596a99e252a2423898d2e327418384299264cc858684282fe060812e93195c5061e0d2a6798d2638847a63c41830ee98e1002c182002818518ac0f618a47c339c92a51d4c4866b14717122849e6ad45f31228472741455f17c855d1bdc4566ca46e3743845674646ab1aa8c6e44246ab31d998100cc03217c923242993d5157cf621579f8917ccf6212284567c8423b08e9fed157c4727b640e736890a1000c5f214980e663898e6157800204b844e2ee8bbea6745f3149855e0008ede84280820399cf204b8396397a51a0c2862615ca0c2434871676384ce1a69d8a7698096754a7de1698f2a1e18ed219580a61069ae5039c55e149800217ca10a4cc8082039812e0e5912e113a0c22e3a2ae189a9420f184da4ac80f26bc848a7779d567229aea31686e117cc55e0bf80e6000812e0e585265d2a0e6a66965a4cc83ba15e8a021c584daa0a43bb641848a63c40e7000855e14980e68429331039c0021578526189a10a106812e1c5844e2e38bb619583ee039848a7829d5a13699da72440e704b871611383ee106a10a2ed86562e39dde75584da6769c89000c55e14995e614b80c6210881a0009d926089d3e76c9dd2189871676e80e66ba841a0fb9dd67558aae1f18c7a2c085a660a8b45039c1d201587ca0ee9d5602785a6a5180e50eec3f2775953213a9ddd000c526579852e206855e21080c661986261c580021159d720ee9ae207487ca17c9d4e0fc9d7654c84ea75f45f3015809e53080e63a78ea23cb8f9a0ef8a4e1d543bb10683ee75d9d4e2ab87c631e8b025308b4640090063cb8f9a3ac83bd000c526579855e14b881a2109d9a17c8c523258c827679da62ab87c62be8a3654c8b460009ae640083ee3cb83ba75445f314998e2579855e1899d8e6398ae6020838e62d85f210683ee75486aa2369c811aac52657980c676285a67678b0275886c68378f323db8dd257b85f517cc526639855e5798ae663898b60b4852e1899d8e031a6ba2109d9a76287162069ae61f286aa0fc9d52169809e015881a1b186a61a683b256c95023ca8f323cda3d63d58f9a3db8eaa570838a852875217c8eea03946ab6b99d9e10e953213a9da5157c526157863f18f86aa121846e75846ab5899d9118fd6226ee455f14995460dd43d7050801640e8c5d0ddc3767769da21219bc10ddc376127953d0dddd921239bbd07ae3d684340c7398837615b83d607a839a031812a0be863e18985261c5852e020804654d8572889884220f869a0f19642158855e3258c82a178439157ca8e2a083c614987161a686aa3138e56a17843a2cb855e0a387c21bd96b65fe962a65197fd1f0c0f222994cd157c52618486f615780f1184c00e50d855e23387865ae9946601455f23384450f5c37614b857215b83d63de837614b856e03186260f5855615680822b980260c287022f683e10f5c52e2f680c60dd8ae60f5856e14b830a1c0852638d8dca157861257398b5184c52e20f927215b830a0da815a210862625483ca184a7e21f8843a261827d184c3ca5cb455f05680820e690ca239855e1dca10a4ff80450f5c37615b852e031830a1c0815a0208ae60e685263258c822f583d624b8956254a6e2184855e842972e1f085010f5cbd625288ea2398e0e01183d6184492f0dd856e14b80c60c2870220f839a8428156334892e1844e9715285661158e95031c37615b80c654d831140ec83684c918e29cc27a08940c740e852e2f683763978e3615b8ae614983161c3831207a803a0e683a6438980a1588a82031442f10b8a7140ec37615b90c510bc42e40e51431588036a66437714983763dc908737491d13f9cc6e31e9f4d3dcc3763748ede1c4852664b8ee35ee8c1d3b7c5260dd8dd24cc43771c483763728ede84283753b7d83e0dd85260c9a081317c12e90643770dd8c5d31cd61a4744c5f14991da474812e5ee992e83983a25968a8e953869a05587152d6d3ba2d68c72317a0092d6cb5a8014e0f25188e63834e6b53596f938fd3da4ab828d319c3ee13d462318890852d6cc66804499f2f9852d1dbc99e1db87622d69219097c25ea9b4ca72e1aa4d30ccc3271e848a7194c3312384867fc44831438482476992e30791d12bfcafe5054c1f04ba0e6304d65a0554aff0dc835a0a3816e4ce4a6b47b920d120c4825eb4a1304e812647f49df2b78dd236f90f285f499313fa11213d4493)) (q (ReplayFast.packedGroup 6 0x1c9cd213f8442018407301c923903ac6d234e407302a8bf2002841a32a80b27d38c6a0e39a3e1a8812631082e601c93a61b49fc67fc9dda0ce81aa1dc8e0aa5d86c102cdf4e0028bf207381c207485126159c5a7349b66776812631080aa106807232a93ce904835e4aaa495023c0ea0239b66002840e7f7a03a1f480b273499da4958a52001994902cc08e6d9800a1039fde1f480ea02c90b271640b300280ea0239b661019fae12b80b27be80f2038821e0139d2503ac08e6d9800a07281be7169cd2776830212b9d261019efa0139fae02dc28a038408f102800901ec36a0009ff101cc0760e381263108072aaaa7ae1a9835a3864073925836a18a40632be800a0e79a3a690a7d20288f2a3cc8f3a3cb8f563f38f7e3d1864e7fb858674985727e685a6076838a1538a562988cbe897a7f64988c0235687964d480623f08e923d09072128a61206c8521018c286095405b021a4a9002c0b66d9805a107800a02d9b6647491da0db806e28480aa362405b00280b66d99fae02a9e6a68f9a460169d26018807204e808e03aa24e0df9fee2b29fd21f7a78201ea49e240873609684260b091d20be97a503ac00a1349eae79a8f0e3cb8175023c07279a805a749806200280b66d980aa2fc9fde4b58ab22bea22a3c68f221668ed63f38b461ee87c67f4807a2ba878a927873623b828207581fd01cde6a0169d26018810600280b66d98bf2333806e1a881d603a9fde4b58ab22bea22a3c68f221668ed63f38b461ee87c69259fd20a08aea1e288ee07f405b7eb80b66d9808e7f781b63c380ea02d9b6601c800a02a84d21cd9eae07581e67e685a61688f2a0168f56a1241b70239fde02d9b660029fae79a8f2e03a84d27ab81770ed97b103ac426476408f00280b66d99e6a2cb8ab22be8c620168f223f38b422d193d60239fed016c0aa79a837e0169c5a0c096c275e408f1ee87c60239fd102dc0b67d3800a05d84ae79a800a12e9eae0149efa33380e202c84227eb40e3a058f363aa8b9a02780ea038889a23287ed05dde6a0148bf27f792d62ac8afa1f4a6bd02dc0ce002850e476a6fa002850e4768cb6002850e28491d24769e6a074805268f9a4653e87ca05d9fd220e8c12776400b79a81b60fe91da0029b6601480977d38c6a734812e02d80b27eb80967ab99da2e3844d025df4e31a9cd221881ba2fc9a3e69181fa21d89f627e964602541fba2793ed02dcc6a21881ba02687d502cc28a749830277640977f481fa1009fdd002c7ae06d806e0fe91da7d3836e7348bf232a81c2218a61e1dda47e4fa800a2df8b824fc92828a5816e4cb400b73483fa7d381c22fc81b647687ae32aa61e1dd886291f93ea32b809602c80b67aba7de3cd8b7e1998ec64fc818205b80092e0c06e2e081111ebc1b601b83fa7d39cd22fc81c22188c6a4fba0aa21e87762c287ae9048111362da3e69190d284f43fb2fc8d8a6d981b673483fa10992d67ab99da2e38b9a0e89ef9362dcd214981be79a805273481b63628d8e218809a1299eae9fb8f363aa8ec6038800a0a0831a0de9dd9363dcd27be812279a80520268862493817e7ab8ec20ff8f1688a9fdd362e41203c9dda0c09d260a29fae10883f67f78f667ab4d470dc9dd906dd1d23339cd271681b60469cd249584a67ab40ef1e187d203b85e617a8f4a14840ef03b8b4e1789009296e11641689ca36743830339fde0eb8b021e4838210e9fd23cea1163f387ba15f8b462aa9fed1f5c0e23a78eaa3cb8ebe3f28f4e9fb800a29685227ab86861339fc5083cb821f5a0f6183820e8544d3b16a966533bc5aa2c0964932dc4d27ab4c9f8d5800d235c00e40488d5061c5860618c77374a7552e8d58a8d397ed061cade2e8818631bc78e2fb4187373858620f83020614c27646963e5554ba33748be601f85863884b9f2528e0d285d52a5a0968691094651fdc15660943df14a8a8a30891e60f784fd1e3cbda2e98b9e2f48ba229f8c2628888662b5878e31b8a161fd4c6f0208a2229089329194ad70bf83022b54c5f29282fa4ec478f2e88b9e2e98c262198a222f68baa2f4a4621e3a0d626aa3d681982fa3a9a8a2251963e10787e5309cba62e78c269508bda2f487fd1c2c4561c24c3373c95d67634c272f68bd22c2486721d886e219893a0be8a412f5c95252fa1511c3c70e0004bbf14a8c712a3c38e60f4a4f307933128dc52a474487f22f88ba0a346a301b812621f435328b82e21a88351272c93e952492f30c8e89236c48671d46572f68cee3408d8d0eecbe628c8a4a0dca06628f893e816849609c85120668c4630942230889b761f49ffd088c7ca69541830008182842822212a83ba10493310eec06e04ba61e060800208884aa0e88b8e830a10a0e5912e02c8096206933210686560ee9dda7559dd67778aa632d43bb01b812e060830a0e8a10a000822212a9332830841a1958b8e2a3839644b80b2025802a0ee892e236859e1699496158919a76d48db04b81828428002) (ReplayFast.packedGroup 6 0x55685ee44a42379049156476850e07f8446595889a5fb97ea9ca9589083c15675e41ff2f9811507ec9b62d8a15d079cd2e1b088f9075e4121928e75073d47206f9469070ce764d68f1d06ec15a057940906dc54a4a6846e3bc41b30d7a38a5c2418b36c8e32317417f0b8a16105ec2ea09341770e68595048ccca1588d0e15a9809046d0f252e411714a91d9044cbc22a840ef09a84c29aa40eb200a3ba29084caa9d40b30e483d224840af2e78a01023c08e1f29b2e1159b41025c08e1f19f821159f19023df761159f1101ee3ca904807a390808d01eca3e90480f2949a47e01e90d64558cda036900e05c93ca4f893424e3a88e0b78efe2d489760038296387941e3a1944101ec07a036a52605ca47e28c997a025407b949a0b230a92c214a8d3101cc0a248a401f28a892a389400b6fb84767a64007007800601e801e01c86c690480060029ff2023ce663e540730018c52007800a01c821a1f09ff101cc072001c0067fa808e1319f4e0078a32002915609c9ff23988495025d41e5379341023c01e4559fc6007800a0239dda0d7900d023cd46007407b3909ff101cc00630a9fe9007dff20078e560079ff200087027f1870e7eb800a01e80f21499f4e1b1807247692060c09d260a29b6610683ee7f79eae31e8ced01cc00a0079ff2000835a1c09fc61c39fae1499f4e0019fea2ed84e21359cd27ab80a216aa7e63cd8ec6120808e01c817a045844d023d40e4d79402171855615683a60ea856e00e83e101cc0067fa801e1389cd27fc80021c09fc61b1870e7eb84d67ab85aa9f98f323db816e17d401f7769ff200280067fa808e00780da4c88c2a0d5843e38a93a9007c0720db9ff20019fea0078e06190401f01c9f4e145808e7fc800a00782724cd94120d580f2393940e17ba2f64e0401f01c9f4e145808e0db9ff200280067fa809603c974e3228c2e0d5932e22488864c9932a26e810e83e801e083409701c9f4e0db80067fa9a3e69182820de82e282880ae0259be102bc0067fa9a3e69182820de82e282880727d385160db9ff20d980ae4068e7502bc0067fa809730889222ef8de20ea9121023c0067fa9ff20c6837a0239fc638480727d38496010809616786c1025c0067fa808e7f184f273484de7be812201c800a7fc8e1213a9eae02883b23cd8ec605f885a3ca8f560c692060c09d260de8c8a7f78f666d986c20a882ae0019fea30884de481830274991da13a800a025895e1ed85d26a5857208e800d025c2b20019fea68f9a463b3a5be34f9f9a20b81da89b9fed023c31a0de80727d39ff200280067fa808e02580ae1b486867eb8c2a0aa82ae0ad82364da40af0368e3a0af408f002808d025c09614586864ad941901cc00a0019fea1319fc601c831a0de831a0238096403a8c2a2e409758480d9023c68a19f936d01cc0067fa84ca73484b27be812212f9eae028800a6a8817a2c08ec27f78e82108869e7eb400b01c800a7d380067fa81ce07081d27169cd26d99dda04984f27f1808e0d7a7ae1388c2e31291da1069fde3f99705023c00a7d3851a0019fea0029f4e0709cd20749b6613c808e10484e2476408f7eb800a7d39dda0739c5a0c09ff20709cd20db81d26d986a202a80720019fea68f9a467f186d20238c8a7f78c2e9f6896e8a984e213b87ba4769eae16a8b023b68f3a3f38b4e15c8031023c2fa82880aa38f8ce650e886a5bf884605582169e087da1d98e0639d8dc626b40730029f4e0db80067fa851a01c84e247692060499dda0d682fa0c09ff21c387020749fae7f19b660fb86a29eb9eae30b85aa09b878501cc00a7d39a3e6919cd206e81b26d99dda7169ff21c084823078c65002c52600280067fa80726d9840a11f40730029c5a0019fea06b84ca734400b0029b660019fea13281be73440639048445002c0067fa800a7fc80067fa84b27be80627ab9a3e69184c610784ca10284267f19fae7349e6a7f785aa02881222ac8b020ef8f363ce8ec63f3807222988ce23288be0628b4a0c68d524f59fee0238d2e3129156587408f01ba29a171a0fe332808e4aea662a308aea25880ae1f88111023c06e39d8dc6548969e808877295a82e601140737f78ab27be81227ab80a27eb9fc616a80067fa9a9a89787861f1889a4f5a29a1719fd20629fee0c68aea33292ba5c1406300184be7fa400b3249ff1001c00a00180620f980b1018c00600283e601c80627d34073001800a2fc83f232a406331a800600283ee0fa83f20f09b667eb80ee7f740070028bf27ab808e7d38c6a02c80626d9a8164858f363ce8fb63f380067f186d27eb84167f78caa0e087d243b8f669fd881a1fa87622aa88d5001c0067ab808e7d38c6a02c80626d992161b1800a2fc84da7be92067028c4237a807209c8a32776804217240730e38caa2b68b5e4488bc237b40070189b667ab808e02c9f4e31a9cd267692562e680060469efa0259c59018deae02380b27d38c6a0028bf210684127f79fae03a9fc6))) (q (q (ReplayFast.packedGroup 6 0x12784867d842237139c221229c69086d83e086852600081fe476421b045852a366420f1ca81ff3b891d1079d6c6604869256741b706d8005070c08204b83da4b98be22528c1d06dc64668b9a2a1238c1e71341b37d6a27e719418f4179719062dcba11c9ca5048d1220488cf6376417703a83a61ac916a0e383aa46481220f48d4a05f8dda2788a7ea5d804632887b215ba5be0c78176270417f0e3858615c9899048d1224328ddd041c0ea0e983aa0e38a2a36ca72e9d78dda2f68cf616190f22a88e1686e8b2610e95ba0c490e227e80fe08940eb1c0800100bc02e1c48b6e03a80ca0418302162859a0be815e056802e60f8bda20f8dce85894be58f86fa04841772dd80fea34410775e802e00080eaa4e80ca057983e1a695ae53f82fe373817e85840eb00b80ea1c3870647240eb1c39d49032c02e149a67d00bc02e01c8d0203a97c2032865503ac63601c40cb0328072340859a087822a00b8bda2fa97c24888a1a6568e5237281b699fa51624481fe3c781c20b8a16a06387726ea8ce63ab8e0213185e230587862ff9356233961d032c072340802e2fa8bda60f883e0328dca18d859a274a99d032c6361ac407300b81fe01c80ca39d80ea04181b23c7410707fa67e06d802e3728dd260f86be94282e223e877284c8312911821208a8e3e29a97c229d841e108866a19c87ea40b916d03ac07207f80ca00b8dca3748bea2f6883e04180ea210883e60f815e079818a45f81b205da8a244b85de108841e59087ea3808e3e3bba91e19a930e582958d06cc21e06c41e70c0837a06cc632a2840eb39d983e1af82e262d83460c080e9041c83e58f983e1fd40cb9d38106032418ba67817f4248549041cdb2376802e210883e2f6983e20691ca1c789de0578156a67a45a0e495ae10784223ff40cb032802e9d380722fa8bda60f91ca1c7916a056815e30f8602a5d980a130817e3739556858858a04190d21d185be1708df61ec896a19989c105fc602a5d980a45a8dda5f0859a1639226011904608785c237d87b22708c09032c02e9d3884260f881a472871e05f8dce057818a10783f610880ca0129e8a7c49e9e4399b2d062d4fe5f0995a41840cb472841e0fd84220129e8a1189e8678690e66c5407301ca74e032807200b8bea60f883e8198a4a0628c5e24c83020be8dce05d913216681b210886021b08d2e0ee9e4106cc072032802e292830220f8c5e373859a05d8bea819893260f82fa44c89b224f893a210a4460628a3e06c841e09fa88a26141b39b883ca18084321b08d2e132a73674b9b7e73797e27ae40cb46f807300b8dca032807103ac94e25289f258f81b21328ac5032c73a2e2883e2b5407303a802e3728dd22fa8bda07f983e01c883e03298b641f927258f8a420c081b3166817610883f638340cb00b8072210883e03a8e323728dd22f681fe60f89f2555859a05da4120578156434a3d618083c634b86c25cb850e108841e088965677c8c6277a407338c81e603a81b601c802e3728dd22f6983e0f086025f0859a163824a03280ef202a9ed032cd4a99f80ee13085be5d287b2032842692840ef142a24206a40eb01c8e3200b8dd22f681fe3138a8a2c98b1e2c380ea99f84c603b880a0798602922885e41140ef03a8e3206d802e3728dd260f8a02079860216682f639b40eb38c81fe01c802e2f68c4e2c78b262a08dca60f883e52f80ea253963e15284c69228d2e15888aa12440eb60f802e20f8dca52f8e3207f8bda3138a823749556166890e165407301c880200b8dca374983e03a94be03ba0761328c2605d815e4b740ef60f8802372893a251815629040eb2008e3299f84ca1318872258895e92281e501cc80238c802e3728bea07f983e1ddaaaa8eea3ea28e8962251914e219a67e30587261308c625c188f900bccce476802e200807245580ea06c80ee1dda3ea13089622578f8a0c0a48a52640ef47684ca13188723e28962257a48a34b407307f8b6e00b80722008e7636c928a333983e083402f00b80733408cce18d8a5d00bcb6e07f802e39d8db23788d0e33d821a37a91da38f82364ae90322f080ee13084b63e9886201c866a5aa96a6233937901cc0063c48c5a01c423729d866a3ae86327a8421b60f928a3338e7638fa50a1af8f8a0b8964646780ee29d867246290ea42240ef4ae811900bc1fe455823600b91da333815a057835e03ba38a502920240c402f08d9d7a333815e056915608691da2db928a07f82fa0c08a3a066802e3e981be3e8841e03f8106011a97608b402f60fa7da301802e51f8cc22758b7508dc2360d79d7908dc236333915633a860229742372db928a333983e3438cf637182368f589aa0be8302055835e591823a20181062a88b76486423747681fe333815e056a41208d82e20d780ee516a2ce29e940908dccda904915628c8cce07f823609c80f275e830208e914617b93f222593c508ed156180822d08de41207f82363809156476850e23288a65da976e) (ReplayFast.packedGroup 6 0x83720df97825b8a4fe00f95610dfc0020dc96e298490763e3a9565ed95610dcc00236b96e219e94a60dc98be5e043735298372558837e4d695f90dfc0025b88dae603437300096e208f97710d6c51214593c10d2c35a5d8a41252783725daa506556834a59c4373000835a5d8a412527837255696da4ed81f65d1a47e5d9851e03e96710dcc0020d69762904949e5b685ee4ed923e9498b8a1ce947a5d981f219b851e4478f8689e829257ca3c259ca90e5db435b000837e5d793b60dc976a5b6835a52785ee28c823234496723b9a2263788db2869976d0dfd3b680b8fee3e380020dc976a5b6835a52785ee1bb96710d6c35aa559559082e296082a86d0dcc002244975e5b6a02e3fb8f8e0d6955a4ed96720dc95f2440a1fa5db4373244975e281929e5cda5165db436ba5d921d0d6c00259c831a28c96da16e835a5dba5aaa068a0a5d79746237823234486068d58be600ea38e84f866a3ae435b48f914a5d988ce4ed434b0d29762945976e8dba11a57c434b00096da88fa0da3f6a02e244975d0d1c0023788cf616e858a01c833e280a74a10a84ae37d433f25397ba12b92e10cee02204b827a4a2431f1788a6d0b0c25226285e264442b776a971673c42b36cc87ca7d142af6d788326af42ab01b807647442a300094d2066429f79187d2266902d0a5d1d20e891d90a1c2e23ab427f434911509ac00239a88ba5ca425714a9f59092c68619786e9089c7aa68241b706d90869d541b706d9ac206d8dd2083e0e621341b700085ba16181b605a41c34379a5906dca9e24b41a3000838e0e58071063c29e0c440eb13d84fa0688c4d031cdce280400300080c603a8526832400396080020dc80c505dc4861238005041d1d247697ba64b8a4d031c526095838e06d852e2f68626083836a0d6810603a80c63728dd238d8e56164823205d800e063833e07093824e2822305b931d070c1c250493368db935d070ca0680b8fda8369126070a965063da76092417718981b604180c6374859208c8e5638d80ea083835a0da899e14b86c605d828e08893e6065959256a8a063fe9d3105dc106189820e06d80c637485920c08e3637280ea0d6851a05d88ce0634177642842e670a081041c6261ac820e0da916a3d4871a19b835a06d899e14b81060a384462bf822251895925698a0680b85b27ee87868ae95a9041c1b6089a10a66a852e056883e210916a09586261c6820e0d6836a012827e14688ce679826a04181765ff96b658aa36e563427f14b99aa083830220f88420da80f2003826a1158c7a44e841a7c6426b0c099e62208dce055422705a81b614b82562b9838e04886261c684de2f68a820e9899e839916aa6682262dd84ce00e81861a69142a0f84da1ac820e0d697da0a387862bf93e67af91ce3559799095c256149a67e3dc91c9095c52606d852ea66803a06182561c380c6163425706da10a1bf41ff07f8006742845e74542377b8845e7cc4223111953a5189385086c21a1bd9b3d086c4721229b1d07fc5f21b841ef1c59b3d070e8b644941b7a0ea732149836e07f870e00080ea397836a0d681ee06d89ee27889fe36e8dc636d965a307831231c802615b905e0eaa67a44883ca59a8bae3538c462c8843a302827e1f6a4461ff41b707b81fe39780ea149836e06d91d209383a605082e6434a0c20f185064b7a5361ff40a7029a87e85641b73788cdaa8f81ee83981fe000836a39780ea1c385269cca83a06d812e0be83023dca49a070821a0f1898610e8b2e184822280b421b04ba0e60208572a01a56252f41ef14991da0868de215c81fe00092060c082fa020986a0d6836a39780ea1c3836e9cca83a06d823614084f60f18b262488c3a828895a07b804605687fd08dd1da15c905ea8f8cda481986a0db8126310877206aa7ae02f843a13e8b2e2c68612248a02e2ec82233f78b5223d8742211421b14991da0ea920607f80020d680ea1c3836e36e91222c683ca10e972e13d8c469f041ff14981e7095918506dc21a0a381fe079a83a149a73260496c6088835a503959e146869222997e6289825603a81b66708c1d088c002831420f000872906dc0ea06d823608841e714981e61c39185079d18627681fe03a910e38d8e5607941ff07f820e14991861c380ea2768e360ea910e0e3971a06383c2464857213e8de22eb8031083c52608382575f3892d083c1fe149870e00080ea276820e09a825606d426b1c385265f580020da89da03a81fe086828e09a828608d825703a870e09542870889c2e14680f24e0933617a8692901a2ba504426b1c3852627680ea07f849e088825738d90ba063420f149870e27680ea000a0e607f8d52086828e0e881c229f8bb62ee801e5c68de206d8b5a2b4a8a609e97a907fd83e2a1820e14981fe000420f2a1983e095862608342572a1983e12a825617f87060d28d723218b3a5c6425712aa93a35c8d96307424f9f18de1086c21a397838e379a3b233d823b2638b5e0f34237)) (q (ReplayFast.packedGroup 6 0x9081ba5a093c61cf819d06ec242314807e00f80d6065a4120978256519839291b81b9097c25e065807e00fa41209080d60a49582179a4a6511429309089ce065425f065a61241d8f8e41ca1ae41b8fd219e8d1a0908c52035807e00fa1ce09785eea40a23e4479e31097c07e00fa41206580f25ed9429090c196090825e01f803e37a81720dc82721449519097c07e00f819605c967d090c0d601f803e873819605c9789067c0d601f803e873829255a407f00083623148dea181839e00081960d88c5237a860601f838a0d8836a262819603591a646b967654a8a0680b86863f1901665f91ea86f8fda3f7907237c8bf62fe82d20b582da0ca8b5234882420c2407f00083623148dea181825e0da898a06580d60b8a6ca0c2807e07c82120e78fe289ea1c20ee95b234d860a4dc819e0e643bb00081960d88c5237a86060e2839f80b8e790e2cfee3e39795097c0020d88c520658a3209780d637a968219aaa810d8c1960da8a3209780d60e7968236b838a4f1836292996010e2c39e0658a32097978a0e295690e7c00265e967e0da898a0358dea1819776a068a065599736565436b0658a3209780d60da839e51994ae1118e4e0ecc66a779439f0da819628c825e0358dea010a9560e786860e28002393874e2d587f90e7e9560658a32097913647195690dac36a0658a3209780d60e7a95644d956a938a22287aa76618e89fe34098de477439f23380f10dac0023148dea0da9466a068606528436b0658c5228c825e035836a39ea81a28189725a0a126a0395b10dac00237a86050c7c5160c741bb92995b1035c0d665e81960d681b9095c1960da967d06ec256065866a06e439b229834906ec19606e835e00f83560359466262935a0c795b1095c19606e835e00f8356035825651983664d695b1095c19606e835e00f80d64548bf20958b0a44f970a0d242573938255092c03e44f8d920d241bb0358912065839a904803e0e7824a177a41200f80d61d38dea27186e639e80d637a874e17789c61b9a41200f89be0a08972a068a064dca12606e95b20878cfd0e7c1960e6a41200f952a19e839e55789722819a650e7c912035439b00080d6065837a0e6952a519a32284695b10e6c1965b280020658dae035837a50a99728469509035c196035825e05c835e904835a0e4866a5524393065952a8d39465035c00237a819603581720d7978a125956a5b29681035c0d65e2803e0b3c8ce4f140d7065803e499968219e866a0e2956a28b82e20d593c652b8512262a0562818a0a5de97560b380d50e2c1965a0866a19e803e0b796ca96a89262828f765d586620dfcbe611780050dcc172018436b147937106ec8ce00fa412519819606e88ce00fa4121cf942906ec1ba0a482bb233803d0a4e5065a0819690494ae1478dae65c955106ec196147825e90481ba43e951a46a41bb065825e0d7851e18b866e06e8196097873a07ca4123468cda89a829252882ba969a9961e042bb9048196179a292511429317ba0b906ec35e838419700082ba0a496de181800206591f20a496de4e482e228b81ba00f800222282ce5bd4293000964e00081ba00f82925ba82ba5bb89722819736574935a065429300081ba00fa02e3f8a27a06582e247c836a4048cdaa5594820a495d2a5d8602487822aa6a436b000964e00081f206582e20dc96d68c181ba00f897228182ba5bb91f25cd836a574437300081ba51d4197000939255081ba00f964e0ae96ee233a5aa5b98a0628296de5b58be6065a7bd0aec0024e481ba00f91f2452917906ec0020df96ee0ae81ba349a11a57441bb00081ba550964e90494820dfa8325bb42bb00082ba5b581ba550a4120dc94810dfc0020ae96d606e9542904948294583733a696e90aec0020ae81ba550a412520823e90296ea0dc96ee8f9964d0dcce325a342bb000939291f819906ec00294996e64e48b8a1ce835e084960e00091f206e425f0008dea354825e3148e7600f838a0ae816e0e0868677d837e087a1ea1b0a1b627e893a99642bb314930d097c38a0df803e097952a19e9fba2818371097cdea0df80420e2803e05b8dea9d9a1ea0ba86323ada652000a1ea8e382ea0b9821e9d98eb694e82ba14a86ce09786c24b285724cc438ba55837d0e0c03e22783490dfc3823548dea00f8a160df838398490763e3867a0e0901e4be438336b867a62f437f0b8803e46a94664dc837e1a095b2a5d906208aa30622e966d0dfc5ee0df41938a5908ea1b819243d437fa96aa1d0dce35655740d7228834900fd67a494803e5e180d62c49781035c0025b893be19a800203595625b8803e5e18db20b786762cc95fa935971e0a3a2ee0d240d700096e20b8803e5e18a2a4948db24efa956452a516529828e5e085ee265851e0dc95fa19c90fe34782466f68f823e18ff63368f5a3f4a27a40980d63788dda16ba36a0a4853614f853a2cd81f23a385960c488ee101a10e0eaa10a3a598b50dcc03e942978500fd3be) (ReplayFast.packedGroup 6 0x89c419f50390ce06494161db82d298986d5064d38a3148192094844236c80f20f493661788516503866a14ca33607c800e0678461110c3d2145825203c8c52064940e4e2866a55d933e0b8905646e8db213288b666e93de1dc8441094d40e0948fee3e383d2125a8aa4e244970f4866e8f684fa4cf4253230a02e125419309480f2327940e507825203c90ce505889e4fc81924cfa81a4e24497003803e22da5ae4f742535039416094844322793f1094d41e0f484f60948686140933d094c2820e784f61108252503898a50583d2364933e08f87bd110d416503889e4fc839e0a082520f484421259df6130a521110c39e09483d21b284961104503503941622781a64fc42530f49366094938a19c866a7f2425303c936650382524e2898a45a800e28197361af941d094c66e03c83d24d9940e50582524cf44f750584f650344fb19d938913dc8c222d803e22793de81e93f113ccdd6738994d13bc4e2132a67d075c8de27a8a71061ca323ee417326a87e1045d6520618172045400300081d50f7c0020f744eb000898101cc00201c44df0008ca50afc0020af422f000822d135c002264419b0008199133c0021a344b70008f1d128c00240340db00080d910fc00210f44970009a61124c002501448f0008605120c00238f447f00093cd11dc00234b447300095e111bc00252544630008ee5114c0025c14443000aa8110cc00246c442f000911910ac002868440300091050fec002427437b00083790f8c0025bc43db00096fd0f4c0024ea43cf00093490efc0024db43bb00093950ecc0024c843af00097110e7c00239d439b000954d0e4c0025ce438300097210dcc0025cf436b00096610d8ce5a377418714a970e5948c2e14a98ea91f817214a9652310920505cc0020d88c9631fa62e01e965228f803e326a0b291fa40a819893a26c886e27e8cfa33c81860c48c4222c91b205c9486037987a2669b061149b250d8ce5a14aa5f50d6d4521f38a910b4cbe60b4a53604ac2d204a808614a89fe0be95e68308caa484aa3e8ef434b0be95e50b4cbe60b442db00082ba16ea1310b5d8da85742d30a79036093829e28d42cf26d90290a7c2ce2bc838e0a782d22d791210b4c52a0b38af20e3829e2108caa30891210b3c29e210852a47682c304b96590a7c84220e808649c829e25188ea23782ba4a2839604b8bbe011a53203fa6e90aec8de09ea10d0a7c83a0a4ca0209ac00216e424b3318cd216442430a787ea00f42031b2826906ec00234b86c2443419732a8dd232c40fb576915638c8ade36f40d7248833501fc6721799fa500fc07e00fa38600f80fa01f9136452403f03e807e035956600fa46a111403f03580fa559807e492819603581ba5e2899608087861798d1e59f867200f835a1c8420301f80d603e95660b8a4d20d7824906ee51601f40fb03580fa59f819619d807e36c81ba945a41238c978a11186de17ba90a08fa23e0338f023d782021e18d0a0eb8e4a143a919080c1ba917807d06ec0d603e807e06ea5165e241bb03e80d600f816e06e8446497810106ec19600f80d603e807e36c967e88fa0da3f6a51680b978a5dd816e08c993e067cd12889aa3d03ec00203e831a067837a080819601f8e2e0ec419f01f8e2e080819603e803e19a9de605b819e06e420346a81bb452807d067c74e49940fb01fa0b20c6861501fc002035807e5e3819e00fa41291f94b25d680fa06e8e9a5e440fb067803e01f80d603e978d067c19e01f80d65e38202065968649b997a5e4816e8f7810252c420301f93ca01f956e01f80d65e388ba5d688a247e834906ec07e035997a5e340fb01fa52655b40d703e80d646a40fb03580fa54a82020d7803e03581b9080c0d601fa07e18b40d70908202035924a00f40d706585160a4819608080d619ca956233819603c93c6178898a34787210a4c2028fd8241080c0fa4c982ba06580fa4c9851e03586720909042945942a55a89966659bd9035c0d6080803e233934d080c0d603e950a45b88e209040fb03580fa4d380fa065820215493c69458241094c5160b04203090803e410819603e80f217882429458196080a91e5a0420306580fa080866a4dc40fb090819614780fa0a48252233803e410a51652b85e6a4694650a4c0fa09080d6511916e410803e2c49602097c16e040e1ea4f4810217540fb065851e09080d694580fa5a096020b785e28bc40fb065851e03580faa7e95b1090c07e4f2807e065824255b80d658182525dc9685095c78e9db424301f819614580d6581824200fa4121cea50652c81f25e485e209189968d0819f01f819619a9685035c07e0359686067803e035824301f88ce4f2419f035807e065819e14793c9067c19e01f80d690494b206580fa8469791067c07e035a29255b40d7917803e03582ce4138381035e45e035803e06788ce4c9419f065819e17ba91e917803e06ec8ce4dc419f917a8c200f88ce4be40d7314824901fc0d601f803e8738196)))) (q (q (q (ReplayFast.packedGroup 6 0x7c82e236c8a2a01f822a66e80ee280a13e00b857e15e8de220f846108ac1f201e8db2101924600b407f0a080da061819201e819e38b843e033866a17b81a207c82e236c9a061dc86be059807e4d7889e4d54223036807a06881f20b883060d341f303681860a0819201e819e38b843e17b80ce0de81f2a47933619a85168cd82c907ce91e4ce4193036818601e8a32492819242081a207d90a9067c07a9cb8db23768ade0a080da061819e17b81f27ec857e160846236a878e842802e2fb41f30a0819e19a80cd067c07a03681860fe914a10f40db9458079033c07a033a51606140cf033934601e909603681674648db2a6c92ba4578bea37840db01e9096452938635481924e088b64dd40cf01e909645293860ef80da03c8d52064938217b899636c8246230803e909800e80b8a063bd8fe288080ce3f481f24708dfe25f8461036c0da061a4124e0807a05993461ae931e05b909604041670efa4124e080da0618552a55931d036d0962c4807b067818608f807a036997a05982220a3822a14596ca4d6933508ac0da08f816636b822201e935e87d90763e3819e061997a5e5828d088c23e03681660678186244800e65e8972281a02e5cd8fee3e382225e58785088c19e061823e0598dae036867a244800e80b8fda87f8df2345997a08896b209742230618912003838a80b4167067818634086365f08912003997a08f807a03693824e18972281a02e3f682224c7a12647a832a58d82762fc81664de8d3685b887a00f893a1eaa77a448915a22b9375088c23e0678186244800e01e9382036997a4e18d02a5580f2088822a4d1422325c831d067c19e425829a0a780f2a558222040429f08f80da0a6807a0a7800e80b8fe23f4819e4258d1a9108a0e269a9024c793463368b2e0b8a976008429f8d58232123a426344917e11882d2215a2d62ef419f0a6823e0368dae19ea43a41ca25219a8b7a06780f10a6c23e01e80da4e08dae19e829a62f80f10a6c07a08f9382036a356003a956500933619ea43a41d8f8e19a97965b293520df825d09dc23e01e931a4d1a81a4d7425f08f807a0a38d2a4ce422b09d82e218297c234d85ce8f3822a8c18462310859908fc25e65e941a036807a4e39412244800e80b8fee3e3823e4d0a8aa4d6a861097c07a097823e4d090da0a6800e0a78232344a976118834245f429f0a6800e09780f2036818617b807a504898a08f93420b8a8624daa64e1c8850e12382323448462245a226586829e8b5429b09780f2036818617b807a504938e0a6a862303429b09780f2036807a4e3941217b823e4d090da0a6803e180a9760b883c2487866aa4a82df143a3350a6c0da80b8fe23f485ee262829a55e8d6d0a6c0da80b8fe2a5da27a3f485ee26282e24368b2e1f4829a2478cda008425f08f9342436820908fc07a4e3941243682f203c823e097818508fc07a4e382f203c823e4da82de0369de250490da4fd8b56003a08e50642f30c694120a0837a036a23e8368fda80b82cb0d9800d08fc0da50490da76f855283681863f6a02e003890a123407b0368a3201ea41209c80f20bc84e608f938e88fa0da761423f0bca41203c8a3201e8272036823e84696be061423f90480f20bc80da08f81860eca36e42282c90ecc0da90480f20bc823e06190960b2423f08fa3e692b93450bce41203c8a3201e827203682f20ec835e128931e0ee931a17888fd0eec3ba84681850eec3b20d782f290480f228c807a09c80da17b83b90ecc2f290480f228c807a09c80da873818617b83b28a483bb03695824c743b303682f2873818690480f228c807a09c83ba0ec93450eee41203ca1ce27381850bce41203c80da43693424e38322941873a19b818607c89968a4936a19a82f10ecc51691b4367344a7be64f917e210a9a50d0c086418425315f857a40f419303e866e06181921ad8251064c192492807a4a18192061836619b86b60d0436701e85164e1434390480f208fa90a3ef8efe3c08b523f48f5e90480f217b95da3368db238c899601e915e48ba4623858342145800e34587861cc8d6a1e485b5064d24a19b807a06186b609481924ce87864e1866a3c142535768cda4928db238ca41203c83b20f383be457922e9188e160ee800e24f895ea238efe3c08b523f4a27a25d87329a0879a00f8742291419390480f206185ee5768cda38c86ea3e18fd23588b3e28f803d061c25250781861ad8252507819243380f9061d366064a41203c83d21788252507807a06190ce145938a19a86da238933d094c19290480f201e81860f48366094936617888fe4e24253064a292064807a06183d214582510d9c19243383d219b86860c8933d094d33e5b29389064c1924e2419f80b8c9d064d0ce06494160f4914a507940e19a819e4d983668de80f241c820a86b9dbe4cf419f433819250583d2452941e36b867a503819e003a81a80b933e5688fd9067d40e0f490ce0649416452941e19a819e4f78a0a24685de) (ReplayFast.packedGroup 6 0xc0822d068e3d606882222da9121088ca3a8579121006c24a20e804e0e3840e2bc826a012801a088a3d628ea15e448814a0554223006804a092808609a8af201383e6103814a0e3852a20e822234089ca013839e3718cf64ae94be80894ba1308071006c04e14aa10e0068d12088401b843804a0068a3a8bf424b013824a101a272416424b021a4aa8d4800e0048fa208dc1be3e94223004812601341cf12c80e1049cde60248af2101840e3788db236e839e0b389ad038dc5e1269e6d005e46208ca356118401301380120738db200584ca1308e2624fa2fd005c1ce36c804e049917628a800e005801203891e208d877a00b822206890d20f994ee8bf423736c8a2a2378ae2375a68e2fba9b284882f642d41cf049848e004401700481262b8804e0e58baa12a84b2046848d004cae2004a10e1e2877e005a99a00b40cb7a684666fb40b77409e2602d9e1501cc04653ba1ed004c012013916200481ce0baa99a0b9876a013807212f802e0e390d285492a213294ed01cc0120738126012876a013807228c80ca0e3824a43440cb07382eaa6680e203241cf0128dca038804e0b6881a1ee802e12b81ce84c98366218dfa62841cf1ee983a6228dfa629407308d8126004804a3728836038804e09683962ea807249c81ce0a4425b08d8126004804a038804e01c82da032407327989f21da883601c825a4a4861d08dc126004804a1da80e20138236372825a09c802e0e390d20b642730e584ae434827284c9a4a21898a109cda4e21898a5096cbda009824a11380c9092c7a637283e64a88d4224f94eea8c839d08dc04a1da883601c804d088c2da4a6a13101cc9aa2888bda372a40a06881ce18780ee51fa99a1038071073c9462398b761fc401304980e22b8804e3758bee841a12a99b905a2e98c160048016950804a37481ce31887261088599073c7fe28c89aa9f58a4209c835e06a81cd049c52a01340e32108ae2013852a31b404f09d804e1a5807a0138ace00380e2012804e09d822207499be66e81267644223013827660d983a6ba81270be98b5038c00e0138c967d681d26dc40a7049a47e045a52664d81a9013c2760038e460a7830200180a65c991da07484e27459e3e7d484d20138abe7a980d367aa815029c276003829e0be83020a287ba001836e09e826a096822207f81d20139ec603484160fc9f3208d9ea602780e2029a15a7d485723a8a0a27d58f9a2dd8d5e09296467d140d309d800e0a78e46310826a096800608881d20c0828a09e82fa1ee836e01e86aa1d99646034a0a20ac83ea2c9824a2a842b37d29ea658e9111034c07a001800e0a782763918c4209a825a08881d27d28aa604a86aa7b18b960c0828a1eeaaaa7d48966508882a7a9900202f83ea3f2a7da08d8c020d580d10a7daea0749d91096c28a09d827a096428b00f80060a2845e0038276074983660e9b263079ae90a2c00e2328e4609d82b26cc88c601680de0b48446904828d08dc00608881fe0a282350a6c26a8204283372a08109dc8160034267144851a0e042635968de1029dd167ca80a67cc425f144851a0e4425b04ba13e30780f1091cc566da9eb22f29fd508fcaa62f3422b7bd87ce7bc42236cc845e6c941f36178a0107ace261768475067dd6e0c09d09064ca3a1f9418747b91de0de41677d287c67d140f354b836e27c89e627e89fe0ba82e6830832e4f480f210581660618316006800e91982d24ac84da06486ce14683ae228828d064cc3276994ca111416705981870bf837505bc446146800d059d52e27c89e627e89fe0c5884691940f354b836e43483c610e857e8e340db0d29205033c156579407f7d1909a7dc407b1fa902e00f401b83881e9003c07a36c80da061819201f80f2006a9568d5800e25e80ce0af8166452940205ba02e4ce8fe20679e323f49c12227931a5c7932d067c07e03c821e067860d059c0ce01f80f2a558192036818642f816e42040cf01f80f2087830a0c58f0a006c1f203681a201f80f201e8db228a821e00e80ce18c816608a801a0b9a8e643888ea1dca13e3a9822200b422b01183a6a2f416701e80da0688165033c0da01e81a2059802a01f80f2087a35607c835603682be067819206180ce03d860e18ca8be843866a08a85e64c6816e4d7422b00f9faa1f29b4907cc0da01f80f20688101067c07e03c825a08782660678632a2f419f01e807e03c8db20e383a6063c26243491de063830d01fc19201e819e38b81f201f86f21ff422315c8de101fc07a064819e38b807e0a3822a088802d08ac2820368186064807a0678e2e10f80ce19a81f20b885ee36c8a2a839906a463866e883800d088c07a064819e38b807e0a382220a080da061843e033866a07c82e217b8db208a8dd208f82da45f830215e800e7109ee2116a33508fc1920678dd207c82e20a0807a36c8a2a11888428588916159800d08acde2001aa3e15f800e0b7823501fc2820368186064807a0678e2e10f8516033866a)) (q (ReplayFast.packedGroup 6 0x14c01e2bc82d210289ca0f9838e35087f225089aa049858615c827e53b84ca13082d652e839e048403b013803a0e3814a007840a10380922bc805683d8051015c26a1e987a2434800a2029131014c01e0b48af202483e6103840a0e38d421fc89aa118858608481262f6805213284c20b5811a0e79225014c07205e84b2016403b013802e214803a911844d00ec04e5fc8bea00b839620da99a050803a25189521e8913100ec04e5fc802e21484ae2f98836a6684b212984aa2fa800e00e805228b895a25589e207a9891014c02ea66814212c84a62fa839601580520168aa2107a4a22caa54e25280c500ec03a050839615d805e109826a0148aa2928a745014ca82014405f0508396350805a2dd805610aa289016c39627287f22ca912283340572dd8b6a014c8e644c404f003850e14a804e1ffa41290289aa9f58a420d7805201597c622397e9015c7fe28ca41201484921118056223957e8d38431015d79e07d9589014c8be22997a252d843255ca34e0f8404f1e7805e013806226e9182a3e84f1013c05e014804e1e7852a0158cce92a805a13284c2069806e3fa8f8a52e8451018c052013852a2a5806201a84c206988fa12d80fa114405f014804e14a805e018806a132a542305880e318994e1c9406b2a5925a9a3879e82a8872939a24631289f62b88adea3e817226d84cd018ca961e7923631b8ace2b887ea04286a22048161017c8ce22f804e1e78cce48d9a72015805a1a884ca000a73a11f866a5a44057333928a28988723e989f606fa46601b8fa1014c4ae12ca0a9013c79e289801e102840e2968942871401b000801a1f2804b07b87161d4401b00681761279f71007c40a35e401b7099c6e1229c51004c59a106840e30c400b5d290e1001c38e35f8b6615b8cd5000c012017804e00084b232380063e8800e1328235001cace0384003017800a000804e0ff80066d79b066da9b1a01a8aca12b8019001c04e0ff800a000852a12b800e01280062ea8ace2fb881a06f9c9a0079cd5012cbc606f9c9a735907a007dcca3599ca1006e30a6b5400b006800201e8ace018800a00b8c6d006c01a002800201380063e88a6611a80527bc801e0129ef608a882a5ab819d012cfa60018abe29983fe8c28f11007c0520018abe12e80d23c4401b79b80027989b06002804e01e80560269c9a12e842274f9e560c080b5002c0a2002801a004801e0129c99007c0ca027801a028800a000801242b804e003801e06b84a612a84b22b29ca27309cc673599ea0ed40cb027801a028800a000804e003801e06b815210883f672890e6733409f028800a00680120129469006c0a2006800a000801242b804e12b84ba13b84c230588fa003809e11980ca7bca8162b299e9027c1520539e1242b9e627899e161cb8b9a0278b06439a81651b8f2a3cc8f361088ed23cf8f9a3db8eaa286844a16a865a794811e03781ce3eb875e17e8cde9c78dd279c41cf2b0874a79c85760819361047c7568568ac2740857679c40a301380a26e684ba00280126f49bee02780a26e680027148aca42b84ee7178b068b740e300ba4e5028c00a026c1be003401b002800200490ae013800633380a21f280e212b801a02640e30018cce03881ca2ae8f9e3ec87ca20988d207340e312b8fa9026cfaa0268cce00184a612c9bee3c980e1028dc521269e61018c0020138c9a01e405f0008079012c1ae0034013000801201e401f00381ae12b9cc9004c40e013400b6af800a6c9811e51c80026d7804e003815210383e61019b626c69b4a2c0801e6b584ca1309b6a6d68b9a16a8eda3ca8f3e3e6844a0048dc1007c04e00294721039b620f99b1a2c080026d78aae1019b4a6af800e0549b2604783861cb805e83780a23ca8f563e68e7e0079b6a131804a6d18dc285281da6db85866b7404b00080126d7401f3e68f3e0e180026d7872e2e6959a3eb85426d1801315b85726b7a1366db400b0029b7260e98360a0400b6af800201380060ab84a66c680126d884b200282466da8f2a2e48fd608f4013013849a1039b05002c4ae9f49ad5000c04e004800600380020029abe459849a6c183e6007400b000804e004804a0018cce0f9800a103800e00681ca1329c5671792d6545404b000804e003801200184a6007c4b212b801a6af9b6a6c68eca6b5401b06f81ca6e64003004804e021824a14a883a006825a088803e09c822e018804a05683020be927200b84b212984aa12b951e0d4801e055837a25680020b1406308b8a22018812e12984ae5478155018c00e3e880de232806109dc8ca231828d088c22209cc2c2092801a00b4223088825b013800e09684ae6ba81be722425b0048ab5088c012092883a006822e088804e14a804a021815a0be802e12c84a612a84ae5478352007837a10b902108bc3962a3928a0554223006824a20e80860048a228f582220ce815623a928a0cfa805088c24a8f5804e012876600680120688b8694586369518436129835e) (ReplayFast.packedGroup 6 0xb963e919808609040130078002474800799f985e0c9a08237297bd000c0120008006200884e00080062008a260208dca52f80120e3800e007948a21280924b74007014800200480820e3801a003801e522805600189f227989fa94d82e60b882ea4e782822128bda18680be005863e843804a0238a3a1518b16464846e03a400702080120008056003801e52280520e3801a0c3831209385860228ae60b681d609a821215ea44600180460e780c202e80be28e81924538439015cdca40d40070e3800227580820078de203b8ae615e974a488800643040530e38db2004801e000808238c81b63788ae62f690f238a8a2a00380529b283560b884620b6856e08ca266491943203b974a522807a85d405336c801200780020208e3206d8de228a8052004801e0208e320238efa0048002007808238c808e06d8f9236c804b27e838e007884a18f809284382f6063860d000c012020801a003801e0128ae69dc8bee939937e50c8ba6848800238a8e32015948a950813657783320de81aa26e80629bc408f0de863d000c012003801e522804a006a7724df94322b98bee848800257783320208dd201882f658b8a9223c8266077815261b987621f88be207882239495925ae98021949805012c0120068002003801e481804a023813a138965a02881ca0749c2e70c8c5a09382e2136845270840a3004801e481808e138801a45587fe306a0e6257886d023c012003801e5224013007800e00080129268c42006825608681d206f8189004c26a0288082372808e007884220f80b202d95560e38102374917e006800200380ca00fa8d28f58416004816e1ab82b623394d9004c0021c28011032c00200388ca1ab80de4af9ae502dc01a003893209e8a4209d803d02cc0020be815609e854a00f845653d87ca67240a309a808e020838e000800e007986a08680a23718cf603689d6591807a00f81d21f2807d029c38e248857e02c8d4a05f40a337880a200fa6b636c80820e3801a2bc912207e81a20e740a33788db200687ba932848e843408f04ba10a007808e09a80a1027c9ea02740a3839a13e027c2ba211408f0be80f1020c0825f38082003801e071813a53c4083007808205a4057027805501ec38e01e40830e3801a00783aa4618c6e2108bda048808e2a0803e01ecb761fa401b00680a602080a2058813201e801e926986a0db99364348c4209a8a0236d83aa6f29121028c0a602b801a007807a0db815a02882620e8a0e633d8a7e41440a3029801a007807a0db80a23788aee33d857e20b91b604440af0b48061029c01e01e8105028c9f604aa621006c07a00791d20db801a3778de636d8aee08e401b00682d2287401b01e801e4748062481a0e6396800e09497d6000804a481948a00681d207284da00f9c22a31820101ec01e2f980ae09a80a65ef8c96028a67e01e801699b8a9d028c01ea34885602840a72f48bde2f98e5a02d9a7202992269498bd22f7a10a0f740b739680ae003801e99f80b6376965a04e948902dc01e31d80af02b8be600780b6396806201ec00e1fa807a14484e902dc0ae2f9800200780b69268062025a8d200f40b702b838e02d91f6003801e05a81c60f2813a5968e4902bc38e02b40b72a08cf60cd408f023800102bcbd23258b5e035407b1fa803e01e87c61f49b3501ec7ea01e803d028c7ea00f800202880ae1f29b3a11e9b0d02bd7027db40a31fa803e1f187d25b48001027c00200fa1169dc8359026c7c62a4407b6ce87ca7db40737e088da7f9406b2b98baa9dc814632080ad018d05a241a271017c8ea37481e262d405b646963e8088dca47240572b9a7722fb95ca03940532ea943e0de821e2a7404f0de8181007c04e0148a2200e801e200822695a805600b814a0ea83a64349131015c4b212b8875007c01e00f800e232804e014a47e9048446037a40a00e889a14397ea0eb85ee01584aa03e83222e84057013801e00f802e103840610297d20009b5230d87c62109b4d014c01e00f800e23288c614a828d013c01e013852a2c2404f902801e00f800e22688b2232850e904804e0d7805204594b60f895725e893065a24053904a40a007803e00388b223283da5f1844655f80dea429695013e412902a06229283da5f184465a58e32546917100ec38e0e5802d007c04e00e815a057801e00b8396014805601687ea03f90d201787e224da13d017c04e00e801e00b8396057805201687ea03f90d2015815a59689521e8a1622758922098405b056801e00b965a12c839605784263fa84aa389805a1f9a0e62f5405b26a84de5f3405724c89466074053013803a007802e0e5815e056884201488ea0cf8045014c04e00e801e00b82d212b84aa129815a21094f2098883a12caaaa596839605780521098d7e108842aa6783461874053056815e0a18bd60148936288842a1fc8482361810e0de98ed014c15e05694be18780fe01c401f057815a0e3840e00786962bc883a01487a24488bd5))) (q (q (ReplayFast.packedGroup 5 0x181060038006000a61e002801e0db809e3078102060400f09a800e005800a371800600791da02b80020db83ee0eaa4ce4488c429b14017002800e38b8e5a001801e4768002106986a0aa836e378a466808858615c8d1233d801603f80f6270904a00482e227581960298d4d004c37a579400f001801e476986a00280020aa836e10a800e36c8e32378a0221618572004801709f818644b401347683ee02a84d5003c00600791da0008412002839e10a800600791da000841a61a82aa0038012005801a00881ba57983020be906682888ca0098dc6029a465009c03e001801e07f91da000855e019807e01880fe3de4023000a4120d7a3d6516401b60583925b396ca579835e5694017000800600791da106986a00282aa00c8dc6161a4661ce81ba02988060334013002839e000800600791da106800e144851a097836a0dc804211180323468586a0c873a0e6400b00781e6001c002003801e0048a9a001800a2ea844e009813a00681c206ca75601c8ae6104829a005826a37391224738af62aa8a9e15b821e91287ba2d290063fc8ce232e9c3e1219f2d006c00a2ea844e050a0e6001801e0048a9a0008dca008826a0f58019008c32607c401b05083ee09a8069005c00a001801200790de3698dce0a6400b004801e05a801e004a67e0008006039800e00580ae00280aa03f82ee026803d002c016004801e99f800201d8c822a68dca0fb94324df800a187813e13f4017007801299f800201d8a9a005802a00d8009005cdca007801299f8ae6000807650c937e2a6800e00580aa03fa85e0bb8022939401701180ee4349c85001c002004801e1068005004e10a007800e000801200e8be600b884220f801601b826a104841a2fa815a00687ba03f82160438046434974a017826e0318d06012851214682660978472748404b7dd9f3e7e59d1e5f78065006c0020048be600b8842007841a00f801a059802300f800200388ca22688c60a3a41253482a219a96a9006c00e00080122f98512100a4120a84017106894609e928e21c803e0058512066401727c89ee67287c653a4013000806e058801e01680020fb826a01882562b999360048412106830201b9a72434878e92a92360078016919894a09e8e0e00f8c820259a59005cdb63739122164856200883dd004c01e5774003004800200780165f391c9005c002007801636e8dca0a540170048002006801e041a10a005802e2b38c6d005c012000801e842991a) (ReplayFast.packedGroup 3 0x7800e481800a378965a51591d2106817240d8061002c012001801e0039206474a0e6002969a000841a0aa836e371858611890e20d88a3a51f884e590a0d5004c00e001801e474969a00082aa0db82a603d90e1003c00a000801e00182aa0db826a003801258697ba4768d8235d812e1d6a13d004c26a0038006561801e0db80021068d0237882c2004862208281b9004c01e001826a0038d0237882c2000836e004a43e26da16e4b3401309a800e0018d0237880021048006007826a003836e0028e5200482e261a89d610683ee3718b7226b89a29ad40130138011003c01e)) (q (ReplayFast.packedGroup 1 0x1801e003820e481400300780060db800e481800a378965a00091d2004945644887a2005813a839920a36d841a5cc87fd005c0020048006) (ReplayFast.packedGroup 0 0x1801e00391d200283aa000400b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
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
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1954:=zu 37 0 [39,33,45] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3427:=zb 10 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3644:=zb 34 1 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3694:=zb 39 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  intro h16 h22 h40 h64 h72 h78 h84 h87 h90 h93 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u94 := (R u126 (R u90 (R u78 (zu 29 1 [25,13,61] (by decide)) 78) 90) 126)
  have u104 := (R u40 (m.sepC 39 (by decide)) 40)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35130 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 51 0 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.1.2.1⟩,⟨(R u84 Z1024 84),(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨bk109.1.1.2.1.1,(zp true [41,55,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2809 u23 23),(zp false [5,20,33] [] 0 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u84 Z181 84),(zp true [11,38] [32] 0 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1198 87),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2195,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z2195,Z2195⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [31,38] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp true [26,35,59] [] 0 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3238,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z708 78),(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1661,(zp true [31,37,59] [] 0 0 (by decide)),Z1661,Z1661⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3463,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 59 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1042,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1042,Z1042⟩,⟨Z1988,(zp false [3,33] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨(R u87 Z2831 87),(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1273,(zp true [14,31,35] [] 0 0 (by decide)),Z1273,Z1273⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u84 Z1457 84),(zp true [26,47,62] [] 0 0 (by decide)),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R Z2483 u104 104) u110 110),(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩,⟨Z3298,(zp false [17,23,30] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨Z772,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z772,Z772⟩,⟨Z1731,(zp true [31,59,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2650 u20 20),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3527,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [7,14] [16] 1 0 (by decide)) u72 72),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1108 22),(zp true [11,31,35] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u40 Z2050 40),(zp false [5,27] [40] 1 0 (by decide)),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2868,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2868,Z2868⟩⟩,⟨⟨(R Z324 u23 23),(zp true [26,41] [16] 1 0 (by decide)),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1349 90),(zp true [14,37,59] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3090,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3090,Z3090⟩⟩,⟨⟨Z565,(zp true [37,47] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1579,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z1579,Z1579⟩,⟨bk113.1.1.2.2.1,(zp false [33,57] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3322,(zp false [17,33,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u72 72) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1779,(zp true [35,47,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u84 Z2673 84),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3614,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1182 87),(zp true [11,37,55] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u40 Z2066 40),(zp false [9,33] [40] 1 0 (by decide)),(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u40 Z363 40),(R (zp true [28,47] [16] 0 0 (by decide)) u93 93),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1399,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),Z1399,Z1399⟩,⟨Z2294,(zp false [23,30] [40] 1 0 (by decide)),Z2294,Z2294⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z614,(zp true [47,55] [32] 0 1 (by decide)),Z614,Z614⟩,⟨(R Z1621 u93 93),(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,5,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3385,(zp false [20,23,27] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u40 Z1844 40),(zp true [37,47,62] [] 0 0 (by decide)),(R u40 Z1844 40),(R u40 Z1844 40)⟩,⟨Z2731,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩,⟨Z3716,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 5 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u84 Z1029 84),(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨bk109.1.1.2.2.2.1,(zp true [47,59,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2815,(zp false [5,20,57] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R Z189 u72 72),(zp true [11,55] [16] 1 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1215 22),(zp true [14,26,41] [] 0 0 (by decide)),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R Z2204 u110 110),(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [31,47] [16] 0 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1445,(zp true [26,37,55] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [27,33] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3246,(zp false [17,18,20] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1671,(zp true [31,38,55] [] 0 0 (by decide)),Z1671,Z1671⟩,⟨bk113.2.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3489,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1096 22),(zp true [11,26,41] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1994 u110 110),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2840,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u22 Z263 22),(zp true [14,55] [32] 0 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1279 u26 26),(zp true [14,31,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [18,27] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3052,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [35,47] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1471,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z1471,Z1471⟩,⟨bk49.1.1.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u126 Z3302 126),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z776,(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72),Z776,Z776⟩,⟨Z1753,(zp true [35,37,55] [] 0 0 (by decide)),Z1753,Z1753⟩,⟨(R Z2654 u20 20),(zp false [3,27,51] [] 0 0 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3553,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [7,28] [16] 0 0 (by decide)) u72 72) u93 93),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 Z1112 22),(zp true [11,31,55] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u40 Z2054 40),(zp false [5,30] [46] 0 1 (by decide)),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2875,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2875,Z2875⟩⟩,⟨⟨Z341,(zp true [26,55] [16] 1 0 (by decide)),Z341,Z341⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [14,41,55] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3101,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z588 u16 16),(zp true [38,47] [16] 1 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),Z1588,Z1588⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3327,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1784,(zp true [35,59,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3620,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z148,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),Z148,Z148⟩,⟨(R u87 Z1186 87),(zp true [11,38,55] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u40 Z2072 40),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u40 Z2072 40),(R u40 Z2072 40)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u40 Z372 40),(R (zp true [28,55] [16] 0 0 (by decide)) u93 93),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1410,(zp true [26,31,35] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk45.1.2.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u126 Z3195 126),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,(zp true [55,59] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1630,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),Z1630,Z1630⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3413,(zp false [20,23,51] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨(R u84 Z971 84),(R (zp true [7,37,41] [] 0 0 (by decide)) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1856 40),(zp true [38,41,47] [] 0 0 (by decide)),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u126 Z2762 126),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3739,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1033 84),(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u40 Z1954 40),(zp false [3,18] [40] 1 0 (by decide)),(R u40 Z1954 40),(R u40 Z1954 40)⟩,⟨(R u87 Z2820 87),(zp false [5,23,30] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R Z1226 u20 20) u23 23),(zp true [14,26,62] [] 0 0 (by decide)),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨bk43.1.2.2.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk43.2.2.2.1.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [31,55] [16] 1 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1449,(zp true [26,38,55] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3262,(zp false [17,20,27] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1675 u94 94),(zp true [31,41,55] [] 0 0 (by decide)),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨bk113.2.1.1.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3496,(zp false [20,53,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 62 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u22 Z1100 22),(zp true [11,26,62] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u40 Z2006 40),(zp false [5,18] [40] 1 0 (by decide)),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u40 Z2846 40),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1306 u93 93),(zp true [14,35,47] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3074 u64 64),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [35,55] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1490,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z1490,Z1490⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u126 Z3306 126),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z810,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),Z810,Z810⟩,⟨Z1768,(zp true [35,38,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2662,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩,⟨Z3578,(zp false [23,30,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1120 22),(zp true [11,35,41] [] 0 0 (by decide)),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R u40 Z2058 40),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u40 Z2058 40),(R u40 Z2058 40)⟩,⟨(R Z2887 u104 104),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u87 Z345 87),(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1361,(zp true [14,47,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3105,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨Z596,(zp true [38,62] [32] 0 1 (by decide)),Z596,Z596⟩,⟨Z1605,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),Z1605,Z1605⟩,⟨(R u113 Z2521 113),(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(zp false [18,23,24] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (zp true [7,31,47] [] 0 0 (by decide)) u72 72),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨bk107.1.1.2.2.1.2,(zp true [37,38,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3637,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1190 87),(zp true [11,41,59] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [6,51,54] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1419,(zp true [26,31,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.2.1.1.2.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [59,62] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(zp true [31,35,47] [] 0 0 (by decide)),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3427,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3427,Z3427⟩⟩,⟨⟨Z982,(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),Z982,Z982⟩,⟨(R Z1884 u104 104),(zp true [38,47,55] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2772,(zp false [5,17,53] [] 0 0 (by decide)),Z2772,Z2772⟩,⟨Z3760,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 57 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z1038 84),(zp true [11,14,41] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1962,(zp false [3,27] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2827,(zp false [5,23,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u84 Z1245 84),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [31,62] [16] 1 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp true [26,41,59] [] 0 0 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2435,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2435,Z2435⟩,⟨(R u126 Z3293 126),(zp false [17,20,53] [] 0 0 (by decide)),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z752,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z752,Z752⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [31,47,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2633,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2633,Z2633⟩,⟨Z3503,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 62 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u22 Z1104 22),(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z2044 u104 104),(zp false [5,23] [40] 1 0 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2853,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2853,Z2853⟩⟩,⟨⟨Z309,(zp true [26,35] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u90 Z1342 90),(zp true [14,37,38] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3078 u64 64),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [35,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1573,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z1573,Z1573⟩,⟨bk113.1.1.1.2.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3310,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3310,Z3310⟩⟩,⟨⟨(R u78 Z819 78),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u72 72) u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1772,(zp true [35,41,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u84 Z2669 84),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3589,(zp false [23,33,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u87 Z1178 87),(zp true [11,35,62] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u40 Z2062 40),(zp false [9,20] [40] 1 0 (by decide)),(R u40 Z2062 40),(R u40 Z2062 40)⟩,⟨(R Z2891 u104 104),(zp false [6,23,27] [] 0 0 (by decide)),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z356,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z356,Z356⟩,⟨Z1384,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),Z1384,Z1384⟩,⟨bk107.2.1.2.2.1.2,(zp false [23,27] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z609,(zp true [41,59] [32] 0 1 (by decide)),Z609,Z609⟩,⟨(R u87 Z1615 87),(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk49.1.2.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3372,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨bk107.1.2.1.1.1,(zp true [37,41,59] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3691,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u87 Z1194 87),(zp true [11,47,62] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2175,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z2175,Z2175⟩,⟨(R u126 Z2978 126),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z459,(zp true [31,35] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R (R Z1434 u20 20) u26 26),(zp true [26,35,38] [] 0 0 (by decide)),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3234 u64 64),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u72 72) u93 93),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1657,(zp true [31,37,38] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3437,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u84 Z1019 84),(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1888 u104 104),(zp true [38,59,62] [] 0 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2787,(zp false [5,20,23] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3765,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 51 1 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u84 Z1026 84),(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨bk109.1.1.2.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2810 u23 23),(zp false [5,20,51] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z182,(zp true [11,47] [16] 1 0 (by decide)),Z182,Z182⟩,⟨(R u87 Z1199 87),(zp true [14,26,31] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2201,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨(R u90 Z2987 90),(zp false [9,20,23] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [31,38] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),(zp true [26,35,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3239,(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1668,(zp true [31,37,62] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3465,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 59 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1050 22),(zp true [11,26,35] [] 0 0 (by decide)),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨(R (R Z1990 u104 104) u110 110),(zp false [3,51] [40] 1 0 (by decide)),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u87 Z2832 87),(zp false [5,27,53] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,47] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1275 u26 26),(zp true [14,31,37] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [35,41] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1458,(zp true [26,55,59] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨(R Z2484 u110 110),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3299,(zp false [17,23,51] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨Z773,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u72 72) u93 93),Z773,Z773⟩,⟨Z1742,(zp true [35,37,38] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2651 u20 20),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3545,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u22 Z1109 22),(zp true [11,31,37] [] 0 0 (by decide)),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u40 Z2051 40),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2870,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z325 u23 23),(zp true [26,41] [32] 0 1 (by decide)),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1353 90),(zp true [14,37,62] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3091,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),Z3091,Z3091⟩⟩,⟨⟨Z568,(zp true [37,59] [32] 0 1 (by decide)),Z568,Z568⟩,⟨Z1582,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),Z1582,Z1582⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3323,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u72 72) u93 93),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1780,(zp true [35,47,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R u84 Z2674 84),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3616,(zp false [23,53,54] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,55] [16] 1 0 (by decide)) u72 72),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1183 87),(zp true [11,37,59] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u40 Z2067 40),(zp false [9,51] [40] 1 0 (by decide)),(R u40 Z2067 40),(R u40 Z2067 40)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z365,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z365,Z365⟩,⟨Z1407,(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),Z1407,Z1407⟩,⟨bk45.1.2.2.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R u126 Z3185 126),(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z615,(zp true [47,59] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1625,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),Z1625,Z1625⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3388,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u40 Z1849 40),(zp true [37,55,59] [] 0 0 (by decide)),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2734,(zp false [5,17,20] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3719,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 53 1 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.1⟩,⟨(R u84 Z1030 84),(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1939,(zp true [55,59,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u87 Z2817 87),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z194,(zp true [11,55] [32] 0 0 (by decide)),Z194,Z194⟩,⟨(R u22 Z1216 22),(zp true [14,26,47] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2206 u110 110),(zp false [17,20] [40] 1 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2999,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z492 78),(zp true [31,47] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1446,(zp true [26,37,62] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [27,51] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3258,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1672 u94 94),(zp true [31,38,59] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3491,(zp false [20,51,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1097 22),(zp true [11,26,47] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R (R Z1995 u104 104) u110 110),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨Z2841,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z269 u14 14),(zp true [14,59] [16] 1 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1283 90),(zp true [14,31,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3067,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z533,(zp true [35,47] [32] 0 0 (by decide)),Z533,Z533⟩,⟨Z1472,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z1472,Z1472⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u126 Z3303 126),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [7,26,38] [] 0 0 (by decide)) u72 72),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1754,(zp true [35,37,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2659,(zp false [3,27,53] [] 0 0 (by decide)),Z2659,Z2659⟩,⟨Z3555,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,(R (R (zp true [7,28] [16] 1 0 (by decide)) u72 72) u93 93),Z88,Z88⟩,⟨(R u22 Z1113 22),(zp true [11,31,59] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u40 Z2055 40),(zp false [5,53] [40] 1 0 (by decide)),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2877,(zp false [6,17,20] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z342 87),(zp true [26,55] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [14,41,59] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.2.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3102,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3102,Z3102⟩⟩,⟨⟨Z589,(zp true [38,47] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1591,(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),Z1591,Z1591⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3328,(zp false [18,20,23] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,31,37] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk43.1.1.2.1.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,6,27] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3632,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,(R (zp true [7,62] [16] 0 0 (by decide)) u72 72),Z152,Z152⟩,⟨(R u87 Z1187 87),(zp true [11,38,59] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u40 Z2075 40),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u40 Z2075 40),(R u40 Z2075 40)⟩,⟨Z2942,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z406,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),Z406,Z406⟩,⟨Z1411,(zp true [26,31,37] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk45.1.2.1.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [55,62] [16] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1636,(zp true [31,35,37] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3417,(zp false [20,23,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z972 84),(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1867,(zp true [38,41,55] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2763,(zp false [5,17,30] [] 0 0 (by decide)),Z2763,Z2763⟩,⟨Z3756,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 54 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1034 84),(zp true [11,14,31] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u40 Z1955 40),(zp false [3,20] [40] 1 0 (by decide)),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2821,(zp false [5,23,33] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨bk43.2.1.1.1.2.1,(zp false [17,27] [46] 0 1 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z499 90),(zp true [31,55] [32] 0 1 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1450 84) 90),(zp true [26,38,62] [] 0 0 (by decide)),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3263,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1676,(zp true [31,41,59] [] 0 0 (by decide)),Z1676,Z1676⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3498,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 6 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u22 Z1101 22),(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2035,(zp false [5,20] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨Z2847,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z300,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z300,Z300⟩,⟨(R u90 Z1335 90),(zp true [14,35,55] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3075 u64 64),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,59] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1492,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1492,Z1492⟩,⟨(R u49 Z2505 49),(zp false [30,51] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3307,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3307,Z3307⟩⟩,⟨⟨Z813,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z813,Z813⟩,⟨Z1769,(zp true [35,38,55] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u84 Z2663 84),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3581,(zp false [23,30,54] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1175 87),(zp true [11,35,47] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u40 Z2059 40),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u40 Z2059 40),(R u40 Z2059 40)⟩,⟨Z2888,(zp false [6,20,23] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [28,35] [16] 0 0 (by decide)) u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1362,(zp true [14,55,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.2.1.1,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z602,(zp true [41,47] [32] 0 1 (by decide)),Z602,Z602⟩,⟨(R u87 Z1606 87),(R (zp true [28,38,47] [] 0 0 (by decide)) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3353,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (zp true [7,31,55] [] 0 0 (by decide)) u72 72),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨bk107.1.1.2.2.1.1,(zp true [37,38,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3639,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zp true [11,14] [32] 0 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1191 87),(zp true [11,41,62] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1420,(zp true [26,31,55] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.2.1.1.1.2,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [59,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(zp true [31,35,55] [] 0 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3432,(zp false [20,27,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u84 Z1016 84),(R (zp true [7,38,41] [] 0 0 (by decide)) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1885 u104 104),(zp true [38,47,59] [] 0 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u126 Z2774 126),(zp false [5,17,54] [] 0 0 (by decide)),(R u126 Z2774 126),(R u126 Z2774 126)⟩,⟨Z3762,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 57 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1039 84),(zp true [11,14,47] [] 0 0 (by decide)),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1975,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1975,Z1975⟩,⟨(R u87 Z2828 87),(zp false [5,23,57] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [14,35] [16] 1 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1254,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z505 90),(zp true [31,62] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u84 Z1454 84) 90),(zp true [26,41,62] [] 0 0 (by decide)),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 Z3294 126),(zp false [17,20,54] [] 0 0 (by decide)),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z756,(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),Z756,Z756⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2639,(zp false [3,23,33] [] 0 0 (by decide)),Z2639,Z2639⟩,⟨Z3505,(zp false [23,27,33] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 62 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1105 22),(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z2046 u104 104),(zp false [5,23] [46] 0 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u40 Z2856 40),(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z315,(zp true [26,38] [16] 0 0 (by decide)),Z315,Z315⟩,⟨(R u90 Z1343 90),(zp true [14,37,41] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3079,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3079,Z3079⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [37,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1575,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),Z1575,Z1575⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3315,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3315,Z3315⟩⟩,⟨⟨Z822,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u72 72) u93 93),Z822,Z822⟩,⟨Z1774,(zp true [35,41,55] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨(R u84 Z2670 84),(zp false [3,30,33] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3591,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1179 87),(zp true [11,37,38] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u40 Z2063 40),(zp false [9,23] [40] 1 0 (by decide)),(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R Z2892 u104 104),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u40 Z357 40),(R (zp true [28,38] [16] 0 0 (by decide)) u93 93),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1385,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),Z1385,Z1385⟩,⟨bk107.2.1.1.2.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z610,(zp true [41,62] [16] 1 0 (by decide)),Z610,Z610⟩,⟨(R u87 Z1616 87),(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.1.2.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3373,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1833,(zp true [37,41,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3694,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(zp true [11,31] [32] 0 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1195 87),(zp true [11,55,59] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2176,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z2176,Z2176⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z463,(zp true [31,35] [32] 0 1 (by decide)),Z463,Z463⟩,⟨(R (R Z1435 u20 20) u26 26),(zp true [26,35,41] [] 0 0 (by decide)),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk109.1.2.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3235 u64 64),(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1658,(zp true [31,37,41] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨Z2575,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩,⟨Z3439,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u84 Z1020 84),(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1889 u104 104),(zp true [41,47,55] [] 0 0 (by decide)),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2789,(zp false [5,20,27] [] 0 0 (by decide)),Z2789,Z2789⟩,⟨Z3767,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 51 2 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u84 Z1027 84),(R (zp true [7,47,55] [] 0 0 (by decide)) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨bk109.1.1.2.1.2,(zp true [47,55,59] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2811 u23 23),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u84 Z183 84),(zp true [11,47] [32] 0 1 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1200 87),(zp true [14,26,35] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2202 u110 110),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z2989 126),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [31,41] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1443 90),(zp true [26,37,41] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.2.2.1.1.1,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3241,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z3241,Z3241⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1669,(zp true [31,38,41] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.2.1.1.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3467,(zp false [20,30,53] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 8 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1068 u23 23),(zp true [11,26,37] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z1991 u104 104) u110 110),(zp false [3,53] [40] 1 0 (by decide)),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R u87 Z2833 87),(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z244,(zp true [14,47] [32] 0 1 (by decide)),Z244,Z244⟩,⟨(R Z1276 u26 26),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [35,41] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u84 Z1459 84),(zp true [26,55,62] [] 0 0 (by decide)),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R (R Z2485 u104 104) u110 110),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3300,(zp false [17,23,53] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z774,(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),Z774,Z774⟩,⟨Z1745,(zp true [35,37,41] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨(R Z2652 u20 20),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3547,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [7,26] [16] 1 0 (by decide)) u72 72),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1110 22),(zp true [11,31,41] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u40 Z2052 40),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2871,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z326 u23 23),(zp true [26,47] [16] 1 0 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [14,38,55] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,30] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3099,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z3099,Z3099⟩⟩,⟨⟨Z579,(zp true [38,41] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1584,(R (zp true [28,37,38] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨bk113.1.1.2.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3325,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u72 72) u93 93),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1781,(zp true [35,55,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2675,(zp false [5,6,17] [] 0 0 (by decide)),Z2675,Z2675⟩,⟨Z3618,(zp false [23,53,57] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),Z139,Z139⟩,⟨(R u87 Z1184 87),(zp true [11,37,62] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u40 Z2068 40),(zp false [9,53] [40] 1 0 (by decide)),(R u40 Z2068 40),(R u40 Z2068 40)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u40 Z366 40),(R (zp true [28,47] [32] 0 0 (by decide)) u93 93),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1408,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1408,Z1408⟩,⟨bk45.2.1.1.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u126 Z3186 126),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z616,(zp true [47,62] [16] 1 0 (by decide)),Z616,Z616⟩,⟨Z1626,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),Z1626,Z1626⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3390,(zp false [20,23,30] [] 0 0 (by decide)),Z3390,Z3390⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u40 Z1850 40),(zp true [37,55,62] [] 0 0 (by decide)),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u22 Z2750 22),(zp false [5,17,23] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3722,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 54 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u84 Z1031 84),(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1943,(zp false [3,9] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2818,(zp false [5,23,27] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,55] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u22 Z1217 22),(zp true [14,26,55] [] 0 0 (by decide)),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨bk43.2.1.1.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,23,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z496 78),(zp true [31,47] [32] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u84 Z1447 84),(zp true [26,38,41] [] 0 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [27,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3260,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z724,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),Z724,Z724⟩,⟨(R Z1673 u94 94),(zp true [31,38,62] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3493,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u22 Z1098 22),(zp true [11,26,55] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1996,(zp false [5,17] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u40 Z2843 40),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u78 Z282 78),(zp true [14,59] [32] 0 1 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1284 90),(zp true [14,35,38] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3072,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3072,Z3072⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1477,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1477,Z1477⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u126 Z3304 126),(zp false [17,27,53] [] 0 0 (by decide)),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z806 78),(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1755,(zp true [35,37,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2660,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2660,Z2660⟩,⟨Z3572,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [7,28] [32] 0 1 (by decide)) u72 72) u93 93),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1114 22),(zp true [11,35,37] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u40 Z2056 40),(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2879,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u87 Z343 87),(zp true [26,62] [32] 0 1 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [14,47,55] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3103,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3103,Z3103⟩⟩,⟨⟨(R Z590 u16 16),(zp true [38,59] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1603 87),(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.1.2.1.1.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3339,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1807,(zp true [37,38,47] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3633,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z154,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),Z154,Z154⟩,⟨(R u87 Z1188 87),(zp true [11,41,47] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2946,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [28,55] [32] 0 0 (by decide)) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1412,(zp true [26,31,38] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk45.2.1.1.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [55,62] [16] 1 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R Z1646 u16 16),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3418,(zp false [20,23,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R u87 Z979 87),(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1878,(zp true [38,41,59] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R u126 Z2768 126),(zp false [5,17,33] [] 0 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩,⟨Z3758,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 57 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1036 84),(zp true [11,14,35] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u40 Z1956 40),(zp false [3,23] [40] 1 0 (by decide)),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R u87 Z2822 87),(zp false [5,23,51] [] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 (R u84 Z1234 84) 87),(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [31,59] [16] 1 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1451 90),(zp true [26,41,47] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u126 Z3291 126),(zp false [17,20,30] [] 0 0 (by decide)),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1677 u94 94),(zp true [31,41,62] [] 0 0 (by decide)),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2626,(zp false [3,20,53] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3500,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 62 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u22 Z1102 22),(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2038,(zp false [5,20] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u40 Z2850 40),(zp false [5,30,53] [] 0 0 (by decide)),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z302,(zp true [26,31] [32] 0 1 (by decide)),Z302,Z302⟩,⟨(R u90 Z1337 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2241 107),(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3076,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u22 Z1521 22),(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk113.1.1.1.2.1,(zp false [30,53] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3308,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u78 Z815 78),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1770,(zp true [35,38,59] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨(R u84 Z2664 84),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3582,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,37] [16] 1 0 (by decide)) u72 72),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1176 87),(zp true [11,35,55] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u40 Z2060 40),(zp false [6,30] [46] 0 1 (by decide)),(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R Z2889 u104 104),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1365,(zp true [14,55,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z603,(zp true [41,55] [32] 0 1 (by decide)),Z603,Z603⟩,⟨(R u87 Z1607 87),(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk49.1.2.2.1.1,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3357,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨bk107.1.1.2.2.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3641,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zp true [11,26] [16] 1 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1192 87),(zp true [11,47,55] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1423,(zp true [26,31,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3211,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(zp true [31,35,59] [] 0 0 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3433,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u84 Z1017 84),(R (zp true [7,38,47] [] 0 0 (by decide)) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1886 u104 104),(zp true [38,55,59] [] 0 0 (by decide)),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u126 Z2777 126),(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩,⟨Z3763,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1040 84),(zp true [11,14,55] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1976,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1976,Z1976⟩,⟨(R u87 Z2829 87),(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1266,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1266,Z1266⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z512,(zp true [35,37] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u90 Z1455 90),(zp true [26,47,55] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2480,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z2480,Z2480⟩,⟨Z3295,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3295,Z3295⟩⟩,⟨⟨Z758,(R (zp true [7,14,55] [] 0 0 (by decide)) u72 72),Z758,Z758⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,55,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2642,(zp false [3,23,51] [] 0 0 (by decide)),Z2642,Z2642⟩,⟨Z3506,(zp false [23,27,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [7,11] [16] 1 0 (by decide)) u72 72),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1106 22),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z2047 u104 104),(zp false [5,23] [46] 0 1 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u40 Z2859 40),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z321 u23 23),(zp true [26,38] [32] 0 0 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u90 Z1347 90),(zp true [14,37,47] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3082,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3082,Z3082⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [37,41] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1576,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),Z1576,Z1576⟩,⟨bk113.1.1.1.1.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3317,(zp false [17,30,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R Z828 u72 72),(R (R (zp true [7,28,38] [] 0 0 (by decide)) u72 72) u93 93),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1775,(zp true [35,41,59] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2671,(zp false [3,30,51] [] 0 0 (by decide)),Z2671,Z2671⟩,⟨Z3595,(zp false [23,51,53] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u87 Z1180 87),(zp true [11,37,41] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u40 Z2064 40),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R u40 Z2064 40),(R u40 Z2064 40)⟩,⟨bk49.2.2.2.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z359,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),Z359,Z359⟩,⟨Z1397,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Z1397,Z1397⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z612,(zp true [41,62] [32] 0 1 (by decide)),Z612,Z612⟩,⟨Z1617,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),Z1617,Z1617⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,5,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3375,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1837,(zp true [37,47,55] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3707,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z176,(zp true [11,35] [16] 1 0 (by decide)),Z176,Z176⟩,⟨(R u87 Z1196 87),(zp true [11,55,62] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2177,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z2177,Z2177⟩,⟨(R u126 Z2983 126),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [31,37] [16] 1 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1437 u20 20) u26 26),(zp true [26,35,47] [] 0 0 (by decide)),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨bk109.1.2.1.1.2,(zp false [24,53] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3236 u64 64),(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1659,(zp true [31,37,47] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3460,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z1021 84),(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1890,(zp true [41,47,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2792,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2792,Z2792⟩,⟨Z3773,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 51 4 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1028 84),(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨bk109.1.1.2.2.2.2,(zp true [47,55,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2812 u23 23),(zp false [5,20,54] [] 0 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u84 Z187 84),(zp true [11,55] [16] 0 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1201,(zp true [14,26,37] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R Z2203 u110 110),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [9,20,53] [] 0 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [31,41] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u84 Z1444 84),(zp true [26,37,47] [] 0 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk45.2.1.2.2.1,(zp false [27,30] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3242,(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (zp true [7,11,55] [] 0 0 (by decide)) u72 72),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1670,(zp true [31,38,47] [] 0 0 (by decide)),Z1670,Z1670⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3488,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 59 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R Z1093 u86 86) u93 93),(zp true [11,26,38] [] 0 0 (by decide)),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R (R Z1993 u104 104) u110 110),(zp false [3,57] [40] 1 0 (by decide)),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨Z2834,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u22 Z250 22),(zp true [14,55] [16] 1 0 (by decide)),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R Z1278 u26 26),(zp true [14,31,55] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.1.1,(zp false [18,23] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3047,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [35,47] [16] 0 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1467,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z1467,Z1467⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u126 Z3301 126),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z775,(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),Z775,Z775⟩,⟨Z1749,(zp true [35,37,47] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨(R Z2653 u20 20),(zp false [3,27,33] [] 0 0 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3550,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1111 22),(zp true [11,31,47] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u40 Z2053 40),(zp false [5,30] [40] 1 0 (by decide)),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2873,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u87 Z340 87),(zp true [26,47] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,41,47] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3100,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z3100,Z3100⟩⟩,⟨⟨(R Z587 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1585,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z1585,Z1585⟩,⟨bk113.1.2.1.1.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3326,(zp false [17,53,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u72 72) u93 93),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1782,(zp true [35,55,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2681,(zp false [5,6,20] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3619,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [7,59] [16] 1 0 (by decide)) u72 72),Z141,Z141⟩,⟨(R u87 Z1185 87),(zp true [11,38,47] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u40 Z2069 40),(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),(R u40 Z2069 40),(R u40 Z2069 40)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u40 Z369 40),(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1409,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1409,Z1409⟩,⟨bk45.1.2.2.1.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u126 Z3189 126),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z617,(zp true [47,62] [32] 0 1 (by decide)),Z617,Z617⟩,⟨Z1627,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z1627,Z1627⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3412,(zp false [20,23,33] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R u84 Z970 84),(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1853,(zp true [37,59,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2755 u62 62),(zp false [5,17,27] [] 0 0 (by decide)),(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3735,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 54 1 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.1⟩,⟨(R u84 Z1032 84),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u40 Z1944 40),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨Z2819,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,59] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1221,(zp true [14,26,59] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,23] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [31,47] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u84 Z1448 84),(zp true [26,38,47] [] 0 0 (by decide)),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [27,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3261,(zp false [17,20,23] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u72 72) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1674 u94 94),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3495,(zp false [20,53,54] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 7 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u22 Z1099 22),(zp true [11,26,59] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u40 Z2003 40),(zp false [5,17] [46] 0 1 (by decide)),(R u40 Z2003 40),(R u40 Z2003 40)⟩,⟨Z2844,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z291 78),(zp true [14,62] [32] 0 1 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1290 90),(zp true [14,35,41] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3073 u64 64),(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [35,55] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1489,(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),Z1489,Z1489⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u126 Z3305 126),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1756,(zp true [35,38,41] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u84 Z2661 84),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3575,(zp false [23,30,51] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,31] [16] 1 0 (by decide)) u72 72),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 Z1115 22),(zp true [11,35,38] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u40 Z2057 40),(zp false [6,20] [40] 1 0 (by decide)),(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2881,(zp false [6,17,53] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨Z344,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),Z344,Z344⟩,⟨Z1360,(zp true [14,47,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3104,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3104,Z3104⟩⟩,⟨⟨Z592,(zp true [38,62] [16] 0 0 (by decide)),Z592,Z592⟩,⟨Z1604,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z1604,Z1604⟩,⟨bk113.1.1.1.1.1,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3351,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z883,(R (zp true [7,31,41] [] 0 0 (by decide)) u72 72),Z883,Z883⟩,⟨bk107.1.1.2.1.2.2,(zp true [37,38,55] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3635,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,(R (zp true [7,62] [32] 0 0 (by decide)) u72 72),Z159,Z159⟩,⟨(R u87 Z1189 87),(zp true [11,41,55] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2949,(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),Z2949,Z2949⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1413,(zp true [26,31,41] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u45 Z2312 45),(zp false [23,54] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [55,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1647 u64 64),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3420,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u87 Z980 87),(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1879,(zp true [38,41,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u126 Z2771 126),(zp false [5,17,51] [] 0 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3759,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 57 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1037 84),(zp true [11,14,37] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u40 Z1959 40),(zp false [3,23] [46] 0 1 (by decide)),(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R u87 Z2823 87),(zp false [5,23,53] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1236 87),(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2225 43),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z503 78),(zp true [31,59] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1452 90),(zp true [26,41,55] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u126 Z3292 126),(zp false [17,20,51] [] 0 0 (by decide)),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z750,(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72),Z750,Z750⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [31,47,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2628,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩,⟨Z3501,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 62 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u22 Z1103 22),(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z2043 u104 104),(zp false [5,23] [40] 0 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u40 Z2852 40),(zp false [5,33,53] [] 0 0 (by decide)),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z305,(zp true [26,35] [16] 1 0 (by decide)),Z305,Z305⟩,⟨(R u90 Z1341 90),(zp true [14,35,62] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2242,(zp false [20,23] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R Z3077 u64 64),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,62] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1572,(R (zp true [28,35,37] [] 0 0 (by decide)) u93 93),Z1572,Z1572⟩,⟨bk113.1.1.1.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3309,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3309,Z3309⟩⟩,⟨⟨(R u78 Z816 78),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u72 72) u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1771,(zp true [35,38,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2665,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2665,Z2665⟩,⟨Z3585,(zp false [23,33,51] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1177 87),(zp true [11,35,59] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u40 Z2061 40),(zp false [9,18] [40] 1 0 (by decide)),(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R Z2890 u104 104),(zp false [6,20,53] [] 0 0 (by decide)),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z354,(R (zp true [28,35] [32] 0 0 (by decide)) u93 93),Z354,Z354⟩,⟨Z1383,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1383,Z1383⟩,⟨bk107.2.1.2.2.2.2,(zp false [23,24] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z608,(zp true [41,59] [16] 1 0 (by decide)),Z608,Z608⟩,⟨Z1608,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),Z1608,Z1608⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3359,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z936,(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),Z936,Z936⟩,⟨bk107.1.1.2.2.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3644,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zp true [11,26] [32] 0 1 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u87 Z1193 87),(zp true [11,47,59] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z2155,Z2155⟩,⟨(R u126 Z2973 126),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z455,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z455,Z455⟩,⟨Z1432,(zp true [26,31,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.2.1.1,(zp false [24,27] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3232 u64 64),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1651 u16 16) u64 64),(zp true [31,35,62] [] 0 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3434,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u84 Z1018 84),(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1887,(zp true [38,55,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2783 u86 86),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3764,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 59 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1041 84),(zp true [11,14,62] [] 0 0 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1979,(zp false [3,30] [46] 0 1 (by decide)),Z1979,Z1979⟩,⟨Z2830,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),Z2830,Z2830⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1267,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1267,Z1267⟩,⟨bk107.2.1.1.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [35,38] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u84 Z1456 84),(zp true [26,47,59] [] 0 0 (by decide)),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2482 u104 104) u110 110),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3297,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩,⟨⟨Z767,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z767,Z767⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,55,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2645,(zp false [3,23,53] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3519,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1107 22),(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2048,(zp false [5,24] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2867,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z323 u23 23),(zp true [26,38] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1348 90),(zp true [14,37,55] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.2.1.2.1.1,(zp false [20,27] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3089,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3089,Z3089⟩⟩,⟨⟨Z559,(zp true [37,41] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1578,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z1578,Z1578⟩,⟨bk113.1.1.2.1.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3319,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,28,41] [] 0 0 (by decide)) u72 72) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1778,(zp true [35,47,55] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u84 Z2672 84),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3613,(zp false [23,51,54] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [7,47] [16] 1 0 (by decide)) u72 72),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u87 Z1181 87),(zp true [11,37,47] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u40 Z2065 40),(zp false [9,30] [46] 0 1 (by decide)),(R u40 Z2065 40),(R u40 Z2065 40)⟩,⟨bk49.2.2.2.2.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨(R u40 Z360 40),(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1398,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Z1398,Z1398⟩,⟨bk107.2.2.1.1.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z613,(zp true [47,55] [16] 1 0 (by decide)),Z613,Z613⟩,⟨(R u87 Z1618 87),(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3382,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1843 40),(zp true [37,47,59] [] 0 0 (by decide)),(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3708,(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(zp true [11,35] [32] 0 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1197 87),(zp true [11,59,62] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2178,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z2178,Z2178⟩,⟨(R u126 Z2984 126),(zp false [9,17,20] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [31,37] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),(zp true [26,35,55] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk109.2.1.2.1.1,(zp false [24,57] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3237,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1660,(zp true [31,37,55] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.2.1.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3462,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z1022 84),(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨bk45.1.1.2.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2795,(zp false [5,20,30] [] 0 0 (by decide)),Z2795,Z2795⟩,⟨Z3774,(zp false [30,33,51] [] 0 0 (by decide)),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
