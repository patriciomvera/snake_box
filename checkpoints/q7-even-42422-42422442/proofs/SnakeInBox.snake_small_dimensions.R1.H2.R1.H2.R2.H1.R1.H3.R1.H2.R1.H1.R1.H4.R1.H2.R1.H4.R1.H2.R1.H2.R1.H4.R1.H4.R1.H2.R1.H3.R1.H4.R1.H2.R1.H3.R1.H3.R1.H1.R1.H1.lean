import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712130803) (lf 8781695105466144456742) (lf 57349)) (node (lf 31339370061833) (lf 12885450816) (lf 31339370061833) (lf 31339370061833)) (node (lf 94905178124557991190806554) (lf 8265069170114444247064) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 729111) (lf 1004399483054063624) (lf 729111) (lf 729111))) (node (node (lf 92919001325703) (lf 9408965512754617893054) (lf 101163660181560) (lf 92919001325703)) (node (lf 11879686309) (lf 918844288233209928) (lf 11879686309) (lf 11879686309)) (node (lf 140200551833759) (lf 9150539910550412492830) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 122607492366386) (lf 6510321741) (lf 6510321741))) (node (node (lf 954846693886673028) (lf 3506485) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106114751783085) (lf 11677368366) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893181639) (lf 1144008871808237612) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 8560226073697495678984) (lf 6912794663) (lf 6912794663))) (node (node (lf 6510092319) (lf 3514795) (lf 6510092319) (lf 6510092319)) (node (lf 135802102669491) (lf 711652307498156056) (lf 135802102669491) (lf 135802102669491)) (node (lf 15906513101) (lf 1008908577555300404) (lf 15906513101) (lf 15906513101)) (node (lf 69826438324303) (lf 8781415881189735350308) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1597575) (lf 113643749955258445950943320) (lf 828755798514925610) (lf 1597575)) (node (lf 128104984289445) (lf 878296495538143256) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738221977645) (lf 7379472335485979164702) (lf 35738221977645) (lf 35738221977645)) (node (lf 2023623) (lf 950352990869733412) (lf 2023623) (lf 2023623))) (node (node (lf 11476787339) (lf 3178761) (lf 1062957271447273532) (lf 11476787339)) (node (lf 34637770743847) (lf 102264782405656) (lf 34637770743847) (lf 34637770743847)) (node (lf 4362592305) (lf 864783491727261736) (lf 4362592305) (lf 4362592305)) (node (lf 15101313232) (lf 1044951124778221630) (lf 15101313232) (lf 15101313232))) (node (node (lf 12282159239) (lf 3211583) (lf 12282159239) (lf 12282159239)) (node (lf 92487031301390908245950482) (lf 14227767348) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 99135754527527676485877828) (lf 8265042159511796252716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 882783596854083598) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 88255274414891845003001860) (lf 3211631) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35737953558581) (lf 7822176175558769311768) (lf 35737953558581) (lf 35737953558581)) (node (lf 113813078204559) (lf 7822257256844736544822) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407143362735) (lf 8781451909986754379812) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 1220741) (lf 1121530463204868280) (lf 8560118009296671146032) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 954870333990141982) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823350956063) (lf 819741997224329246) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 950352991003951142) (lf 14564368585) (lf 14564368585))) (node (node (lf 96217938911371) (lf 3490079) (lf 8560226103384309628990) (lf 96217938911371)) (node (lf 105015240155303) (lf 109961766567966) (lf 105015240155303) (lf 105015240155303)) (node (lf 106115624272048) (lf 9371783751342576058408) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990891) (lf 8707601867903835865096) (lf 1990891) (lf 1990891))) (node (node (lf 972861642219094152) (lf 3457353) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 29140480991253) (lf 123157785346106) (lf 29140480991253) (lf 29140480991253)) (node (lf 128107668906121) (lf 819750793317351470) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638012073) (lf 765693304540315668) (lf 15638012073) (lf 15638012073))) (node (node (lf 88859811120685952352403462) (lf 3539321) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35737953443865) (lf 6715398552731947221016) (lf 35737953443865) (lf 35737953443865)) (node (lf 114912858317001) (lf 7379562422871689527354) (lf 114912858317001) (lf 114912858317001)) (node (lf 130857723101360) (lf 1098968476816998436) (lf 130857723101360) (lf 130857723101360)))) (node (node (node (lf 10134560903) (lf 2048236) (lf 936846584397135922) (lf 10134560903)) (node (lf 26941055131685) (lf 878307492130979886) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691405471) (lf 7822257243650597011486) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007699) (lf 1044951123436044330) (lf 1007699) (lf 1007699))) (node (node (lf 12013756563) (lf 3195179) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 116559507521576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 97926681115941660810297348) (lf 7084333445201925619756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 7674647250169005228040) (lf 16443580645) (lf 16443580645))) (node (node (lf 12550627475) (lf 3490133) (lf 12550627475) (lf 12550627475)) (node (lf 93091568007182266614972436) (lf 113263388508236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15772246155) (lf 8265006131814288850990) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 936830094944108564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26940786663461) (lf 10603749406) (lf 26940786663461) (lf 26940786663461)) (node (lf 136901614182553) (lf 8264961083723387158552) (lf 136901614182553) (lf 136901614182553)) (node (lf 1744981) (lf 9150503900445091135552) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 6789194543922755797030) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 90119) (lf 17114783987) (lf 8560081977201117233194) (lf 90119)) (node (lf 97318121824421) (lf 13690830915) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911211163) (lf 9150593950447406153752) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038938879508502) (lf 950373879711924232) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 756688309476966532) (lf 70926620958785) (lf 882806690624864312) (lf 756688309476966532)) (node (lf 1062946280693907620) (lf 1008918479804039244) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9371810785588751548574) (lf 774711498374479912) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1040479) (lf 1004407182856798264) (lf 1040479) (lf 1040479))) (node (node (lf 3691192343) (lf 3424567) (lf 3691192343) (lf 3691192343)) (node (lf 12953460911) (lf 109962840309806) (lf 12953460911) (lf 12953460911)) (node (lf 13893165191) (lf 7600878308063751618604) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 936823497874341896) (lf 15638257831) (lf 15638257831))) (node (node (lf 158336117375000) (lf 3178857) (lf 158336117375000) (lf 158336117375000)) (node (lf 101717107859607) (lf 7822131139562495524888) (lf 101717107859607) (lf 101717107859607)) (node (lf 44535523139655) (lf 1144019866924613684) (lf 44535523139655) (lf 44535523139655)) (node (lf 13503516619794991923246) (lf 792723698397610020) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 873778601320824964) (lf 113643749955258445145505848) (lf 1044928579018129450) (lf 873778601320824964)) (node (lf 101716705222793) (lf 900827138058944536) (lf 101716705222793) (lf 101716705222793)) (node (lf 1423171021246464044) (lf 8264916051025648255006) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1777753) (lf 950357388916310052) (lf 1777753) (lf 1777753))) (node (node (lf 1417355) (lf 3293455) (lf 1062963868517138492) (lf 1417355)) (node (lf 61027123585067) (lf 113259898847256) (lf 61027123585067) (lf 61027123585067)) (node (lf 4362575929) (lf 1008898681950601256) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 6272532570977943535624) (lf 942181) (lf 942181))) (node (node (lf 1677893641) (lf 3522881) (lf 1677893641) (lf 1677893641)) (node (lf 102266796662930) (lf 102266795671606) (lf 102266796662930) (lf 102266796662930)) (node (lf 110514274869385) (lf 9150503889449974857772) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 78073915998222) (lf 15638257865) (lf 15638257865))) (node (node (lf 125905424130181) (lf 3482023) (lf 125905424130181) (lf 125905424130181)) (node (lf 35737953558569) (lf 6420241640352802766872) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191291231262545068174) (lf 9150449851752004452406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960209) (lf 7010591500505180471332) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 13221666949) (lf 2089211) (lf 936845484885508144) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 92363473453096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 34638576082975) (lf 1116979577059967006) (lf 34638576082975) (lf 34638576082975)) (node (lf 16711950553) (lf 1044957720237375526) (lf 16711950553) (lf 16711950553))) (node (node (lf 113811198828687) (lf 3195173) (lf 1071971069114302544) (lf 113811198828687)) (node (lf 131404458762415) (lf 123155906297886) (lf 131404458762415) (lf 131404458762415)) (node (lf 12953518256) (lf 7822284270745919422504) (lf 12953518256) (lf 12953518256)) (node (lf 1876069) (lf 747672308961034248) (lf 1876069) (lf 1876069))) (node (node (lf 972878684850651272) (lf 3457357) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 33538930286613) (lf 112163071557696) (lf 33538930286613) (lf 33538930286613)) (node (lf 8560262138234951729288) (lf 954858784151732270) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 801722101559345172) (lf 7449976939) (lf 7449976939))) (node (node (lf 100616656707719) (lf 3359103) (lf 100616656707719) (lf 100616656707719)) (node (lf 94298575369917379513745432) (lf 819738698689445912) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101206735) (lf 9371810782835944980538) (lf 15101206735) (lf 15101206735)) (node (lf 7852679219) (lf 855774097744314404) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208351879) (lf 70927023726655) (lf 7231979458684443410482) (lf 11208351879)) (node (lf 59926403964965) (lf 107215269134388) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200686117047) (lf 7527136360068471586846) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608356753915930) (lf 1098994318964588586) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 46732801155093) (lf 3326251) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 125908377215173) (lf 8264925065921484406828) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 828737106817253384) (lf 15906676933) (lf 15906676933))) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (node (lf 31339772796967) (lf 139651667968076) (lf 31339772796967) (lf 31339772796967)) (node (lf 59928820162629) (lf 8265042160611307880494) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 747687702123823140) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31339370061863) (lf 11543085091) (lf 31339370061863) (lf 31339370061863)) (node (lf 1116994424628641944) (lf 7527109335172172431384) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 102762974726248130400632852) (lf 9371954901322555981888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 7674647266661679644710) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 548883) (lf 16577781943) (lf 792727001495896106) (lf 548883)) (node (lf 101716705222823) (lf 14228676692) (lf 101716705222823) (lf 101716705222823)) (node (lf 855786745484361882) (lf 6715371534432717832222) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023641) (lf 950349690858405902) (lf 2023641) (lf 2023641))) (node (node (lf 900812294652502148) (lf 3219847) (lf 882809985133166652) (lf 900812294652502148)) (node (lf 26941189349391) (lf 1144037463741677664) (lf 26941189349391) (lf 26941189349391)) (node (lf 1581121) (lf 6715398561528040243240) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 122609505796156) (lf 2089183) (lf 2089183))) (node (node (lf 10268893331) (lf 3211577) (lf 10268893331) (lf 10268893331)) (node (lf 12953460905) (lf 136351119769646) (lf 12953460905) (lf 12953460905)) (node (lf 57729259987013) (lf 7084387488397454164012) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 738668408241160206) (lf 16577781927) (lf 16577781927))) (node (node (lf 417827) (lf 3309929) (lf 417827) (lf 417827)) (node (lf 105015642742935) (lf 6420223625954293252120) (lf 105015642742935) (lf 105015642742935)) (node (lf 100948774286038799349235726) (lf 1144026463994478644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718439) (lf 8707655926492527198244) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630585349) (lf 136905641238713) (lf 8707718980185845383210) (lf 4630585349)) (node (lf 6789194545579406164104) (lf 1144021517937393688) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356244527) (lf 6715398556030482104350) (lf 35738356244527) (lf 35738356244527)) (node (lf 5973385241) (lf 950363985986175012) (lf 5973385241) (lf 5973385241))) (node (node (lf 1679493) (lf 3424537) (lf 1071984262045827132) (lf 1679493)) (node (lf 61026049777679) (lf 139648178307096) (lf 61026049777679) (lf 61026049777679)) (node (lf 8657575997) (lf 7084369471799921393704) (lf 8657575997) (lf 8657575997)) (node (lf 106994141370981130044981282) (lf 7674512142180183867400) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84628054252196339615170568) (lf 3227973) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1089973376620322962) (lf 123157516910646) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 128107132035269) (lf 9150512896649229615148) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 6789140490831622602772) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 125355601207428) (lf 3309941) (lf 125355601207428) (lf 125355601207428)) (node (lf 66524279136297) (lf 7379472332187444281368) (lf 66524279136297) (lf 66524279136297)) (node (lf 1712209) (lf 9150503894947532996662) (lf 1712209) (lf 1712209)) (node (lf 16040730801) (lf 9002839860469435924516) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 1543577607) (lf 17114816755) (lf 96765613670448) (lf 1543577607)) (node (lf 102816082649227) (lf 878307491996762156) (lf 102816082649227) (lf 102816082649227)) (node (lf 69823216672815) (lf 7379517371482252951582) (lf 69823216672815) (lf 69823216672815)) (node (lf 16711884953) (lf 950357389318963242) (lf 16711884953) (lf 16711884953))) (node (node (lf 927837191354310794) (lf 3326245) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131403384971431) (lf 95668786282536) (lf 131403384971431) (lf 131403384971431)) (node (lf 614467) (lf 7527172394363048755240) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 6494019600652427411464) (lf 7047258149) (lf 7047258149))) (node (node (lf 3959644171) (lf 3457359) (lf 3959644171) (lf 3959644171)) (node (lf 64325255864341) (lf 136352327729216) (lf 64325255864341) (lf 64325255864341)) (node (lf 5302231115) (lf 7084369475098456277038) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 801722106122747924) (lf 16846266603) (lf 16846266603))) (node (node (lf 127005338427527) (lf 3473791) (lf 127005338427527) (lf 127005338427527)) (node (lf 106115288719513) (lf 1008889885857579032) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008921229322191048) (lf 8265096210403906191418) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662515) (lf 8781695104366632828964) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7305658333200028598407) (lf 115457138711701987074490430) (lf 8560226096787239862322) (lf 7305658333200028598407)) (node (lf 59927477755949) (lf 139651063988276) (lf 59927477755949) (lf 59927477755949)) (node (lf 105015911309487) (lf 8265042151815214858270) (lf 105015911309487) (lf 105015911309487)) (node (lf 1728715) (lf 116010288382000) (lf 1728715) (lf 1728715))) (node (node (lf 10182981059645284720644) (lf 3211569) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 35737416622121) (lf 105564659515436) (lf 35737416622121) (lf 35737416622121)) (node (lf 8412670172896167502018) (lf 837764092583641132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1044909887320457224) (lf 15369543845) (lf 15369543845))) (node (node (lf 105014031999119) (lf 3391835) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638307581975) (lf 139651802185806) (lf 34638307581975) (lf 34638307581975)) (node (lf 12249124504285802504260) (lf 9150593962542034059310) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726093) (lf 6494019616045590200356) (lf 15906726093) (lf 15906726093))) (node (node (lf 57728185999399) (lf 13087653934) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638710399027) (lf 9150449835259330035736) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704470204565) (lf 9371954905720602493000) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 882796790993616934) (lf 1117027414004498644) (lf 1117027414004498644))))) (node (node (node (node (lf 1204357) (lf 70926621122665) (lf 9002812842170206535722) (lf 1204357)) (node (lf 128105521160359) (lf 16644595832) (lf 128105521160359) (lf 128105521160359)) (node (lf 1126002723126591642) (lf 6420241643651337650206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728663) (lf 1071979316391034894) (lf 1728663) (lf 1728663))) (node (node (lf 1269899) (lf 3350935) (lf 1071961172301299772) (lf 1269899)) (node (lf 61026184060967) (lf 94568200896536) (lf 61026184060967) (lf 61026184060967)) (node (lf 70922862583869) (lf 8264925063722461151272) (lf 70922862583869) (lf 70922862583869)) (node (lf 106390194929471084095537232) (lf 8590614588) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 10671546515) (lf 3178813) (lf 10671546515) (lf 10671546515)) (node (lf 63225878454323) (lf 12885426228) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535120437257) (lf 9371783753541599313964) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 7674611224670521081870) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 55528894308389) (lf 3244397) (lf 55528894308389) (lf 55528894308389)) (node (lf 9076626847213796245654) (lf 7084306412609045069848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131405666967755) (lf 1117015860944044084) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718383) (lf 801730897652367396) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1122437) (lf 1121531563521933496) (lf 6789203556619568693296) (lf 1122437)) (node (lf 8560118009301034123400) (lf 878301993499017246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738356211743) (lf 7822203200455068467230) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120901705) (lf 1044957720103157796) (lf 8120901705) (lf 8120901705))) (node (node (lf 1171471) (lf 3359007) (lf 129750962896956) (lf 1171471)) (node (lf 97318524510375) (lf 10603626526) (lf 97318524510375) (lf 97318524510375)) (node (lf 8657575985) (lf 7084387486198430908456) (lf 8657575985) (lf 8657575985)) (node (lf 1876163) (lf 6493992579054663139336) (lf 1876163) (lf 1876163))) (node (node (lf 119307280490633) (lf 3211591) (lf 119307280490633) (lf 119307280490633)) (node (lf 64325255864371) (lf 109963645616186) (lf 64325255864371) (lf 64325255864371)) (node (lf 128106595131529) (lf 9371900847131911159852) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 9002749779680795328532) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88858040197222780681601030) (lf 3424633) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66524816023605) (lf 8264916047727113371672) (lf 66524816023605) (lf 66524816023605)) (node (lf 53331750395977) (lf 9150539923744552026166) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638077617) (lf 936838887815741476) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 4764852231) (lf 16846250171) (lf 8781478939281100046386) (lf 4764852231)) (node (lf 1053937981860438154) (lf 1008913530458210348) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 96114251527134608856891438) (lf 9371765731446508404766) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1007709) (lf 950363986388828202) (lf 1007709) (lf 1007709))) (node (node (lf 3422724115) (lf 3260711) (lf 3422724115) (lf 3422724115)) (node (lf 105015105872015) (lf 105564391079976) (lf 105015105872015) (lf 105015105872015)) (node (lf 1613893) (lf 9371954888128416448552) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 792708305234821128) (lf 7852564549) (lf 7852564549))) (node (node (lf 1532059) (lf 3375445) (lf 1532059) (lf 1532059)) (node (lf 64324987297813) (lf 116561655005256) (lf 64324987297813) (lf 64324987297813)) (node (lf 13893214411) (lf 9371765740242601426990) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 882786895388966932) (lf 16040943819) (lf 16040943819))) (node (node (lf 1035923583082487942) (lf 3342721) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 136901614297241) (lf 7084369463003828371480) (lf 136901614297241) (lf 136901614297241)) (node (lf 1745107) (lf 7600959383852160712768) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1098968477622763556) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9740205152082650513412) (lf 1148555360443678942) (lf 1044936275599523896) (lf 9740205152082650513412)) (node (lf 130304007577771) (lf 900827140743299136) (lf 130304007577771) (lf 130304007577771)) (node (lf 140200551866543) (lf 9150503881753393463326) (lf 140200551866543) (lf 140200551866543)) (node (lf 1663131) (lf 1004417077924724784) (lf 1663131) (lf 1663131))) (node (node (lf 10268876933) (lf 3195187) (lf 10268876933) (lf 10268876933)) (node (lf 1369121227842879528) (lf 116559775957036) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8412670172895966150788) (lf 927836086473228332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 74775381114888) (lf 7047274567) (lf 7047274567))) (node (node (lf 999903581552427150) (lf 3408225) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 93696104730989123407757334) (lf 136354475212896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13758980293) (lf 864791188308672564) (lf 13758980293) (lf 13758980293)) (node (lf 1941709) (lf 7010528450110397169700) (lf 1941709) (lf 1941709))) (node (node (lf 57727649128485) (lf 13087719478) (lf 57727649128485) (lf 57727649128485)) (node (lf 94902964506261946789871642) (lf 7600977376260437671960) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1098995421161226388) (lf 116009886015530) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800691) (lf 1071947978161750054) (lf 8523800691) (lf 8523800691)))))) (node (node (node (node (node (lf 90117) (lf 17114800375) (lf 6789194546121779052586) (lf 90117)) (node (lf 57728186064937) (lf 13087801408) (lf 57728186064937) (lf 57728186064937)) (node (lf 105015911276715) (lf 8265096191712208519192) (lf 105015911276715) (lf 105015911276715)) (node (lf 974919) (lf 1004403881100640264) (lf 974919) (lf 974919))) (node (node (lf 110511187370119) (lf 70927023808609) (lf 8707718987882426777656) (lf 110511187370119)) (node (lf 130304007577765) (lf 927851487487967304) (lf 130304007577765) (lf 130304007577765)) (node (lf 140200551768223) (lf 9371900839435329765406) (lf 140200551768223) (lf 140200551768223)) (node (lf 6241820749) (lf 950363986925699122) (lf 6241820749) (lf 6241820749))) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 100067235512366) (lf 11879702701) (lf 11879702701)) (node (lf 15503794375) (lf 6863008545114027376684) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463))) (node (node (lf 6510092313) (lf 3162467) (lf 6510092313) (lf 6510092313)) (node (lf 105015777091751) (lf 6862900447727854010392) (lf 105015777091751) (lf 105015777091751)) (node (lf 15906480325) (lf 954868679756480564) (lf 15906480325) (lf 15906480325)) (node (lf 69826438094895) (lf 765702105196740644) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 1204363) (lf 113643749955258445950943288) (lf 855777391849996330) (lf 1204363)) (node (lf 101716168319113) (lf 783709901133471768) (lf 101716168319113) (lf 101716168319113)) (node (lf 11658630518499585720364) (lf 7527046288075924013086) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1630359) (lf 1004396186398179364) (lf 1630359) (lf 1630359))) (node (node (lf 13624270987) (lf 3227913) (lf 1071964470836232252) (lf 13624270987)) (node (lf 25841409253391) (lf 105563317338136) (lf 25841409253391) (lf 25841409253391)) (node (lf 70922862583857) (lf 900812289283096616) (lf 70922862583857) (lf 70922862583857)) (node (lf 123709958062288) (lf 1044957721847988286) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 6715326495144419672198) (lf 3350935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 92487031319405306755432466) (lf 15033172020) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 99135164195684672269221896) (lf 9150485875051465343020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757367775272) (lf 1044913185855340558) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 88255274414894044026257412) (lf 3244399) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 31339772813353) (lf 8264898033328603856920) (lf 31339772813353) (lf 31339772813353)) (node (lf 131405532717199) (lf 8264979114614571089974) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 9002812838871671652388) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1351813) (lf 2056315) (lf 828759097049808944) (lf 1351813)) (node (lf 90068884532267570048622626) (lf 1008913529518686238) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 34638576148527) (lf 900806791724957726) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885013) (lf 1004399485067329574) (lf 16711885013) (lf 16711885013))) (node (node (lf 113810124955787) (lf 3244321) (lf 8781587032269226901566) (lf 113810124955787)) (node (lf 97318524477583) (lf 112160789856286) (lf 97318524477583) (lf 97318524477583)) (node (lf 12953567416) (lf 7379562412976084877352) (lf 12953567416) (lf 12953567416)) (node (lf 1925315) (lf 8781388844198808289288) (lf 1925315) (lf 1925315))) (node (node (lf 972878684850667668) (lf 3375437) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 64324987412517) (lf 136351925076026) (lf 64324987412517) (lf 64324987412517)) (node (lf 8560262142083443769540) (lf 837765192095268910) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 6567833605142233874452) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 100617059377319) (lf 3187075) (lf 100617059377319) (lf 100617059377319)) (node (lf 66524816023593) (lf 7822203197156533583896) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709085573325) (lf 7527136375461634375738) (lf 123709085573325) (lf 123709085573325)) (node (lf 130857454665904) (lf 90168543903780) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 11208302727) (lf 16779215084) (lf 1071954575231516722) (lf 11208302727)) (node (lf 33538393350187) (lf 1008913530592428078) (lf 33538393350187) (lf 33538393350187)) (node (lf 140200686117051) (lf 8264979101420431556638) (lf 140200686117051) (lf 140200686117051)) (node (lf 679963) (lf 1062965521945559082) (lf 679963) (lf 679963))) (node (node (lf 7748434236364146507923) (lf 3244331) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 123156577386536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 97926681115943859833552900) (lf 7379481350381815316524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 828737102253850632) (lf 15638241477) (lf 15638241477))) (node (node (lf 12550627467) (lf 3539285) (lf 12550627467) (lf 12550627467)) (node (lf 93091568025198314593222676) (lf 116561923440716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8634004080183119200394) (lf 9150449847353957941294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613))) (node (node (lf 31338833174565) (lf 13087522846) (lf 31338833174565) (lf 31338833174565)) (node (lf 864792845495894168) (lf 9150404799263056248856) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 64327135043605) (lf 9371864829330008408128) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087123332661300) (lf 792724797909237798) (lf 13724918087123332661300) (lf 13724918087123332661300))))) (node (node (node (node (lf 155655) (lf 16577880247) (lf 8707655929791062081578) (lf 155655)) (node (lf 101716168335525) (lf 13691805772) (lf 101716168335525) (lf 101716168335525)) (node (lf 138001528610987) (lf 9371954879332323426328) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777875) (lf 1004417075240370184) (lf 1777875) (lf 1777875))) (node (node (lf 900803497552822404) (lf 1729453183464112192) (lf 936849886153408568) (lf 900803497552822404)) (node (lf 1433647) (lf 1144026468625399884) (lf 1433647) (lf 1433647)) (node (lf 9371810785588751483038) (lf 6862963506918730334248) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 778271) (lf 1044957721445335096) (lf 778271) (lf 778271))) (node (node (lf 3691175955) (lf 3506487) (lf 3691175955) (lf 3691175955)) (node (lf 106114751766697) (lf 112161863598126) (lf 106114751766697) (lf 106114751766697)) (node (lf 15503777927) (lf 8264961094718503436332) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 8781695088973470040072) (lf 16577847527) (lf 16577847527))) (node (node (lf 303139) (lf 3211625) (lf 303139) (lf 303139)) (node (lf 135802102669479) (lf 8264852997332330070040) (lf 135802102669479) (lf 135802102669479)) (node (lf 44535523106831) (lf 1008916274136809524) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718443) (lf 7010555471708161441828) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1089541) (lf 113643749955257345633878072) (lf 1062942977796046890) (lf 1089541)) (node (lf 128105521225897) (lf 918841536568459288) (lf 128105521225897) (lf 128105521225897)) (node (lf 1423172670715232300) (lf 9150359766565317345310) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 6510288981) (lf 1004403882979688484) (lf 6510288981) (lf 6510288981))) (node (node (lf 1679499) (lf 3277077) (lf 1071971067906097212) (lf 1679499)) (node (lf 61026049810447) (lf 116558433779736) (lf 61026049810447) (lf 61026049810447)) (node (lf 70922862567481) (lf 1116985074618105896) (lf 70922862567481) (lf 70922862567481)) (node (lf 876647) (lf 639585917903945736) (lf 876647) (lf 876647))) (node (node (lf 3825410069) (lf 3547567) (lf 3825410069) (lf 3825410069)) (node (lf 133053390700723) (lf 105565330604086) (lf 133053390700723) (lf 133053390700723)) (node (lf 128107132035271) (lf 9371864818334892130348) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 6272631656766815633428) (lf 15638257833) (lf 15638257833))) (node (node (lf 94569275629700) (lf 3391859) (lf 94569275629700) (lf 94569275629700)) (node (lf 35737953558553) (lf 774702702281457688) (lf 35737953558553) (lf 35737953558553)) (node (lf 8781650092566125297806) (lf 9371810780636921724982) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960177) (lf 8560118002699601379364) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 13221798021) (lf 2056435) (lf 1044931877553012784) (lf 13221798021)) (node (lf 102816082665643) (lf 878307491728326696) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823216705583) (lf 1144001175226843166) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272217) (lf 122606687617062) (lf 15101272217) (lf 15101272217))) (node (node (lf 783713206178758790) (lf 3227941) (lf 1098992666878574672) (lf 783713206178758790)) (node (lf 131403519221903) (lf 136350046027806) (lf 131403519221903) (lf 131403519221903)) (node (lf 1597507) (lf 8265006128515753967656) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437))) (node (node (lf 1269787) (lf 3359055) (lf 1269787) (lf 1269787)) (node (lf 64325524332597) (lf 113262583201856) (lf 64325524332597) (lf 64325524332597)) (node (lf 8560262142083443769480) (lf 1116988373152989230) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 7010564470111323176980) (lf 7315742763) (lf 7315742763))) (node (node (lf 127005875314855) (lf 3383707) (lf 127005875314855) (lf 127005875314855)) (node (lf 94300641436780481776877608) (lf 864774695634239512) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14027432137) (lf 9150485882748046737466) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395719213236274) (lf 8560226089090658467876) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13355835527) (lf 115457138711704186634747998) (lf 7674701316454277955634) (lf 13355835527)) (node (lf 59927477723179) (lf 116561319460916) (lf 59927477723179) (lf 59927477723179)) (node (lf 106115691307167) (lf 7822284265248361283614) (lf 106115691307167) (lf 106115691307167)) (node (lf 1827019) (lf 116009886285866) (lf 1827019) (lf 1827019))) (node (node (lf 46732801122309) (lf 3359023) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 11543150636) (lf 1450033) (lf 1450033)) (node (lf 117111478853765) (lf 9150368781461153497132) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 855758700152324104) (lf 15906676901) (lf 15906676901))) (node (node (lf 4228112399) (lf 3473751) (lf 4228112399) (lf 4228112399)) (node (lf 34638441930791) (lf 116562057658446) (lf 34638441930791) (lf 34638441930791)) (node (lf 100344827939109294114947140) (lf 8265060175009817395246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 7674593222366639472676) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26940786663433) (lf 11543273516) (lf 26940786663433) (lf 26940786663433)) (node (lf 9150449853405433495704) (lf 7822257240352062128152) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 102762974708232082422267924) (lf 8265060189303468556360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114389) (lf 828753594928267302) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372063017957968363702) (lf 801734196187250730) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 15033172035) (lf 97318121824393) (lf 97318121824393)) (node (lf 1126004372998078634) (lf 6862945487022662680606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777815) (lf 950352989393338382) (lf 1777815) (lf 1777815))) (node (node (lf 1138699) (lf 3227907) (lf 936853181466918972) (lf 1138699)) (node (lf 61026184060971) (lf 1144050657881211000) (lf 61026184060971) (lf 61026184060971)) (node (lf 35738356260921) (lf 6862972514117985091624) (lf 35738356260921) (lf 35738356260921)) (node (lf 1826975) (lf 127557509644348) (lf 1826975) (lf 1826975))) (node (node (lf 10671562903) (lf 3277113) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 139649654702126) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 40136939708425) (lf 7379535393577343860780) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 747675607495917582) (lf 15503777959) (lf 15503777959))) (node (node (lf 1351717) (lf 3342697) (lf 1351717) (lf 1351717)) (node (lf 7010591510958326464662) (lf 756688303771942936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 100949364644900102929465358) (lf 1008922871206674484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 8781442902787499622436) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 2483200005) (lf 136905641107641) (lf 855777396279197738) (lf 2483200005)) (node (lf 8560118009301034123428) (lf 878294296917508126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738356244511) (lf 6862972508620426952734) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288969) (lf 1004407181514620964) (lf 6510288969) (lf 6510288969))) (node (node (lf 13758734469) (lf 3473689) (lf 1099005860212703292) (lf 13758734469)) (node (lf 61027123585039) (lf 92369580261406) (lf 61027123585039) (lf 61027123585039)) (node (lf 4362543153) (lf 8264961092519480180776) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 666607520231620616) (lf 1892581) (lf 1892581))) (node (node (lf 101715094462613) (lf 3293509) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538930286643) (lf 136351656640566) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912455598217) (lf 9371873825534146887724) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016101) (lf 738671706776043540) (lf 16712016101) (lf 16712016101))) (node (node (lf 125355869642884) (lf 3252619) (lf 125355869642884) (lf 125355869642884)) (node (lf 66524279136281) (lf 7527046284777389129752) (lf 66524279136281) (lf 66524279136281)) (node (lf 44535523156041) (lf 8265069186607118663734) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906709713) (lf 828752499980042276) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 2617319431) (lf 17114816747) (lf 8707718983484380266544) (lf 2617319431)) (node (lf 129205167055019) (lf 954870334929666092) (lf 129205167055019) (lf 129205167055019)) (node (lf 69823216672799) (lf 7527091324072197799966) (lf 69823216672799) (lf 69823216672799)) (node (lf 9150593986187708924056) (lf 950360687853895722) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 927837191354310790) (lf 3162407) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015105904783) (lf 11274715176) (lf 105015105904783) (lf 105015105904783)) (node (lf 1614019) (lf 8265042157312772997160) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 765686707470549000) (lf 7852630117) (lf 7852630117))) (node (node (lf 1302683) (lf 3211601) (lf 1302683) (lf 1302683)) (node (lf 33538661720085) (lf 139650862661696) (lf 33538661720085) (lf 33538661720085)) (node (lf 7181279307) (lf 7600878309163263246382) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 828743699323617300) (lf 15906726091) (lf 15906726091))) (node (node (lf 127005875298439) (lf 3506559) (lf 127005875298439) (lf 127005875298439)) (node (lf 136902151184567) (lf 1116976278525083672) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728595) (lf 9150593969139103825978) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 9003056033251550101540) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1122313) (lf 115457101795695841518534718) (lf 1098976174204158002) (lf 1122313)) (node (lf 59927477723173) (lf 918841538581725238) (lf 59927477723173) (lf 59927477723173)) (node (lf 105015911309471) (lf 9150485867354883948574) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 122607358148656) (lf 2056403) (lf 2056403))) (node (node (lf 10268876947) (lf 3244337) (lf 10268876947) (lf 10268876947)) (node (lf 35737416605737) (lf 109962706092076) (lf 35737416605737) (lf 35737416605737)) (node (lf 7822338331541218279556) (lf 864785690750517292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1062924286098374664) (lf 1892455) (lf 1892455))) (node (node (lf 999886538786652302) (lf 3490139) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 93694038668630720082395158) (lf 123159530176596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912724082885) (lf 9371954891426951331886) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 6567806592340562624548) (lf 15906726093) (lf 15906726093))) (node (node (lf 57727112241161) (lf 548916) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638710399019) (lf 7822320290746845429784) (lf 34638710399019) (lf 34638710399019)) (node (lf 1098997070630109380) (lf 9150593979034708475980) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 936839987327369254) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597573) (lf 70926621122617) (lf 801734200750653482) (lf 1597573)) (node (lf 128104447402121) (lf 17046683715) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738222026805) (lf 774706000816341022) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827015) (lf 950352989795991572) (lf 1827015) (lf 1827015))) (node (node (lf 1400971) (lf 3482023) (lf 1098982770468175932) (lf 1400971)) (node (lf 34637904994319) (lf 95667712540696) (lf 34637904994319) (lf 34637904994319)) (node (lf 35738356228145) (lf 9150368779262130241576) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709958062288) (lf 14161018940) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 12282159251) (lf 3195197) (lf 12282159251) (lf 12282159251)) (node (lf 63225878470707) (lf 13422362676) (lf 63225878470707) (lf 63225878470707)) (node (lf 57730333745221) (lf 7527172396562072010796) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 792711603769704462) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 88253503491431971867082756) (lf 3309933) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9076653869361651826838) (lf 7379454317788934766616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912858300559) (lf 1144037459110920244) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 7010564478907416199204) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 10000343173) (lf 1121531563521802424) (lf 801737494722134064) (lf 10000343173)) (node (lf 8560118009301034107016) (lf 878304192522305566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 69823350956087) (lf 8264925058224903012382) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973286937) (lf 1062972118612672548) (lf 5973286937) (lf 5973286937))) (node (node (lf 43432789794827) (lf 3408159) (lf 130850474541116) (lf 43432789794827)) (node (lf 105015240155307) (lf 100066161770526) (lf 105015240155307) (lf 105015240155307)) (node (lf 96718788228421268288241712) (lf 7379535391378320605224) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925351) (lf 738665109706276872) (lf 1925351) (lf 1925351))) (node (node (lf 119309428007061) (lf 3375433) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834789) (lf 112162668904506) (lf 33538661834789) (lf 33538661834789)) (node (lf 128107668971721) (lf 9150593961442522431532) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 738671711339446292) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88859811120685952419553314) (lf 3449251) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 31339638497305) (lf 9150359763266782461976) (lf 31339638497305) (lf 31339638497305)) (node (lf 1513254010252525640) (lf 9371900852629469298742) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 130857723298000) (lf 1044925280483246116) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 2617434119) (lf 16846332141) (lf 9002839868166017318962) (lf 2617434119)) (node (lf 1053944578930204810) (lf 1116999921515298860) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 96114251527134608856825886) (lf 7084387480700872769566) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 761883) (lf 1004407181917274154) (lf 761883) (lf 761883))) (node (node (lf 10134659219) (lf 3309863) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 109962437656616) (lf 131404458746023) (lf 131404458746023)) (node (lf 46734412161093) (lf 9372062974519473537064) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 7674638242969750470664) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671579283) (lf 3391829) (lf 10671579283) (lf 10671579283)) (node (lf 93089501971846011145191444) (lf 123158724870216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 13758980235) (lf 7084387489496965791790) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1098959680723976212) (lf 16040943787) (lf 16040943787))) (node (node (lf 1035927981128999046) (lf 107212584542232) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115288604825) (lf 7379517368183718068248) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 66528306045013) (lf 6494019617145101828134) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 79791760605869319544422404) (lf 1148555360443547838) (lf 1062950674377441336) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 1008913531800387648) (lf 11611234469) (lf 11611234469)) (node (lf 140200551866527) (lf 9371864810638310735902) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 1044957720908464176) (lf 2056347) (lf 2056347))) (node (node (lf 14295441557) (lf 3227955) (lf 14295441557) (lf 14295441557)) (node (lf 1369129474381430828) (lf 123156845821996) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1630279) (lf 954857684640104492) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 7674701293364533772296) (lf 7047274535) (lf 7047274535))) (node (node (lf 8191210140077751713934) (lf 3440993) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015777091763) (lf 139653010145376) (lf 105015777091763) (lf 105015777091763)) (node (lf 15906480331) (lf 1008906378532012084) (lf 15906480331) (lf 15906480331)) (node (lf 1941677) (lf 7674611236765148987428) (lf 1941677) (lf 1941677))) (node (node (lf 31338833158153) (lf 12482797626) (lf 31338833158153) (lf 31338833158153)) (node (lf 94905178124558541550665770) (lf 8265060162915189489688) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778329) (lf 1004392885984198664) (lf 778329) (lf 778329)) (node (lf 7986896951) (lf 91268055531558) (lf 7986896951) (lf 7986896951)))))) (node (node (node (node (node (lf 155653) (lf 16712130791) (lf 792726996932493354) (lf 155653)) (node (lf 57727649128457) (lf 13422362691) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911276699) (lf 9150539907251877609496) (lf 105015911276699) (lf 105015911276699)) (node (lf 581655) (lf 116007604027400) (lf 581655) (lf 581655))) (node (node (lf 110511187370117) (lf 70927023808577) (lf 855785092860592184) (lf 110511187370117)) (node (lf 15906250925) (lf 1117002671837872200) (lf 15906250925) (lf 15906250925)) (node (lf 7084410014100092207262) (lf 9150593953745941037086) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 794719) (lf 116010423156786) (lf 794719) (lf 794719))) (node (node (lf 2080579607) (lf 3359031) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 102266258800686) (lf 106114751783081) (lf 106114751783081)) (node (lf 13490512007) (lf 7379517379178834346028) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 8781587002582412951560) (lf 16577798375) (lf 16577798375))) (node (node (lf 158333969612824) (lf 3195235) (lf 158333969612824) (lf 158333969612824)) (node (lf 105015777091735) (lf 7379409281792660979736) (lf 105015777091735) (lf 105015777091735)) (node (lf 1062963875027697860) (lf 1008911876090232884) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503584176538450182222) (lf 6567833613938326896676) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 1597579) (lf 113643749955258445950812216) (lf 882798990016872490) (lf 1597579)) (node (lf 128105521160357) (lf 878297595049787416) (lf 128105521160357) (lf 128105521160357)) (node (lf 11658630518499585720364) (lf 7600833264370896437278) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2023575) (lf 950356289404665892) (lf 2023575) (lf 2023575))) (node (node (lf 11476885643) (lf 3293449) (lf 107760730013756) (lf 11476885643)) (node (lf 61026049810471) (lf 109961363914776) (lf 61026049810471) (lf 61026049810471)) (node (lf 8657575999) (lf 918826688061014056) (lf 8657575999) (lf 8657575999)) (node (lf 843877) (lf 1071979319612260414) (lf 843877) (lf 843877))) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 102816619585683) (lf 16643981364) (lf 102816619585683) (lf 102816619585683)) (node (lf 99135754527527676485877768) (lf 9371846803936382615596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757233557544) (lf 1062927584633257998) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 95119098552453) (lf 3285391) (lf 95119098552453) (lf 95119098552453)) (node (lf 31339772813337) (lf 9150341748868272947224) (lf 31339772813337) (lf 31339772813337)) (node (lf 131405532684431) (lf 9371783759039157452854) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372022478413690945710) (lf 801730902215770148) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1613957) (lf 8523833459) (lf 855780690384879664) (lf 1613957)) (node (lf 90068884478223274941366282) (lf 1116999920575774750) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 34638576148511) (lf 954849988058710046) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368537) (lf 1004403883113906214) (lf 14564368537) (lf 14564368537))) (node (node (lf 96217938911367) (lf 3293473) (lf 9002947961154144174142) (lf 96217938911367)) (node (lf 131403519221927) (lf 113260301500446) (lf 131403519221927) (lf 131403519221927)) (node (lf 12953567408) (lf 7527136365566029725736) (lf 12953567408) (lf 12953567408)) (node (lf 1990851) (lf 738665114269679624) (lf 1990851) (lf 1990851))) (node (node (lf 7969822186296669536392) (lf 3391821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 64324987412501) (lf 139650460008506) (lf 64324987412501) (lf 64324987412501)) (node (lf 7969930299079227113608) (lf 864786790262145070) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150634525732254580904) (lf 792714902304587796) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96218610196615) (lf 3219847) (lf 96218610196615) (lf 96218610196615)) (node (lf 66524816023577) (lf 8264925054926368129048) (lf 66524816023577) (lf 66524816023577)) (node (lf 14027448525) (lf 8265006138411358617658) (lf 14027448525) (lf 14027448525)) (node (lf 129757943038128) (lf 7674701308757696561188) (lf 129757943038128) (lf 129757943038128)))) (node (node (node (lf 13355786375) (lf 1999084) (lf 1098976173398392882) (lf 13355786375)) (node (lf 59926672416811) (lf 107214597963828) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115691372719) (lf 9371783745845017919518) (lf 106115691372719) (lf 106115691372719)) (node (lf 1007691) (lf 1071972721200316458) (lf 1007691) (lf 1007691))) (node (node (lf 1220629) (lf 3260715) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 136350717116456) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117111747322053) (lf 7527055302971760164908) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 7010591485112017682440) (lf 15638241445) (lf 15638241445))) (node (node (lf 1269909) (lf 3359063) (lf 1269909) (lf 1269909)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 1679437) (lf 9371810776238875213870) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933196) (lf 6567788577942053109796) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 22542605918217) (lf 11274838056) (lf 22542605918217) (lf 22542605918217)) (node (lf 1116998273120780456) (lf 9371765728147973521432) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 102762974726248130400632900) (lf 8265069192104676802624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114419) (lf 8560081975002093977638) (lf 16712114419) (lf 16712114419))))) (node (node (node (node (lf 155659) (lf 17114783975) (lf 8781442906086034505770) (lf 155659)) (node (lf 92919941079177) (lf 13825065027) (lf 92919941079177) (lf 92919941079177)) (node (lf 102816351084699) (lf 6420223629252828135454) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827033) (lf 1044957718224109576) (lf 1827033) (lf 1827033))) (node (node (lf 900812293645844612) (lf 3162371) (lf 1044936277210497080) (lf 900812293645844612)) (node (lf 26941189349415) (lf 1008922877850550356) (lf 26941189349415) (lf 26941189349415)) (node (lf 9371810785588483047582) (lf 7084324435803647606824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843423) (lf 122607895576632) (lf 1843423) (lf 1843423))) (node (node (lf 3691241495) (lf 3522871) (lf 3691241495) (lf 3691241495)) (node (lf 11879686313) (lf 116559910174766) (lf 11879686313) (lf 11879686313)) (node (lf 8486430125394151096454) (lf 9150404810258172526636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 1044909888931430408) (lf 16040911047) (lf 16040911047))) (node (node (lf 319523) (lf 3228009) (lf 319523) (lf 319523)) (node (lf 105015642841255) (lf 9150296712871999160344) (lf 105015642841255) (lf 105015642841255)) (node (lf 61028331806735) (lf 1117002666804314164) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943823) (lf 7674638258362913259556) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1409359877) (lf 136905775554745) (lf 1071950177185005610) (lf 1409359877)) (node (lf 128104984289417) (lf 954870333587488792) (lf 128104984289417) (lf 128104984289417)) (node (lf 1564735) (lf 9371720695450234617886) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 116009483075620) (lf 5973385289) (lf 5973385289))) (node (node (lf 13758734475) (lf 3293461) (lf 114357799878716) (lf 13758734475)) (node (lf 34637770711055) (lf 123155503644696) (lf 34637770711055) (lf 34637770711055)) (node (lf 4362575921) (lf 1144006672784982056) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 7674485120582419595272) (lf 942183) (lf 942183))) (node (node (lf 31337759285257) (lf 3178821) (lf 31337759285257) (lf 31337759285257)) (node (lf 133053122240658) (lf 109963377180726) (lf 133053122240658) (lf 133053122240658)) (node (lf 114912455614601) (lf 7822347323339725979692) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 6493992585651732906004) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 125355869667493) (lf 3195253) (lf 125355869667493) (lf 125355869667493)) (node (lf 66524816023607) (lf 6862963498122637312024) (lf 66524816023607) (lf 66524816023607)) (node (lf 8781650092566125265038) (lf 9150485880549023481910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040927441) (lf 8707691955289546227748) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1105927) (lf 2056427) (lf 1062946276330930224) (lf 1105927)) (node (lf 102815948431499) (lf 1008913530189774888) (lf 102815948431499) (lf 102815948431499)) (node (lf 69823216705567) (lf 6863008537417445982238) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885001) (lf 950356289807319082) (lf 16711885001) (lf 16711885001))) (node (node (lf 927828394254614662) (lf 3260709) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015105904807) (lf 139648580960286) (lf 105015105904807) (lf 105015105904807)) (node (lf 565315) (lf 9150449844055423057960) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349))) (node (node (lf 3959676955) (lf 3408207) (lf 3959676955) (lf 3959676955)) (node (lf 31339638464533) (lf 116561118134336) (lf 31339638464533) (lf 31339638464533)) (node (lf 8560262142083443753096) (lf 1144009971319865390) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 7231925398996240449556) (lf 7449960491) (lf 7449960491))) (node (node (lf 100617059360903) (lf 3408255) (lf 100617059360903) (lf 100617059360903)) (node (lf 94300641436780481642561560) (lf 900803493190074392) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 15101206733) (lf 8265060181606887161914) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 936838891037130788) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208417415) (lf 115457138711704186634616894) (lf 8707718984583891894322) (lf 11208417415)) (node (lf 33538393350181) (lf 123151745310772) (lf 33538393350181) (lf 33538393350181)) (node (lf 140200686117039) (lf 8265006123018195828766) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056415) (lf 122606956052522) (lf 2056415) (lf 2056415))) (node (node (lf 10182836929063844724740) (lf 3457327) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 26941189365801) (lf 100067101294636) (lf 26941189365801) (lf 26941189365801)) (node (lf 125908377247941) (lf 9371729710346070769708) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 882780298319200264) (lf 16443547845) (lf 16443547845))) (node (node (lf 86441664369572064459407374) (lf 3490135) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307680295) (lf 123159127523406) (lf 34638307680295) (lf 34638307680295)) (node (lf 12249052440094493458500) (lf 7822347324439237607470) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1639370194458083372) (lf 8560036937906308562980) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 57727649128487) (lf 13087637548) (lf 57727649128487) (lf 57727649128487)) (node (lf 1116998273120665752) (lf 8264979098121896673304) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 119311307415701) (lf 9371864833728054919240) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641205973) (lf 8560118003799113007142) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 1106053) (lf 2039929) (lf 7010564482205951082538) (lf 1106053)) (node (lf 128104984289447) (lf 15033983072) (lf 128104984289447) (lf 128104984289447)) (node (lf 1126004372998078618) (lf 7379454321087469649950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728711) (lf 1004396184921784334) (lf 1728711) (lf 1728711))) (node (node (lf 2885804043) (lf 3252619) (lf 1044939574134423612) (lf 2885804043)) (node (lf 34637904994343) (lf 86871619387416) (lf 34637904994343) (lf 34637904994343)) (node (lf 35738356260913) (lf 7084333443002902364200) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843297) (lf 127558314950716) (lf 1843297) (lf 1843297))) (node (node (lf 10268893319) (lf 3359035) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 12214255668) (lf 1466419) (lf 1466419)) (node (lf 57729259986953) (lf 8264979109117012951084) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 8560036925811680657422) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29140078370853) (lf 3178861) (lf 29140078370853) (lf 29140078370853)) (node (lf 9076653869361651925158) (lf 6715371531134182948888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 100949364644900102929432590) (lf 1117009263874179124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 792723702961012772) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630683653) (lf 136904835801273) (lf 8707908131370195288106) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 878296495940796446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823350956091) (lf 7084333437505344225310) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120967257) (lf 950373881590972452) (lf 8120967257) (lf 8120967257))) (node (node (lf 1679533) (lf 3490073) (lf 127551939608636) (lf 1679533)) (node (lf 91277957943850287122169870) (lf 94568603549726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 70922862534705) (lf 9150404808059149271080) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349))) (node (node (lf 101715094462601) (lf 3342661) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638579237) (lf 139650191573046) (lf 31339638579237) (lf 31339638579237)) (node (lf 128107668906181) (lf 8265096202707324796972) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 7010501419716539875348) (lf 15638241481) (lf 15638241481))) (node (node (lf 1368103) (lf 3375481) (lf 1368103) (lf 1368103)) (node (lf 35737953542185) (lf 7600833261072361553944) (lf 35737953542185) (lf 35737953542185)) (node (lf 53331750412365) (lf 9150512902146787754038) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709681) (lf 855774093315112996) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 4764803079) (lf 17114816699) (lf 1062946277673500720) (lf 4764803079)) (node (lf 837765199746654346) (lf 1008900880973791267) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 69823216607263) (lf 7822239229252087496734) (lf 69823216607263) (lf 69823216607263)) (node (lf 778333) (lf 116009885728810) (lf 778333) (lf 778333))) (node (node (lf 7600842271574514024582) (lf 3211559) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458746027) (lf 100066832859176) (lf 131404458746027) (lf 131404458746027)) (node (lf 1630403) (lf 9371846801737359360040) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 7674611221371986198536) (lf 7315693637) (lf 7315693637))) (node (node (lf 1269907) (lf 3244369) (lf 1269907) (lf 1269907)) (node (lf 64325524299813) (lf 112163608428616) (lf 64325524299813) (lf 64325524299813)) (node (lf 7181295691) (lf 8264961095818015064110) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059))) (node (node (lf 819750800968704134) (lf 3539327) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 101717107875993) (lf 1143997876691959832) (lf 101717107875993) (lf 101717107875993)) (node (lf 696403) (lf 9371954898024021098554) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 1044925282094219300) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 40134926082057) (lf 140204578824383) (lf 855785088431390776) (lf 40134926082057)) (node (lf 97318390292645) (lf 1008913531129298998) (lf 97318390292645) (lf 97318390292645)) (node (lf 140200551866551) (lf 9371846796239801221150) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728667) (lf 950363986791481392) (lf 1728667) (lf 1728667))) (node (node (lf 117108257235091) (lf 3326257) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681343016) (lf 112161729380396) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8412634141899923931268) (lf 900814488306352172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1071931485487333384) (lf 7449944167) (lf 7449944167))) (node (node (lf 999903581552459926) (lf 3318163) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 93696104730989123407855654) (lf 136353669906516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432139) (lf 9372062977818008420398) (lf 14027432139) (lf 14027432139)) (node (lf 1941733) (lf 6789167521225479897124) (lf 1941733) (lf 1941733))) (node (node (lf 31339370061861) (lf 1597492) (lf 31339370061861) (lf 31339370061861)) (node (lf 33539064487979) (lf 9150485864056349065240) (lf 33539064487979) (lf 33539064487979)) (node (lf 972894631594852500) (lf 9371954907919625748556) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 1044926379994873894) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1138823) (lf 66528306077753) (lf 828755793951522858) (lf 1138823)) (node (lf 101716705222821) (lf 17047249022) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738222026797) (lf 6862963501421172195358) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023647) (lf 801722103908155412) (lf 2023647) (lf 2023647))) (node (node (lf 1663115) (lf 3514795) (lf 104462195081276) (lf 1663115)) (node (lf 61027123601455) (lf 10200973336) (lf 61027123601455) (lf 61027123601455)) (node (lf 4362592313) (lf 9371729708147047514152) (lf 4362592313) (lf 4362592313)) (node (lf 123709958062288) (lf 8590712892) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 10671546503) (lf 3244349) (lf 10671546503) (lf 10671546503)) (node (lf 92484965266054652776169490) (lf 13690830900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 57729259970569) (lf 7600959372857044434988) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004648) (lf 828740400788733966) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 88255274414894044227608610) (lf 3342701) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9076653868811560468630) (lf 7527028270378879615000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912858267791) (lf 1144050653250650164) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485231) (lf 7674647265562168016932) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 11074084997) (lf 9187586568371679461560) (lf 828759092486406192) (lf 11074084997)) (node (lf 1400875) (lf 878307491057238046) (lf 1400875) (lf 1400875)) (node (lf 35738356146207) (lf 9150368773764572102686) (lf 35738356146207) (lf 35738356146207)) (node (lf 8120901657) (lf 116009483632676) (lf 8120901657) (lf 8120901657))) (node (node (lf 43433863667727) (lf 3440927) (lf 134149009473596) (lf 43433863667727)) (node (lf 97318524510351) (lf 102265185058846) (lf 97318524510351) (lf 97318524510351)) (node (lf 106115691389105) (lf 7600896320263237877800) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 7674584199774221926408) (lf 1990887) (lf 1990887))) (node (node (lf 119309428007049) (lf 3408201) (lf 119309428007049) (lf 119309428007049)) (node (lf 33538661834773) (lf 113262180548666) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311039013001) (lf 9371954890327439704108) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712016073) (lf 6494019607249497178132) (lf 16712016073) (lf 16712016073))) (node (node (lf 88859811084653856798556166) (lf 3473785) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66524279119913) (lf 9371720692151699734552) (lf 66524279119913) (lf 66524279119913)) (node (lf 1513262256791076936) (lf 9150593966940080570422) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 130857723297968) (lf 1062939679261163556) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 4765048839) (lf 16779215084) (lf 828760196561436722) (lf 4765048839)) (node (lf 1053944579064422538) (lf 1144021519279570988) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 106115691405495) (lf 7379535385880762466334) (lf 106115691405495) (lf 106115691405495)) (node (lf 778315) (lf 950367284923760682) (lf 778315) (lf 778315))) (node (node (lf 12013707411) (lf 3326247) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 112161460944936) (lf 131403384938639) (lf 131403384938639)) (node (lf 55531042054213) (lf 783720896652492844) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 8560081958509419560968) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671579275) (lf 3424597) (lf 10671579275) (lf 10671579275)) (node (lf 93091568025198314593337380) (lf 136352864600136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15772278987) (lf 8264979110216524578862) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 81372450881556) (lf 16846250155) (lf 16846250155))) (node (node (lf 1035927981531652230) (lf 10201096216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 136902151184553) (lf 7527091320773662916632) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990867) (lf 9150485886046581620800) (lf 1990867) (lf 1990867)) (node (lf 66528305913909) (lf 765703200144965670) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 9740205152083657170950) (lf 1148555359906676926) (lf 1071957873766400056) (lf 9740205152083657170950)) (node (lf 130303739125925) (lf 1116999922857476160) (lf 130303739125925) (lf 130303739125925)) (node (lf 105015642808479) (lf 8265069173412979130398) (lf 105015642808479) (lf 105015642808479)) (node (lf 1126021966727823514) (lf 1062972119417978928) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 117108257235077) (lf 3277107) (lf 117108257235077) (lf 117108257235077)) (node (lf 1369129474381430824) (lf 136350985551916) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5302198343) (lf 1008900880973856812) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719))) (node (node (lf 4362330137) (lf 3473761) (lf 4362330137) (lf 4362330137)) (node (lf 101717107957927) (lf 139654620758136) (lf 101717107957927) (lf 101717107957927)) (node (lf 130306155323589) (lf 1116992771199516724) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 8560054952304818077732) (lf 15906676941) (lf 15906676941))) (node (node (lf 57728185999397) (lf 13087752250) (lf 57728185999397) (lf 57728185999397)) (node (lf 94905178124558541550665754) (lf 9150503878454858579992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 729159) (lf 1004393985495842824) (lf 729159) (lf 729159)) (node (lf 8523800679) (lf 8560145025396877279270) (lf 8523800679) (lf 8523800679)))))) (node (node (node (node (node (lf 548869) (lf 16712130743) (lf 7674638261661448142890) (lf 548869)) (node (lf 57728185999369) (lf 13423370312) (lf 57728185999369) (lf 57728185999369)) (node (lf 138001528610995) (lf 9371900836136794882072) (lf 138001528610995) (lf 138001528610995)) (node (lf 974871) (lf 122604673794056) (lf 974871) (lf 974871))) (node (node (lf 110512261243017) (lf 70927023611969) (lf 8560172056890246201400) (lf 110512261243017)) (node (lf 15906218149) (lf 927853686511222860) (lf 15906218149) (lf 15906218149)) (node (lf 9371810785588751548590) (lf 9371954882630858309662) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 778319) (lf 122607492923442) (lf 778319) (lf 778319))) (node (node (lf 1677910023) (lf 3408183) (lf 1677910023) (lf 1677910023)) (node (lf 11879702697) (lf 105564793733166) (lf 11879702697) (lf 11879702697)) (node (lf 15503843527) (lf 7527091331768779194412) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 9002947931467330224136) (lf 15638257863) (lf 15638257863))) (node (node (lf 158336117375006) (lf 3228003) (lf 158336117375006) (lf 158336117375006)) (node (lf 135802505339063) (lf 7526983234382605828120) (lf 135802505339063) (lf 135802505339063)) (node (lf 1695823) (lf 1116998268757737524) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182190) (lf 6789194542823244169252) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1597587) (lf 113643491687329514818043960) (lf 936842186350624810) (lf 1597587)) (node (lf 128104447385737) (lf 878301993096364056) (lf 128104447385737) (lf 128104447385737)) (node (lf 1423172670715281452) (lf 7822194193255813709854) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 9076798002143725928598) (lf 1004399484933111844) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 13624500363) (lf 3326217) (lf 1044949469739221052) (lf 13624500363)) (node (lf 34637770743823) (lf 112160387203096) (lf 34637770743823) (lf 34637770743823)) (node (lf 35738222010417) (lf 927833887449972776) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 107760730136644) (lf 876645) (lf 876645))) (node (node (lf 13745439023113) (lf 3440961) (lf 13745439023113) (lf 13745439023113)) (node (lf 133603213631667) (lf 17046683700) (lf 133603213631667) (lf 133603213631667)) (node (lf 128106595147973) (lf 8265060173910305767468) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016103) (lf 1071934784022216718) (lf 16712016103) (lf 16712016103))) (node (node (lf 125905692598437) (lf 3342703) (lf 125905692598437) (lf 125905692598437)) (node (lf 66524279136309) (lf 9371702677753190219800) (lf 66524279136309) (lf 66524279136309)) (node (lf 8781650092566125297862) (lf 7527136373262611120182) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960233) (lf 828752495416639524) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 11074183301) (lf 8523833403) (lf 882802288551755824) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 1144021518340046878) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823216705591) (lf 1008893184392462366) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272265) (lf 122606687060006) (lf 15101272265) (lf 15101272265))) (node (node (lf 113810124955783) (lf 3178789) (lf 1062953974254895166) (lf 113810124955783)) (node (lf 105015240155279) (lf 116558836432926) (lf 105015240155279) (lf 105015240155279)) (node (lf 106115624272048) (lf 7600923341861002149928) (lf 106115624272048) (lf 106115624272048)) (node (lf 1089999768121016514) (lf 6494001586253917896712) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 972878684850667656) (lf 3440973) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 33538930286629) (lf 109964048269376) (lf 33538930286629) (lf 33538930286629)) (node (lf 8560226109437932765320) (lf 927837185984856110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 6789203541226405904404) (lf 1925227) (lf 1925227))) (node (node (lf 127005338443943) (lf 3416479) (lf 127005338443943) (lf 127005338443943)) (node (lf 66524279021593) (lf 9150368770466037219352) (lf 66524279021593) (lf 66524279021593)) (node (lf 14027448521) (lf 9150449853951027707962) (lf 14027448521) (lf 14027448521)) (node (lf 1990771) (lf 8707718976887310499876) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134610055) (lf 2089087) (lf 97865125298226) (lf 10134610055)) (node (lf 33538124898341) (lf 107214866432052) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691372703) (lf 7379562407478526738462) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 1071979318270083114) (lf 1007643) (lf 1007643))) (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715618958) (lf 139649252048936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 125907840344261) (lf 7822203208151649861676) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 7674674271766769500168) (lf 16443613413) (lf 16443613413))) (node (node (lf 1261716) (lf 3408215) (lf 1261716) (lf 1261716)) (node (lf 34638441930803) (lf 136353133035596) (lf 34638441930803) (lf 34638441930803)) (node (lf 44535388921925) (lf 7822320302841473335342) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639370194860933164) (lf 6789149506826970382372) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 57727112241189) (lf 13087604776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1116998273120780440) (lf 7379535382582227583000) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 102762089264516544363790356) (lf 9150512907644345892928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 7010564480006927826982) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 548875) (lf 17114783927) (lf 9002803834970951778346) (lf 548875)) (node (lf 128104447402149) (lf 13826023502) (lf 128104447402149) (lf 128104447402149)) (node (lf 138001260109995) (lf 756691602306826270) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777863) (lf 122604674351112) (lf 1777863) (lf 1777863))) (node (node (lf 900812294652502150) (lf 3187075) (lf 1098979472739041336) (lf 900812294652502150)) (node (lf 34637904994347) (lf 1117015865977405536) (lf 34637904994347) (lf 34637904994347)) (node (lf 9371806279240076607646) (lf 783718697629237288) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827023) (lf 122608297689148) (lf 1827023) (lf 1827023))) (node (node (lf 3691175943) (lf 3178809) (lf 3691175943) (lf 3691175943)) (node (lf 12953460909) (lf 123156980039726) (lf 12953460909) (lf 12953460909)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 6493992582353198022670) (lf 16040911015) (lf 16040911015))) (node (node (lf 352291) (lf 3260777) (lf 352291) (lf 352291)) (node (lf 100617327796375) (lf 9371657641756916432920) (lf 100617327796375) (lf 100617327796375)) (node (lf 100949364644900102929465414) (lf 1008918473160097844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 8560081973902582349860) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483101701) (lf 136905775456441) (lf 93467078787114) (lf 2483101701)) (node (lf 128105521160329) (lf 1008913529116033048) (lf 128105521160329) (lf 128105521160329)) (node (lf 35738356244535) (lf 783713200071098398) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 122606552842276) (lf 8120901717) (lf 8120901717))) (node (node (lf 1417349) (lf 3375385) (lf 1062977062656868412) (lf 1417349)) (node (lf 61027123585063) (lf 136349643374616) (lf 61027123585063) (lf 61027123585063)) (node (lf 70922862567473) (lf 6863008542915004121128) (lf 70922862567473) (lf 70922862567473)) (node (lf 942187) (lf 666607515668217864) (lf 942187) (lf 942187))) (node (node (lf 3825410057) (lf 3195205) (lf 3825410057) (lf 3825410057)) (node (lf 133053390676114) (lf 116560447045686) (lf 133053390676114) (lf 133053390676114)) (node (lf 128106595147913) (lf 8265069181109560524844) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 6567779561946705330196) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1026915284316102788) (lf 3277173) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 31339772715033) (lf 7084324427007554584600) (lf 31339772715033) (lf 31339772715033)) (node (lf 8781650092016033906830) (lf 8265060179407863906358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040927409) (lf 8781478931584518651940) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 1006706695) (lf 2056379) (lf 1071953475719888944) (lf 1006706695)) (node (lf 129205167038635) (lf 878301994438541356) (lf 129205167038635) (lf 129205167038635)) (node (lf 34638307647519) (lf 7084369466302363254814) (lf 34638307647519) (lf 34638307647519)) (node (lf 14564270233) (lf 1004399485335765034) (lf 14564270233) (lf 14564270233))) (node (node (lf 927837190347636870) (lf 3309861) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 96218744414351) (lf 94569274638376) (lf 96218744414351) (lf 96218744414351)) (node (lf 581699) (lf 9371810772940340330536) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 8781397851398063046664) (lf 7047258181) (lf 7047258181))) (node (node (lf 3959644179) (lf 3440975) (lf 3959644179) (lf 3959644179)) (node (lf 64325255864357) (lf 123158187999296) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663051) (lf 6863008546213539004462) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9002812830075578630164) (lf 16040960235) (lf 16040960235))) (node (node (lf 127005875364007) (lf 3441023) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115288719529) (lf 954846689523826712) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101206729) (lf 9150503897146556252218) (lf 15101206729) (lf 15101206729)) (node (lf 16846332147) (lf 8707908128071660404772) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13356032135) (lf 115457138711704186097745982) (lf 9002866889763781591090) (lf 13356032135)) (node (lf 59926672416805) (lf 123158389325876) (lf 59926672416805) (lf 59926672416805)) (node (lf 140200686117023) (lf 9371810767442782191646) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 1004403883784994864) (lf 1826971) (lf 1826971))) (node (node (lf 10182981059645083369476) (lf 3178801) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737416622125) (lf 102266124582956) (lf 35737416622125) (lf 35737416622125)) (node (lf 117111747289221) (lf 819749693805723692) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 936823494652952584) (lf 16443547813) (lf 16443547813))) (node (node (lf 105014032031887) (lf 3359067) (lf 105014032031887) (lf 105014032031887)) (node (lf 30239992635415) (lf 136353267253326) (lf 30239992635415) (lf 30239992635415)) (node (lf 12249124504285802504266) (lf 8265096203806836424750) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941739) (lf 8781397866791225835556) (lf 1941739) (lf 1941739))) (node (node (lf 31338833174537) (lf 11677491246) (lf 31338833174537) (lf 31338833174537)) (node (lf 1531963) (lf 9371783742546483036184) (lf 1531963) (lf 1531963)) (node (lf 134704738771093) (lf 8265096218100487585864) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 855775192826740774) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1138821) (lf 70926621139049) (lf 7674647268860702900266) (lf 1138821)) (node (lf 101716168335497) (lf 16643981379) (lf 101716168335497) (lf 101716168335497)) (node (lf 1126004372998013082) (lf 9371702681051725103134) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023635) (lf 1004407180038225934) (lf 2023635) (lf 2023635))) (node (node (lf 1171595) (lf 3318163) (lf 1062953972912341052) (lf 1171595)) (node (lf 26941189316623) (lf 92369177608216) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362592317) (lf 7379481348182792060968) (lf 4362592317) (lf 4362592317)) (node (lf 8657838161) (lf 129757338239036) (lf 8657838161) (lf 8657838161))) (node (node (lf 12282175639) (lf 3391803) (lf 12282175639) (lf 12282175639)) (node (lf 32439284441139) (lf 12482723892) (lf 32439284441139) (lf 32439284441139)) (node (lf 57729796874309) (lf 9150422824656682041388) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 765690006005432334) (lf 1908841) (lf 1908841))) (node (node (lf 29139809902597) (lf 3195245) (lf 29139809902597) (lf 29139809902597)) (node (lf 9076653869361651925142) (lf 6862945483724127797272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 100949364644899552838074382) (lf 1144030862041055284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718415) (lf 6789203550022498926628) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 4630814725) (lf 1121531563521933528) (lf 1062942979138617386) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 107212987334686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356211759) (lf 7379481342685233922078) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288921) (lf 1004417077119418404) (lf 6510288921) (lf 6510288921))) (node (node (lf 112161729888388) (lf 3522841) (lf 1071986461069115452) (lf 112161729888388)) (node (lf 91277957943850287122137102) (lf 95668115193886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8657575993) (lf 9371765736944066543656) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 6272631650169745866760) (lf 1990885) (lf 1990885))) (node (node (lf 101715094446217) (lf 3162439) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579221) (lf 105565599039546) (lf 31339638579221) (lf 31339638579221)) (node (lf 119310502109321) (lf 9150539918246993887276) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241449) (lf 7674584206371291693076) (lf 15638241449) (lf 15638241449))) (node (node (lf 30239724216359) (lf 3408249) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737953542169) (lf 7822194189957278826520) (lf 35737953542169) (lf 35737953542169)) (node (lf 53331750412361) (lf 8265096208204882935862) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906513073) (lf 882795691481989156) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 2617368583) (lf 16846315707) (lf 828760191998033970) (lf 2617368583)) (node (lf 1053944579064430763) (lf 1008900880973979692) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 96111964126363120197550110) (lf 8264961087021922041886) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 761931) (lf 122606955495466) (lf 761931) (lf 761931))) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 131403384971407) (lf 102265856147496) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663171) (lf 8265096200508301541416) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 8707628889501600137224) (lf 7315693605) (lf 7315693605))) (node (node (lf 1269899) (lf 3293521) (lf 1269899) (lf 1269899)) (node (lf 64325524299797) (lf 113263120072776) (lf 64325524299797) (lf 64325524299797)) (node (lf 5302214667) (lf 9150404811357684154414) (lf 5302214667) (lf 5302214667)) (node (lf 16846282987) (lf 855765297222090772) (lf 16846282987) (lf 16846282987))) (node (node (lf 1035927981531660455) (lf 3309953) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 136901614297257) (lf 6863008534118911098904) (lf 136901614297257) (lf 136901614297257)) (node (lf 680003) (lf 7527172407557188288576) (lf 680003) (lf 680003)) (node (lf 9224480056519836713138) (lf 1062939680603734052) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 9740061028098481635332) (lf 140204310388927) (lf 882806686598266936) (lf 9740061028098481635332)) (node (lf 11879686315) (lf 1008913531397734458) (lf 11879686315) (lf 11879686315)) (node (lf 105015911243935) (lf 8265060166213724373022) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056395) (lf 1004407182319927344) (lf 2056395) (lf 2056395))) (node (node (lf 14295408787) (lf 3162419) (lf 14295408787) (lf 14295408787)) (node (lf 11215908654132681343016) (lf 113261241024556) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8412670170696942895236) (lf 918828887084269612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1098953083654209544) (lf 7986815079) (lf 7986815079))) (node (node (lf 999903581552459918) (lf 3375457) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 93696104730989123407855638) (lf 139652204838996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 130305886871749) (lf 837769590141796404) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 765702100633337892) (lf 15906676941) (lf 15906676941))) (node (node (lf 26940786647049) (lf 12214362166) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638576115755) (lf 9371846792941266337816) (lf 34638576115755) (lf 34638576115755)) (node (lf 1098997070630109332) (lf 9371954912317672259668) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 1062940778772791334) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204359) (lf 70926621024313) (lf 8707691958588081111082) (lf 1204359)) (node (lf 97318121808009) (lf 878288798956634136) (lf 97318121808009) (lf 97318121808009)) (node (lf 33539064504365) (lf 7084324430306089467934) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826967) (lf 1004393987374891044) (lf 1826967) (lf 1826967))) (node (node (lf 10403045515) (lf 3547567) (lf 1044942872669356092) (lf 10403045515)) (node (lf 61026184060943) (lf 100065759117336) (lf 61026184060943) (lf 61026184060943)) (node (lf 70922862583865) (lf 837761893560385576) (lf 70922862583865) (lf 70922862583865)) (node (lf 15101313240) (lf 14966325308) (lf 15101313240) (lf 15101313240))) (node (node (lf 12282224791) (lf 3162431) (lf 12282224791) (lf 12282224791)) (node (lf 92487031319406406334308386) (lf 13825065012) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 57729796874249) (lf 7822320301741961707564) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 855761998687207438) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 88255274378863047984037892) (lf 3162479) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1515577) (lf 7600815246673852039192) (lf 1515577) (lf 1515577)) (node (lf 131405666967695) (lf 7084387493895012302902) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452463) (lf 8707664933691781955620) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13221568645) (lf 1121531562716496056) (lf 7010591507102250238000) (lf 13221568645)) (node (lf 32438747504683) (lf 900827138461597726) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823350956079) (lf 9371729702649489375262) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272277) (lf 122606553399332) (lf 15101272277) (lf 15101272277))) (node (node (lf 9961448981879698046982) (lf 3473695) (lf 882809989159747646) (lf 9961448981879698046982)) (node (lf 131403519221931) (lf 105563719991326) (lf 131403519221931) (lf 131403519221931)) (node (lf 106115624272048) (lf 8264979106917989695528) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547))) (node (node (lf 828746454143238280) (lf 3424585) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 64325524299827) (lf 116560715481146) (lf 64325524299827) (lf 64325524299827)) (node (lf 128107132035209) (lf 9372062976718496792620) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016041) (lf 6567806583544469602324) (lf 16712016041) (lf 16712016041))) (node (node (lf 88859811120682653817520134) (lf 3506553) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 66524279119897) (lf 783709901536215064) (lf 66524279119897) (lf 66524279119897)) (node (lf 1513262256791060552) (lf 9371954895824997842998) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1071986469257216176) (lf 1071946878650122276) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 9597689991) (lf 2048244) (lf 855781789896507442) (lf 9597689991)) (node (lf 1417261) (lf 107214061076526) (lf 1417261) (lf 1417261)) (node (lf 106115691405487) (lf 7527109338470707314718) (lf 106115691405487) (lf 106115691405487)) (node (lf 680011) (lf 950373881993625642) (lf 680011) (lf 680011))) (node (node (lf 12013723795) (lf 3162411) (lf 12013723795) (lf 12013723795)) (node (lf 131404458745999) (lf 113260972589096) (lf 131404458745999) (lf 131404458745999)) (node (lf 97926681079912863791333380) (lf 6862972516317008347180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 801715504489578504) (lf 15906709733) (lf 15906709733))) (node (node (lf 12550660251) (lf 3473749) (lf 12550660251) (lf 12550660251)) (node (lf 93091568025198314593337364) (lf 139651399532616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893197963) (lf 9371783754641110941742) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 855765301651292180) (lf 15772246187) (lf 15772246187))) (node (node (lf 1384489) (lf 13087473688) (lf 1384489) (lf 1384489)) (node (lf 136902151184537) (lf 7822239225953552613400) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728659) (lf 8265060184905422045248) (lf 1728659) (lf 1728659)) (node (lf 13724918087124272316468) (lf 7674611237864660615206) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 9740205152083657170948) (lf 1148553160883421374) (lf 1098979471933276216) (lf 9740205152083657170948)) (node (lf 15906218155) (lf 1144021520621748288) (lf 15906218155) (lf 15906218155)) (node (lf 140200551833775) (lf 8265096195010743402526) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321749) (lf 122607358705712) (lf 6510321749) (lf 6510321749))) (node (node (lf 14295408773) (lf 3391797) (lf 14295408773) (lf 14295408773)) (node (lf 1369129474381414440) (lf 139649520484396) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 98531217785703672605851654) (lf 1116987273641361452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 882780302345797640) (lf 7986798631) (lf 7986798631))) (node (node (lf 6509813785) (lf 3490145) (lf 6509813785) (lf 6509813785)) (node (lf 101717107957911) (lf 6346391613663047041048) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432133) (lf 864793387331960884) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 8707628904894762926116) (lf 1957999) (lf 1957999))) (node (node (lf 57727112224777) (lf 12885426211) (lf 57727112224777) (lf 57727112224777)) (node (lf 94905178124558541550600218) (lf 7822347312344609701912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974937) (lf 950352988990685192) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 8560226090190170095654) (lf 8523800631) (lf 8523800631)))))))
set_option maxRecDepth 524288 in
private def p37066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b8475890f1219e26548d4888f11be46428e1c04b0de206c28e0c6ef095f010c0d841a9835209ec25751a191a6223c4ca8766895f46840d48ed52322237c44791b90fc63b6c2578eee8353010c0d48ee103661bbc783833f1ddd46fe47981bb237b225446b51b984be1f8c76d804303661bac8dc8f02a3770cdc19c8eb1222a3c1a8d0c1a91dc21f8c8dd91230416468477351bb85161f8c76d91a11dce082c7658299052e3c14756875b014246d613d8258a3430ccc7775115808e246e37781b28b4b135403585a50e1a14320d4c7e31db606a4758804701ba468486a81b30d6e1bac8678f03236a46e448d828b2352096488a80a11df60a6c75651b984e23bba48dc1df05ee23c4448891b084e3bba8dbc74b048546d60d48eb1008e46840d986b7219e1bbc78387e31db63bbc1a584951dce46c61bd8efaa343077c3f18edb04be468476a91b11dce082c891919111be223c4778eef095a0bda8d8c1a91d6246c486787d1235746ac78351b38ea21d4c33e51b1a3423b543f191a92322237c44788ef1dde097c8d7c1df0fc63b6c8d6c4a705ed464612f9190a3533b548d48edaa3570d2c77751a9a2460a3c1c68efaa34f3bec24d82f6a34306a475880dd04fa46848ae832f234b1f5443151a184fa3bbc0d3825f01ba011c0ef87e31db6100c207840d049609341278efb092a468436287d100523c1c026834b1dce082c1128ecb1e020a5437d81bd05ee468e46989c311dd46863f18edb1dde3bec24a886314c3433c77d80dd008e38247058a61233a467e26b867ca33b1b1c01481d30d8e00a440881210735298686780dd008e1f8c76d8e091c16082c1e7837f07020f547658101052a17bc53086270d8e142c01441a983523b5413d919ba2fa1bbc78383571ddd45b6197802304b506a63f18edb22da06a413291599e0645060219170835345641b2916d232a3c1c1a88ee7047a1f8c105912322fa1adc0d49141065a15948ccc023016d465e47782f8a32b1bbc3e881b300320cb28b6c23d0fc6097c8b68ee7041608948918f01050e3c0c3a586cb0486237c447899521e1464e46f888f095f246421384af1e11456611e81df0fc6456412f916d1dce082c1128ecb22463c0437d81bb11aa22444709191848646163a582871e0545b61a48eeea2b345648c28ee6a2b308f40ef87e31db6082c1128ecb22463c0437d81bb11aa2244470804303661bac781874b04ca090a3f1c28122b23b9c8b68eb10fc646161a89184a31f271447047e38fc646261049188a2cb082415c918f035e1acc35a9164a31f005400b81d9231b1aec12c518b8572095a8c4c281230f010c0d5431d81b20c728a2c2a11daa0a2c15782ad2289461678391838dde45f28c0c423048245d448c517fa1b203b23f1c7e31e0e1bbc140917d808606ca3f1cecb05021f8c780917b844245da5d7c4a9175d1f8e14091591dce207436681f10df61f8c38e510989a6012c37884f4935b134c02586f109ed1f8e14091591dce2074366916d1d62262c44889ad0fc6178c88451798eaa096a884cefd115b012c8844897912e22b28bbc6e5035945d64e188dea2db0a04023916d22e73c0c8b8c6eb036545be46a89c511f145b6023828103661bbc8b4516b8c8a051a8b4c76310c9459e0058320a2cb076400e8258a2c7193c2a551618c8217da8afc9b3126145763e8832ea2b3010c8ac515b857609528acc21d0355455e02586f1035d4556204867ca2a726648a8c9b31195453e3af80a704b5453637787d1065e00640d9514b81ba0cba8a4c8e30e9a22544c386b0a28f0a5c14c91459d5a3c1405091438eb609628a0c6c90dd63c0c3a58243227f1da489ec8df1386265289dc3290656006435b81b28d3b18fc34e48bd831e015c15181bc9173272c45c40d38c1222f44dd896881a3034400e80d2a2733af477783531d6144de1e183ad078a2e5289ac3b1078e2f62899ceef1e1212ac773513182aa05641974eaf86aa0d64757512f80a61bec0de512d955e2a743ee8aaaa25737745fa83b71b1944a6306860b02ae26f6053867c924f02843aa825c913b26e44dd8926913726f44df889b113a250445a8525224f1814098512593522502891cecb1db60a3476a512183da078475f511f8d1a4476324869ea237054c0b951198d1e43f288bc5350a4e189a88ac403065e1b0412b51138eba0962888c419221f216442b86c6a1db43b40bd910d82ba00a22a6c6fb037d151e2a6860f0a8d442e26985f10dda13e2884c6f103651d663ac87570cf9441e3278144a20b05540ab8028a207193c0a3510192f21c964e3895a8e471c9435287228adb15442b650ff909e092c20b50fd8a0216b287dc85510f943e64278862a1ef15642c250f58eb60972879c3d90ca2051a4a9c8c11302274a0a4c25504b205643ae875f0cf904fe0a48613027d104e49789c512a51046209867b082143c63a58766a1df1bd43a68788a1db04640ad817aa1d70b740ee47738ee61df436350e982be05d2873c3a1085e439618b8376a1c70c5c20d835ea1c318f41d98824a1bf2d445bc865583022b2a2fdc5d50bf619542f450dd82a605d286dd0dd21b636a41d28d86a1bb2fc45f183a117a5436e1db83ab1af94366758812b1dcd435e04c809d0cf9435635a90d3808e06ca868c18f05520fcc12150cf81ba0cb2866c18b033d) (ReplayFast.packedGroup 6 0x22463a5915880171efc3f191231d963b540c789b103be3b9c11c86e50016225477083690376235444888e122fa1efc76a818f238a464289dd13b19e522568d38894a35b063c46988df037a0024122513b99ba119422f913aa34f26c400587e31dce1efc8918ecb1daa063c0ef91ad06ca06ec469888f11de26c43df87e3224646e40ef91a6a35b1f8c3df9123235a1f8c77387bf224647c28d3cedb09660bda005c7e31dce1efc8918ecb1db62254005836506d23b848d688df111e23bc8d384a71ddd46b63df8ed5031e46441f7832b0fa20a1c43251a793621efc3f191232372077c8b9c2f71db5002e4d88ecb0fc63b9c3df91231daa063c8dc81df1db6002c00481b911a6223c77788ef2359002e4d88ecb0dfa3c143558ee70f7e1f8c8918ed5031e46e40ef8edb048a237c470888f112223bc46a81b9009a015c75691a700161efc3f1912303523b6c16f8d410966351423380ca912b010c8b9400ba35e22540058ee12362008c00b87bf0fc6448c7658ed5031e26c40ef82251e0206cc37d86b703760d9419651afa362005c8b9c7e3136208e437281b2a2cf3c1416f8eac912b46c404980170f7e1f8c8918ed5031e46e444a400ba362024c00b87bf0fc6448c76a818f2372002c44ac8d511222384122874b22e5002e0499167236246bc00b87bf0fc6448c7658ed5031e46e44d881df03523b6c0dd81bd117a0d941b6800b1d5a3bec06082df1e0a1d3412288df11c2238c4478891112a23bc4d088fb05ee1e1c248886709120fbc19187c903661bbc78351678f7e1f8c8918ecb1daa063c8dc89b103be06a435586ad0df6091478088e111c6089444888951dce235447d836922ce06e28fac9cb136946c604987bf0fc6448c7658ed5031e46e44d881df23620a1c781874b012e091475691eb91c646f445e51b19362077c3df87e322463b540c791b901261aac12288df111e23bc76d8eef1d961bec7808225235a3b9a8d7ceef23ea46bc77391eb00461efc3f191231daa063c8fc919107de0fcc8d88328a3f33b2c4d891af1dce089478086fb0f7e3b540ef88e11122235445e80971d5947d63df87e322463b540d48ee11dde0fd46a1816323e7213c20c51af8f7e1f8c8918ecb1daa06a476d91af1dc20da46a08eef07ea129c6a18d4508ba10428d7c9b100461efc3f191231d963b540c781df1db647cc77784a723ea0ca41b281bb11a6223c47791aea3ef1d3478251f59dde024c3df87e322463b540c791b903520fbc8c051f381261efc3f191231daa063c8dc86ab048a47c646f888f11de3bbc8d7d1b9235e26c28f5c7bf0fc6448c8f5488d911a004a8f5d1b9035233728a3c29d05ed1efe13d87bf22831b948be47bf8f7e45044d887e304720b443e147bf84f626c43f191471d96083c04d82590eaa1d6c3df51d3851647a402b8efb23d606f28a0c27b23e21d6c8e99140a3e326c411287e322820fbc13d87bf0dd61d540d9801704b546d63e88f06a28326c48da82250fc6450413e87bea28326c411287e3236a45043df51b593620894780820b1d961bec0c691b903be06a43f18edb236a3ab402b8297037a234c447891923e20b5477d8eef092a10928dac75b01420b5c8da51f184f6451e8dc81a90fc63b6c8a38cdca3df05c406551ed831a0a2c0dd81bd06da015c77d82d31d5947ae37e82d51e0947a6145818d06d606ec0dc86fd00ae3c1416b8eaca3cf1d7433e51e5936626628f1c25f22f947862f085e31dfa477e26991dd8b0613e28ecc4cd0db2178c27145778aee19f24d8c04323b123de4e188f6916f0fcc211489f913e22da3f0c7e101de225c4d851cf8fc215948e751db8dca06c28ecc7e303621b9437587c4a3af0b6c77d51d591be223c48c8422a39f17842f184f91df9473626984f8a37f1d9c17b91bba1aa265a8cdc06903b143564e288f094c33c1475686d3814243d2257c7091e010c6637781ac83530c64257831914c206a437786d31e0e3b5477783f506963b848e68ee6863329840d483ef237e0c6477391bb1dc245347838351239d0c668df91831e0e0c648cd8ee08633089478086cd04163b2c37d91bf03be29840d487e306320c5c1a28eb1008e06cc37586f11e063bf426690d51daa448c3a581bb0d6223544e28984a1ab435453081a923a70fbc8e8c09b04b5466e8df8a6103520fbc8cd91cf9d62011c06e81b30d6e0cba8e6c3ef07e63bec1bd832b06521f4406e8f0706ae3ac28e5ceb123933c1c8e3c0dd22b946fe8e38ee104be46fc77751c794c209ec0d48ed5238b0fd4777476d8eda226644c899ca37f29840d4841b03be0fbc3f18edb238a0374758835706923c1c77387d1041608941958ecb1e020d941bd91bea38b29840d4841b03be0fbc3f18edb22ba0ca4783836506963b9c105822506f63b2c78091bf9df61bec14a91bf05ed46ae4e188d294c31f8c76d818d031e06447658ed51dc247141058ee72356069c77783490696129c7588f0701ba45743e8824d049e092c201840f081a29828d5c18d1d9647141058ee723363ac402381b30dde46aa8e2c18f1daa1b4e13d9186835306a4369919384be461a369c1a90fc63b6c36986eb035a06c413e8019008e3bbc76a8eb106ae0cf47838ee10fa20cb48d4919323211b4e0d484af03524704783918704f63b5478186d30fc61adc777833f06ae)) (q (ReplayFast.packedGroup 6 0x26c3aa90eaa3cf015c0e051e185420fcc12182410d5600240e044f98046382470591e109f23b528f0c27721d6453c8f344f98bc63bf40058ebd03161b6c01981a3119626cc4cc84f90dd243c478144f98bc63bf42f080270032002c75e86db09f247842b28f0323e31d2c3b551598e0a1b1a875c27704b530be2828028906b1f1c0058ebd03161b6c01981a3119a26944d787de852b13342f184e0801f3b6c0058ebd001e078476581df06fa07e4780870903b601b4037801f1c12382c19686b70fa6189c41a83e90c9e1d12007cedb052a0df400783ef185e0a2c8f88ed522b247f48758eeea3fb002c75e86bd0e1e1c247828f010da248028acc3ef00d2456475651f19db60a540078c2f051647fa617c3ef06fa002c75e8c2f23e207540ee82190e1e3c0478286d124023b542018eef1df609b414e91fca403002c75e818b04c20a4c3a6824311c626cc465819f0066433c75851f186fa007c1964c9f812a327a617c3ef06fa382c35e81dd00da01a475691591daa100c20681c91df605ec14d816b185d45660058ebd03160a4413080950482238c4d988cb23e1003e14a837d001e480435e915903b948061be832aa3bb219c24351d78d761b040ee801f0661003e14a837d23ae456400751d7852a0df435e832a801f3b6c14a837d181e002c75e818b1c16076c10c8f010da2480476a826106560ca43e387d101c2037c06e8f071d6200cc1ac819b118e23244e189c511be260c478800f1e0a0b6c16e8efb02f63ab404a8c9f05ee10cc2178c40801f1d3437a800ea1d7002c75e826106fa477446389c311be475c04a8ead21d60b64901cf051df643463a690d0a4033b6c14a837d181e47fe0058ebd059a3bec777826d23fb477424a91fb9192435417b51d780163af4136818b048a327c3a683f323ae3c12607c28b181e46be00e802303ba1af41984c0f8516303c0ee801f00d20cc475686c1052246ba607c28b0d761c3c12e8f0505263b5214acedb1d96303c145829722460a6414a8ead1e0a3bec05091f98eb6100c12e4c0f9db6303c4e188c723e33bbc8eec00b1d7a062c13691851e0e1f446bf91dd1e061b5c0ce819f227200ac01b90cf01ba3bf437685f1020243cc3f851dd8fa235fc0058ebd0316382470586e723aa066c0cf91390dba1b448678efd1e020e0426980490be2445c27b51d58dce002c75e802b006e00cc77e8eb109a617c48ee518583161b6c1aa819c981f3b2c76d9185181d473e7818f0523731d243b3518591a6002c75e818b06ca46141bd81b90d4a3bec00091a9033e23244e288f11dde125417b51a9801646c475e4c0f9d963b6c0058ebd181e0ca419687d11e0e46c40058ebd0db60fbc0c591a91daa100c77d8eef092a0d548d3819ca353237c469824304821aac00481bc981f237c76d800b1d7a062c0118019004e035c07080dd1d6200cc60791a906561adc36087c70faa1f4478386db06b2068446588cd136626944cc88ab135e46e40058ebd06b21b6c8ea8f03239e1daa8eac00b1d7a0d640198e091c1603bc2f085e31dfa15dc27c51b980163af412f826104b63b528d4c00b1d7a46a48d8c26d1ddd46a61f7800b1d7a3ac4019818b04863b542018efb1dde44e424a91a70335303e0058ebd01ba3ac401988df11a63b2c76d818b0d4e1aac0dd81bd0012015c7568c0f07de327c76a84031df63bbc89c826d092a06848d3c8cb1366464648e8422993f062c1308240981f1a9c3a3800b1d7a0374758803301be03840118edb0316382c19587d50fa61f4478383590342232c4d9891d23223c0c8d48235191e327c8d38ed50e9a3c1416f8efb088a05d460751918e8e1d2c8c891af84ba3b528d4c00b1d7a0d643a391a904ba3b543a687a71e0946a60058ebd0066062c35381a1119626cc48e87471c16469c76a874d04c23c1412082df1df61114223887b02ea312a8d3c2d304b63bec12f8eef092a10aa8c8c74b0e923b5416b8f04a30b002c75e818b06ca0df476581e10375456600f83289aff0dfc06f832c93631b8c1f283ed06fe0e0409d8895a22e189c383874491231904313484180de076a3f1c7130c4d1efe024910a8393002c75e8eef22720cec1aa8ee11e0e0df40d2c7d1219d002e3f18edb1362002c1058ee71dde129c0d28841041e3c043df8ed52372077c1438f030e961b2c8df41a98fa20caa0d2c7bf1daa1f8c44a91a91dc2471444887bf1daa1f8c76d828f1df626c4005889503920a44756828b035206946bf84672277025c06541a5912226c400588950392072c3f187bf23523b5476d82911d5a0a3c77d8841034a069c0d4845d14d2025c8ac911091231f8c76d89b10016082c2598ee690831efc76a8891227520e641c8611108144ee89d8eee801f091400786b0a2e723cc4c6c9b31319225600587bf1daa1f8c44a8eda82c7058c8acc161005144ee3f18edb1362002c1058ee7094e1efc76a91b9035233cc89d8ee107ea33c4208845d08be225466e513b8fc63b6c4d8800b04163b9c25387bf1daa063c8dc81a922763bec14783f323aa090a89dc00b0f7e3b548dc81a90fc63b6c89d838d112b0a4c1488f051d5a223e387806921d5002e3f18edb1dde12b44d881df23721efc76a8ecb0fc6448c00582251e021bec44a91ad111e23bc8b948958f7e3b543a58f030dd645f43df91851da9) (q (ReplayFast.packedGroup 6 0x3c1c8ea8f02884b003c773800b1d7a078c45b8f0904be003c773800b1d7a062c7779133068e0a1478186d7033a232446589c51366244448e842507de0f2a45bcf09116e0d940078ee700163af40f1825f096e24641d290d913620fbc7778ce9227306947834ce9a34e46124d8c0dd0651246677384b700163af40f1830d173122de185800f1dce002c75e8eef068e078c56943cb801e3b9c1e583c91036472486c4895812a0a8c1224577854a15da06bc0d701ba13e22bbc6fd235913e60058ebd1d6200cc773834722fd109e160838d03ad10360ee838d1df6124c45b437f80de0762077c18b03c60abc0dd40ed80163af415c82bb1d963bec0f191e8801f003c077837f081a13e41bd80ed09223bbc1be8ecb06ca0fbc213845984ee3b52213cefb00163af40c591e113862464213437f881a382c27c837b01da0dfc00780ef21d23c241e884911dde0df47658efb06ca0fbc8a285771daa225491288e1138a248422b845902d621a475682cb1e0922565d48c1902fe1a84674457789f20df4765837b1df645142068e0b01da0dfc00790e91e120e04207887b112a05ac75682bd093233b43ad8576912b306461682bf0aef21a478244998142483a206c00f01de3bbc0058ebd04be09cc1338f031daa026c3aa830904b103be77784f906fa3b2c1bd8efb01da0c9c1c0837f06ca003c0058ebd081a15dc76a80ef04be09cc781809b0eaa096415f84988853270c46381a081df002c89c8eef07de10a40058ebd1d6200cc89c818b1c12382c077457780163af4758803322723bbc0c58e091c16099c8f089c3118e03be0d188950db63c040778f06881b003c90e8285243a3bbc076800b1d7a382470592231dfa103476a82671c16382400780ed243a488c77e840d1daa13e41be8ecb06f63bec8a28eef06ca0fbc0058ebd031647844e188c70aee48a444a86db1e023c1c11589b08aef002c75e818b000609044708583138a2484904440d8092103420785772216217a914ceef00163af40c58e091c16068c0cf889506aa077c7808f07136320c44d85223a43a3bbc27c837d1d960dec77d8365001e002c75e818b006e488c76a82672452231c4e191e191a6237c8f05229912a489e3da8f00a44b002c75e8267031643441208f05012a0b2c7565223a43a03b47048e0b081a103c41a80412435487690e8f02a4431aac0e0521d89f203b41bd800f1dde487413b921f82b2213c20b521d80163af41398efb092e2bc290dc09b016d482602080b7012e3ab424b91b582d6115a077c6e101dd13e60058ebd09f23c0c8da82731ddd46d627c92092432002c75e91b500663ac48d290cea36b482490d91b51ddd486e0058ebd2412486478386db01da0fbc0c581a3119626cc48e921b1daa100c7778efb092e109290dc8cb1366266427c8f0300163af490492191e0e1b6c8785217a2ea231a27cc0ed242e056427c52198fa20cb290bd209242b1f5419644f99c12382c41a84f8926725d4499520f857a096227cc00f050a13e28dac00b1d7a0d548da832c89f3382470584f90eaa483c4de8258a41f03b47778403001e0ae415f84991d95445e8d588c689333c1477d800b1d7a382c3da8309060e3c0478490fb03ce12644348cce89f3002c75e8ed52402445c01580151daa03b41f784f9001d48360058ebd03160a2c16491f70485481e360832c89f3002c75e818b0f6a1eac7808f05112a1d3446389c311be090c14582a509f122560058ebd0da2062c44a5117816e382470590d6912b068c0cf81c90fc120d62bd867c8853232c4d9891d08511f860f38eca89f33b2c10881d481df08ac418889481db481c007800b1d7a03b424884bd1df63bbc41a8f0109f20df476580ef1e0e0d543f040ef8fa2457489880ee8fc310ac906891889f3002c75e832b06521f1c3e880d701c203747838eb122721b6c01984f90fc120d678492070016445c19583290fa203747838eb12272206441a511780163af4368800f01da3bbc25e8efb240e062c1b2837d1d961bec0f3920f118e270c46988df222e06fc8f080571daa0284756520f80163af40c5819d241e067a88bc00b1d7a062c46988df0376478414582af1daa43d478240eda40e002c75e818b01da0d941bd837d1df63b2c88b920f242a3c0436886fb03ce067c46389c311a606fc0dd805705160a841578ead1daa1b4c782521581da0e041bf800f1c12382c11592151e0e1f448ae88310dc2037444ac7f107da191444a85f4a42b445c0058ebd06aa3bba907c00b1d7a00cc75880dd22ba3bbc1aa8f06a22f03b41be8ecb06f63bec1c0837f06ca481c007800b1d7a062c7048e0b24120cbc8ae86b70d8a1f5478386db241e068c0ce802b006e00cc0f38efd1d623c0488b816509ea484e2bc867ca41f1b040058ebd0316231c4e188d3241e3c0437d81e70a9a06ec02b828b05423ab476a921181420972907c8c7241b270c4cf87af0f6a3c147818f090dfa1d24157920b90d21e1a904c0e101df03740b340eda40e003c0058ebd03160cac19486b70d8a1f4400c80d701ba3c1c75886db00660d640d188c9119a27144d2898b115603bc07685e10bc6049477e83e707c613dc40a81df045608442878f011d961bec3905207801e48160058ebd23fa3b54900c2671ddd47f6777800b1d7a09cc8fe51ff84ce09cc76a91fd9e06) (ReplayFast.packedGroup 6 0x1c24899442991e20bda203c00f1dce002c75e800d1db607d44884405801e3b9c0058ebd001a3b6c0fa8347116d0f2e1f78403001e3b9c0058ebd1dde0d1c0068edb1daa098425381f5234e22da076c75504ad0036006920501da3bba123c09b22b5090616491f700163af40c5828b058e091404a8eac81db003c22c800d09f222dc46589b3123a3b9c254842a801b1164076800d001e3b9c0058ebd03160fbc2018ed51dde0d1c13388b7118e232c4e189b311be266490682411e061b5c3a582470126025475684290aca1daa120c0ed08063b540058ebd1dde099c1f7800f1dce0d1c22c88b7118e270c46f920d080a101c006818b1c12382c41a83cb0482024c04a84291d591166076800f1dce002c75e81e303fa3b2c22c8f008797382c70480ed080e101441a84031daa0034007828b0796007404b8ead05560a8c7828ecb0e1e0e340ee43cb8516002c75e8eef04ce10a41e58eac88533b9c05b80150082032c23090d9027e2eba1e5c2ab22fd0e3e04d825881db0f2c1c7800b1d7a382470581591dde09cc1338f031daa103c41a838f001a003c773800b1d7a062c04d8eef016e0d1c139802b008a3c0c77e87550dba096415c80ed1d96234c0f18428871f003c773800b1d7a15dc1c7442385160ae49128ed4871f0f2c48788ab09220fbc77d800d001e3b9c0058ebd1c1605647778423123a26cc465891103c607f47658f01071e4614756817b02d6306a487c8ab079624840ef849107de243c48888cb13664644777490f801e3b9c005890f1d792486455800d124229221e6c125079929260078ee700163af44878c889243003c773800b1d7a078c0fe8ecb1e021c2418481d6922322dc777490f869a0d3c89c8eb09157002c75e8efb001a003c773849d19e615de1a38eee87973bec006800f1dce002c70584f90aee077c1e582371dde124c67488b7118e270c46983111a2229441f98ed501da462c12a8ce123ae007400b80a108920e3c8768c1e8797077c27c800d001e3b9c0058ebd042a3b2c1b59145121e3c2424f83ca8f8f1d6c12b45778aee3bec006800f1dce002c75e818b0f8e078c0fe88ab1d963c0476a91851d5a0a9c04a8eef092633a41f98bad04820ebc47089c5124246d23e3cefb001a1f1c76a8eef19d20fcc64547c7801a003c77387c701da1f7a3e3c00d229e15dc27c800f00163af446a89c5130a2e4c86c80dd238e0cbc78386c10f8e1f543e986db04ae29240058ebd0316382c15c82bd057e3b2c78285ab0dfa329c44086b10f0232b22bbc4f91df63bbc674857712223b5464688ab801a003c773800b1d7a078c0fe8ecb1e021c24455491199d2003c7738493001a002c75e818b1c12382c1f98c8b03c607f47658f010e12461475682a7012a090447089c5124224441b291b49223322c68181db0762007c037806d1a2e0cc432887d30c4d15de60c8eef19d2003c7738efb0926049427c800d03be0c1445b88c71192270c4e288d311be24441e4857706ca0dac76a8ecb07e6434466f8f05054e1c3c756913380d2077260cceef19d2003c7738efb092613e40068d1107e63b5460c81df191b22dc46388c91386271446989110aed30660078ee7092600346748d1107e63b540058ebd191a30640f182571d961aec4554ce9801647fc75e4c198926002c75e8c8d1a22078c1f98ecb05723b52487c18b121e244c4e189a511a623340dd81b90d4a00040d048ab8572095400e81d88fbf026c12a4577824a13e477d800d001e3b9c70580ed04aa095c00e80170046009405086c10eb60cc47568f0506ca045c15983c921da337c2198c1889f3003c773800b1d7a0d341a791ca88b30e3438482150582075a006c00d08b1109e40d87de81af1d342bb400d84be3bbc0078ee700163af41a380d71d96078c45b88c9138a2444006812509f20a947828f0900163af41a384ab079a207c21344f984be3bbc773800b1d7a0d1c0f188b7118e270c8c08577235a3c14257c6fb084f1ebc78040d7801e3b9c0058ebd1dde0d1c12f818b061a035c0fe8f010e1246142138ead1df602541538ce881af003c773800b1d7a0d1c006812504be22dc46388c91386271446f891101ae12bc16082c5240512be0058ebd031647240eb801f00d21af438783311d5a3c141f780950e9a0aac12444259e0a3ab4206c74d0556025412240d7801e3b9c0058ebd068e0d941c683c909263bea006c4251d9644cc03482c3095e09dc76a825f001e3b9c0058ebd1dde0d1c45b88cb136624742068069239212bc0078ee700163af41a388b7119a269445588c71386237c35e86bf03961c3c782874d01ae003c0058ebd03160cc41f7824701260034014804109f14726257800f1dce002c75e8347116e231c4e188df03b20754387838d240546161618709042a466a257c00f1dce002c75e81df03fa12bc0ec5133884a3b2c13b8ed51d5a44cc15382ab1df63c14387830d084d44ce13b8ed5012a097c0078ee700163af40c58eef068e44cc45b88c71386237c12291818e961d34781917f8f563c1245bc00b1d7a062c45b5133801e3b9c0058ebd1dde0d1c2128ecb04ee3b5412f818b03be07f47808709084e3bec674c49307e6460248cc0570546062c48c81bd0d4a1aac0ce9217112924660c588d311aa270c4e288c711c206743538894916f06748c2819b0dae)))) (q (q (ReplayFast.packedGroup 6 0x762002c00b1d7a001476d91b1000d00364c088b4800f001476d80071df6128400780051db6001c77d828b001a3b840058ebd0316035c75681991d960b741678f051daa1d3412188e1138a070647882fa83330db40f082f511e626cc0cc83ca81af003c0028edb000e3bec145800d1dc2002c75e8f0902d6035c47789c311be247c22d845710d20db47828ecb05a2327c76a40d7800a3b6c14582fa8023232c4d989990ecd003e0038efb001a0dac7704005800e3bec145800d1dc2002c75e818b001e3c1c1a186db0f9200441f783f71daa0af415c82bf1d5a3b2c782805706da1bf40e088d311aa270c4e288c711f20c8400291fd034500460068ee1001e3c1c3e4800b1d7a1b6c1a1828b0316072476a80d71d960b1416182411e0a3ab404a824911c626cc46588fb130e0c8c002801103461ac413486f5080d035e0e48ed5001a3b840078f070f92002c75e8343000e3bec145818b06da0c7c47e89a511b223942118ead05963c143a686fd01ad108e04a8057244209220e4c00d1dc2003c78387c900163af41a180071df60a2c0c582bd05720afc7568ecb1e0a0db402b86fd063e45bc0e0400f80163af400781c90dae1b44203d2271e05066635486a50316235c47d81bb03320c7a007c0071df60a2c0068ee100163af40c586ab04823b2c1b6800f1e0a0afc1658ed51d5a0fdc02b81c111aa271447092251ddd003e0068ee1000e3bec007836b87e23bba007c28b00163af40c582411d961aac0068ee1000e3bec1b6874d1daa0af47568057038223544e288f90d5e003a120c2b9058a47dc76a41c9800e3bec0068ee1039209041b2836d06ce3b2c77382c504223c1437a8f010612101a120c2411e0a0b142578eca84831ab40038efb05160034770800b1d7a062c37e8ecb05720b0c76a8ead07ee025412488e3136623ec007c00f063d07260e48f0306d60904782436b800e3bec145800d1dc2002c75e818b057e0b141658ed51d963ab4211836d00ae238c8de81c08483072478180071df60a2c0068ee100163af40c5836b138a23842118ed5057a0ae47568ecb00ae0db40e088d71366268c120442383160fdc13491b686d7001c77d828b134209069058f08839347543da8f011dde001c77d800d1dc2002c75e818b067607241338ed5057a0ae47568ecb00ae0db40f3854d222e06820e4c00d1dc2002c75e833b000e3bec1f8828b0316068c46389c311a6237c12184231daa3b2c15e836d23ce3ab206bc1c100120922003c00b1d7a035c76a9201000d035e06b800b1d7a0aec1668edb03c23b2a003c0d700163af40c580071366238c1208edb03c23b2c16d82d90849001e06b81df05160034770800b1d7a062c46588d7130e0dac0e482c1058e0b247658ead1e0a078c0f380570e9a1bf47738f01038212f41b28007080e3c1a003c18b06861f2400381a2880f20c41f241c986d623ec46580d700163af40c58edb03ea07847738ecb05b60b647828ead081a23a4491899d239e0034770800b1d7a062c0e48f0706861f240d18005080d07260058ebd031647540e481a286d723ec06b800d1dc2002c75e818b0d5206641b58eb101b2101e8e2832286d7002c75e86db1e0e1b5c78186dd1dfa01242c1910a81af0034770800b1d7a062c06b8ecb05820b3416d82d91db63b547828ead04c2103447189b311960daa06bc0d71ddd0f2e0c588cb11ae067c00081b881af0f2c76a800d1dc2002c75e833b04ce0f2c76a800b1d7a244448c88c71d5a270c16f80d71e09001e00386b087970034770800b1d7a0aec16a8edb1e0a1bf48f688d31386231c8d8800d1dc2002c75e836b9222003e19d8eee801b002c75e818b001e3b9c0068edb03ea0dac27c8577080e231c4e188d3084e3b2c1e584591df61d1c76a82d323a63ab23a3c4591df60f2c2138ecb06d613e42bb8407118e270c0078ee700163af40068edb03ea035c48c91668797003c773800b1d7a003476d81f5084e08c41e5912306d613e464743cb921e3ab42138ecb06d613e42bb8407118e270c4cf88d3001e3b9c0058ebd001a3b6c0fa818b0796028477d825d21ea1d1c78282990dfa22ac0dd878709220d948ee490f884e3b2c1b584f90aee101c46389c311a6003c773800b1d7a003476d81f503160a5c48c80571daa06f437e8f05013643d2213c36b09f215dc20388cd134a26bc46389c311be003476d800f1dce002c75e818b08b23bec1c68c0f123a475c8d7890f04ba3ab476a8095081a091478286a70d5e1c3c0ee801f06621f4478484271e0d247622c8efb06d613e42bb8407118e270c46f800b1d7a062c16682db05b2109476a490f80d210ac11d81d48aef00348d48eda88b3003c773800d1db6126c1b584f900163af40fa818b0aee0a2c22c8ed5116e3c0c36b826f05ee10140ce48b78eaa026c13f825a88b315dc145800f1dce003476d849b06d613e40058ebd03ea098422c4577801e3b9c0068edb09360dac27c800b1d7a07d41e58ed504c20a3c22c43cb801e3b9c0068edb09360f2c04d836b09f2003c773800b1d7a003476d81f50aed22ae1b584f9001e3b9c0058ebd001a3b6c0fa80a10aef095412f8459a3f6101a202d0d511910f2e1b5800d1db60a7414d8a6086d7003c773800b1d7a003476d83ef07963bec24d8eef068e09b48d3840481df0dac37e80ee8857) (ReplayFast.packedGroup 6 0x1a2443945978d0e165a2cac6870b29163e343858e8b271a1c2c941a1831606820cdc18b0335240e49589028cd326043344939930224e2009c9b30025228e4d988a292db27144b6492f938a24ba464c9c51191260e4e28996929326a44a449679376259a4bac9bb13711f2e4e387ca92d3271c4b44945938e251247fc9c711fd25ae4e5896a922b272c48a48eb939623aa491c92313b125ce49189a692e3248c4c94935924624d24abc97512ad23164ba88c4915325d445448a592ea2292489c9a512251ac64e186b089ff270c27f488d938622324b7c9c3133d1f2e4d587ca8d63260c358496d930a1ac2334c9730cd125ae4b7866892d325c4334460992d618224b3c9690c1124e64b68608926f259c30444ff926e13fa449c93909fd004e4498012a4731bec0dfc18d037d48de20182570d820954011832e9aff1f446bf523582a64766089817490e31a2443850e18fee43828dbc651236d43f62e390fca2c321248b0442787b2109a191c5d906451a7e348869ea23700d48ec440d831e103287dc69322353af634890fa89e3134c27844f789a613da3ebc5dd0fad038e2ef80e28d431a3435045f98bb217e22fac5d90be9158e26b856289e7134c27944f589a613d22d4c68f0b511a8e34686a28a1b135428645ab8d1e16aa2d3c68f0b4d16b634785ac8b5f1a3c2d748818d22220243cc69110f121f6348887c8017002c75e50f3822e43ca0bcc69302f105ce349817282eb1a4c0ba487b8d2221ea43fc69110fd450e4249142a46711a486c495b9012256a8b2c27522c948c6014869d0222050260cc83b107245144008c18a45f054c08f847d02f71a4c0bd50dd8d264372916c5030c4d48ae00f8100a45347b48a784f4a44f1934912c73d106d05de3498176a44738244125221807202222f9c5d90fde17ca90ec7ef0fce237a90bc8490481483e3b78cf2a41b18940a152098d1e1404313520586a20d647d352038a5e189a8f2c473023e0e5a498d1e51261480627e856d0a4615862b08944a3ff06dc7fd49419352180c4a08524a3fb0ec43fb8824a3f7170c2c251f78b6e46ba44ec89d097547d61e584baa3db213442586c6a3d319ec431493f937624fa8f3c6c7084a200441b51d78eea475a8f0c07515e5477623e83eaa3af1dbc36350fd8f3643f28eac5b31a4d474e42491cf890645828e5c829136a27264e58689139221b28e4c77910c947164238689088e1ffc43651b7900e0f6441f51b58fee20a2120c6930902090287ec693019243f22f3c5d50bcd46c6346869ea35f13f429245f78c8617da8d6c803107546a652988e0a34f213c8d34ce18bb233828d3c47922c1090e3488242a323081c762518b827e050408b83e4930f14044c351818c460502767d125116525864c089609d873c2c76181e71d9d252e4e5894aa2ff114489c516f900623848b3c83712b6115a8b0c69122c117de2ec85f6a2c31e6443e515b8c26189441d514f8ef221728a2c8050e4e20da2f9c4e90be5450e348880310f50dfe23d869106fd17de3f585f6a1d31a4c8745139836e0de288cc5c7223144ce4e888ed935223b2891cf071049447618484c0a2171f6443250ed8ab219f21cac0f500510e4e1c986250729436640788f8a1ab03ec868c1170c8a050a47cc69111f112be34984ae848711d41214f098b3e0342765c68d1d953c1e39289b69e0b0ee4781c7dd10493bf60a68ee69df717648b04ee786ee0ff4770c907122f271c48b4edb807202da482c9cb12093b563498ecb8c961a7a758c79d19e53ab604b80289c1747d44824e09908226d2688c4fd12cb272c4b2860899e7202440686c699d31a444bf846f0c4a21ea670c6450bed1a6e34685cf0c8e1a6a494c92b125132b64e8895193522542653c7f7074e439264fc69308f643a2356d10f0d59323e22e84be991b054c4694c8b8bba19f2356c471082a105c19386ac9913435c0144c1f900e20ea60cc7330d8e303e3b7884d10b92ebe349846121d1298633d885e94a30d547d2490993762422458c9bb1161292640289af90021b1a4cec84f10bd0f2e1e589c8930f1e5c2d3497f8d2211bc86e495d90a62144363495b8bba21443eb493d8556413a490c69110aa11ec440491f8bb217da48ec5d90be524664c0897e92231a4488e490f8d22120c3cc887e921b0474048c5050c4d023e04780150121115e399845691fb1e743cf86c691c3200c34887e50fd2212447048fb90061a4423788f9909221ea472c31720bd238643c88df8f161e4436348d98ca2050a46bc3a506ed234e3498467023e05d2213c651084d232e495890c9183193439e883e88b7116c4ad48b58eaa0962455c9771083272c4e447e3909e1f263bc88608e8f1a243ff843b10d91abe07d81668d5b094c36346a9839e0e7234ec0f901e600a22bbc5010a950d7e18b835e8ac3271c49e454d8ca20f7c22c44f993762572257c473023e43a222dc9c713991166089814288af200c34887270d8e214c3c58878884f045c0a144258fca1fa4363442393022302203c97f130226fa1e5c9cb12490dfe08990e886db158433e436b8d1a1a720cfc037033d0c8e32085f48643026c18fc2d12285092638987110c4d090e42a8241901e21ea0e4c71310810386070838b0333189c389837e81c3075c1f288050fc5035e36080e1065d003e35d800780c6)) (q (ReplayFast.packedGroup 6 0x4b9a9afc5130a3a4d7a9b1c5d5120e242c392800d0bf617ac098851312714d8611a804726a54d7e4b289b5104d4d76084817f194e320c9adc909139e47129acc17f18c12e36086810917191cee317863d18051c1e34185e88ca72134425866d0ce64bec39d91ed0ca61c1638387050c4d4d569aa85a8a6af19fc2f4435f883e0d7a9aac2df0b4d4d4e622886110ca212c927c6ef0fe14936341856f249a17a26dccdad1b72493c6d853338fea4cca9a8cc2b269f05fc5dd52fb8dc24bea9a6c88326854d260bf8a9ca51b010425e83db079e4c8c1ee8101003e008c0aa80db269219dc425884d109209742478173268e4a329a5c18f04c2067a839c26704da4042528d07326962944833534b867e0d0c7e150739fb241cc85e53478ef24d1a4e4c9c90d314a36432934b0fe21acc37786e10dda033c0ee82350b0a17049464c458dd631129a5c8650fe21bbc14480b6a6930f6c08083cf26464d22465c8cb12c5311614381b2979f2f3c0bf8c44a693177c4308155269620d40119348a6971a4c348848ea69321849a3c77b016d4d169948825136a21049a18c07238a2f7a9a1c67f25154d066018db726770424653524f8d06493a991c3db02b20104080802301ba4cec22f9322a67f18bc99ec7dd0d064a2a99dc3db0082040406e81592673213c20a533789b6179a99ac17f180d4cce3fb8b34a663488c436532f97be05fc62a4dbb8fea1fdc6dd532d82fe3162995c825080e1a62994c7f50fee2f92993c7f50fee36fa992caaf159605fc5bc5113882a444c2085323909e106498f8860a6431724350531f84fe22d2743ce3f1d3e0cec7435073867641ca98ec0410201258646589d492032584480531b8b9a1a8298cc447194d4c5e33d8166a62b463c47853138a02171c2a544eb810e0f5408b9102864713ac07f8322a62322643b4530f8f3221fa936c69b0b9a1de493687c8a61b1de487b530b87a64c2640388c0939327244bb49afa44e45144d753078ef21612982d1e1159d4c0e326873d0a854c0638481dca5ff005c04552fd88ca130260fc3d3183d4bee36f8864a5f31edc35148bf917e165297bc847089621b2977d2ef10c94476232911ca5eb0cdc1fe4d2b9a56220c69452f38f3617142d552f180c64882977c7b510714bb61968023003202da975d2e310922184373869102b2118c75e88f90e9e185c8cf8cf2a5d30c4426052e78a22209a972c7970b4d25b63fa8824912725b402c88928e771cc439d86c6a5c7212442f52e18dce1fc296fc6e725bb1d3c36352db8e8620fa129c253082d4b6696c8bb70c6e34d296cc6310c562ee296bc93511a14b5639f8838a5a71fdc1d38826a5a305740618172a59f143431352cd8bca4b2e926857090433c1c41052c98ffe4b1e4b389cea58b1bb427852c3a20a1aba960c11501194afe3bc92bd8eea13d295dc3a710494ae628085a6a56f045c0a347738ee647b442e4081810204540a052b590f24ace430920f8eea483a1b6c0f90ca24aa41f092a30fd2189430b861d100a051c21291ed01021a74882836ca56315444b552af808a13ca956c8490f914aae32883e1241a4a8a954c65107c23062953c0450dda13da952c4fd138d4a8e328873f07c220fa924c67f0c5616e426d9248a54303040628028a53f44140b350f78b8a43da94ec8492537200c43c52998de2473294bc11321f548c6312814692fb25444be479f822a48c23cec79f0f3a109294ac06304654a4e31085aea52312040ba528f8bb219f42fa80450af249a2946c05f0162022a945d1230bd14a260209268a50f04241d28130a50b011427a5283818e43ea940c097016d49fe4e6927d8e4a17a292dc5c724b549ee08f90faa4f3072c4088714a4ef00fc04547398e861ce427a527580be022a939c85510f522fe4a888be8123019c0485271a3da19f2937c621107d49b633b8585008a13da897c47d225d49ae332886aa4d3435c05b52678c12449429252658d8e15743c685a6a4c71d24365871f0ed249864c1898aa4bf2234463525d807202dc00e808a8b471d642d18562a36b0ecc8da525b8a0216a292cd14524af47b442f525589fa1642929c71d12da262a090c03f09e5046e090811aa20344042f25251995a163a927c4db0bce15ac926c94912bd492e4828ca6a41719fc3ee920aa493179c39289790d3119a633489d28ac318fc34f45218a4215842b55247823200a2922c17302be121a921c6ed09e9490678385e4a47f15642d346498c921a8a91ed0cd080a0bfa91dc15902cd482e34c91010bd14816423886ca2ff1b8c27a51358e82151a897c1c3073544863ec90e0a1c71e5c4ecc84910f1272e90e8878938f15442c749c5809213d24e1c6e309e126ee2808542937300ec01f85f4936704844d5c0650c4d046e08d8028935315ac2c7894b1285226e31d889a934f1ffc8bf49a58dea482a4cfc3a121c5265e1ab9204930f171c4c3419f8dba067a486c6931219264e36591b8848f09dc1234895831a22524c2c3c3226926060f59120863b064418e492b83e644ba0dcc18d037106f60c681bc837706340dd4245831e091226fc4cd09bd138626684e089c7133427145eb8baa17aa0cec18b0339068e0c581a28b231a1c2c845e98baa17a22f2c5d50bc91a66342869890db1a24436416d8d1605b2437c68910dd21ae344886a90e7) (q (ReplayFast.packedGroup 6 0x232e3fa934c88c70f6c32e85eb07e6194c1ee83cf26321cec465846308de11b4971884910c21b9c3f887cd10f24cbc5c68ac702fe4a345e180bd0f2e2ffa465cbeb18a2232a5f5cdbb11060e7c91d8c5102ce19ec42f87d9104a4cbc4da8f43120a2e245fc8beaa63317ac1f9865307ba0f6c1e7923b18a22f2499788cb11063d0c5c48beb259b043479f4f43910605fc0848c611e7f47144b093189c3b010c9a94df582b604640ba45eb87ba0f6c3298c510cba4c921f9c65d0ca60f741ed83f318a24c921f9c65d16e6194c91d92cd079e19741ed873b2646194c0b3867b02aa0ca443088b7166203a418b8f3f073e1fdc07487dd02120c5c70e85fb1e92077c1f98ca71bea241c48589051e8623fc392800d136a0d8438385eb250e4b4c368802f26964cb696b84dea64719745a052cd87b6197455652cba026098481d528d888a04345fc814d1216108c0b6527d8ca648ea480c119175d0d7e2f4890106bd499e38f8079249722944c852478aa2164a915c77b10c13d3633b887c9e9704749234df5843a12f479a8f571b730cec7a54db58c5e18e45f94daf88de21ea688c84b06552fa63438d1097b71a1c27e9266966703240bb465d8ca62f6c6d7862f0cba2ccc0b386a10d3619ec2d8886110be1d8c3ec914916352cce0b386a10cf621842c08b1c8cbb0f3c1ed865316662f6c6d7865d0fee0e7c3ee831717d203a40848db50c5e48ec0b386a10d3619ec0aa88610652160470e85fb16a936d659983db0ca62f6c6d78be9021203a432e87dd0c5e31441cf870712b2258c48289032362329c98c835f0c2210b422288f9098a0c2c6164be98cba31445f44bf9821a36e25f4c1670d421a6c33d88610ec6160455286a10b621f7431785d50fee45245c3868b021a1114653890b127213f49908bf88cbb18bc628923b073e059c350869b0cf616c4430885f0ec616043ec8b170cba2f9c8a48be88cbb18bc3fb80e9021236d462e8c5f0bf619749264db58c5e1a2c6da4dcf82aa158c33e4dcb909221e43d488609b5f194c6288ac71642194c91d8b3f166611140868bdb0fee0e7c18b8377120e245c0a6865307ba372c5bb884707fa100420f823d15f20c443bd8daf0511372e0a68445021a1fdc1cf831706ee242c211816d236218440b3867b10f611b458680bd26422daa629c7d925c52f6e1ee8bdb16e922fe05e88be97b70f741ed83cf0ca62ccc5ed8b24917f22fc0b64bdd82aa059a5edd23b2362059c350869b0c5219ec0aa85b110c2217c19487630dce16043ec84f117b62fd48a48bfc97b703a45ed8dcf17ba372a5edc0e9062e3d345b384db16b92cce1e783dd16660f3c3298c5117b62cba628c15302cd2f6e1e78b150fba18bc32983db079e0e7c8d881670d421a6c308867b0b6221843b1858117b603a46fa8c5118a62f7634184db25961c1a5edcbdb17ba452634184db259937d60b3867b10c21a8434d87dd01d21ea443c81050d1618bc99985fb165937c602a925e9b7311146534db58bf62ce26d9c23f206536c630991b09b5f1dec0d38da190c2219463bc84b0fe131c6130826f04da40aa62ac26704d24132620c0152455301e603845508963132603cc31089a353a5efc44f0886114463246538622194a5e7c017004604025e4d2e3109223e443087cd25c1194e32984c4971b4d645f548cba66a320a329c3db26460f741e7839f097a4a34236846b11962e34329873b8c6a1cea329cdb10fb210b46da865317922f3c5ef93591ba12f7e0728bd5269a2d022fdc5d50bf625644b1872512ca227c4db81310a2a209a5eacdd502fe31925e7cbc9021203946da8bcf17aa301c5ef8d9b194e241c9b187251be21c1c9b585cb1be9301e08480e5188e329c48393630e4a31c4383936b0b9631da5efc5d502120394591814d108e1a246538317120e242c48289090f9623fc48b8423127226d44e7835f06c210040b684cf104e21cc206818b0da21be48a44bd59b2637dc63f9341062e211c0a6890711fe245c1af8361080234d40c9823d0ef60a225e7c10902fe2f545e78c8311064d725eac67f268617a444189592496312a5e4c0e51b6a2f545e4810d17122e3c9a68b8a97ab2fb45f5934d17dd2f260728bc917a2300c653890711fe1c941af8707177202d45fd4bc9a68a220c5ea8c07194e19fc93e89068ca703946da8da11882194c5f08bc917be36bc5f24c419882315c62a8daf18b136866bb8da31b4236946d7c7dd2699194e082842d01ca05fc0a68a751b6e36fc6bd88470fba0104080801f01b636cc6d787c90ef2194c3e293610b96022a6d9c5d50d161a0c3838959117221044b2896b02da21cc27d854f0aa202e43bf85af1b6536d63fb9329264e1fd49964b8da51a12f41ed83dd1b624dc45c6886091974a34235846d097a0f6c1e783dd073e4d7c9b29325236218a44658db190ca2e36020936891972dd435085b12636173c21680e50fb24dbc9b888610ec64da401d8047046a06d44658db51b6215446dc48cb971a2d9c1bc88cb0e0d4dc6350936f2636173c42d87bd26c201049a9925d05aa0a229b7c7370f664db63f8884b10c14d863de82db26c14dae3a087c50ef21dd49b3854700764da60808023268d4d9e02491cca6cb4c84992535f96fa1ffc59952e790e2382441445fb8baa17ec2f5935f026222bc44f89651382) (ReplayFast.packedGroup 6 0x11446084e67981a32640bf8b909c2b4ef470a82b31ccd4ef615482a71c314eee34886930806122a9dcc441087610d462653b783b2008436353b583a60e629d9c453088e316a9d8c6910d26356c61a844d1ac94ebe0299396a75b11146e453ab8e1e07629d4c48b09120b041cc53a78d221a4c21f843d086231929d2c053037d4e8e28f871ea7131a3c349809727114e863a68244a73f1bd438f539d80ae0ac49cb47cb8f9624da9cdcc93193a11346065399825e01da9cbc6fd03794e5604a9376a727025c066539180f2228c479538f837a4e3638f938b92e223729c4c05f01994e1e559938595c605fc54b53838e1e466a1bac3751d1639bc0fc8e2aa703194441f460786920d347e0437586ea39ec0fe8e2686eb07d41018e3886e70dd43038372a6ff02841678258a6fb00bc866537b80de01a42d442798eaa09e424c5379a2a61da29bbc74d05260be498a8244a6e7015c9b9537585ae09629b9c6fb26e30a5c17c91a303791a9635286ab0ed13d1e9b88f4706a63e5a9b8c33d06763cc29b7c78310dd4dae27e85b70b214da632187eb12394d963c985070b4d4d8e2ac85c50eee13b42c253618a721b8c01f84f6a29318b48a4535f8dbe1b9c41b535d8c6616dc34c45fd93a2274c4a889190b1e17f434c5359813609726dec03f0dc614e427a4c09a6b230241d28dbca6b30e9c1df8be090d71fd4435534590924d144305353857e09629a2c849268a21f2928c0fb0be93b1e37486ed10c93ad676381f903da081475a4ec7a4a207fc0f38ec6a4a3494475c5009a01240a47dd826120954026804826304da3df2804cf8f04ce40229a6c75b071d0cc606e8330a68b1eac262534183ce07b47c4533590922182829c1b7159d3e2e7c590531f8e09c47da505384da09bc84b4f8b9f16414c1399044a6673fbc1538f12a6632d04997caa102fe2af2994c05907d1345e2f683e8920733fc18b8d1686c7258c4818362a4a307cc7b14ea7843e06aa4e0c14d17f211144e04c4b8dd606b2624c01b19e52706483891707f117b61ed8a9d24a23d0c591805907ba17b44e08c49146e220c5e48c4a980f1dd43f7885c938327041ee8b2493833d0c59185ed110622c42378b2691630c4426245ed879e2c5492885ed157122be3a093128bdb0f745928059116217b426987f7115e25dc4bd884112ea43843ec891f01ee03fc0a985d9265122be45888af00b231442f8858310c922be7a18b230c6e22bc7538b1c915f04244578059116217b40a98f43164618dc1cf8b1d16361a0434c85b10b6a2c7c28087410a9601cc09880e502cd22be7a18b2300b222c42f684d30c6e22bc44f8841138243843ec891f01fe03dc9978b1d023a1a0401486990b6216d458f80c3180d17b60a985ed02cd48163fa92049163494402c85d907ba0f3c45885f5123a03fc07b87d9162a2c9455c89f521c21fdc0a989b510824ca6997811d265200a2997c97f175e2c9c8e28b16a6531a4c04b90d702ee210c216846f10da2c9a8dac6810d3122c61ee8b25079e01649288613162a19047a18b230c6e1a141cf8ab91636054c4bf8baf02ce2c9c58b80e5238a22c44e74ea78d0216e434c48b18fee04244ba88b1236a04c428e85151d4e259a991c0c7018600a298cc5d125a71f142cf87bca4fb011c02585f4a4a33d0c59183db269144362e587790f89418642488f991f221f43c58cf29e870164758c63f23613ab66fa90dd02a603fc08e8ead02ed36ee0bc86790c4616ba3e9c32b0faa1f4c43d4c45838e1c52435c8251c1221aa603c623023a16a45ffc55f00512fbe320854a97d7010402285f497cb01046284bd78f0613f42a8925110e52f568f68860979321249718b8f939621825c6ced102523cf24e5c849241e272a304c59112a218225c1cdf502f205dc08e910c970333cc43f4a23a1ba37d40a98613023a05dc2fa8097008a00a2446c0431889197604b80ce8ca721ec758887c8bd725c446840e788c2131202cc3db0cba01640738bd10ca631449a48b8089ff211c4e440e780b219740738b2288c74c5c42f43f382be05da075c6130c461522073c0590ca605fc6288ab880b3039c1f98463073e17ac3ee80e90ca60f6c32e873b00b205fc46583dd1792314456640e7a4fa01641f984630bd61f741ed865d0e76194c1ee83cf073e2f2462884c5060a13fc55080eb01ce301c5f24059a4fa12f421683f308c617ac3ee83db0cba1cec32983cf073e2e3402c932901ce13fc41280eb136a2fbc45c8905108221c4436877f0cce210c6288861091e2e0c45b810d02da0de405c81b505c513fe4418ab081d74ca43ee8825136a24144208bf9238a31445c740e7a6522f945eb8883108e4cc202cc39f079e194c32e83f30bd60f6c39d8463171a11bc2368059153d02ee36087f080b319fc3ee80bb00b217a44ac890517f22a8205dcb83062e2e0c05d884902ce21840aa877b06522dfc20f906681772e0c50f86971092059c4308155241e1dec194887916fe1ea420f906080b3077c550810d01ce03ac3fb867f0fba17543428bf9251a241c48589050e4a24e44da85e5099e016496986cf0a221be438f898909fe02f405d8a2311192e36216817f171a11bc0bf8abb0fba19fc07485e912b224140848ca715792e363ee80e9119619fc2f48959120a2e340848ca718a22f525c6cc5118b1))))) (q (q (q (ReplayFast.packedGroup 6 0x444071545d8c1618640a1520d8c224832a10c11500e14606446823aa087312c0d686ef10b940fe08b9421028d12863079180893b127425484b320a1127682184ad2101125e24b84a9093a12cc8224497892e40fc2569074892f128424b903c98b310cc62c545b8a96151437191cca8b31914a20545780be515601c808ca8a721243cc8878a8a3193c0a08143010e0f92415c82b1121513e563818116e53c0e3178f02a89b2c8ca25c181157151260ac8471287520ae327925101f614a40a043fd939a245c1fe407f8baa1a0c4b4407d80fa000403f4823904617fc41554478f364ae2a22c9b5108250aa920d241105528e651c8028a88704540418140a8834944a1f87ef2509448e31c868309b61f74891543f81f6247aa1ec47721d102ee35a80baa87748ec0208250a67b18f4074933c84a3213c87f841704a202daa18d431168a10ec5945439823e11f486e54378d1221044b294358cc250a299bc683266d50ce08e80db005150c6217843516693166217843518b14ece54a818115594dce0f69372919718d446549c1862e2702905c63524154ec621d93b2a74f4e9c9d84607823205ca1a8c3510c0d31561308c54a8572214a1554258d2250929f9c67f27e54fc637693f0a5e3084c97853a785164e9a9a9c75b26a53a9e01e8ea69b6b18f46da5291823e4a424c3c691130d067e0c5819ea85f044c5d7542d8c7e17d22f9c6410be550ae423843528531fd44364bff8b5a16ac2848bfe912317644485123a2461792a13c5b709fa163a2d1c67d0146168a4d4c55113514c0e0af8693260550962ed84d50ca2200c3135423944229640bf8a34a84318441cc51fb9b4228d27b7c4d309ae47ea766c63f12393b0e7668ec303e607fc7b7541f83b62602a0bc3df10064e02800c7f509fd3686a0b84d3200249446d053ff843e06ba6d0c01b004a1ae49a38da09fa33f4450a50019fa240049ff541d8f6e1a829ffc01b004a059c33d9410a003006c01381011d6228527e8c17f13bd3c2e33d88609d9b3c2c80081e51fa1260675a93ff13023db40fb8ecca837176c26a941aa82f134c9b4801b0bb6009c26a802102d2505c26483d307be048c08081670cde19ec42f941b906620b4313541789a64da400d802702d2505c430866d0cf6213c424816702020f7c9fe84c328330c242475417803600949a3541588ca1312a09c01b004a213ca08d34710c1503e9f784c4a81b4d64144540b909e2182a04c059280f0c442645405861e13229fdc80f27f5500e26b85db28030564981c84f0cf92a1e8238f2105224092541c5c5260d2a062d89303260e2a042da85b915052a0654385b715014c1e26984d7260d49463229250952721243488a7f89ae176c0a9867c94fb29f44448887152529f653e888314fd4b9626b84d525c94ffe75a8edd1f1e07947f2530389a6135498153fd8ca2176c26a880727f7045c31353f982ca19f2831c86120b310547d7d3ef08313e867d090591f5e0cec83e5059866a0ccc7df4fa19f4241641a39062a7ef117c26253f584de09a481e901d21d7026c87553f38c561a624ddc5c71375070e0e1847107354fc62f884f687f71fac4ce43f987f6199c1fc53d98e061d5c36353758c961a7a72bcaf7017a2ba2727c0a10eb64dd2713c17f1531340e229844d1a05388e7138e4f1cae09b47114e4f84c64f62713ce731c4e099c72753ef81364c7e98f845f116d3a5e00a8e7d803a02da71dce971c7609b41398e7c9c77389c1388e3aa3bf011437491de9cff38fc74f826d1cfd3a3e7198e8f04da39da73cce791c6d4fb63ca878f0d8d4fae24581c3073139b673682671d3d4fa60bf8ab0a7cf1a3c3498015002e03529f2cd611aca220c6b14ea585563a926f3c7831bcd386605e87831c314f8e20b93e181364c7a9efc2db04714dc63b086c69c97015c9b8492b831a24aa707ce4b1c7e079470753a980c60222748c66f0cda1a44349841508320e0c9d44e799cf209b474853dd8bd61c729edc25b0d8600a29ecc2611c5d4f5e9eb84ad096239fa9ebce7309723a7a74bce971ce609bc7174b7fa7aa2dfc0c18c28a7ab05f40c08bb8a7a70e0c9e8c70903ad4f2688b81b89d171b9474553a9859a1232745c227007a06ba715c21b2791383630e86910c3e1a4c9d44e039c1a38ac70181ff1d154f3e45288cea79b1c3c0ed53cb8a7e02320e8c6bf03a200a2635c70903b5319e63584db18cd39be5668433168939169d68c6e9c8711346cf4e1f9c3e39bc71381e31c85387e9e58e1f03ea39129e5c1e903c238aa9e4c70900c6076a9e3c74b04894e9e3498c3f274e11542258c5aa74f1a443498c6f0892372289ed13d0819380638781d69bfb01a40ea4c3fa74e30fa6fdcdfb1c8638040f28e269bf737f40f081eb1bf537f66fe81f71c3d357e3a48768987f1a443498c3f1abe11046194c3f8d221a4c2198435187d391e2c690ee9c7338bc73981e11c8d3836706820703f638e2706ce0d03fa37ea9e2c03b01194f0e38493b686eb0dd49e393c51cde078c0fd93c2a78f0dd40ef8e271c5607a41008e1f277e37ea9e2c1df03c207d40fb8e45277e380a9e1c1df06ea390c9df8e00a783018c0ea53bf80c639ee38481d89c9339ec9df8e1f03f239229dfc1ed03c238e273dce271cf6079c72153bd8cda48aa608cc11182e113c65b4c1188aa) (ReplayFast.packedGroup 6 0x99c67e54a19c46435aa4ec84d04b5526e0ea81d700da0922a46c533137213d2a3bc63d020a04c2a24c0a704b950ee2828890a7d309b47eb53e38c822472997c3cf04754676192919ca36b46d422684451b7d46d66ea84531b453d7e84e8f5f06a63f228bfc6110c260e62298c53122fd448637890d2897f037420a4305860a12fa7d7c59b0cf90c2e18584c89bdf119412e4c7f80be0222605c6ef050206b2604c6ed008a4732601c80f10fd3006306867c97a318bc31c8dee978b486490d84188e7715442da87830bfa21c22b8c19506c5094612885710e762f140ac80e502fe1fdc1b2856526920e9c99f899d109e4f8c55587e710c2433c7d74bc58ae21cec0868bc527d24cbc79f9348978b05fc1b2881526923f448909448917316d48da473b8ae2094463f873b133a213c43081590fee0d94072881517a2302499f8c0301ee486482c473b821a03945f68445029a302c5178bc925c64d1495a846d0e76300c3ec8c01178a1c1c05e8959117205b2605cc0b1e7e2f42890cbc9265131fe128857106ca159463f8159133a213c9f1886100824d1c22f93e10046486420c4c7f8ae209440728b2307661fdc99f943b224231fc6e8543b821a3cfc9984c7fa242375453b8bc88ae315c4a4682510ae231fca3b53e382b2213ca1d93e286c323fc1b0547782fe18d434080e5293a0e7ca4d87f526924cfc997844d108e52844e48385070e51dc55585b50c8217649048aa8a943113484e84c5083e0c3c54c549da692512699784c928920c3c1de8a99083e4202a24c311152d3abe12684168ae32ab41288571166231fe2b2845d2892056442793e28ae315c49198b308ae34cc475783090ae231fa870c6ef03613abe1ff933118ff18f45bd87f5108e50a459189cf077e25d4757882501fe03dc3ec886510be1dec3ba884b03660cbc52843ff87fe113422a8d5c87ff37542248d7284a309441ff90e1171648ec63f4d55a1ae4d1a63fc3b314861fdc6aa8bc918fe4cf46234d5598c6321c8e289cf12ea3552870c3ff04a248ec8705317a05e40441368f82a1c304343fb8365102a43845178bed17a211146048ca71e7e241460589b517923c0c60150e1a1c24cc2890c445021a329c482912116f543865918445021a329c48289b51aab527487043ff84a20ffc56449cb861e13122fccea71f850ffe12885f917c20ffc91d8bec87ff2f449198c0b029a211c2269429139a245c1ff8bb90ef64c5c43043ff883e42741ff8465047e2f122fcc251102a528c6bd8a75077e5284971934525d621242368da310c235543b7877b1396342c12b9329083e17e2a50d4a31af60efc2b28dbf264e4cf46db94a11b4605644ce884f0fce21843bd92ed20b1528e919923b16460efc5bd933129431fd431e844d108e50a44e78975104a52763ec8462a4831a3c28088909df70efc99e4eaf96464cf45b94d118e361a0c26d9240937f1d8c8a445f9847e4072128c2511d5e2a544df83b30fee0d9431a8565293a25ec4ba90e10fb22ae4a5085f92212217c4ce8d1114a126fe1d987f70c6a2ae4a508efb0fb2438491d89bea9434cf45634eaf84a205fc086863524763abc8da85b526923f449978aa91e7e4ad49f44eafa4761fdc31a897712f63abc4ba9349074e314c412549da36a16e456054938b722a924dfc9b5137e210448c91b50b6a4cbc4f18ac5238a4ad45664ec5861e1f02757c841265e47149f449458cf2059a128d49304a22a522b8c42d09890946a4982510c6a1a042b28abb15720efc56085b90d3225e44bd894512ea48cca4e882510521f6443287630ef6497444685711d5e3b12a4fc775250952763fa8acca92709440bf948d247618d4a49949ba4664fa294ad2950475440631a86810fba44022b3c5b9163509462b382511529526620f9447847e40ba128c5671576526477d92330fb20c8c31a856504a22ae41df8acd0fea20944da89bf108224648da85b5265e2b140b392f70cf2511c55b5499a4662ae41df8acd158e1fd499e45678ace0c8c0b3867b02ae5042128c15908ba213c12893e28acf523431a86810d0a20540bf9499265e2aac896814d0baa48cc55887f5108e113443689c9139a1c942b38968a933205422e8159133a213c43084150eea0c9c3f845678ace1792a4bd23316ed52562818714a9271fd4a3bc681154a51dc5505295a52a022a9f1d3e310c152462269204a91f16d45b5548d82fe2a7aa45c30909894ad63cb88492569511e2e39446a867054ca1990dca19316d43c190c8a86705dc04b9432a913073c38a45718d0216e42b853678dd24d9a95dc7f72575521e031808ca20316e426d91010d31521613d917ca4ff11343fa88470fba49fc4365483874e4cfa647c3d102b2213c91d845d191e03e420b9481813609dc05b547f8c8a50faa3ec7dd0bd151ee2369344a8f3107c11f83fe8ae314742b85121a5c626d489054778b724ee622684fe9b4b26e40a04bcd87720f145e64c65887210cc6d24c59a77231646325475802a005c065547381ee03fc01450ff82b211c487f54718c7a0f14414546f88fe4362a36d31d02cd402e7c88c55201551ae26a85db0c4d373e01185df1b9d51a634885d91092435a920c62f2481519e16282c1110151969288645248650fa3cfc6130f3d518e15d82b907350d8e1b18706a8c31ad435d8744a8bf)) (q (ReplayFast.packedGroup 6 0x3192911c7f5244650aa93fc1eb275d2e7e5c880bd173d48b602390e0a36b0e0c43d514f9092453a8d7c4fd0b66148a89cc06903b544ce086844f22713b3e37486e7123904c60988ecf235d44b63bf8fc890470ef44115123832a3e9a883c05f0051423e01781a0a11315fc9575063a7d60e5a6a7c6b9005110f621e8d4ea0bb435c2b1503380d2032a536c4db14da3f262d992a4910323f44404f5f82b21aba411c71b10453d1e27292509c87185433e4df79d960f9a6e8c64b0d45157e191855f28e536de4b988d09b2718d49954d8b8fba208a688c4531c8529b63ed8a6c8ac3136c536407f8ac23b2c03f4a6d8c5e1a0c2f2482b810e22ba3cfc81124591c1e13d921a86c7097c934407f96460d8c598807f169e0eb43fb879f16e63c0c99f89b501ca24145fc8d8a86c72c8c3838561022e3444275836304862d021b1cae30f3e2dcc3ee807f169e0ee4341862f1a221584219841b105603942f4836312c61c9449489b7097607e4411482b8c9e2854a218141010a4a7a3cfc5611a22193c03f8b4f0e0e205407d943f0fce2c8c1dc879f10562cc41f28a6d1b1748ec5a04a6d87de0c5c536482b8d22045c407882a8f3f01fc2b08d110e0e285440a80fb1282021c191945128d21e7a688c07f169e15842b28b5b1b162b8c1e1945916e634443ee8b2289e31ba42784d8b96b601fc5a785610aca51645b98d8b16621fdc1d691231645362e1ea8b4f1b160ee45914d8b96462d6c5b984db0aca1f7484492c5211d25a63d3885c92932124a29848510f51c1e3838b229283045c04383d5220d1c1e2b0870716f625043fa83b912922dcc781933f136a0394420923b28562d024a4c64f142a03ec1919443258525065bd87f5077215945ad912328b22dca414d13305691c662a789688ac301fc38c858f1b164c8455488291092205434d8aa5153a18e42d984fd07721584555912d0d06136c89185e50fe6256443c894b128120a62c79321156220a434d8aa490532aa42d986390aa23ac455585d50d06136c4148aa1109e26743ec85e510c2257c3b189490ad520a6345814d1051362e03f87190b1e2a8a6bdc75f0ac530be26a8c2e92831dfc4e3458f82fa163c1df8b188b1f25042b0884923624c843508b19169a18445a585b110f21dfc2c7494196a62c643fa933d1d622d32440c80f08fe2202459c9411165335e4078878996709847e149bd937a0522647c7f7075a2092624c8a500f12f4642492b328a52e3e4278b8f133929b6195905c91272124915471982d21c643834829908e19a4a15470780fe2d3a2c7c5510c7a4cf43ee80e90c061c1c2c787db92a2257a38cc17d2765157e08d943a8aa741fc1a98fb084a33d1c7d3905706823d4a03fc2511d9601fa250c24903b50c6e35f86c5102651aa0c7c4d70abe1a7203fc251191e1284079807f02b22674427921920c501fe12884a101f203ec0728c8f102a01fc9719345109211b443086e70ef606cc3f886bd0f9a21e43d587a709920f6c09b81d713022b8a03fc68b02d24c9c8da8df718920e7c1ed8dd1196605344239429139a273c4e9891712ea2424211818f17a2143c66b8d9314da35ec2ea862f00fe04341bb91fd105215442a9893902da0c6c3ed87191125335e99f8bf91b6d2f469938bd1104a20a4a54871b1b15312626194190991128612881670cf6217c43086e702ae15943bd876f1ebe335c32780b70072011462484a110f21ea42a24cd78aca094493f8f5f268a12f40b3867b10c21dec446885f0dce0f6c0ab8c8f102a4a1492887f10d7a1d1405b8cd715c53d7e12881670cf621843bd923b116e223442f86e70aca49fc1ed815702aa323c6d091b519663d7c25e8fc90c9e510c0148039008a12842a487b30a893f262b28815250a49443f886bd0e8a507a7afd0331f923d7ca51541f8cf619bc33a856524d2335e00a8039283d323e128945d0aca0f4493f80f90992323c86a9233061e06ac59180e519ae0ef48408fb306aa0cec84791c720b951761e89406a4ff132409f816728ba00e4337867b24d20a144304dd19b024cfc6e84df79bee366a66bccd919ae32fc317868324fd32ce65f8cb3021a32a466c8f3f196552a63ee94a9021a36daa20d2510c8a03ec357944109a60c8ca219104a51718bc94554b5802a02daa59c097294952c610f8c0aa9570444014548385023a9a6fbd3271bee520c6df54a580be032a987c46d261d4a661cd839310160cba323c0fb24a20f6c09f8087007e5192128d4a50c8e0942185c05906152e9e0259298972f039491d46478c8e1594350830f0f6e218433d893782ce01045e780b68c8f205449b91b10992131430886290c8e0e7c02c94af085a1a849908dcb172e2ac455094b115492e5e3458ba1172e2e7c5d385d50d0652e249bc565102a132402c91b1295e191c262808f255e10b4a558059073e52d499087f50c7a1a2c49b94b70baa1a0ca598b3916ae52e60a688470aa219a4a1454b7967e52c45ac4937820a2b842ea868b15b62b7c56b855109fa0534423807f126d52d65738b7716be52ce26d80751dfd52c638d87f5108e11348e554afa476064499454ad88ca4ca2a55d233265112fe02381b08323213c0ac845d097e51b20c7c18f0322100222dc45b0e0d52a63ee8df71ba23cfc6db54a7808e45c2a52ceb104a305a412854a3a13a) (q (ReplayFast.packedGroup 6 0x2b845558c41032a022434b8fb91d76172ca8955299106549c20f8b20aa4f42e47e18269205d549633d87c8aa47447c5b95521883e2702a8fc18316e55476765817d155549b60c18aaaa47f17343bc886110ca49b433b923ea25b17243de912d16d526e64dc891e81671b7c41c40ad815a02cc014551b823e05d2918c44b2461546617b88f3237a4e728f5c25908be096a44ad1eb1129545e167870923354dc62ed85dd0ce219cc9b855159556544e570807516b1544637184f6aa1f15a428c84dea48b16342dd50658c260e2483252038a82480a832c1c903b601b43134d9b9b3a36244448d9a9f8349142464fa38dfa07847254f4f803a005c0464345868a4194a87835506763d3a1a2d5111f463f041a28f989f470cf41ab8fa2aa233cbc799833f1e71543e8328f4906863d6a832c35906a60d04832550d803a005c0444f59aa1a00cc01b8f58aa1b3ccc01a8fb6aa170e2c715550998fe017c91a80ccaa0f04dc0b35505827a150404755038db60d6401981a0a79f00c49e78078aa031b440d054ff83c60682a7ec8dd11d253ee0de8009048953e63278c2f0052020c2a24b3388d62cca3edd3370fb61642a7bc69d18a153d63ff810d029a107c42383171dcd53ce02f865ca9e3017c9e252c182864b0409f51f184d247c22d1c8490b4621e2a77ca9929db05f455a53b3a89a2c627d2caf103062bea7a8d3b315453ceea768f511e760cf47d24f5186a60cec7a854ed9f863d741a09066a9d73be428e90a4a9d3140c2a454e7804a006c05b54e58dda4a12a71c55d0b5d538600f8023019d4f3e9e7819ea9bf470c0d886e50a91537611d823300c60772939c47b02be49cc75e86251c9e05ea532ca65254235026a7cd4f0361536e01e91da9b4b028412a45678ace2c7207ec64501fa3692a6cc14d021a11140b654d7a34e26f2330d23502a631446fa8660a9871b2c37d93a2a41b1b3c49584df125e235282dc6dd119224bca6181a09d5b3ab47d19065068e416a756cead1f820cd483f4ead86660cec7d8461d87be1324187830925de1fa4a6b861d241a4efc43088c11d5a1a4c0a9811321f651443398677100a020c32e8a8324e1535e42494170f6a21829dfc3df09920c2418784c30c3a502c9df545198a2044c07c94d08c3f04fc0a380f90c32187c08a945094ff1a4c53f54d5847e107c18b9012a9a7107c18b81951f314efe9df848ea41b0f7c26184c90ca23d4c184861d28164efc247811321f6515c0a3461d87be1324977885b0ef21ed4a6086170c3a483407c92689d0b52a47424593929621042c950d587a24352a68c153250205caa67c1b7056d1cce40288010d8e109439954cd8f2e4a72284c5a70b561424065483b8ca220eaa65c057052e06f2a64cf871f5607b47b354c782a605da1bcc7ff06f1095e3ae8256a2670c0c9f687bc9d5b044c8814d178ffe221c4e443b18fee0ec489946679a2e0f9a330cead28d9164e2ca85930c0649aa121c243101e09743ae887881a7199c33080d302d932b64388cad0b2d531642a8878a98703a42704f558a3a137a13ec27d22e10cae194832b003e1af40ee4f5387ba501a798cf531eaa0d5479854c187be4e029dfc3df0ca2045c8798427100e46dc60f91c7045a4efc1cc54bf90064a8aa5ec75f04b152ee4418ceca8931f749a1544388de4d129d3c159015602d4889535791c2453a994c5cb0e7a1de43dd4c65a6520f9a62ccc6518b10c96315935682c3058419253378c5a4cda61fc64f2885181e61f93a682b7056c30352ab8ebe51222fdc63b0bf50db61b692aa97af16cc5eb53438c5e4d0a900c5b324014bf6401930ea5274a4c43f52e18efe21ca937c60f24dd44461e992fca1ef213c0ac9110971f156442787790b8a2e3c87b88630dda4b82a5cc0fb0bed070e23881c30736073404654b7804e006c08050d38dca434a396c72d107d529e88a94a710c54676193919ca953177c2ee832ca947200c8d688370e7e0f8a1d7c3af134d51663159458a47f1bb42c24b8f90b21e345c74e438042009426a80cb0b511cce3998838971f1a3c2ac85c51c8648fa4dec15910921a44a018b8f13794fc631a93f0a75b11c49d686aca8fb188c1cd545f8e6a517aa34c0430e0d367e2248d9ea8bf1ca4363519f8bb6467aa2ec50723d951663ec9356a8a3441433e543f8d721b143f8543b87aa070aa10c7790b961612a0fc5dd0fe10c96192945ea8331f7495d53f18cfe51f2888c5d924264942876c68f21d943de34785590b8a4d9487b87770ee24442979c55925e54fae2c0857b0b4d4eb60e782e6a67f24bc4c5533d8ab2170495c52e18d1e4d94888521da5f61ef2888c6c7221e322a4dec99d2806224c43088230eea1af42ee87d1137a4442411c86125c2217a203c7dd27e6101c4114f019e023f2c0f28ffe980f0734a104821904217a24adc5070c4d254e4a9816c8e771a0439d48df9092301c90e895b11bd48c64238b92a35f1844918493f929e24fc8d746a988e21aa2995c849180e23e2993c6e923994b1668893ad1b550f1e1e38b99077a2f2a1e3c3bf078e3282961c9bd014a0962277c645010217d42778028a56700bc36b81a0a54b01249f8443d887210f26c8cd912492365a8e5c97311b9363e03f8d8e923f17d4921891e97271fd48e54047808e06aa1e1c3b907860f145c94c658882) (ReplayFast.packedGroup 6 0x48fe21f8783110a1fd497352318ef6502a8b7c4e50b0944b685d902f054a3fea881c3b90fea22143ee928aa167021c881505d80d20b3c0ea4115822a4a0a82cc7dd077e4a2a7d7c883268a30b27cbc5dd065d3cc608b839b028e050c757c0632789356e0898172989b120c91a4c33957e30c603f8b488147028c0674433886630cc6268431186130ce2178437186526ae34893fa887b04544d54433886610f26a8d05d0cf931560ed81350491143629680650a1930d66ad8c35088a3542629c117022612125e2c7f51e052dde0b78fae96eb2dd46388c5520092dd67c48fbd04ca3dda508ca1124752dce3d794a8932f265c40f881b2165265e85e881d2169154e79889970aa52dae1aa8f9696c70cfc756433996c60ce41a78f9896c73e9c1a1905696b30374867845d065d09e613c8864969b00a459fc1631d5d2cbe3c692b8964300b4366851d0bc6138499f8720961b04dc01d822918fd0386a4d838901c12be614c878895570f4c4038396917f059c325c0412865063e0c78b4d0c962674412884f10c21b9c3f887d1109e056482c4191832248ea412c64b2476063c5a688251556192c1ef88bf158f117426148bf831e2d34508864a904b063c5a6864b104a22fc508c159109e502c4ce87e5219e416245fd23b0c9520963258825095e2b1a45dc4fd117d1a7e235948a8c971a7c32583010d3e063c5a68aab191a447c5e28ac6904b05fca91469f86022dd434f8a1116e62cfc4128ac7029a063c5a68ecb24662aac5bb8105089a2be445d816d26422dac05e8b0d08ca522a57cc301031e2d349198b77104a2b1c59f844d108e0534590891715f21194184818f098a2d3257ccb3f031e2d34586947915f21dec187922b10ca2134425924f281928460c78b4d1106525a34fc825158e0c0459f818f169a44b40bf8aab07a228445bb844d0d3e44745864a11831e48cc5a648258602063c6468b4c86030c044128ac70226063c5a68ed5246a25fc5b9846b16ee2c345ac88830c3a2dd2412c301165e2c844128ecb16e5209659f864b16ea2fe494687f7074e18d44828909136a273c50891c5104a314c5bb4a119422220c5bb92b517a22dac05e8b0c86032cfc5b18ac715560c045e2c17f16e50c061808b77031e2d3488f91b10d42319430889d90f621322180cb2f088a0534555810916420e9418b818f169a211ca7a87ff15f20ddc483890b1212245c21189cf080253640bf887305562dcc1858b0d223e0fa418084c896c72cbc555810916420e9459f8317031e2d340a98b6316ee111c3ff83771216242400689cf238a2f145b991b10c26437487d846b26423cfea70946c978b054c0c78b4d15562c84508863711062dd491f8c510cc251b47a980e518822f3c235804101b64a1c9a380b721f65454187865d0e7a4b4a5b1c18f28862d321fec31707fa47125acd235085a1a7e0c78b4d0c962dd434f944316ee1fd40c78b4d28862ddc0898ecb16e6284491f945118a243ec5b180a90e761a740638b6a8d3f192c5ba8b3f158e1a7c0c78b4d14220f445908b2f251a043405e8f3f16d64ad45bb469f831e2d3450884c90d3e2ddc424886115c3483c3d589d88d3f063c5a68b3f158e05343258b75108e52444e68917061e2be4a3c8b208c97063c30e8b4c831f192c5b9944f03062aac0a99235085a2c848b78b7511120ee40c78b7724da120c9488b3f161a2cbc20d831715c212ec492891507f208fc34f4ae18c96513c5b98183155648d40c78b7709062c34177869f91262be20c7c64b16e6060c555944f164245bc5ba83b90c6a222491a842d247e2d8c34f818f178a1fd4a1c8b3f161a211ca15923108361cec4e489d50e2e2dac2dc892916b212ec3279313010e0bc4570516f8c96513c5b98183155648d4216923f16c6044c87d869f142245bc5bb8887031e2f14a1c842721e62cfc58680f901e6017c423802901862daca4785fd8f0615442fe936e8d3f192c5b986810d3d49b63258b73289e0dfc93654358c06165a325c64b2a3a2b1a896cb75247e01fc5b1469fa47e2d8a069c68b09fa02f40698bd68b47054c346869f0c16184430985a321f5192e88f8b750d362d6431c8153225a2cbc3fb868d247e46c49908b630c161844309864b16d616cc86e90fb15561a1c27e8551085a02e42d181090b222ddc4a78951110a259c4e89434a25b447c5ba811f02a650e486e9291095e2c342168b77167e1fd4a158885139e27444ea897512a224a47658aab078a44b425d841b164144b655594710e2e0bac1778af90d362d6491f877b225a2d8aa95c21b011952a622b8851253544b689687c4a2df3b2c3288a1110061a44a278153022643ec948923f0b4652a48b7551f91c2267287ec59312ed2f160c7951f1556513c300c4732469063e5b9926d247e2d8c50886010b62523c2dc8b590c9e14045e2923b008203cca2d80830052063c04b925a978b219c2488181158e48d487e84868c032cbc3ff8887247e2d8c3408bc5167e211c8e289c9139e1804a954bc5a47e213c0ac923b008203cc430899d0ef62f12a95c90921ce2c82a94c11f21b95496430949d2a4d544e08a808322050f2e1e591c4a47f1de4432923f16e61de405a8af9255a2ddc50880ab016254940b391150f92213c426949d167e54a45ba842516422014393841f2a4e221c5a68f532982)))) (q (q (ReplayFast.packedGroup 6 0x221423a8bab14422ef434d90e313b22ec45da877f11be2edc3ee8a6d26362eca23aceb115e211d469c848102fa309a23acaf10d4216c423a80e902fa2bfc24089d90efe1e5c34d85cd184a30845348c2288eb10b468084750902276434d90e319e2306c3bf8cf519f2053408288ba97772bc467f8bbb1d6234dc07490cf1a7e1a6c6918d2f0d41433e24095089a5f17242e68d311a521e0c5344d1b88f22bc457d888915f911e61ee83e107ae11e488f89a994422bc45dc8887177a4d5c424929d100623845d9877f0f2e528c9138681176a190c5d88d1b176e13f426d89a90ec6217223cc3dd07ae08f4145847910ce121c246884f02be2674a0593e10fca1064867923a88f30f741eb83e1223e11e45788d2f299a4752697caf1229e060c697514faa464a743bf914eaa472bc48eac1831a79453e5789523229e4752a91c1832a4546a63f591a8aa47296447051d590062bc4a5192272a45346e68d85b723a9346e69085b51a35548ea9181831a41548e321818326a2349c5348d3488f32bc488f818319f908f611e911f047a0f741f08ae908f24b667d28bb8935f2ee431d92d91a424da43f584e9181e26ba9a8c0e501d217dc69a49af97722964314863b25b234843f589ae88f32bc444384791383060c5de44798f324a7211ecae92a464d44a998af12a5a222423f848308f233f452c8d0b18523454183879928a6106c946920f138202e43de823d04320b8aa99c3db08d611b457d8883177a05fc61653519a7654cc57883db08d64d42a99cd3b2a5a120ca98c181185554b6a968d3f111234f2a96c885110e34eaa91cf4315e2548c442952d18563b2ca97c17d177554b623e8ed507cd548e2488ecb07ce11f423f8bbd02fa30b2a84c17d185505be027851d00f2492c391409f82de027c28480d08a6315fc29854f98dc64a12a47c81d0a3e081c391545992e21c8aa1dc6fb03e2015c151926ca86b0b149d553ff825a00b403d53c58c4e0e2c25048bd8df622f29c7c6f50e3e26248d582a5125522f638f938b1179484e022921324d14dae4b78788a5b7191448e529383e64a4a96bc039012e515c16591c9267a02da949c6fb0a3a1b549c6892a852b00d414a413580c204d404451c9858e542287ec1e70df6015c9c7505b858a07626cec5331a96022a6cbc22b10620fb26cac98b1322416c452807a9b231bec9364d83807a4ffa6bec03f257935e6390924b00f51f563ea832e9a9b045ca1d4d4ba8ca13ca6a4c2c320653516326880707ae4b6a60cd2d7033d29c601c808a94d710f49e24a69a5264cda532cf4b0c4d195e32886568b273b2c2c98b2294bf19cc94d45938b2629c24a6d40b012e4d1a332d0fd27e51656432872528b1164e2ca8b1b0b262c6433288830c3a2c92332c593129a299c33f862b14be48d42168b19191a50bc58a8b170ffe211c39d89c90b6219924a6cc5101e603e408990fb13ea4a84580459394be165444385930b6216d458d8a670c5619fc332c9f514ce314407980f901ca044c87d80b9246a10b49508b01163a1e0c4a684d90bce25644a5884110de21c433294348b27221c52f8c5101e603e408990fb017248d453393f312ee164c3c18a651601299e62880fb031d299644393f312ee2104a1c847714ca4a848e28a6694bf523c58f494d81e603e405594f88b2b523c2ca8b1e8caf0f840a3459598a203cc07c811321f602e491a842d0cae29c444394fb0b2a253453492a11a89253691a846b0c3a352a2caca7114be16dc27e8c5101ca044c87d80b90f0629ac2ca8843129a1c9419287d910bd29c6a8e8b2694d7297c32b85b709fa3144072811321f602e491a842d110e53ec3c18595129a254439289d1064a21cc3ec87f30ffe29ac6c38c8d1af929ae30e883b07b235e252fc6572a3a314407d811321f602e491a842d1b2e221ca7d8d830c3a365232bd51d0b6e314407d80f301f2044c87d80b9246a10b452f935d27e6196432b8d9714d64dac95089511a9227449b74a5faa3a044c87d80b9246a10b44bb894b10824dac3328a5f26de2c9a52fd235022643ec62880e501f203cc07d951d1b2202e44bb894b26d6195c33284fd0b6e16544bc8725108218cc2168a7114be35346a494fb0e8e0c946ce8a650fb219441ec8c1894e350e49508a651a2e29c26c8c0b912ee252c9b586650b6e25e439288410c6610b46c891c908d629a49504d91a6de3644a2c8d96a393195c3328d451a9a32344e487ff1a8136469b791c91b21547662880f9022643ec44992ad2501459e40191669b3b352c3c18d9ca9f7220c31a85b729f64dac4a5895112ee274434c8659285153ee31a87f50cca195c4e454a981f63142a4bc887110a3662a47c9f5022643ec061811529ed236608990fb0ca223640a083e128ad0c6e87d86930042009418d9439019d1f6e2a887daa4d74d743c18977129621049359426a52725644a58fc89e9b3d3494947438e86305a3cec79d25395146443843f0e75288e3258a22a413193490445fd8d0216d42fe544f82a6118445f53fb88961e0c4238872a24f136c2dc933712be258c892889f224e148a60bc64d0a95304e60984490896305a609cc1308aa33027aac6cf1ea94b9e0af885508f6105a948c6fd0e9a0a94a7d5283a0523fd41518f229ed74a0c7b581f31e014a0e0c981ff1e0149b60de938b0e39) (ReplayFast.packedGroup 6 0x53c0dac83112d1053e098800d223e21240a783d304822dfc578414f829e04c40068379159e450c94e81b504f20f8c8c3898111f62124401869121c61e2c95692e31b9e0cc4030812286f34a748a184bd0f5621241f1838510ba0cc694e87910f161a443f487e528361b1a13cc3831c0106d623f846d07c500ee01d8100801b003488f8130801b04c40068af104f206d44438a5d177a0f641988181185906d613c800d029e2bc40988acf073e296469e8bb90d1252e41ec865119fa34d468585d508761ffc1988c2906b6043468a87e32816267469387750ede1f64418882d0fca1a0c21284011a4218b426d85e512b224144b289a706f213ec57481b527da1c52200c50324760fd609b87bf0a910cc6628811321f648d407980f9129a4a842434279801a3e920a8c64326d21fac2fb9145106e1b8c91380ff2451003609883df15320544006817f156900360a8813107be1a7c57f8a9902620f4c57686370262053c56787ff02120cc44858909001a273c5748aeb04f2314457780e527f64a1c57b807323c2193439e931286631ffc1cf89a719ba09e466f844721c9061e9b487eb1d8e49620a8cd3d02a204c424888151116275c462818684f3213c230815f082e10545d783f3098a06266bf827882a304c41e98151142234520a8c13107a6342c22983df177204243ff8cfd092220541cf8847062e05341bb89071216242448b8423139e1004a6c8873081a23a4491888a82631f4c57d8afd11062bfc0a88131288647ea098c45f02a204c4a3d8ae925d60624198814f159e1c6c1fa8d051a260ec4485842329b202f495a8d1c87eb0544098814f03120fd4567445f82a2510c0c48331029e2b3c38d813118420fd69a28bc9097a51ec11e88490d224cd482183e910463ad42ee80851aa90cc60a88131029e3434567947b047a33ac0db92ad1a522f24975884925c64cd495a88231206483c69887d11b9616d47f441898262053c1f287d31176062452c8a5d1106296a0c4c7d315f61f4c45d813108ea06240a78acf11362674432885f181e1dd43bc80ed0ce619b442186770cf6212c8f68d2b02ce0cc4459842d097a123c41381b708be4f443d9945f26ca0fd444187ff1a622f5c69143f59a32349469985b71fe63fa41fa8fde88bf117c3d4868b0c26188c312949b0e29117e3e18e0108bd22ce42f867b02ce0104432877523da19dc3bc8acf098a50cc05b87b70f6a2ba4459801d012e4d940db81d51cae3c5244dc7d3117604c423a8189029e2b3c46f84c5113648ec0b38c510cf62ba44308bdf0f6e1ed434b90c091371f4c45d814f159e04c40c488df098a11d41f48661027603cc57488b3243206dc22788f927a21ed4a05889a91f33a8c750949b1ff9237e25e88df07d2461c07c813b01f604dc079813311f2267c3de898110b6075c35e8822933f4f4497d8dfb0fe21af42ee884b0f9a1d1431390d7185d23e6700898125f61c0c3d38bd491bf48ec628848e91771f4c098814f10924ab445d8a4f1a16341c5e492e3266a4ad418c882319de483c68487d113b2372c2da87a7214e3f2c19d90709177062409887d328862ba40a7823d23f62bec56781b7266a483c4ec8dcb0f4e117e34b8ffe847b075c700880d13b1062618484c515fa053c09883e9024a11ac22f842d0fa651ec23a84910fee08f408688bb1a7a345467e8847029a329c18b928d120e242448b89cf080221cc20688e7118a0622459cc2b1f5e30a2458c17902ee189433d8dae913706dc44d888308a2240c7f3489b9a32340418b887b88863f9a413d4bb19d5202618493f688eb11d468547d38262053c76583e88d17054ca6884798082059a098c15124662bf445d815107a22a6423c8151191a48cc57e814f159e18f40988cf519fa340460d871b00ea3ac435087f5020a33ec2d885d526422f6c57b4131826203a457d86639d62063a098cafb15fa18f423c8151191a48cc0a78acf073e1a8409885b10fba198c34581050fa6349438d80750bf622cca3b47d3820a1a2c1cf87f50bf62bca331c63d185a30843fa871b00ea226c41341318d4216c4758863d029e2b3c1cf8d1f184e1c6c03a810502624c84696447995fa0544919869b11bd08f66168883185105460a783ed15fa2bc44448ecb15f5053e11e814f079e0f5c578815121b211e44429529185911e6a948c2a82a308f40a783cf07aa0f5c578815121b205f45de415195e22214a97414f82a23b2c0a74439885e23920a8c151223e053a1adc7ff021a10e420d8847062e3bf20a8c14f1d6231920a7c23d03be11e4578814f02a2212443d880f1a164584574843714b24cac90788f92286202443e94d71a7634d467e87dd0d92342c3e98d150f8e0c5c80a906d20de43c492786ed13323e6c8349151033d05460a7823d109221ec407914308f22bc444483e7246a54c20a7c47915e208f41cf952d07ae0f844d4818315e254b44d481df14ae295469e8d0b19fa4d4434487ff087604244d788b11a2a106c8738317108e241c4858ee711fe0034331814f02a2267c1ad928712721b6c0178df126f922c657893d51852057c42787e3133a10543f292ec88f308f445844759a1a220c687423d88f208f41ed80591e8611d4510cafd11bf2bec45dc88315fd11d62379423179108f668d84791bee346c5788479047a0f541bd83871776)) (q (ReplayFast.packedGroup 6 0x13761808a0289970f7c3288807084e23e447d8c1e86030c0488f8a1486030fbc2698301099606049b4878114822a0426e88ab27e5137624883ef0036009c012802109ba291c423843510da47143f98a3925464ff41ec8a331d1a0ed451b44dd8ca2176c26a84dc8f03194424885db09aa221c52384dd900626ac4a444cb86022f1c0c08a1e86032a4c5ef8bc7141e134c26593690602276c5188a2d108e10d4315867f15024fcc68b89c912ee289c3fe87f910822ebc437936f0c9a1e045128a2908fa42fc26d84dd14561ac43bc89950eca431a180c4d326d21a4c1f793fd246a29fc216884313f20c04315867f143a2a0468b4bdf9526221c50e4bdb823e0094010943914d3033c87d493f89b618c45348fc9025224fa5ebc17d13c52f1e88f818314292f1608492c9238926be1eb89ae951b134c9b48a8c9787134c26b858497831a345dfc159233d2ede4278bb6977b136c77f4bbb82b212225dbc69302be467a5dad0dd21f611ac32e4bb3844e536a5d8d23521f611ac0674baf900e1a4c08f946a97530f442604b918ce619b43134b7f8c6647da52ec7490dae1d9c8a9937c94af1d549bf4a539ae610c46ea496b981e247426986c6904b0b0c8cd460984ea360a2cac22321c115be343855112d615ba0c3c1872642054c0c385951b6205ca2cac46b29c2061c7658eb128d90d7e04b94b50cb9061e230846b160a061c1af8a570b26044c87d80b929521184233846b08de10b43498c5101ca26c402080f3012e38749a3886510c250fc339884d10961fc435986e1102600a402f806900d6031c31387a50c9e04ec3dd87bd046e16c418786090b2a355c64d94d319d518266ac8c9d29a633b22cac8832416294ca7d8d6686bf061c2358b0f18a21184233846b085a0d7c42389b1160616545e38bbf0c6a220ca148317139e419c4ba841f257629745d4459596022c44441860886bf11ac2378b12830f11ac2378a5706be061c589435f88c211ac58241878c3a3d4c230846708d6061c5e08b91177e314452f83a301ca2f3c5e18041268e19fc315886510c21f64916884d06be09745d4830f0511061e216846b08ce27c45818b01030e1ffc6288153104a51b446b80e5179e006448393470b29297e0c384d326d129763bd910a94b71cfc3de4a5788d62c3a0c3c643030d295682881ed1ff5294e6a98d6d1382351a4ebcebb03d63da212cd113240e09624b4c231260208ea0c4c15f109e2ebc23081770986105420b818901cd258607289c09137111c304c7ff12c24712200c4510e7509064b482411daa447c54c8afd236204243fb863d0c2643ec05c8eb1031e175435085b111364c8498d8af715ea1a1c27e85510c11090657689d715fe4dd44248241246610024ebc9d7287225a688f896886631a0c1984a4f83c64102510c67d0aea49a24ebc9d71d962a624ebca2113ae53b2510c9d714422ba24b4c695156a4c6c4b44a2195e2049488f8eb103222bf47588a210fea003460d8c27183a0efc5e28e0925ed28863fa86a11d62447c44d86890d2a0034082807f149e03945758a21031d293e00681671c3a19ec0aa885f10c245742c08f3b19ed28863ee83bf0bf5275e51089d6946b201c39f83d7107d2886574843f095e226c88f932126362bf45778af715ea1fd44238bd693af3234578496192c2235e084831711ad27063ee87f7074e4d0a4dec3d1256d26a6043865692d3003457a807f15f915be4a1856e9247044ca1e445fa22e4df2006c45f001a226e34d8af2801b003422f932115ed003644d892308be003476589bd13522ef444287f515e225a426484c306121edc2168ae910c2210c5eb49bd88be226c31c800d2362184c4e08af113ae1fd4264931b137a1a2c2618309156a10b4574810501a5275e4918afe9353117c4d48bb30b9a25a24e0c89b1246221457f49bd95ea4c6c22f49af823e201c897489b91362bf22b0c96512b215824d4cecb08bd267e93e891a92d31a8422f492388be242e8d886111b961a8244dd11f08bd21ee57a85b915e5117e44d845f15f621ec30e8af1110e2bfa481c7830b2d23ee08b839908ba471a47cc117028e447400348df900a1c9c41f48bb88ca001a263c80510021f1496f87c2875f04241d7445f88be4b6422f8af110f6221c4e0445f9136003426484c710f60c4418492ef0fd62bec3ec8a9915d204245678aff031e2bac1d780e908be241a44dc87b1441131e576889b156a0034233811f158e37d42638179253201a416188bb0622076245dc6bd10220cbc1cb489b9c4e2bea43dc89b10f62bc4a218afb1167389c55a487b91362bc445992e30c3a1784a1f8849001a21ea44dcafb11122bf445d8849001a226c57d88e1109229fc0c08a34918b454c0cf48bb95f6222494e8afc91672bec0068849116622ec69b8a5311122bc443dc87b10c122ee45d94431792134c928942291772bec578888914b62f22459c849001a4a748d4889b92d220e2445c0311ea921ee57084c8904f469ca8f89bc8fa70084013812328d511d67f681f91fc1117e3928324880353bc57843799fc63c6c15190048663136c90041b58d22380452f949a829f06dc43d41318bbe176433a946c801b04c4006814f253a200c32883d907be212434881b5106e0cc4a0188e08663200ca2988492286121453f88e0829f0034098929d1092) (q (ReplayFast.packedGroup 6 0x39aa4b4cdff005e39340fa8bd7073e064c11d8c1d1cc64acc13788cf12d222940268076983b00bc5eb85d923be397436e81a1119e229403e85190f66397a4b4c1f5073e064c0cd88cd1192244c47883c905ea0d9414589689837143c28e851f1cba422472f4c01809e01e25f7ce61073e185c3058e69107a20746554bdf801a39aa095c12b17af0d1c72a43cd9cd60e7c30b860b1cc220fc40f83cd264904ae09583691ca217741b28bd6825739545ef88cd1226078c2ec85df095204ac1e48e1b024a4c72095c4a902552f7e0f185d917be176436e86d71cba477c7314bdfa9fe067401b8e5d23be2f6e5e08e5497af177c1964bc78072176c2ef8097220d2f0613982671cc516ee3058c008827137c20985ba92ab15a44aa4bbf8dfa4e748e58788976f0f046554b638bb219f23fec021004a032a1c2c385070e2e422d0c68f0c2a168433e434ba11642b41a590ca8aa7121466b848a86a3154c5db83511e660d3c7ad43398ffa0ce475647fd96c61ff25dbc55306a20d1c1a58f38976b067c42a90a08817102c8aa49ab842626aa4aaca7f0a32457c4aa92449763202c8ac45298a2e271a286c5030a5214342c24bafa64203525c7c18724691fce04b859f00d21fca5b5c6cb0dea264c930871e965f18948324a8d886630d2545c03124192a0e22294f4938f00dc4e348b188de22c21adc3a106b52a06518935694ff1b54a874a738dae47c2271c6dd09c51e8e13287a284f30b6c13c455d8aba2cba36cc22f2a090a5636c829494df08649e94a6985aa47e2354c4d70d51165601e859494c70a048bd4287850e312a053c0a71af5296605394bc949f4b9406a4a399ede0352518ca8301a928b65418b8e904318bc4104a2b8fea50da514c27327e9289e31794188d53390c06a43c790221aa21e1c3c3078d28962208d1089c700dc27148bb8e12086c45d8e2a943f20143849380941f073c1cd4a078946451a4f1c12d00f5271e36e932d033d26ae031943492fb121c0c3848e92ef002400193c92199253602291df0b062fbc95e492185ba4e0a42ac6d721991e8e1488095278d1e067d98fab10323ec223ac4750f0253240f481f11f1d11d63d1847503ea07f47f247a39ece3d8c1018f6c8f0307840f38a4e82ef1a4c33e861902e905766d2825502ba05da369d49315591b1636b937c810b193c0428140838323240e046c385ae1b4a095c12b07911a6617b91a30375180e24187a301923d322c8c84910f915863108c1689bb18bc2ea868709fa158206ac4dd01aa368450141b3a462296206ac1b3109e2f040d9884f09ba035440a84d30d8a05f40c08a2f24a2208a26ec85513c506ce0d989fc863724843128c9e81ab1a643c081b314ee03542c88a9081ab1e0406a8a7b0c06137206ac8670f02180c52181b314ee286450786c3004a1afc0108441129a2a34a0180d50bc20c6a4a6c0270d8a0cb40ac849110ce213ca0184150832123415d93d681ab253453180d50f4a38624a6c80708e24ff46a683d91d1229341da8a6e8d33447c50c4603836628643c0911f176e29da2ffc5b50d0217fc301869912fa271a487c3d3158d23ee32685488f0306cc4fe88fb0f0211840d989fd003625341f947818f0223ee50189f910ab06cc5db89fc8f0336844f1459190aa1a445df431b82b2009ca3641b3863636840d943018d8a1ae43f892e28367278c2c8831b0d861afc549869f0f4a06cc180465fa05a40341368f80897f409c803826d1ef50c06983801b004a4d1c76294e683672a4c35f86c306361a7c3d283ef004a097462884d30036135c35c8781298e061c9a381b32842539c18784c905121ef411284be83670c6c00d8025268e219434f80210d7e32340ee8a930d861e94628865f0602283c2e8808b016a44540d987bd0622279c7618783143906ce00d802101161afc36183ef004a097435c87450f7225a40d985ec8f03009401080ce8cbf0c6c01091b10c262ed20d9c01b0d7206cc4f6841f16e916463c0831b8b220c6c34d8a148637280c18d86338306277a18dc59114060c0401280210c9e27e40a98113246a05cc18d8483019d16465018633140e16449ba865f17ae277a32fc025004246c43088613121e29a22c8d31b0b223b2c4ef459197ae0c045078bdb23621a8430985b121f602e450c863b09fa1a1c47d85910cbe15445458a73110a2f1247dc95113a250ac50e4633940e28544d58a0f11f6280c1808633117225dc4208a19285627e45498a1c9357282c50a89ab004a00840678a0307de060c4fc94c713be054c629817293f306044f149ab816a280c47d8a150ef24ab44f6841d07de006c01286b92a4a3c2c0d78307060226aa4edd02f20a2099485c49ab8306060424e816713be278c09d8133063523ee5018301135623ec444888515262a424d5ca030602276c4d58a0293b72a3c0c08a449357222450a48fb951e2a4c53e48f9a85a4454766486d823e05e23f9c2dd019d13766d08a428603137418087f3223e277c50a8a1d10da0094010846f298e4bf4067486d82fe278a180c30110da280a455c9f9191a278a436c86d1b42278c0c3948b13e121b6455886d13c522ae88f87f31fa121b664687f313be112c50789f90ffe4fec4e7890911ae27d23c0c1130f011ff675687fd16d60ce23fecead06960ce23f9c61d09b91e0601280211761) (ReplayFast.packedGroup 6 0x143c0b5939f1cb209e4732419b8256394c08382290676384c01980f11cc21b440cd830f063a39040f386fb00ae1b6c46488d5131648e438e8365102a0f9218ec19b060604ac729810704524f041c18e59006603c473086d10336097c0958e5306ca0df472883410346231c47b831d07e239521acc6fb29950cee5e38106853b00fc99342958da2079c37b40f1820e066c12f812b1ca6176411793611cba00dc36e829d1c360cec73485e306b2068c4678933112e0a54287808f024a03c214ec1070bb204ac1e68e52820f19c430a860b1bfe0a7427b8e5f020e1b7c3718e630b0a39742a285690a322d52083c29d1bfe15f40f28e410e12041c72685978f6a1ebc9b8457d89ee397c6ff857d1c26013c30a86710b52041c726812b1ca60a741158597005e1b6c56f8ae3119e16dc624457d9bfe0a740838e4d230a39040f2802f0db6234444c88cf126613dc72f819b04be19cc33885dd0bb617643da87af1cc639943b086d714fe357ca2f8e5d0aca270a27bc1071c9a1ee414ece611bfe00bc0ff86db119e22940838e4d0256394c14e8e6509ee01e402780531c263904108870f104913de2558dfe853b04ac7298dff005e041c72686d103fe1b6c46788a511a225c414e8e5f1132066c12f939f0afa264c731429d8a3e01e402780531c26390410888250de61c7a083cdff005e066c12f812b1ca607dc36d88c711a223248d5897111e216fc72f81071cca16f417c8e4105160a7472c8a6f1cc21b4448941079bfe16fc72f802f03ee1b6c46488f111a225c44678957114a066c12f8df90ba613dc730851f020e1be617f818300f913de3818bc11bfe16fc72f802f03ee1b6c46789330336176430a860b1cc629fc72e86e3008a13dc05a945a8b7f37fc37c84ab1cc21eb46ff86f9095639842df8e648df337fc0fb802f0db6233c4528c011c2622ec73087ad1cc237fc73286f91cd522ee0fb802f0db6233c4528c011c2623444b886d1273e39943f98e410def1bec38f45979bfe00bc0c988bb1c9a07dc36d88cf11a222944b885970dee398436884ab1802233470982350fe64e7c73248cd9bfe22ec72681f715b622ec7268dff0b9e165a37cc02f03ee1b6c46488f1118e46ac0cd825f0256394c2de8a071c82396416c8a6e8def39342df8e650e062f040cd8193051116fe01781f70db6232447888c72356066c12f812b1ca616f472082190e120be4145829f2336384a2dec29924fd165e01781f70db623444b888cf12ae229434a8df90ba6176472f81071cc2165c28785191cba0114a8845978256394c01781f70db6232447888cf114a066c12f8c0100f2384c0298e4104321c248cd828b05f1041e0fb802f0da2147c600871f0e4616f403c807d0b7e1bd437c86f70c7a15440838967129e165a45dc8bb1bfd15f62ec850f0a3a39742be84f0917700bc45d8e6103fe1b6c46888991199244e37a93a2919b22ec73082f51cc6066c12f860b0d461ec44c98e649177182c3dc86a28db7066c12f812b1ca6433436d86d11cd20cec73044ab8bb2306a1e6c5df007704dc01d43c98a3a2a2a0cdc19b0fb219cc42f42f58c164be20cdc3c90256394c73485d90dce17743f886750bbe066c1ef946c8337066c1e484ab0256394c734833b0bb21b9c2ee87f1102a39ac00691df0c2a182c17a803904521edc9a385431e9d0bd672e8e610da218543058dff0a9207fc28e82f50342516446842f59caa19d43398421083e0bd420b8dc087932f6c5ef433b8bba176437088310fe1066e0cd8e4c85eb04ac72985df06760d547288e6906f648620cdce5504da2f7a095c193025639045eb8e55079a3934253826d03ea263c384819b119a232448988f105ea0a2c1e48e13053e0a6c7328e5917820a245788acf117637fc0978968978317742ed86df25b90f263848e551c9a129c215919b06ca086c1e4812f1bfd2e7e01c806304364f2a0cdc3cd1c9a07d472a826d17ae066c0ce84ab0dae398a4c7c3cd1c9a07d45eb8e5504da3984368819d119223c425382fe8957176401b91df1cb9124e3558766879b0f3473286730f5621821e6cbc10efe124c0958e41073e19c430a86190c1639ac61088691cb230741e68215230a22ec70985af1bfe051c0fd812f173d0f363058e6b236239542558bc102d22f5c73086d103fa1bd440f871d131e244c1e64bc197823086610877f092604ac720839f0ce6185c3058e6b10f2308c00387091cc220fc0fe881f19b5308e3bf86730c2e21e46ff81fb15cd30860958e41042a39840ef82130dea30825e0cbc1183a39aa610c6d117ae17646ff802f2a0223444b8871d0e3e2074287851d1cd24a9c72e4c1d892639540958e41095630746108709042a001c6ff81fb192a1e0c6634c21873e185c3058e61107e207c6f38d62983b3954255877f025639041cf86710c2a185c30585af230a398441f881f16a12f063bf8bd7025639041cf86710c2a185c3058e6b178216bc8c28e61107e1b440fe881f0dea1c74572898b042623248478dfe9783124c0958e410cea18645e0817311a601a418881d49783182c8d88e6b092639541cf8c1d0f0631f41878697001a397c3db8bc0983b182c8d88e6b0c2e2c3c34b88831cbe30f43dc883e89270c2472a812b1c820b0472c84930cea19cc30c82c302f6384c1628e650c2e519c0b58c6f10d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219261ac02f185f014c37d9266985b3b641338ed09857309c1a092ca984f3d141308f40984b099c13683531e79308e816829f1e2d05be018816e98432f1c8eb42fda2e60bf260fc4bf04c63e3260ed02704c2412260dd317183632cc8284c1ba0e6098c7ca45a789aa135c2d380d496eb2dd460d8c1d04c609c47bf4c1d9f2209ac7b84c1b96ea31c4139900a98271cac5ea4c11813622dca4e8860981b1af439387f097e70a742a14bef978e1b1a5f1c88311352f7e4f187c697b7026c8f54bd793c643d25e5cbcb1f4e4074130903c97972f2c801826d1ee92f2e13382631f0d1c0e3e087030f892f1e42587e710bd2f065e08fdd04c23f8a5e0c26d04ce3f6a4f1c79b01aa4fb21ffc9e307fe30ec2258c8697431cac8f64b9d8cee4d948f64b81852e3f72590c61b0a852aae32888df084a1ccc41d4a8d807a45c2545c651183e045c21391c71555278e1ff8c6293874a845c1498f8c8a263a4d6c5bb2361267e12a8da5014a05ca4c7c8ad133e24724b4c9691a86111c6a04969889611446bb49578e4e10924a9ceb11d960402208c411242a105a4a7c63525750d3e83a8fb5129e0d3c1a6909b238e3d5a4a7d0751f6a0cd482f491398264e6a47ec8e11922324c2238c9c91c323842258443196d2386657845119810cfe608833f192121d65ce84db174121ce33b88750b5d21ae2d385a90efe02e44a988728ac3230439e85608cb31fd431a8d930cb221aa45dc8e1117523de0c391d88ed724c43b5443388662a3447b8443089e316a47bcd9f189d2336429913707820ea45f148bb8c9a200c91248978c2e1d64524488f9ea2223c0c1817d1591223e5a7817f157d167e16b805f0b3e028605080ce90a7214c5cc91371749214e4298cb107663332429c3ab226e32d2428c7af0f62152a41ec869093e36aa3fec6d103fe43323f6c74d054a09123ebcdd71bd6221c6f647618fca1f5a390c69d027d1bde03391ee8db7083c490426584ca0a443d1931505f11b361448b7500191a66428885311fa2e022e9c6fb112916fe1a8914b06710f361e68ec88b2f072c1cd45498c8615222bec4d501aa1ff43cb85ae8a9315243f6883686cf0e941b345498dc61b8448e44f780ae1bec14b926c879b0f347fa44ab911e3fea253cf77066a404a24ac2a305563fe220cc91512490fc676c81f320950f360ff8f6886d3177c7cb4367862e415a1acc2d31b490cfe64e84531819051614c8144824314cc090433b853e0be218ec7f924a509e671681f91d2508860f68358837f08cc23a8ace807f176430a860b264e13c401f854a83770e0c16c8dfc83371c3c16d81dc828f083400341458dfa06ea083c293274103c6499899b13221a9438f403ba67e1c7a016ce550cea19cc2ee85df01e2105c20c832d06ca0e341bd845d1c8200b47268e53094e07a401d8e21111a398c138810717662f1c7308e130df60a5c34c410780763884021802d1c9a394c25385d90bbe37fc08381011c3604b41a48bca820f1864305814681e339540168e4d0bba177c30b8619065e39440788e59092a0fc40cd81071ca60e5c19983671aed041e6ff803b1c42010c0168e4d0bb204ac73081bf040a12ac65d80591b8103c62ee85df065e03c47288e550076388430b86190086066c6ff81071ca60e641998221041e476a083c03b1c422234731804306ca00b4726812b0706398472082050d9612ac02986fb271a48e2078c5dd0bbe0cbc7288e55007638842ec8043020e0ccc19e833f01e2394c70d81451cd1041e2ee85df065e39440cd803b1c42010c72a81071ca60884095c22523b5041e0cd8dff00763884021802d1c9a080408391db0255041e72a819b00763884110820f1c820da408342219bfe00b4726803b1c42223473182710ce6398425581bf245633d20dfc5d90c2a182c2a4854b0afe2e9a0cdc02d1c9a395401d8e21111a398c138804317662f1c7308e13033606fc72984a7040608841068e410df60a5c1b48698844300b47268e61040600ec71090e117dd06fe01d8e210ce61654431419b8076388419980f10446394a0a2c10107c2493a095ce6100e600ec71086150c16470c72e85490a3a328a083c333162900b601d8e21050200b2078c03b1c420cf419f8e1b245a39a2016c03b1c42041c18c80f11bfe00ec7108107222a386c01681df041208741108e411ca6398402986fb0256397428e89e3114246ac0df836506d24654728412b807622b4710410781e200ec71086170c1639a4083812b03be082410e82211c82394c730883d0d9a20748908e610df637fc02986150c1639742a480310a3a1c844c48991235622940df807b074a3632095c03b008e3882083c03b1c42041c729821d025645dc730412b9c3600ec71081071ca608748ab8e5d0bc603c430c860b0282185430580f10e2e15246ff8e5d0a3a17640948bf2820f03c46ff8e1b005a00ec71085d90c32182c1cf812d028a041c0ef82090442390473080530df61b3440e8b211cba26b42878d78820f03c46ff812d007638842ec91571cba178c5d081ef040e390473086e50e12165a078c03b1c423a9c01d82811c4100ee2ec85df0256394c08380f10076386a078c0f11cc21b44083812b1ca619d42ed85df0c3200cc19d8e1302e6066c72681f900721b6c46388d1235625c41ac8e41042e018c0148f4f1566) (ReplayFast.packedGroup 6 0x4abc85284331862319a219ceb1255e42947658c811a690ffe1ff843308d23a6c74f8449111d11a66078cef18d911263288807236e109c8798a350e7a29aa219c3ff1006514c1ff8e9b1d3e10cc4478803297e194441d811707b2109c8e38cf887ff2b2461d90de836b06d422483ff061211a488f911109920f7c9988b7b166205341fe8b2287ff11a488f83ff213a123c9858f53099621fa234d11f18c6321c23483092222132462b83df1a2e2e2a234d11f07fe427424783d32616132c2648b89171511260da84491d961a6c8d893210c7e4abc852846914aa0c2426494ad098929560688f29031e2d8426d8c8288d31a6c8d8863f255e429431486a126423b2c63c8c7b18c2211c234830920a21324262839f1e8610b40478b931df253ac1028c1488d342945c280d11e522e1c828831117121ee4047909d216a53ac2258c36889333dc56441b588d2447c2348ac925fa15f45b988031ea64cc49c284491662111484e887f11821cf432684bd216a06d452a487fa70a023c77c8aad00ea2d6a234c46910fe4c848d88611261e03447948b6100fe33c25b0cb0b017a2d8243fd3211d961a6c8d88eb1255e184435090a5261e2e140688f29170e41443d88b8910fd2e1e0c78ac1158a2b0c5c3829f127d2e2618884bd011e42040978ef8970f30dc26d8c3888d351ec234889317121f7c03f8c29205d11a6a3d8893170e4cd2224c46928de42742248b0e99ef30ec5bc4cef89124b1484e4c8182fa349a618cc3116a131e663c8cef1901318667b8c609a6b2b0c0c784db1581349e557807f154d320e03f8b5c98f731ec64184db18e9345e44d8c4689570a3414882930955035e06b867c886710cc242909c987701fc5b24b898fbe2e248174c299a6a349a5c4cdd31a2e35c25c3cc3b18c630a40769446970b2e1c5c484db170931a621a8abc98bf2da46a08c5f086a31a26a0c441089a370a633cc6718d134fe01c929486eb0dd40cc4a0f9022283a69ecad900ea2d1a69dd02f0d8642ea69cc44b08a2368a68ec80b064e479268cc5c71a3a4902599c46b166603246dd48e5890e35946c48dab1b92110c4724437886e10c46d145979022165a255d0bb09563ca2689c77b1a261dec87c4cdd9a32337269bc74d00a61bf415281bd23961e1a21bc42f086e357269acd6b047e373265fc23f1b4606dc65f4c8f9c02075c6fe880d02e619ec43c49bf85de2c3a48ac91513690bc658782f115c522763ec89be875b0eb444e8c8e8a1b14042864af98dfa2be21fec84707f92ffe2d38bfe8f9b1c2c3e64ba589222e92606c6b318192e6e4038b9a9a671b2c6af48cd892223324aac03112a92cbe30c8b2e9a6307cca6147fd805e1ff23b0c8010ec129fe0188a7e8a630114298455d8b8e15723c5d29d0f161e44a6680d5084934be0198d949a5b07cc9c743f582760fd2695c62b224d2dde3478b7694a70a5ca8c43fd888e0ff221fc43f14a534a636890fc9a4b0aac723409f8cf2027a691c0731ed5348607490589a3f1bd49314d1d8c42202c9324d1b8b1a0ac45df4d19885e10dc58248f9915a23e20b0c0f502c1256e347881112b534462a88d1095c32b843db8a4e8d33135426b8c188ca71a643294d17847e34ea68ad07d203a0aac78e4d13849633aa688c5b324a9303e2448c592139296e9b484d30bee1fac6078c5b14b517fe3c185ff28a1343e9ac86cc9a1b16a406a4d098e4e1f0a127c68725610936127824d0d8e00a440893b499b312d483a482b8c9e20aa3edc4fd0b661f6a66bc1130d264b4466b8cd90051341e57f82ef1625341639e89ba9a03429c7dc81e71fe533fe32689ba99fb0f5c96a443f887e10d46ae4cfb8146189a67cc199073133de62e84db18bd336666c843c99eb11f4a8d4cdb915202fa48ac905122a336a678cb1115964c840688b6f017a3ca2677c4db18e5126e84e849b210124f624186031bea03544e144579e3624f4802411187b2035432888030d221cf4418845722ce1774088832899db327c1444111803e04449674ceba3820a222bec4d70af9337e3198a1499bb2ca42188b0299b70dcc14683f899b319d40b94cd7a5a2031c0144ccfa4620902665c7ff11ad32ee28187a4996f1fd4069c45501a532ce02c92e888031ffc2004caf8cee217a655d46104b532a63a08311221921ae0a68847089a21aa653c5c5261a3b1c5ce4b7387be505c5b984c890770f64403883a994b005c12e4ca387a24472545d1ed0f91132e8db873f07be194446f84cb15150d5e1a4835712d930662d780d4860b0164182434b869642b4845834706923f349168f609737045c1ec94628ac3172c2b0487590ea2e6a2d0cee107f1028e03586150cfa168405144e39832138a64fc04323b5324e77c8fc303fe42d2648c42510c92ede08f8172974b2e945db4c6f95ca31bc6384b999b36525c6c288831b0d2e565cc83b707422e525ccccb1074a2e625d2c3c3076e0ed45d24c7d98fa22244438d7498fb35cc4428d7097a70f0c86d4bb787862f4c5db8d8698e333346658883199d31be444888519b1307e6e48dc51106371a5e0cbc103c2079461649b98c8a26e260ecc1d0fe126e609b89b8983b539492848139952328c2dc8ca4897f12fc40982671839204e60f8fb88f9b21dc3e6881298b71dd43bc93691492012491392bc987b010c48dd1711236)) (q (ReplayFast.packedGroup 6 0xc7c85d939f22e60cea24cd0b9216a1b2c8288043012e02dc13d902f0e960a6c7fd87f30f790a6e14686fb0e3e25c4a7e41b1a0a242e498c81b080ab414477c90b90dca0154856829b09323ca41329485205d126604b8043016e09ec81790ad20a21f043a086db15ba3fec2da828d15be1e6c568429ba21210dc852856916a9015682886951df2015429d852b0a1e14c4852803100861eb485d829b1ff6083ca6f429b80a616f462488da83633ca402182650e0e40ba02ac6e5008617443d6858721761d2402a8ffb041e06c202ac5bd23962be2028cef9217202847e1805120a20154017826f03ee1b1446788a50a1e1b5c24c807c80ab3be485c8fc301420144828826f03ee1b1446488f111a225c446788a50dae00bc34a8055093a42d414d94eb18024e7c14a8f2921761fcc7fd429ba1723f0c828826f03ee1b1446488f1118e45d4022829b205e0a243d192811e510a6e04d90511d363a7c2e887bd25a616643cd90f51e52102c84e829b05f112760508fc320a207dc85c826f0d8a233c45288c911e201543d68a5d217512660c1923c843b127491e4055a0a242b421b86f880a33f0c77c90b91d363a7c10e825f04d240bc04d805103ca1262028d0b91f860874134902f0136097c9a990bb0dae3be4028850f00aa42b4a408041008a3d7485287b9216a03ac9cf898b1a5e2324027805325663ca47fd8f3b1a920af491b90dc80ab143c134902f0136097c9a990bb005e3a6c74f85b100aa3ca40278079114246ac9ce84999ff60ae40a4405581364d4c24c82bd0ebe4ae41af4051a172026c9a990bb0e921b5c017818b0d2a3a6474e8535215a52042e88041008a1ee42c38f5d214a42d426685270a3a1bd44c4898b1a5e1ac44b788c9125e014402a87852566540c27087f9108a0d0431587ca8a6b026c9a985b10a6a4294a7c87ba8a6b10dc85c85b10ad229fc66889350f76229ca40853500823d7210ecfc30dae3be410e90ad0d561b1435388d1008a2264a4090f1205d1aae3dc8c928d4f429485686d71df2067c46889710a4d14d610a822b1ff6420402993fe8a4f1ee43d890b5217614749cf421d9f863be474d8e9f0b621a9c8528045043a077c64981e503f653e429a85271ff64204a2d8709165e22441c5949b09420c0c73e421d8b621b5c77c802f0d8a233c46888a512e21aac35986e30dda42d485e851f1a621c7ca4780791ff61bd4840804d2176087482d46ab808a3be494291cd0a1e190403c804d009e014c7948ffb230a0b0c2bb865c8d4f3f0c36b8ef90a3215a453f89c71266324c4cd8d5f0f5e42ea122d377217618fc17c88f311de26348ba82450d4e1aac38f463f85220a347948ffb041a2482141c6eb0506360a234c25f22e1112628b84de887f00f402f92d3044e023221bc51f0a3242d4a7c90a48863025c79443ff8136052215bcffb0e922efa15acf430991091e5e6912a8337143c2e840a18336028202ec70100ba06f20dac2211ff5066e74d8e9f109e48ec9189288814306d40a980a123621a84765869b0c2618fc2e4816721ba43ec04b804124ea02dc77c825f1e7e0a2c16f82c705b242ec8288ffb0b7a07ac063d1ab232d02860da80c7287202840cd8b4116622dec2348aac833706d406392970182032406280d529ed047612f80b6818f02840da80c7048e414408e819b087e427424e8383161e3fec14c828d1a75091e0da80a1018e32341758b0f033610fc84e8b4116f6091c5568a35108e4274175823f1f4a0c3457183c1210212ec1c189251ff62104152886e848f3a6c74f844916f250ac4ea89290b260ee425d419b818e32345a7411da4f6031e1ff811d20a213140c384ab205e031c49386c30f7a42ec2158a6a818f3ca406390fa823b0ffc1878311023a36946fe902f1ff62c3c65f90531a15047674d8e9f1e5243eca638613030e526c7fd82a3146902860da80a1191a51bc2408431213902860da91d3036a22c45a780a120a226fc4498afa818f047414f82972176066c7fd40a1818e2ddc4588b4f10a202e4175850f01422c3c21b824716822cc41d590810976249447582b50efe0adc18686d2856f2cc46fe91ff15c50ad617582b5056e08fc0db821d15c5091e5f68247061a3694a238bb8848f2f846fe91ff1745028606388b1169e214474d92350226193c587824701420c3485986d39b4a084489640a19bfa44b42f580a125360f94a89424790ee243432e40c791622d3c42887970186031c4068247161e10dc84e86d316822d841868fa51b4a511a369ce9b17f61b4c43f90ac848f054c91a81130d5e4abc8528873048e44b464781dd0426084435f872090e735ac6b484db1add20364068b0e90a34a5c87d94c7161e184c3118625023a21444398b778ba242b45b28a5596da16cc5ad48738f2e21cc43c48519e522cc455683ab21022d8410882291ff6214452a4b6196622b8c0ea91fe94d70a647fd480d8f2e031c4c38677255621e4896880d03b922c60a988b108de059c2628041012e0c3c05b4a55856242ea2f5c75d24210ffe243909d087e0ffc69c8d60843b077c1158229043a084485a8ef91f863fec368937d0bd60a52218cb4f168210c458745e38bc6429251ac247205d21fe4248b7688d3226c59143ff9baa36fc2218d72836b06d41ff4433957e2c1c05e8b4a87ff0ffc34d8eb1223e) (q (ReplayFast.packedGroup 6 0x22646af90bb00ba041c817405d8b6201cc74c8e9d0136167c794829700ae532c02e81b90dfe149449d896506e20dbc84e8a6920cd0286078888d014110de0de828d205d0f262c0800881e342e40508ef920a203c412f89db079242b421b934d06420a2c7fd9141216a24ac9c58d30886f42ec456843687933be400485650afe429421b90bb269a0c841458ffb0792450485a4437a14a1b5477c80090aca450485a8205086353ac44582b7a67e4e7a078c0f100a21f148a080a081e342e40508ef920a200242b2857f214a1b540289141216a0814a7580f111150a16828849b09822bc2083c74b0daa4de2050cef9001202848288fc303ee00bc2b285810b0642b485286dd0a32271c26f825f183624d44538c0100f23ca40298a571ff50286004856520a242e47e186d704de3be401781f710aa234444c8d5f21762324478876905f21d2c145902f016a4d32028c0b5001302840288009020e0a141418fc2850b041c1428009007202dc3da90b5013a025ca40902f056e1eac36890ad1e5242ec2d5858d0e9a0aac87789a3134226348c7840d0862065458f44318dea2efc38f8ffb0a1e084c7a742b78f6e041e4468106851f41448178c1b2729041e0048107215a00e4147921b016e306c04b809d10f62bd42da925b15ed0a3e00480a90369091636886fb052a26244c591ab119206f400090cc836b00e49a341a1a696231c8d59175252210347fd8f290436515a083cfc320a200e434a81a12436041a0d0c69504fe041e81781b50f6642d436881f9020e143c299939f214a262c464934a820f0a4c3d990b503f217446be8587214a43bc6db934a80132234004407d8b1a2efa004cfc3034242d43688c93020e42b477c8009050a3a6c74f94e700fa151c02286e9129a49a428191ec80fb147c3d590bb0dea1c7c4c888a500fa2b6c1888183168d06863da8008820f1edc004c88d0011015601886cf1802492c9cf40099df23a6c74f80550012041c2a384d3008a477c374894d0a06141488291b317dd041e85a90511df242b47e1802f03ee1b4428f8c2f1ff62b6c5aa87c3047616d45ab879b27c22c2481784ab051e0e0c84e4009a0a23f0c0fb81070012097c60d921b29ce026c8bc8041133a1d0439491d70fa23cec56940098a1e07dc01787a70e8242ec567827f205e0a4c9bb82f900124e42083d051215a3f0ca7c84370f4e429485d810704be306c90d809b22f2010491d41078dba07dc9be93cf15e6231c004827f22ea041c81740559df241447e181f7005e1ecc85a86d100aa143c12287fd0342097c60d921b29ce026c9f09179003201040ac8f5d1e760d34a819081217a486437387d106fa0e0435689e32929091636881f711a225c49cf81b58f5242ea02acfc30da23be482881f7005e1ea485d949f214a53ac9cf8989131626448d588c9114a067c600825f18363ca452b85bd1ff50146050805100aa520c85c8fc3036a091415b90b503ce3fec4d587ba856f3f0c12290ad03be00e4a40902f04d21b5c3a58dbd214a00dc2b482b70a1e1dac26f42b79b7a42942b48039290240bc3a594570f5e3ca43b4913d217509160ef80391d363a7c3dc90b503fa079c8408ffb026a4bc4031813d011a1284296838b0c4d06d685c8039290240bc13486d7036a42b427990b5048a143c3dd89ab1ff60a544c5898321e1091685a90ad217200e4a40902f0e9621ec18687bb28ae26ac24e8f28836b00e4a40902f04d21b5c3a587b9216a06d42878533214a1ec40cf90bb11a225c49cf41b58f7242d401c9481205e1ec485d86f5036a515c0468f2900c622547fd41b5807252048178213061a3fec05b88950861015602880390142414402a81b503be2ecc85a81ed04063fec84080630b2a42f4044947f026e2e9c7ae85e3031d00d626f80351eb9089e09a808d0a5a14f49e241b58d2a06d43e290ad217236f411390a50ad22b720dad05100721c1c81789db036a143c29f8499216a3ca404a8244836b00e4383902f20a242e42e88587087e3ca415b87a3216a1ef447187930f3646f40a381b4856f089c74584930f5a09ec03190bb225a0ada02ad05100a23a6c74f8fc300aa077c0fa81f903c2420485a8ffb00c638aca85838924065152249c0392795015685c90511f8609bc02880a100aa143c24990ad0a4e42946de87c48a4f15a44e344938a1e09bc36b85330a7e429485a819f11a222644b884930e3d015685c90511f8609bc02a90ad0f8a13ce36b8dbd214a067c2b4821d8eda234202ad0b920a23f0c13780390d2a17442c3805526321ef4794879b043a486c92e902f1a96494414890a519ce338c26d8ce4843b1a542e890b9007241447e1858700aa1ef43c685990f261e6c98c8e9b1d3e0a24a068159043a429427992431a962d8c047808b0816103c94a806102f229442f6888e843b3ca485a90b920a23f0c13786d7006e067c46391ab04423fec0038217043901561378dbd0f5a429485d819f0e92231c4b78af91ff6018ca95405180a2149c02a452b83be06aa293cef92172298c85a82810086520405b902f012e3ca48c48ffb05464a4c270c8ad214912762e98ffa80ab01440218ef90142414402a81df040a476c85a405580aa0c7e12f89db0363502c60840558d2a01543e290b9216a1b2c82881b10a1e1264794937304ca3fec817809b04f6) (ReplayFast.packedGroup 6 0x145c4c8829481431b442b285810b0642b485280370891017685d8093216a1bd47e186d100a2000c004856500ba40bc2c08583215a429401b851709be24b4499896f1322349438f8f2901de324a02ec05d00a1024e02887b50005017600182b927c1014600190b900a2097c02e807d205e09a42fc407d84be06c202ec05104be42ec85c80030012159477c805d00fa40bc0218a63216a1b2c050852b0125028653190b522ae15fc10490ad1ff6147c696407d9df242e43a48003001215948b28ffb00fa42d436581f301263a6c74f80a080fb45ec001405d9df2014412f90bb21721d2400180090aca3a6c74f8fc30dae09a4817805d1ff6079403e90b5012602862bf80a1215a346c794407da176079485c805104d240bc12f8749000600240788f290562041c852857f00fa42b2083d0b912aa1ee485640f180063a7c74d80a1857a0ffa02ed0b900a23f0c134902f0136097c02e40939df210c4852405d80060ae474d8e9f0291014685d90b90e92000c004856500a242d437a8d33132a26648ba896f22be028402e8ef9043e00f40788ffb020e40bc896840d0fda1e2479480930b0e017c8e4865c820f087c30482750dde1bc485e90a52236011c7ae40f1807a087c74d8e9f22ca018c817840d1e5220941618c7f011a4f0408b864f0491017605090bb00121594699899922be26344ca91ab00063a6c74f888b214a03c47fd81f31a6224ac9ce90ad051644b41578f290ae609d402e909c81e3000c104828122ad028685d80090aca34cc4cc9151132a45d48d580031f861ff477c80a1205e103479480ef1ff6079c94840ef8586084c02f865d267a515a050c0090aca34cc4cc91511f861ff477c898d132a46ac0508ffb03ce0a5442a939d033e143c0198f29214a026c7ae805f09a61a7493b40a19f861ff477c800304260ae4007805384ee0e3a028c05114c6000a028d0b92176000c00480511df208b47e186d70e921594029902f01423ca489f840c81431b5ca2b850f0a7242946af80371262137a029cfc30dae1d242b28e9b1d3e09dc04d814905160af415c8f291ff61bf43dc90ad1abe16349b5899480a33f0c36b90bb00060024028902f01423fec896805303ca1bf422f81bc814315948c28f29081a23a444c8a7280a31b5c0018e9b1d3e09dc0288ffb03ca4df456788c7045646ac84093af273a03bc1458f29213a296402ec40b1b49014604d800304ee002410a82b9159e09549e881fb21020e0c1be93a6800700242b290510142000c02890ad00ba051401e86eb01e242d4083825f035e077c1068ffb02c6160c85241638df61b3c28b871f1312262c8d5892f0442137c79480011c9e10da083c051215a03c485a814500ba000c050800920a215942c18287214a077c10682230d9e145c7fd81070df640bc38f863f1312262c8d5892f037a000426f414580ba0144856800300123f0c07890b5028a097c60d83211c9e160c9f08ffb1e52429414585171a5105167e1905101e242d40fc8051215a000c0048565031903c600187a700bb01448568003014200242d3805d04be2a3485d90510aca3a6c74f8fc31836160c85280370dba03c485a81f90a2e0adc26f40f18af622dc20593e1007203c4173805f02c6213c41a40f18dbe4f840318e2b006a051202ec051215a414485d800301420024078805d216a0684817874d0b060a1c85281df041a145c367829b1ff506860788003014200f413e40f180a242b40019051001215947e180f1216a07e40c6c5830a524292078cfc320a242ec0788f29031a3e8c7fd418da0a23f0c0788f2900061b7c85d80a10e1238ac10d8007031a0a3c17281f5070642020c6c0a100c601442d38003028b00e445b8163275903c682890bb00060284004856501e23fec0f08583028a429481789c70a1e06820a2c27f27c22b3c169822f050903c602885a7000602840048e9b1d3e086c7158039012e515c08d852f0a82189c3b8880b28bd01461e48002806b086ca8b400381e21f1407880030142002485c90b50d96414401e85651d363a7c2bf90a5006a014412f89db01360c84727934d0eb63fec794825b03da088427b815911aa28844978857028a16541118047217a446c7ae4145a102265c02dc6ef13c5014636590510aca016c7fd81ed0df60144817827b020e088c567410784f64d3416a828480b700f4031820d0b96023201ad0a5217242d48288e991d3a42ec01a8ffb063e0a640f6818d0dea1d2426686cb1a3e34cc28d8511132a266444c91ab12de1ac44c688f5028a06f43c387fb108a1c7417b843b00b64b1ca144035807a42e48288063041a0234044850f006a097c0d540358d96347c6998203133242048af8137006903c6001805d97660282028c74b051a4c44a7e4003800601743e24003a17241440048fc304de1b5c2b280f11ff6078408390bb043a3ca4028902f0e960a343b48995133245d48a893c700062152028c0511c9d087614b8e4b05f246ec352410783c209bc36b8d5f053226544cc91ab22a24e5c000885481e342e48288fc304de1b5c05080090aca1c2410d800701e224841688f29205e1d2c89f87a281e31f0402ed0b920a23f0c13786d7014200242b2857f214a00dc02e90b503f2087442a405d9f8600dc85c905104de1b5c38b8b9f1ff6078442a89c709c6231c468862d2356)))) (q (q (ReplayFast.packedGroup 6 0x7fc82581fb207a077c09795171ce61c245978f1b02f24114262816b094a2afa050c09b0072052409a86d90aea124c29f806500be189c173882f081632aa037c0630072026c044808d267a035401ac69d253d003e0378003001a02d400081df014200d40078f69268207a47dd8fa7033e017c24987c0801f000c05080351f7e3ef43a48e2d1c5e00040ef86cd01e23eec37a82031f4e05147dc800f1e220a7c2c6878912de23bc25c82fa801f018c01c809b059e41740448107001e180412e4035800600040ef86cd03f207d40f08035031a3fd47f5819f8f820676249853f00ca023c76581370ba225142d7418d81e21ef20a2c0630072089a078cb9f0f8100d60f081f503f200e40ef809b00be515c04480351fea14fc3e04035806a41740839079070648d2050c00101423efc0fb8ef4814302843e040ef81de3aec1028fba81df07e40fb8ef08143000c050800100da1b343de853101de3ef475d8fb71e221d2410086d5053e3e9c0978fb509460bec07888f081df000c3de85310142000403681df0d9a07dc0fa8ef31dda3b8c01b80ef025f0b3453740ef801a3aac14f86d71dd621a425180ef003e00840a2824b039a06340d183291dbe0d0c77b812f0dc241820c6c29f038105169e88c03162503be3848c6b03b251bc09740a1800201b400181df0d9a026c167810720ba01a40ec811f0d76097423990e880db275c0fb81e11d91000600180ef0f8201b40008ed9209a413c3a48f89028a028478d87bd0a622e7c82381a11fc5051636b85650afe1da44629046814301b40008ed900be00e48268f890dae3674823819f11a222640a2406f81de000a000c0010f81014633b88608023085c2644009903e41f2000c00301de000c0c6806d00023efc0508ef500123c9c3de8531173e428c7fc819f052e232447882f8801301b40008ef500be000c366809b01423efc3de85310926428c117819f20fa232425a88f105ee0a2c028940b04b90006001806d0d9a0004006921b00723aec1378ef28003000c036825f00023ef475d874900123c443de829f173e14fc7b48bbf14a6161c25a85d11f4e3b2c117808e801301b40008ebb00be3ef43a48003015e097c36687bd001214fc2498f6924ea08bc37e82991d963e9c2e884b50b0e0bdc3c4897311e9000612f800300da1b3400087bd0a6201bc0ce80111e4a42840d0d39d222e067a008c6fd0a621b5c008819f1c963c820cecff11e26067c14f88c911e212e417b406f8a622e7c7768eab033e0a7c46488f1140e0bdc77584b5059a29bc7714001800201b4779805f04be000c36687bd001214c42498ff7214208bc14c819f20f6232425a842880031b5c12f800300da1b343de85310012067414582d300de00440cf88552122000450391a3272d00463a4801080df3fc40378fee833b14c405786cd013606747768ff1294a14fc02f829924ea27c4a7b419d8dae1d2412f8011033d00263de825f01361c24167810700d2545c2158219019e1cfc39b8008831b02d400640ef84be03ba0b1c4d5183104be2628b5280ab147402a4107859e40ca036c06d0f7903b62b4904680db01b43e040a1a16e09bc7df406d80da000c36681b10a62097c076825f014242dc7de85bd005e445c5da40a184be02847db8fbf0daa1d248d085bc81e3260c3b340a184be0282077c1b10d9903b60768f8880ef4bec5ea406d80061b340d8800304be01dc097806d1fc63da47fb8ff91e261b14202833a80db097c29880030d9a01b414582cd01de3e247de8fb71f7e3ed43a486d5094646fa077c28b005e2ed446488f105f203b68268a5d209d01be0cf8405140d01b60368f891f7e3c4414f8ad080db097c001802f01da29bc03686c926fa03bc46888c9113223c4078814480db4f441c5870903b201b403781070e8a20c443241078a762e4443040ed8a6203b436e819f11a222640778107028b41348dc904e825f097c3669517025d01de12f800300ee04be7f18f691fee028636288c911e212e417f407784be14c40018219014201dc7c48fb71f7e3e9c78880310676013c47988a3273101de12f807701d903be7938a5d1e4903b601790a120ee411c36b80ec80ef097c0cf88cf114a1b7401780ef009e01dc083812f2079041e0cf88c911e21b74017833b247a12d483e40ef805e097c07740f186764264251923c81df3c7478d80ed896a48f2050c2190e6e1cfc395825f00061b3404d82cf00d210ac32e80cb0013090c2e4800900a31d744304009a6b211cc68e84c10d8e29f40d9400380a2000c3d5800880f3189c02ec039026900ce076884f258500260288003001242e402e90b500663f0c02182810a5600cc7e1828100f23a9c77c407980663f0c140856500f23fec3d890ad1a62262c497888b09c101e603982c50e1e08240ec9157009a4294a75888b006224d445380788067024c817874b0aca09a40508ef913563fec0f389ab1ff61bec049902f04d21d2c36588951e521da44ca8999235645444c68855033a1c74000803324723d741d38b0d21010286365856526f21ff2049c2bf0eb6014a02ec0510f5e000a028c003001242ec028805d05063be404990b501423fec0f986f51df215942c190a529d61b3c01dc03b11150286001805100ba0824143405d80a200247e18093216a01747fd85810b06028485690a51266) (ReplayFast.packedGroup 6 0x3242033c1e51db101360018067000203b4026810704550136033800f00060004076828b0f2a1e6c3cc820f28164bec083804d0d86412c3e28f8905a23c6c6088fe31a5202d40cd40ed80ce000400181070143502c0254067801e00040018067014203b4115818d1fc6413482586cb0f8a0a2c0d19005037215fc82392931db2088c81e881f098250ec16f8f1a83731e6c0ef85d10a1e090c45e8f1a834702843cd80d50f2a0b5465988650fde2f520c6c20d0416092a076c79b01aa1e5439b8bd481431e6c06a87951e162194a058bd525f61bbc3e286cd05aa0b4416b809b182208d405780b502f60952033c00f0002000c07693351ce239cc785940b0eb2012c0c680670f4a1bcc38781a280cf502c02588650dde06343e2904b1ce639c478587590f26171c96985c517aa028488489f106f2411c106820b1db240f428e806681db4cd4007904d00060004432940b0096218437780ed040a2f54379870f0f26068e7f1904b0f8a502c025886503be068c05a918283474134365886110962194a05804b0dde1744287871f1316260c08d825f17be401445e835f1e35046ea05904d21e2046c80240ed90961eb49ec904909a628c453e80ed151101360268864831743846528cea81432184a0591ed004a0972026c6cd19d6461a025c6cd0eb6343a007c0010006219400780b50362460c366400f80962194a05886110961fa402681070fd6460c18588650096502c430884b0fd20134a3481070e7e1f143f58ba700b61d5c99a800f0f260a0c88f85d0801f1cfc3e281df19221e944f892d30b8e08bc543820d0416003c050822d0a3a12d453c404d8d9a026c5eb404b90c2212ca0588650096016c366804d18220b544e540d981b207840f68fba81b33da40fc8ff4809b012c3cd80d50516218442588650fb24cd4a058f0b0efe1b3460886c301360b5416889e304be02bc0bd86c925f63b1c3f787c5009a036434d8ecb011e0fb4036822081b3174428780d903160fb4a83806c831731c4251824481b311d40d1404d8f8a2184425940b03be08cc11a82550d363b2c04583e7003e01346208365065e3d640dc88f305ee128c7da8fef20be3d5c848818b219a25dc06c84cd24bd06e68a891bd176a06e47b442558ba2021c447404b90c21d5ca058d0f0096041c15a88610eae502c6878043123621843ab940b1a1e012c0c687c503be124402194690ce64cd412f80a91c3a191c14280d50ba21e9428786410de61c3c385870d04fa3c2412a822f05ee23cc8de94cb1fee09947ee42858f8a077c43288610eae502c68786ef0f264b4c2e38bd509ea00844f8808b045e08b4543800f041614740508067903e2a12025c8610eae502c687819f10ca21843ab940b1a1e1bbca34884b266a08145ea93d90e061c3c3c9870b0e1a17440258067020d09ee63e93e48347068c638404b86be012c11793e480cf077c2879335040a010c430866d0ce6097c0548e1d0c82224413e8067045e095463e8432848b3ed484a82451fdd012e0068d07110e26fa01ec64d04f6012c32694e9007a09ea141c64d29d2088c46f427d8d26299213dd0e1228909de7a590fa84eb531c447425b84f64d320bdcf4b02f508ae11586cc845f08bc78b828d1e2509567918f171e4a3c4c3a586cb0535092e9ef84c084870b7c262422f85222e02116ceab05223b4a115c2d50989089e119870f29b908860d18cc51992330c6668a6d198d087e69f823a843b1eb435041f5807a4ea208dc27b1821031e08d83988003031c00087bd03df1cfc64f40c7818e00043de8c9f031b089426440c78f7a1f0400080c70b8a063405a9176831b0354372872b1515031e00087bd018e000c0c68225020d06363de86e50f8241348278749207a06342e78ecb2212411c36a81f50e8a023c37987091db23f8c0f7885306ca4e9446a898322ee097c3b341f58f8206342e480d503ea1ef20c6c7bd0dca1f04826904f0e92087443091770a62212c426825f04f6411c0c685d1200a1b543a2858721e21bcc38489951fc625bc1528788843b1ef4372872b266a083e5ea820594fa2a4453d8885151d031e00080c7040702d461e42018c2e19cc43c41f788fe300a09ac135099107d63728c1283832b94573888315c506ce56f8aa900ea2d5a0d1c4a319b1031e06387bc825f3b2c34d808e81e31094524883f0c1e1c52063c0c717660002063c0f10002000c063812f03423bc40f68ec8834308140f58ff4825f000c00080f1025e031a033c0670199031e02180c723b61ef2063c7bd0dca031c34c8c12818f031c3de419f9d6238720cec51d16d504ae3078836818f031c021812a818f1ef404b84c9018d06362e380d528bd031e02180b704be031c0c691da818f12d4771907d1fd60a6406385bc831b010c05b86e50f821cac39f889317aa035453e85c914f504be02181df23b503c600080f1020f010c870886481e3083c3de40a19e3a41ec132901c80df308c14982911e4d003e81490af04ca3c8a000c0030d9a00040ef800f1f12041c078806f1fc64d040f1904b207a1f047388e73016a0282037c10701e2000c00081df00de1b32078c7c1020e003c7c4800103be03c47f1934103c6412c81e849300be0672078c00f020e39c47398f890002077c0788145209607f481e4107801e3b64001800f0d9a3e2400081e51fc6)) (q (ReplayFast.packedGroup 6 0x1c34122883300f109164608aab011d087699a940b1e16121c5db848a841f201c33686730112023c32689b280bb31bc13d81e1250606e40f9805d03ce3f7478982a71fde05cc24541f39eee3da41518f10837309540d1419d8e1e1e949bd81d882df024c3d8800d009621844258757266a502c3d7831329ce3a5c16482cb058a1e544f1828519223b1c6378b9903c2065401c8fbd1f6e02242b4929718bd0336000800310ca0334605831114c61eec432828118160824183816e819b218442586770cda502c432800100060334188830f0612003412b8e9703721eec0f78221033a07540ec82450d661c4438985af0ba207cc261838911221fc20f9c66d0ce612f41c882490a7a193c0f8c207270d0676187830910c2502c12b81ef109a4cd44328f0b033907be74b809722762f9405b419d861e067474b83090622082c11081ef050a244c0f080390112059c09b84c283df00dc1878e9706120c4425e897d02f2059c02091c703de023428781f315a207c411641ef843a40fc73341b9861e0034430940b0612095c74b83111e161ee473d819d020e012e02590a8819b2184426933528163c2c0008003019a0c34183800d04ae539c07587bb02de08440bc81b91922072c243832b050a127c472896910d23e820dcc30d001a084418381b9028a082a0dcc27b02f206e41428487071a2e647d082ab094d06e615982a7205905bea7388612816095c42693351e16067413d8c9102de201438a850706bd06760508145812e083a075d2fb17410336000800301d61eec066830304be2184425884d0cee19cc99a940b10ca43ac05780a9028a20543f487eb181206e413293b70d7e1bcc4028713031a37f46a4827d1066081c12d819d051a192c7ac8bb511a2226414781ef216240a41549094851f3bcc77a89931de10a361c6828c833b3ef47df8fbb1d7606747db428d851a0a3c0f790b114ba42ba147cedf066a12dc650428da0f207bc7714207851a3eec75d82071f4d0a3614681fb03fa3bc20dcc86528164cd4430884b019a0c0c3dd884d21d602bc05481450fd619cc785816f0372078412d819f090e122c37b8167100e46dc4f391c718820e6432e88330b3a09f212dcc95193a221c64c416f90ca1fa434c816e828b19cc637827b028a099412d8dfd00d2466c6a4865d023e1acc4ad87f1173219141f6828f051a3e9a147c3c3174a0eec5f8428da0f207fc771425b84f6096c1258283a16240a41558f2284cb19b433992f12782001c031808d022e14f43cf425b840a09dc245414583c206e405040eb8002000c066830310c2212c42693352816219478592fb27861ee42d3830321d602a44ab827b0142067c24386f702ce1efc8e380eb0732365c92887f081d7169c5d840cda816304400688611096213499a88651e16539c18980eb25f61ee4a2f895723da2e746378709019a0ba40a28283252e11f40bc8985119a2d420bccfa7145241ea0a2c145252e47720a2cc1d111d03361898e9729ce025c16388bf019903ae18994e710c2213433b866d0ce621943dd825b058603ac3f58c9118121c4c0c692f1028a2aaa075c00d2816304418982c1050a0b0ca7388610cee4cd46378265252e192c0bc92f10c46047c2d783eb0ba20a340754265a66a31bc006940b18220994141428da9ce212c0228ec7016e47b401181cf17320cb47d08251074620f2141cb9921be0ef48914265a66a502c1428c5f111e2194785828304c90a168118fb504d2425a132d33510ca3c2c13242838d5e3022132c39f111e31bc3ec9251031e059c86f93b301ca18bc2b8425b9d2e539ca058c11001a2184426933510ca096c63787e902df05bc648425b806e0c4c14581e125ae00e4046808905d2082c287852d0a7a4a5c0f98489045a0e1412ac1f103ce3e9a125c24b03fe3bd475582b31dd5092e7df8f1105663ed20f0c1e1079909161e9930b24de16bc2e841d783aa075c00e918c848721e4a628256806f00dc7fb422d9f7609a481441f3a15e3ef46948ff683c307840f381f31d7508ae85b90af1f7a40ac7798ff70da234b2111c3df270d088664681d5298e02840c3421d834607840f881f31dc5083e23c80b684173c9478882691e2d07be36881ff27ba1ff20f2ced31dea0aac7554091812219720f0cfbb1de207947fa419f83c2067c7fc82a1205907868119099054a3fba0dcd4570b8e53ca0d1cff51ed207f47f5419f855e0aa47ee418d8b5e23ec2e8416f94921c5428181478a0e1742083c697161d02860508ff91fba0aac78940a1814212541528f26814340b41588f1680b73edc13490248097409c1348fb8806f3da41348fdc801f44540b34001809a003c0018001043a1f142e68861043a412c34d884b109e219482680370dde016c0cf88150fd60284083403780960a2c765904d0d961b347c482d105ae3ac49578fe31e36411c9a086fb00ae34a401b81bd0a3a235476c88c924ba097c86640a183be1b2c12d917d200a097c8788999131a1c8c38e850f0df64a9c7f19047041a147476c404d809a028400080ed8f1e03b208dc16f1db102860018001001e01340c6904d20961b2c0508815008621943f5891b020e097c05a81df02362e9c4cc9047131a1c8c38e851d0de61bec76c81471fc5066e02b8d90831b0004026800303de028636680a10eb603b63ca879b01aa) (q (ReplayFast.packedGroup 6 0x216c41b419d800206740d5cad915c6221c5708ae6833b00043da87b703c200e468081ab0b1a0c0c34b819d16d906ae7fc90b103ce3efa0cecbff25e64662037c06f08ad05e60318179244103be0778f891db207fc825419b843213220bdc207070608720bcc3d127810516407823c819b46dc50f81dc81272c445878883162501ee117837880ef326c64c88831939019e4ec8c6e80c30fc40f681eb1de1017603680671f11016e6f18ddf1106378202bcb5116a6220c5a74051a53a0b248a1404d8c9a305c2bb8cba8097287c41f864d011d00ee01c9486806f31049104031a03a41ec1348fa680133fcc81382a52155000601b80010062172c5e1804d00120c2401d81790f7500de000804d00120c4405a80b10356000405a81b1009a000405880ab00120c4418480310b9600ec01b87bb0b962f0c3e486772842143429b80cd0e162e4403094ab011100de0018001016a003401b803b02de1bec0ce80310b961eec0258bc30a1e013400483090156151c11581e10af2139c272871f131246ac49593a5028a0d9402889870f2203444ae8ce880a3000405a8003001a0134004803106120c443e487e310ca212c47e8285097a15843f8403b800200c439485cb178601da018c04d00120c4400080b1016a06ac000804d00120c440188309016a014401d87df03ae11749d3837d098500ee05a80ab000600340588311290e0c24115816f00761ec43878e011242012c0ec8c8d0416147c02b8b0916ae02f456040578ab24dea01dc16f033a0c442b287bb0afe016c445851d1266266c56d81ff1f7a3ddc3a587648063013402e804d000200241848311000602d400680ab036221947858c0b00621eec2bf803b011e515c0b381370346015a01dc56503c200ec115403190ca1f2433b8f0b0f7200c2004c001009a00243d88bc300f61c3c16280cc80f7000405a80b11236000403d804d00121ec43e486770b0a139c8b7884b109a21945e180930f5e000c05a800d13c60c4c63b817b04521ccc460417b8c9a20540ef804b0e86066c457806b0cb905e638780cd8f924cd44268ca70f49003e00780cc80f70134004805d8f6200043e488651e1619dc018c585254a059a004c0010012172c3dd87290e6a2f0c5ea40098006000405a800d0156159402680510f7615fc01881df060e01741048211042608ac0d8816f00b6067428e888b1266264438f87230dea002202ec00104060134018830703be000402887bb0b8a0174a79822900af000c05a800d036201ec1058057006d01ee00180b5001a1f243f181b1109a05e40b780370142207c0ce8d9080bb0134018830703be000402887bb0afe000c05a800d0156159411581b1007705bc01b805b033a1bec28e803a8063000402887bb0afe000c05a800d016215940268313051605ec092805d05820ae4161948703560a14105816f00b601e4018804f0a3a222c496893512de229c03d81ff1f7e3ef43a489a480bb05ec000805101620174046945700ca08b20d1c1a3037241e40f18fba845b4a5c00080b5009a0c4c001800d0f921f8c99a81b110ca0ba4a58848902de46dc63781b9027a0e1202ec05d000105ee00080b5009a0c4c02887bb0b8a035405580b1045a0b04161888f02a605ea116c001011e017605a804d06260a2c02887bb0afe000c00681b110ca302c02e805a8457381c702814900f1014600080b1009a1ee402885852a22219478585f102cd087612590b11e460acc84a405d82de00dc02e822b0a3a3bca02ed29300ba3aea02dc05b214107ce188830f230d06f6007909f019b147c776400f8a2e146477840018006000400780cc833700dc0b7819d041605140cd419d8d961b447de416f845a42ba0a2c03704164a0c0f982a30da23b4c28f8c348057429c7dc81ff1ddd003e785886500560a04007402b90c2212c3ab8677266a2194785802b06220c3c1848e9727560c3c18483110f5e05143f5861d126d05160f78e97028a00e4046808924b61abc3d286b30fe105160f081c080f33aec779805d84d23b4a015c86110961d5c33b9335281621943d787b1012601741868307001a539c74b80790e1e08443d281dd23da32440bc86c91d8e1fbc5cc802b012e02dc00c8041065e036e05f8f99066e3cca015c587009616a43118621028a02dc00c802b00820cbc06d414580460cbc8319297179e3d6406dc0bf1f7a3eec7db85690a2e104a05fc335069a3d2203cc05d061a0c1c04988610eae3c2c3d787b1028a003401b804b29ce077c99a940b10ca082c02b807904f61fa43f58a491922302495186f31616223c0de816911b622a405f8095205615a48124079806e082c02b928303e60a8c15686fb0da240ac142848709160d9494b923911ba25c438f8d310a1e4974769405d90c21d5c33b93350f6205bc181819d02de02a4057830310c219b433993352816219478587af0f62017403c87eb181208740f0854704b616941228167238e0954419882d0c4e036c099810084ab0e4c4709093069e204a122c4870dee059c40391c70c4e20cc1cc421da8ae33fca794079840a31bc0f094b300be53dc63f405d82de0c0c049933528163c2c3d7805d043a01e412d824511c221b448942459e3e3fbc151902280f3024c3d781e100f24a0c0f981e726663f7203cc8650fd221843ab866d0ce63c2c4f888971922) (ReplayFast.packedGroup 6 0x24000870f0f521e640b1811b03ce03bc37581a082370024000911103b6005400e934680db0364004800100da083410b80b324de004408d86990f8616040cd86251492538c2e890fb1352223a0cdd2a31182087a08dc217107207143d48163098e4a8c4608a7080db000400480d9038e046c3e186990eea1de43b78a5b00da479c307864d09e2063208dc009038e00043d481630355036600087a70d32046c0cd80010f4e1a6406c411b8002046c00487b50ef61de474b941518d5046e000811b0f4e1cfc34c819b8416015a075c0eb1db1046e00482150335036636f876f01b101b62128cae80ab03bc08d805500da128c17e41b59f7e3c441558f76828b05144ec41a380c6194462a4147a1463c8415590248237046c78d4055a1323c7c02a8eea813f027c2dc85b51bb103ae76982611d7501ee7db81a3208d01b636787230e3a147437a8ef480bb1224172400f884a20e2004c00f00121e5c3cc805d0002197404b8015268d017600480010f4e1eac075806d001e1e649f0807b15a2000400487ab001e1e649f080eb0f4e08d401c805d001a041c3ba87a9149e1e44348895d01bf1de4934408984fe078a030c0df0651014e32694e8809b00e42c08e970c3a0222007c0010ef600040268a8d009a00e400480010f4e1eac036800d001e1d3c3ba8779268e078c04b809d0132388c083940100f619f442589e300a608cc1e7897d0989014e0a38076809b03ac000877900121e9c3d5823500c2539c02681ef27c201ec568404d80021dd43a7879503ae0702007c0010ef6014c00081b5001207a4000800d00a6393c44687ab0f4e01843d4874f201212fc11a8c6f0ef20134a4f800f0407330c66a888719a507a602981e903db00040dac097036907a6075800100121eac3d380610f3603543ca874f046a31bc3ba81d680a70004446800100121ea40b1805283c3054c5dd41a384c240920b1c4d509ae3432029c00100121e9c3d58053046a08cc3a7816327c21dec006877500f6388c083827b07c2292401c877b0ef249749a39227013a026442d867c82c7000400487a70f56014c0b1877b0ef2068a0b1c00900021e9c3d5805302c608d20d5c77503431d3c0eb416380021de43bd800d0f56041c71187950eea47b401c926880a7002400087a70f5601b402993e10f36035400087750e9e31bc3ca81d680a7000400487a70f5601b43ba8c6f0e9e01ec12d879b0f2a03540eb400980020024029820b0ef6164401284d702c60b4c45a40338eaa00ca029c001111a014a02dc05b16d222144438df280a700043bc805281e3007497f405380a60684078800100121dec0d1c1e30469051e012950d14925302078c00103460024000877b03c60684029806d001231bc52f87c300021deca7387550eea292445b91df01e2267421288330e2a53a40a34053800200243aa8053000200243aa81e9000200240d0877b03c607840d54053860e014a0f4c30900a5068e0d1800883c7026c76d41a18342002400087550f66169c36f80d8834722dc40493e0834300043da8057281e002202bc057034222244428b7a83432df44438b78833f1cfc39e808c80c301847f1806103423b220ced443033904ae0f481ed20f103ae4468000801300044468008813f376c2d98de4801300043bc800100121dec4ec94e7241d00260008009013e04ac3bc877b0346003474b94e7002e388c083926910b603ac11987c3046a01641ed8d9d27c6022a095c19f013e002400087790ef61dd4095800d1d2e539c00b80971c46041c934807b10b603ac8f6827b255208d440292270115067e0008009013e0b8c04b819f03471de43bd934729ce00e411a82310e56308402c419f813e0b8c04b812b813e00240ef80010ef21dec9a394e7001a01140208039046a1cac39f87410f6603ac8eb84bf10be1f445cc8c2b1ed23aec7bb8fbf1f6e34dc28c8057110a2d72050c12b0e29027e04f80a100021edc3da8009060e0c3404b85a70ef21dbc3ba934714920d7c9f39475173a054c42f80a30e2a109204fc0a1012e002400087b7060e0c440d1819f013e11e49a340a180021edc3da8009060e0c3418880a103464a7405085a700021de407883d707c209d40dcc97d091a26740af87e525da47ca0d1cae104f5041e7168e7104c200b2004c00900bb1dec000400980ba0024083800115a201ec3bc81ee833b15f41054107833a017400482e10516061c2368107038102ce37380b2820f088c2644009833a017400087b700120c24568400980121a5c57140f190721b9c3b780f0806b02ac01a405d833a00043bc876f0ef61dd40838e3900ba01b4a738e970072441404693470e52517c04e91ed1915041e3da87b70612068c68084bd033e041a0cec19d03c606e400087790ede1dec3ba94e7001a081c94e825b04060bbc56c420798de33cc03341b98002067403687b30b4e1b7c0f1876f037201ec103820ba41e2762103c5a701b209ea101cfe3200a0a9482741e383c600043bc877b29ce2f440f3cad915c6221c57340d98e4e255c92b406d81b23f8c9a0904a80bb01740368fe283c700040ce82e303731de43bd800d012e3b6c02e8bc11ed10676000819d0371075e2129256833b067400081ab060600043da92d703c106760ce800103731dec189419d80021ed40ce8f131e223c8c0f381aa8363))))) (q (q (q (ReplayFast.packedGroup 6 0x28c465340a38c36028a0e0c8830cb106ee20d84388373032406a92a0836b216412941ab800241420d1c5b9168d026617980988343544c5a3419d9092154c2c8419b8f362cca0c6c447089a315a0bdc70f0f8505e63c1882926dd051e2409234828b0ecc81041358f8e267c3128242825b182c0a482572251048e3fb84dc8237154427e85b312ca250c2b541078c5a0cc2078c5b3049e250c2b640ef9d962a8a02acc5900a900ee9ba803a81d702dc93480970c3243ea06fc57f24a1036608b83d5028503363d08c44802b00540108a70802b29c4078801500be09da04cc3a90975022e0458aa281271a245e2408b96320efc5a840899e96437203dc89b163101de6198b5080ab01547228daa80df00ac5a9406d96a2063c3ee8b18805700ac55f4055944a0152033ce4f07e5018e6fa89c280ab4ec46274053888231a2026c17d159900ee55c817d153900be2748d188057113459b401181d217ea007caaf02fa2b2a004cb5d00ea2aba003cd271529000e00180018002003c004800705860042007c00f03da001a007c009001e001c017919b0e2201a473d802b124200040a2828727c203bc033877b14be1f0c00691df01d619742e38202805f0024003800f124200bc0fb8001050e0b64167802b007631bc077877b0f66003425f8b99032a3e247df8fb505e621a434b8de88077002401781cf00021de43bd876f0eea539c0eb402f8002003c1438009000e0b64167802b124201a489c8c6b0d661afc38880ef0ca6019c52f877b23be00340758053040500ae0048007001e13240dd84c4801f003c004800700020046034913b012e2f949a3400f8012001c16c82dd001e00442c88056802300240e380070002025c9a387750ede006c0eb400f8012001c16c84c4800f00240178063001e00040088213000e4f0473d87130ef21dec3db831304264bc401d90d50c9e2fca008c009005e003c000804d0022001c3878145005605e42644011809a003c00080550d32082c008802b805609ea02ac0010eea00bc004820d0e1e1ea40b191ed0ef61de40f1803901310046017801100110136004802f00c6003c02693c11cf6048a026c009005e003c000821b041a085c02686990ede1ccc0cd404d80c6086c10b80cd107208343a7870f044e10946a2801b011500be0078009000201343bc877b005e01543da87ab15c20a1c74b81d5038205ec0494055805e00043b7877b0ef21dd4026800f0012015414394e71d2e39ec0ec80ef0e1e081a02ac02f00021dec3bc804d001e00249f082871d2e39ec0ec81d501de1c3c919806f00ed00be026800f001200040ef93e100aa08543d5820904221edc570831104f6079414181b51a2a1b44017881f00da1bcc38981cb0e3a25344c58547028e232428e95011bba0e846d6406d80021de43bd94e70eea475c8f685dd10be2e643e88335017e3a0402ec04101bd0156000877b0ef2539c00793e1009a015402e820b00de09ea02ec05500021de43bd8e9729ce1dd4026800f00121c3c3d391d723da22340ee823b101646d402b40558002003c9f0804d001201540ce806f012501563bc877b1d2e1c3c3d3888d265e0772026c00f001200043bc877b14be003402693e1050e3a5c8ef8e7b03b2075438791b7028a0154189822107a607c202ac0eb00de03bc64b930b04b50136000876f0ef61de43ba800f00121cfc02694e71492075c951870f03964a7402a8211107e184c7e090dd111d015600480010eea1dbc3bc877b29ce075c387929d0396297c8ef888d001e4f84026873f001a2054037900900f606e402a404d8e7e297c1888059230100ae9f0806e801f002400782c50056084c34c8063000203643db83030eea1de4978803b0072193c882804d0a861abc14e404d8c2a186c38991ed24d100ae000804d025a000400787790ede1dd40048ae1060e0a1c3db804d058a1a6406c8a5f03ae477c38985470b5a079c01581bd0fae027c5af888716b50136184800f81b2000403682870012003c044810701de018c9108039034201349a387750ef6046c06f80250136213c42591ed252e278c0e7805c820f046c637408980da036400480010346018c14380392442521c09a818d0c9e1f0c2c0852d01120b9423281db0e222e4404cc77b268e003404e80991c46041c33e41a381b20004036828701de003ca3d81c0834309e4738418d85b62ea49e6406d8012071c007800100da083410b87750ef21dec08d800d031a130410291d723da177401c81e31c46037a0c6c77b001a1dd416d82cd0d32388c08391ed0072037a036c009001e0364000806d025b015c08dc7990d32082a036c76f0ef61de43ba81c729ce1b1c4468bc700b208ea026ce951ce607e4717404b81662924460400f80120364036811b009604b434c806300021f0c3bc877b0ede003c910804d011246dc09b82e503c2059a025c12d00c61a4410081f7100648840d19380801f02cc0078a49009504b603193cd024746dc910411b81b201b408d8123025903ae07590090a3a01ea096c69900021dec10581e7189603ba091c0d9000201b414380ef02361f0c2c08009222207242d887630ef61dbc52f800d1d2e477c34f861d031a19c4335854f0cee02742b18caf24d244643ec801902461284314883309820b34075807b17962b74a8a8875025a493208dc06d01b2) (ReplayFast.packedGroup 6 0x1f8c05b40af80b242ca056cbf91c16253a043c9db04c609c481b4083aa4e020c7eb826b1f05020e1338273206d005e08b86450bb2005c041879f21aa021c1ea93bd0e521af42818313039e204435989e30e29021e86a80ad02c21764322811701061e7c336801701fa02bc23880df131e0c4c0e580870e6208da06fc0830bb2191408b93bd0f3d02be40886bf022e165c1cd8a0f03a62d3418940ada1aa020c28185d90c8a045c3cf801710221afc35e86bb28be3d1ca3f80ad22960fd47068396815b020c28186bd0d7e1aeca2f85d90c8a045c3cf8017128202b4408877b0f56522418940ad8cda2182041c0fd01064afc9284083802e02b405780df06261af435989e3022e1afc07e864510c2064c3dd864501f6020a06fc0fd045502be05688110d7a03f408b864507a2037c05789bd04464b0206fc3d1015a19144088f30815f2d6496040ad90221af408b83d50396165c1cc80ad16b24342056c3d51022045c0e583990d7a19140568d4d22960362056c3d5022e165c32280fd01f6247c056866d0f9102b635f8bc90c8a116487b848a8107037c48f401790221af435d80fd022e19142ec8017131e020c056839b073202bc3cf87050c4e06fc28580e3080645b2071c6bf0c8a17645ba81d525b617d442d80f5191102be40881170bb2191405683990736387c0578acf0e5606fa057ce3b1c46100c45b40ad902209240e781cb06ea2b3c71d93e11c45020e00b898f1022045c32285d907a20f540418249039e1c241c1837d0cda19bc20a86071c6602bc7478ea303f22b3a041c3d507b20f4400b898f0c8a020c05680e3045a37ec72481370a7217d2116c017131e0f5404180ad01fa2b3c711818b81364d1a071c6910d1a263c0718acf18de39fa071cdfb0ef226e2056c66f1c76003456795071c1d020e04185d90c8a045c38288110c4e1c343de408381fa176432281170f3e2044313850b28fe1afc42d81d521ae0e542fa401790221afc35981170c8a17643bd801719c24b6c43180f50cda2e443cf850b015a271200bc77b01fa08b400b83d50106038c9c487eb007a19142ec811712b608d468991c72315038e041837d06f60f54675809b0c8a176408b895b0d7608bc17380e3031508be04d86450bb2045c4ad86bd0d66278c5eb80e382c208ca041c3d519d6026c33786450bb2045c4ad8811045e0e740718083046508d634980d084671afc014869301a219bc30d950700e1020e04d86bf0052186c1698c070106186c35f8029180e02d44dc422f807a1aec0e78e910315005e11686910d261dec01e88110d7e1af435980fd022e005c1cb8399039e072c2458ceb02c2093200bc22d0cda1dec35f86bb0d6603f411781cf03960e340c58017233908be3bd8811022e0e6c117872b19da100c8e390d0845f204408b839b045a00f43bd861b0d7a1acc07e871513c64eec6758239010e08aa116c0fd0bb2191408b879f045702d4a32400b9a463c043f0800a81fb045c07e4227839645fa112c4e50b961512111ceaf0731086e6cc8d8f188d084651b80288403094405fc0bf06920ccc797403d807a50120c9c6730cda1c148f6406380c6064a0fdc645238649f487092da83db19fc69041e9921e132a0e0c90f1421069e0ac84168333086c35740e381ea038a031c063156e11441084193966a2b342278b128317062ca06418d900a193439640af9cee39d40cc40a39faa42340fd8f0c80c7114c108403d807a02a4057818d07be04c4031877b10c9018e1ef815318a21fac419882d0fd251b4a5b806304ee09f4a70945d0145063601e8c5101ca02bc0549443191a48c41cf830f0ef648ac4e5869f10ca2134425842d0fb20974a068ceb032608940d3924f0bda0f6c7a187c50f7a17bc2d8877f0f9a06340e08a2f14ee29d4547933b062e0d8448341c1943a070450c418d8ce647b4386827c807b48c4111830f0ef648ac9de8865109a212c05a818d07a60f7488f8831106620b43f487c50f7a1f4c4f181ed084a503401e85d0831b48ac3bd886510860c3c44982232462089c02c83cf0bda3d0c3f782010456318c6438c851716290c62b87f5031a07a48f6422b952a2b2c55e8acd17c62aea100c22b0ef6219411380590fde3d0c1e7922b1096224c9188a1523da1cac10089ca845705fc1138f4304464c941138f430bda0f3c449822324622ac49988a9f11064b32113c77b10ca0c3c1138ceb2456213491880a91bde272a113c3e9044748c41ef83db07a2224c187877b2456272c785886519d6212c24786af05aa48743f8422198762b2210fc9c1031d086e07d83230435087618b8372842f0c5c3ff8216843730fc882421993622f741944217a6b60dda0f4c72b11ae1ef448481e8842b000483342138c6217a2108cb0308aa2aea106c3b11c1647f200bc025003a005c59f42099f6a0d0482f4207865a0ce2101c7170c9e26ea100d133091d0446328878b100653348d68111106d07de1ec930880c711ac03141f5964e220c59241f19822306a0f6c7930f1a32420f4c9cf25c1079e12c841083cb0bb4a67406788f6019a09ac9972101019e18d806725cd04b6306812c80a749cc09a402b80a600aa0efc491048d07160e287c88243523409040bf868e02fa0ecd413104d075e10681f483ab160ca4f41c990961d82088c7270221071e62d85f6838b)) (q (ReplayFast.packedGroup 6 0x47d4a1540db8b761a8a06ac20101b5032e1448b75001902de1358f9e815302a400640ad8026198204cc84f04ad009e8e391a52295009620e83cb0131008611c90d30461006e8e289cd122e111c01e810f083e0c5c00d83f9029608fc47b401b883e0ff2009c01302c6280a009c013175e2852009c01309a649443194013815a280c00d80b7032e1a5400980d5143201fc50585c302fa37444ef401b815a504c0db819b032e004c00d8027004a00845228a3d148228ec523942b0c5e273c4ba8103042102de0568a03036e0582056d413036e006c35c803d016e02b40658a39178616c40df81af060a10b46d081b70336065c0098a45148228ec5238a430cfe02fa0dfc0d5032e06dc01080272826009400d803d27b602dc0658bc30b8216c451c810f00262dd41888da1148a29045218a33147e101c51b40cb836e02dc05680cb032e504c01e810f03e2035426b81b7016e02b426a858126aa0c1414341b7a82605a40cd81970026286450e818f13fa18bc0db9205139e25d451880b71406040c4fa41b7886a111c4558a0283533874041419b80260c020cbc0d52642058c0cb8a9302c6058450141978026081205bc01b004a00f405b4013a23e058c0098cdf140506461398f9482c7134c06a803d261a539a065c0d509aa16049f582cb02c5004e00980cb01aa17143cd85a6810f021c4ed901104d641520b0c9f91429032e009819102c2009400d80b7007a035434793fd223e504c94e80550912280c0c980cb2139064e25880008323006c01381b9252d0586009879b01a9038e0719039095a415a071c4b3095240ea009ca31002502b606a85c50d51004e00d8025016e00f400994252826314c8a14013804a006c05b803d01aa1a3c9fe80e3015a004c35440e381aa009400d80b7007a1a3c9fe83e1061a48c424384971405032e4fa841b13f902b606a865109a6009400d80b71a0a3b2c01e86bf00421a3c9fe81dd004e353c00980210036023406a84d709aa009406585af0f621eb44c08a4b149a0604519401381aa1a3c26b85db246a5004243400d801a004c57580ad0d26054c0878193246a4a5c0898aff08f612042418aef15da0c5c0b08afd0ca2200c071416182c2043c57880ad00262bfc0c9923509062ba42408aed08f62bbc21681530d262bac0068635109206140c780fb0c8a4a3a0c2c3a1062e106c3ee8a27122a0eb2087c01315fe510c056c01302c22ad40c08af115fe02b49758aee815b043c0b08ab515fa004c57f818115e22bac00692e324661f640568aec821f073c55a801302c206045788aff13da2dca07ac8490f16217a06fc4d90bce179407287d902ce477c8f4401382c2004c0bf810f15e2003455a89ed15d6054c469944f01ea2bb205fc6352001004e54c8013031e043c57890d515da043c5788013031e3d7c86a80df1a060434577814d001a2bbc8e289cf12121ffc009818f01f651fc4c781a915d60c5c1fe80bf06ed043e0b0818303022a6406fcab514ce004e0b0801315e2064406f810f1569037e94b80df030a2bf4577801315e20584315800d2856273c4ba810315d5064e57881610323060c54c418595de004c578816103062a640878ab5108e05840098af10c56219c006815323b24a5c0c283650e8e121c4e989ed05be032406280c112322bdc34e88b911b24ca457a4185a52e054c32889ed15da201c67a842721e603e4079805f19ae1972087c01315e206040b041038fea3c12057c471141e1ab2009c01303262bca009c01302c2003405783d1022e13ac3278143159e03949858aeb15fa1fd41de9448815f004c98580af02c205fc08180af002605842f0800d1756042c0c88bac82171fd43158847029a1134a4889cd139e245c392897527e23c0c1ab92f4820706fc057c013191a2ad2009caed0026058400681c124762bac4b08afc808f211c3ff81e680272bbc57687ff02c218ac33f85d50d0a00348e28447139e27444e984ff121225440cd85b515ea05b455a81530026011c0578b8f03a502be0c98af30bc2040c54c8113015d040e0c98af3075e0752057c0af15d62b3c1d189a6808f040c302817302ea02e448181868027058433f862b15da1ffc006844709fe066c34285d5238a274c0b68ab503262bcc4f589e9139e12442f085890aae024c4b38a99030a040c087810b252e2e3c46180af18a20a2c5758013159e37f44d88047062e065c0db8f6482db108c086814d02da162c49c419b82c219fc31587ff001a111c27f85b1238a273442381930baa1a1457b8af30a02066c55a81e7821a053438c886a8337064c579800d238a273c484844703362ba40e9882b159e2bac1d181b7043907566548ace83a72a6444d8aea8327064c54c8161001a074c3fa81ed15d5074e0c9850f0bc2003457e81cf02a6234c0e98f53011e4c145768aeb01d2226c7598aef179e2024480846103cd074e0c98a98839f22cc0b041bfa69e05820c9c19302d2219c0e781bf15ee2bac00681610cfe4d744bd89750fea289c9358aed19462ba20dfcaeb032605a443381bf039f4efc57e41bf82c2003488081c515e9064e0b0867f001a2ad40a988d3285e4a5c5c7859313da2bb457787ff238a49ac4e78af712ea04540618a270d3a153457e416184822bea07ecdf50372531a07ac89b15dd038e742884919f5037e91d80f9012e) (q (ReplayFast.packedGroup 6 0xc9c58c800d0fc61de43e48f0b109a05fc54e81e903ea1abc16581a883d30f7c12d40bf964e0c9c58c8169001a0cbc59180bf163a1f8c3bc87c9038a2c5c4328b1f05960b240588083019607d4184831103d24c2c58080d115a6083c54e8b1b047e02f403a8ea8817f0c9c58c8b27065e2c8c0b4800d0aca1a041988a9d277e328c86a83d11c3a07d45928b01158e13243fa8455162e0b1439d80bf010607bc58f85670f564462198cb27065e05fc591432f864e2c6498d8ecb0d362c7454e8b1b020a18ec196911f26422c045928cb7163d0cb61848ecb223e132426284650ccd0cae44385fe86330f6419041e190be0784432430399fa0c0c18c4327892200ec170c69505c24eca01dc03b16450c86328825b11be1ad4144c6c1028109360cd886510c21fa43f2884d04ba093201dc03b001e2c9a10dc2ef083a08fc144403b86560c9c01d80f506464ab4190821a86570c8c01d8001032e076420e8d80864f00ec2c9944c807705d401d43238922512c170c59305c22a72190c1530d222124956933504a61dbc11a8dcf28d90c7e0ac831b82ce0104152402f8aba1764320924112b6202c017824513750896168922081432014050410b9106042a05fc883017d009621780248207221408141ef83de00320b0c43502c107f63208224838f1dbc0e341b588e207f420a81b5064e07e208dc6870235071e3f581c686331f943f4814086071e4c18141e190960952007c007110a3b2c88f800e8287063c55384db1549050612a821110c1001e331800702fa4c6c88f800702ea2b0c56587f51df62ae2003c1751d964c6c34a911f000d003e0ba800e81b319d40f0811701b205040a18039011a0e1c21e42a782a6356c5e7826882eb3ac40c7931b0d360c6c189810718a201048d8861321f60b4c18c8b5502a605d4216862901ca168c5af888503360a9c43288430fb2116ca14431b86324c6c62880412362184c87d82d30c523b2c189810706362a9c1e285a30336333c4328b6916761f644429222863746c430990fb01723144072933712b2252c4208d1106324c6c62880412362184c87d82d326420c4c08385a3199e2dc4a158b3c86334c6c34d911f26423ac48d8861321f602e40c78c5101ca2d745b387db16dd0c4e98d800d1b620aca083d11f0d364c6c5a48b51168e18e476a93210b463ac45518b4b16a6041c0c7407180e200a20bdc70902f50c3ea708068861b34f4551403180620c347ba8273203d0c36133826b1f590c2e1a8838106890c162c78b7c8607141c395927880d3025c03480288603022c1dc8aae845712141158488849304cc09d824885ff16e42da8b5685fb2cdc5a9844b160d04864e2853702410bee8628fc5068641aa17cc1b904d1068e0d18b4e85ef0af415d94c685cf1ed48db40478ffe04344e68047139d09d6401815081ff03fc2ec823104d201ac13a42e5837206ba170c183163106be31281af21b9057e0af847726710a06140800c85bf1c540fc42dd80023a6a16dd15d018d0b5e00682d582260aca0d2c1a523e5011e4b384fb008d097e0a991d9252e3144062848680bb097c02e40eb84be474204cc25f0131019e12f80ea807b097c033402184be0082006c03d00190b4e12f928083e3097c0f8412d84be04b2029c25f00a50b4612f8e968067097c01941e384be078a0f7c25f03dd0b3e12f88f88597097c60842c984be460a0aec25f02b90b1612f87de8587097c1ac42b784be4b5a15ac25f24250ace12f868a856348c400642af84be0c62156c25f29390936126800c8553097ca5342a7a4560032152c25f24350a8e87f800c85434ef4006429f84be1f1a14ec25f22290a6e12f92ec8533097c8a641ad84be06b214bc25f06250a56186800c82930c0c006412784be0522083c7f50b66136c34185d5020e15b44a1894717d213e40939336821f00f4087868b182216040d442939e162274530428f80024202146c001205d0a2e3c190c28513097c3ef9004806b02c401a40c5818a0812141c02d0506098c1308e2c850739c41338e248503097c61e427f84ce0d54807400980122b9213ec03d230d02be00090b88027004c057427b8026288a0ccc013033109e60099322805f004c017404b8026012a13bc01323cd082e009820a806b004c01a40c78026031a13ac01304f909a6009827684cb004c648425d8026255a12dc0131555071e00981c684b3004c5244257802622ea12ac01323ad0546009815084a7004c5e4424f80263d2a126c0132265092e009861e848f004c39942458026517a121c0131101090600984ee847b004c2af423b80262f4211ac013256908ce009864a8463004ca39422f802649c2116c013170508ae009879c8447004c1b6421d8026483a108c01323d90816009869c83ff004c88241fd8026443a0fcc0130d8d00a6009802883db07b47e78267206907b6139826b1ef9028e05181ed03fa07fc77441eda3223eca0f3c2631d6d077601e8bda83ab0e8c1de8da883a72e541d183b507762f620e7c03d0106043a044c0ab0162004c04441c99c2a396c7528e1681af0da406b41c1800606fe998841f036f2c8c9a48ab8835f200c403848680c3004c9b487eb0c86189408f915b00c2152441b83e303921cbc3b9873883371dec00641979126003205ac0b50019058e11f841d205d0586442841b0772) (ReplayFast.packedGroup 6 0x44c08a92d1040a3142090c18301cd04060c189dc81cf284c073911f142d039e0738a01142604040078a1a8203040440a81d913f6284c0738a0126ea27744fb89f307ce086420d83668203039c5008a130202286c90b937513c205f44ee41019426039c0078a0081cf284c88f8033142d013e14887a3009e336c47340dd9c7a38fc33e40598f0201647ec881f1fa5016640e881b1fa900560a180dd067202f2001c08d002a12f4446800d01ce016430585dd0ce219cc33a91b102ee0c6c0b38003034e00b4020914b04ce0b4c7148e311c220fdc0b58abc81cf0034168808d002a12f4349868d0cda19bc347800306364e4c0d387ab061202f40e4841f1609016600680e7008204fc4a9808d01ce003402e884f1096452c42d8015097a01043da8165236604fc02c888d06220c243db8101001a000c9a2823305a202f420f8a5126620f44091814b05f6002c489410183d2297c08040e7802a0c4400682d1011a00540b384630f56055c33c923b097a4d14628813f00b2223418487b50f6e1a842848003017a457420f8f3b037e0f441ef81230296002c19f8ad119820a2c65e4059811a0054006822900720b4411281ff2a0d005605e8059011a04a409b801507ba297c01b4015801a0164046888d098a4fbc60d81330002107c7118283025204dc0a280e708ce0054632805d0c8217cc42d891d024212fc0a5c69716810516006800127de0a0c711805d109e06fa094c0bd00b204a4099c041001a04fc4a94129811a223402c8041001a0a940948283023a388c86b809d05a60b44262814505ae0f6c099813b09425004424885b091e0b8c3ca81e0828b003402c8041054a22341418e23023a0274a008059001a04fc0b2946d178e223402082a50006107c2628283023a388c86b91b3013a0b4c0df818708de0acc309862310b62474767928503f21ca492d854b0f5205140a58f711e1e0aac7c9414b84c6197c5a2878316790516136827e8253003464683d1098a000c22e81be80b3016491d88b680b3118c02c8039111a0034711828310b60d8a02cc463111a0034141813f0252216c91d8145223e3b2c7588058828b00340a2800280b30034019869b0d4201644d68bf517fa30142d88292828b02f48ae8c25028a0cf47c282631ee504a6006888d02ba052c0a2812903ce3ae20aec15d02da04a4613416d985a0984769415d9e6604a475d414b84da099c5c641459e5a098c795408d811a267442f884b028a16fc05e4145a80e0a1a046c08d0991034e408947d0e290236006885b011a0514628923b02ce19d43db83630d42034c0e04145801a010404684c327de216c37387b706c61a842ec85dd028a1fc2046c85b001a1834349868d0c3619ac3378167055201043df87b5280e1edc1688543011a092c7019386828b182c30b82dd005a20fc13182670f6a1cfc1438e2482870d4405e412d807a0572031c063014d046e6fa827904590346056933080e3186430a85df00e1029e08c8284814b3adc1358ec080ff0c7c16240598d1a19dc33c805d02cd00ce006931b0066130c264830923621a843dc87b700b201fc01881cf103e07b40b7407f863610240964059806607cc26440338d4216c4758869b1d9636d402c812f26420c4c019931b102a00340c7807f014a1d8c3db87b301a22b04a5792e31672053405340d19b6a1c6c068818f00ea06cc55381430aa213f4341852081a33bc476e826d23263afa052c03310c901fe2ea8695152e2b6c56f8add1566136c341810500fe45a427e85510a42205c08d40339d62016434d931b102a0034346814526423b2c8d886a10c1618442d894af0066372c05287630f6e216c3d9900900ba059c0a5818f014e1c6c1498adc814f175459c8b5f16ae2d5442386830add029678580d102cd00ce8d89321263600cc053820d098a4c7c42d80a50b75051600682af059e0162019c309001a1a34162940b05ea00ca09ac135132e41e440c907e827f008c00c811c810f021c60d412383b61af412481670cf607fc4118045808a494208cc11904d6099c7e341199ef209cc81840d38072010409f409981322182068c041179e0472050c0d103c21c9c3ca817b014103463f287e90282278c68440bf888a1a143ff91c5277205b44e94087911a021a05ec0bd157205d405e8ab9064e2c64006869f017e007c011801902b6033c0e282d2817f0c9c58c80bd15721a7c0068189058a0c9c58c800d017a2ae434f8b0103122c5c11f81530b2651b41938b19017a2ae45918593017e323458a8a9d14be07d45928667028902fe0a9897f08de046413d946c817b0c9c58c800d02d202fca3d92eb255a2c0458b8b1d047e034c5919335046a0b141058b1f01a21ea42da80bd1e31034e1938b19017e48cc58a810d04a6063c9568b1d223e1a6c99092e3164a2c6c58f87d9024502fe1938b19164e02fc58a810d0ffe06a4591931b1d961a6c58e8a9d163618ec19693211602034c58f41a982d21a540d481b6841b01f400641a982d20c9c58c93bf03521ad40f7c6bb051106a605f8b1503ea2c9c592863503de114c3ff8327163200340d4886110be1dd43ec820d098a0774107d1e3183508361938b1906120c44580820d15a506a65928635163a1a041938b19001a210c33d884b13920c6c0b386af0ace16d40d493670c9e09144dd8b1e83df)))) (q (q (ReplayFast.packedGroup 6 0x2ac499a8a9b03b22b8410d8aa080cf017c558809928f64bac54d8aa1047e019c557911f253a0a7c146841f1539019e04c805f15624bac550947b153608fca218a9524662a7ca908a9c80bf019c551805f152a006c04c803d15421134046828103e20c2425e8a9b058a36ca046c03d0992501c184827d058a073c03fc7790119019e02f8a95030201fa02fc05f1542213c3498099247601043e4806680bf006c1f7805f155a01fc551911f1d6246c43508613021d017e02f8aa301ce026400d805f154602b41f7846b058a0a040e74099832e2ac40068aa300fe1a5402f888e8127485c447407f8036001c556405f80be026454e911f02a62134427884910962a84558801b0126059c07282330082452c134824f01822a8c03f80f70152063a060c00d030e0774a4c40a9954219cc556841b042a0c5c54f9439100e2a6c2f594e102c6482405a8aa524922a9a04cc1530126059c02094108127008c03fc15314be51b202fc15302ce08cc21680410d26124400d8aaf0c6a01fc0c785d901ee2a741808093095e213c23b9401153e435c54d8269046202e413c805f15521004a7d923f154e2a9438b85790aea151a049c15300fe063c54e816701ee2abc31a849115420584a1582eb13a6246404982ef153650e454f83e704320c5c071409382a6059c020801b015202d41348aa704f222e4554407f955e054c0b380e50cfe440c54e407380be00a2030d35d168d00eea2281028037024c00d888700760184158842100010186049801b110e00ec5a0841b0001010e0a988072546010c6ad401b90ce0094049805700360c644338025003601840a98d5b246a012424380c104bd01860128b2b157e114c433809300ae006c3288b1904462b641d18049166e12245418317049a0a8410c8321160e3a0c070814e80931f8c4ce815924760ac418d81a4803700940498b4f10ce015c551801b07f6071c3f585f726d2190c42e8049228a05fc33d8211157e152403080f705ca05ca00dc0250126223c0128aa31632063c0748093169e19fc43380990fb2084c4b1889f12be44944ac88411296015c3f487e500fe18dc4ff8815003607bc0a0825d0de6237c0c6926f0c262d1c0778b2b00e603c41dd8ad90b2e49e418189af08e61dfc5a58b07166e16dca1384fd0aaa2dfc9fd85230d9e0c72078c15315462c640c780e91a562d24a36817319ea0714a7040738c2601cc18685970396089c2398239046e0a6414a40ef81d2175434487ff074a042494389650a261454953908680ff00945518b19031e03a40498b4f0cfe219c02b80ef0fb21f943f4883302fe084c55f8959120a00040a0807f056209340cd8b3705fa218433980b5169203c46658b2a81e31a4c1cf8aa3023e0f5c3cf8b47061a34aa03fcb19083e2cdc3f184af02a60a6c0af807f23e503be01280931632026600088650336107c4ce8b368127447c008c025001e03bc05e800f004a041c55f810516a21fd434d8b470d120efc758818f00da0042012c025001a024c88f800101320e7c1ee83d301ce502c43287d90fd602f40c7841f15422d0456b8b2901d20c940bf810912b22af40688905134e061a04cd40704fa0264073820d01950266073940704fa024c88f8001004a0034a0580bd0612107c04c8aa115ae0eec01840e78ef2000a049c03d01261a6c98d8eb102ea4c840198b5d16ce063c5658b6f1686136c34185d5029a211c0784093807a003400080931682030e20f80bc8127220c000800d007a2d0c20f8b24804b0034765861d000202f420f8025007b502c3f18002804b2d0c4418b40803700940498a010036187450b401b8126280401e8a1b004a006c07386850bae134444180c3031e19fc08083d1021a2b1c4fd410d829a211c33494908203039c061818f007a286c44186350036133c4fb810d08a628ac4da8a2713e5030e01e8a1b0fea039c441863501262804012801b0d0a175c26790d513ee043449c89d31ebe47144fd409380360604073403d8036039c01e8181140100f600692eb13f648cca3d82c513ee27bc4f9821929a9009600d80e702fe277200dc01b140200f450680e7004a024c4448a1703b2200c94e8a8104ae04440a8877f141228144ee893f031d024e012801b1402039c4f0921723a607640cb832313ee27bc66e89fb083e0c5c1d0823f05de0fe420c84ba804b006c50080e70202286c00d8a0113c2039ca54818f13e619fc0128a170126440c5cb89fa804b039c4f092970172286c01e8a0d246a10b400d8a01110e133c268822313ca010c4fb87ff195a00943c189fb124627ba012c3ef090e00941264043a1e6109c0fb94f08037278400d8a17026618744ee401b81ce18d4a218a1b1106006a01ec9e10252285c0618a1b0c0627bc08a8a01001a323423789f7007a022408d812d13f6000c0218443014d045630189ef024227741bf921713f627dc0739235085a222431a94a9031e06144f940c38252285c07388830c6a278400d8a010242277494b811501860814049923b13f5024ea1589cf12ea039c31a94a9031e040c4f9401b8bae133c64689f700362774049818913f5006e64689f7285e27cc00d89fa825327840948a01026627742a6929701f203cc13c413381ce18dc64689f7001a1a542eb84cf0312510c4fd8a1b0126000420f89f28253278409089dd0247) (q (ReplayFast.packedGroup 6 0x447c5a7862b0cfe17541f780511656011c55f9297012e097a023cb53108e015422387ff139216c48e28685017e011c5a540518632012e025805f0bc2447c5a7817f157e054c00c946c8097056488f923b03b2502c015c19b0ef20c6c02082d3027e01545a78087169201545a980050f561edc5838bff21922d2a010c0b9160e2d2c5958b4f16a6015422887ff08021e0c5a48871011202d462889cd13a205c424380e5012e53cc39288ed03ca2b64010805f2952195c011c18f16324fc45a84021960e11443c187ff10e2274447681e515b2274c48c89cf1212273439280e5169e054c3498637021200840c785d9024e2c641d28377062a47ca010c67f0cca4d742f385b1168e136489a401f80322cdc0a98b4f242e50e408f8b5300aa0bf45838173108e02e45f28279169617f49b78b49139a274c05a8c51122e246411f865d00d253cc0bc806b05d60bb456c801f016a2c64a36947903fa196c030401f87aa008200cc02302b60064a1c8b070056538200cc15b0032008c00f8b3716562c6402580cf127a2d4c02a825f1136017a025cdf502b6032411a848680572c6490b8df5085a177c00c801f166e054c5a78167040a00ac5a490ed016a0ab4018c23f083e0a32015c269049e01545a980e5095e50e459b8b07108e17f45a582790bbe03dc0c79249168e00ac5a8808b00da232a015c1af241100765f2888e8027059c5f581fe800b0c1c0a491930009002e0158e6f00dd001600e8779017a004c002946f003a019c173811700161edc3da804500620524184830705a204fc025916b23be151c02b80a306962b6c07884210379012e0258001083e108460f8471243d012e028804b00b23cec743820501f6507c86b4059a2ba0dec90f4051933a29443ea885e80271dd400e400b803a0c2418380650026002c35b86e701660142009c01d0eea01c403380bd02ca0c1c0a482b7245e0074173811700ca1edc3da80310612004c86f807d026a016420f8421032a32e203ec0fb23be04e401c87f1268e012c2ee8f4f16420172038c01d00ce045c03280390292050c37380710ef20b4409f81ff00264572038c08d017901961838149056e00743d5804500ce00c41848137000a0b9ca3780bd00ca3cec0008193083e48ec60f406586f60df4174401d800a05240188067008a020c032819300720c2408b946f00e246dc1ec883b100e067c39e81c3003a007c0e682da80e30004a05807080cb00c4022814901060004184800528de0194a058105000201c60618c1e80cb019c879800480971f3c06a8210808b01f403382bf0292001408b87b500960ae415e8065054a011404d8067000a22dc5cd877502b205240da86bd014a208a032c8b702b2026c3bb80b1036a01c440883c70e2a103c30d883480970ae415d82bf00ce0524183804b00fa1ed445b87770b06056400581b524a22e6c0698117026e04f401a8167017a019433a866f02b2189c07580bb061501f603e814881ab005c3f840a5909e0ab2033c3090062223ca1c8004800f05d498d869500be03840038067159900c6018830702924c6c76582d124420c2434d86a10f6e035403c830d001e038c5af407980f2029413982671dad038e573807580ea017a06ac6a10f6e21840a4931b0cf60c6a018c1491d960c24183879928de24441f58bd301aa507401840e180ee015600d8b5280a30f9400a404b83c6038200ac015040e02f2002c00b06120c1c00286b30d6e095435a826507c9002e0058309060e0f94002400b86120c1c00283e3029206b405e911f001610840778195223e038c1838ae303022aca005c309060e02f40a4800b032a2b62005c309060e2b640a48307035a0c2400283e3223e03bc071800b0f6e0144432940b00aa08ac16581188017052418381ad00960c2400283e3223e03bc32881ef020209dc3ca800a82031ed412e8864801707bc12c8e351c6e194405e883704ee1eec3f2877905363e7419e8f37026e092400540ef80023f0a025c309060e00141f18149035a02f402585b102920c1c32480011f8606540788ae30302038c559404b817a0c240a4841f084201260248b36807f4d1c018400582920c1c0779193000a01f40184005800a4bbc3f287e913c60c1c0a480ef007e02f402883090f6a1edc3b7825524de192412d824700960a3c38a842105720b0490f8102800b04043db800501de05243508105051d040600280ef02920c1c8c9814900620aec8b0810105ee012462c4105884202f2080d075210609cc7d4400581de05241838005007f1de43f1810710c9001608080ef020a05d408787750f6e1ed48e9869302920c24183822502a600142a3803f129a477c15a860f0a062f1c42d896a800b001418681a300b63ba2087c149060e2194a05810798160b2c0184103800a068c0818da71bc6111c6e14105820203bc11d8309060e012402a848902061a6c4474103811e0c34772410181de0c2476580e30476012402a848900ae4212077c309060e03bc05e40f1860e0c2456c40ef81e203bc1da83b9074232d2078c32103a503be0ea8ccd074e32c2002c08f061a0012074c18300bd038e91a82c7252d038615b82e881ab026c15d887d1d7a0ab2060cecb0d360022054c0030b021a8204cc05f07820eac56a408d81aa0942033c30516d1017e02f8ab10476019c551809900be) (ReplayFast.packedGroup 6 0x39407c80f3040a4d1c17c803900d201ac0138487207e04ec1c288630fb2232c0c7405d909e064c158940b017a108474f8e9b00ba48ea033c19316b6019c0c1805f0c0252a46288b2d031e258405e406f902a535a036c18316b5019e560806583022d6a02cc18118e5012e17f8a54803b012c1269193049a447c002800d0006093405e911f0002108400e404b809601643d4800501410166076804b8e7e00143de805924de4b54059873f0ede1f940254059800a1cfc3de806500b220cc3078c4503c10196400880504a90166002873f0f7a4d7c41b87c300ca447c3e4876f0fca050402580590a061742032c0050e7e06c43de406380020414158404d8002106c05e404780060fbc20d848721390116317803a807b06042208b7a8057000c86f40258006223a006c02b0019000e001803d00c9000e140806705020094a058003223e3d0c023402580fe0114012401180222b9a006c04d00c600347e1406380c64fa2026c1ab00c64152016c02d009a19f2012d40b00050036137805080070034165800d050200fc001808300024cd405e841f004a2d12033c03f00050196165800c80c709c40c8405783022d0202acc510b0215ec02a402d80ae00b201fc0bd007e4ab405a877901064c6c0008421000d016628380cc807f01143bc80b50196020c0008865016202ac3e4867b109e4ab40b391c7000a02f420f8059007e12f405680d107a2018a02cc333068e02dc7b9404d8cde39b406e4033806608247ab4017802e0f92019c0331e6a0cf47cd403386a636e2015cc1b116e2674015923a80134c6c026890b223e00cc34d8ecb1d6250249578b6716ba2df40c78009011e00945de404d9d96017c0ba8059266a013202ccecb00be05d402c804d800e003c0264059841607640ba879900b101860c18ae280a34cd40578051001e0182028c0af00a2001c88f80332172006c5be40619d9605d4026805e80b7060c5914051921602ba01ac799053d00ae373829d005600d40288e2300c20a7471186e7005600d40fc87cf00823552028c041031500d62ee82830eaa07e2015c29d0dce00d40288283005602849f04051806a02f43bc885b01ce0a74028820b0f861ca43938c0d06d601943478e791cfe016c0008421013d019642d805c80a31de435d87950f264f8471181651aa100d63bc885b00820a7437387a90f6600d4028809b294100d635d86170bbe0a0c01a809b03a24f82030c7510ea64fe202cc8b70eea066c0ce87a90f56478c05e820f097e1a8400086970326107c6e240579c7a099c74d405582ca036a029c04105a60a9a028c0410239013e04a804e807300e404b80728097278c12c8c4503f1012624882e11645011688f80a910ca3ac4022936c808f003401980c1025e01e2022c0450efa000a022c00d1d963ac4785946d263604fa01ac6150bba0b7a017c64d2412024200cc019076e017a015c5d9283d008e6c58f0727e1005e3f787e7002e07e2010c005052d007e87c80268033001c0ec8019000e252410e9334803300745a88b2b003e00845a78007295248d423d8c4d252e00640368b37160e0ca418b815310921a440cb8053047e406c01690190d2e19f405d90170aea166c04e856280432d3c003884900be07640cb8b37083e05fc18b8abf239e2c1c221823f0b424cea00fc061000d00760038275031e001c94e877f03b22a04a66825702222d245a58b47127e017a003c055000e1a5400e931b00cd00760ba8007803a007c003401d911e00740c780650d5e51040cc80fb24a21914037866f02ae055412084ed0b06036405a81ad1f16029c0228296803b223c5a7805516a6178433f804900962d443fa802b006a1de400e8159247628b458c806d01ca2d2c905928b0b6e0e7c0d0401d96a61fd4315867f0bc2175455f868900aa2cdc0379205277204344e685b10a9e1c9406f8584800f001ca548049031d001e595805516a6017c00e8021000e11dc02c4007803a00840038487008e0fec0c74021a98e03f408d8020800f001c017818e800f01540038b5100ae054c349805f16a61764038802316562c6444d8b37109e00740b380ad01ee435c23b805104d101c65a8805700e2176402f8055000e2d4c9818b371632226c00f8b2a80e32d4402b869302a601c402a80070ab600740b3801f04d203dc0dc802080e317642e2855926c64d94117402f96a2015403b8048805751040c7804900472d445a4805500f63b2c0388b4f0c6a00ac5a588b90b6a25e4392802280572d4403d8ecb169e18d45a4868100e22afc08b8b530fea01540158b372772068c017818f02162c62015cb491d962d3c3408b5116a61fd402a815924761abc072802b00da063c92490f910422d1c3df820280f72d4402a807780ae001c00fc4af003d01c6300801e80472d4431a8b530fea1a0402a8abf00ae4ee459b815924761abc07280228097297c18c804b031d019e88f807680cb3d7c4474061a5c64cd43ec87630d361a847588581168e16c40c791491691015e40a8055000e223a024c049008e2cac02b8abf02a6059c0728b5100aa01845a789c11631018602a800680b301ec59b405780be01540bf8007169d01260238b51165601545a98049166e47144e78975144e2c62024c04716a22cac02a923b01ca2c644e08ecb169d011e023804880a309e401040478096))) (q (ReplayFast.packedGroup 6 0x14001801b003a000420f8196803b004400b801300be03ec0c787dd01ca002403983250e4a25e400c80710c5e000c45c823500dd006e009805f0006547400480050836000400880170026017c07d818f01ca006400182210302482c56185b5046a2b1200cd2ad00050056001801300be044c312811700f5004e0048011002e049400983c50006001400a841b009100560009081010e0152009c003266a0014105823b032e02f4032803500610016002805f00ea0024011400580ea000c7658b4100262ca40a38004802701d47658b410022005c4448181157a164c62894a901ca087a008c0f5000500160c08abc8007001400b80110446000a008c011001200745a04011800a005c0018223017a0044003805f003200ba008c005002e000c00a801b000e0f5c05e83210836017c1db9080800b00440028015000e2c5c1dc80130302009c55e4013800e03a40024011800a000c00a8009000e060c02f86350092004401d818e801751040c7400580122d040018015000e001402f8011031e0114024400580122c8c0048125004a054c0b38041015a1a4c00a801b000e2d0421a9205139e25d43fa94710e2e0f1431e89d112a2000c01d81610042063c175811f007a03dc87d8b0f017209e404b80690072086c5b68239016a1e0c1c38b65248e08f40254003802a00240038013002e000c002818f2952017c1e2800b003e2d040108161007a0bc200fc003000a063ca54801d81d2001a005c003000a063ca54805f0012016c00340058006054c00980170012001c0b380e5009218bc00a87f500360024003803b07721f749a18b4080070024003802b002a004c00b80070006063c317803b0051000e0058013002e002401280050d5e51fc07d801d03f601b433786790cf601f400180d70065004e009801f00b20024003803703022af455d807d043206ea01bc0070012007c009801516622b245a0835b0051007e00480070092004c003801f0132017c017c1830043001ca188015003600245988b410212085a00fd235003e4a5a009c03f008600fc0098021031d004e08f880702a6004c0b94021800e00a402f803f023e054c3498807002a006c00485e1030600f4098816702e62d04571802f006e106c0108ef8807f002418c80248057015c55e402980120124003402383062d0200ac009000e2dec074802b159a00245a2801516f6001ca548593246a4a5c6288123031e039407980f916e200e404b81b90052019c03590f3002e0ee490580230b6216dc38b9163001d00ae0048b7b0302001a00ac04d000d004e0a9864302ce025c07f401181f619140408012800b001440a8011004a0054357401d8c8a03ec5f581992581005633d802528fe494437680fb0fce01f40fd9131048601e41004011800a001c012807d2882108405a4005803a002400287d9004a51fc0c787dd00f90016056802b00be205423e848308ee001c0028ad500c22b9c56b801111362b4a002c483000e2054015801d0fb211f402e808302d2001481e82f303360144431884d1096005401f8f1d00a63fac16681d7203a013c7714053825607ac122808f1dc500fe81e82d91fd6327c095402b803a52a40c787dd0b250076004801d102a02f41dc802b00f20a3a01ed439004900ae11d802b2872007405e83b90012000401e8ac915662b3455e863502b211c44b69339136e0a8c18a88ff032a0d7201ec02b287200740048001007a0604002800904422d043bc80b508e243e41578f8a805750e400e80bd07720024000823b005606045bd822115c6058417980b480572b2456686352445007611d8006802f0024015801d16f201dc0cb8b7d002e017c94b8c51024602d407c80f316de2d9c0dc832b1621007600e801700bd00765bc8077003a00fc0c08acb295231443f18052807f00ac91a92972a3a007e6288097018a019a00ecb7900ee045c044865521ba50e487d94a918a2048c1618041003a53cc04b8053061e00fc23483d5235e031c14c801e81132de403b86010ca9005e5bc818300ed000e00180168033000c00c400b8006002a003c003000d021e00180928107000c5e9407f8006068a03ec003276501ee001894880f3000c1f2407780062d4203ac003166d01ce0018b4e80e3000c5a4406f80062d2a036c0030915019e001848680cb000c583405d80060faa02cc0030911015600183e6808f00149f0402180ea003a00ec00302a647646ad82c323260084065877905a9003e00e805900ba2f9c038800f008e0154036405d80e2003c0238059017a03d40ef841b000603d402a921707ce0a3a023c003008e003c00e807118ba065c11d819d266a30dc3d5821a80b3000c0238059003a3174038800f26ea064c0cb823b033a0a7c0b18c3680b35474007404780e20024032400f801e2d7a00ec00f16be007400780471d962fdc039800f02ea31d2023c91129ad00760388b5b003a01bc07a8058803b003c056847b16bd003e038807700e2060c552807103020174038869500ce221c007886718ba31cc21a8319003a011c621405d800601c434a8067001e219c91a8c51252e010407981b9090e0c645ae400f80e2003c02e4077801e2d6a039c17d00e3000c5a34055a66a212402a85a280cf2d6c0c08ac100ce2d6c0388b5b03062a92038c0bd0772009e001923529524a5c4338c51012e) (q (ReplayFast.packedGroup 2 0x764003800900c5000e4ce800180320054009805f0012000c00080712882059c00e818f001e01fc14940018026017c00c800b0022005c00480190026017c0018c510036001420d8001044200540c08ac32202003c00ec167187e02140ff401b80063144004807c8007004c02f80090006164c03e40038012) (ReplayFast.packedGroup 1 0x82b1000a0024000815902ce000c14e8041109e502c0069347008e027401640058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37066 : (runProg 6 (evenMask 217) (s37066,get4 s37066 0) p37066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h81 h90 h94 h120 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3028 107),Z7558,(R u1 Z3 1)⟩,⟨Z1006,(R (R Z4011 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1492,Z5037,Z1492,Z1492⟩,⟨(R u43 Z2214 43),Z5984,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z175,Z3263,(R (R Z7740 u94 94) u128 128),Z175⟩,⟨(R u70 Z1133 70),Z4592,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1617,Z5300,Z1617,Z1617⟩,⟨(R u45 Z2331 45),(R Z6500 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z509 u90 90),Z3569,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1229,(R (R (R Z4813 u8 8) u72 72) u90 90),Z1229,Z1229⟩,⟨(R u107 Z1815 107),(R Z5442 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z787 16),Z3763,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1390,(R Z4924 u90 90),Z1390,Z1390⟩,⟨(R u70 Z1985 70),(R Z5603 u90 90),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2801,Z7420,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3073,(R Z7596 u128 128),(R u65 Z27 65)⟩,⟨Z1028,Z4064,Z1028,Z1028⟩,⟨Z1530,Z5213,Z1530,Z1530⟩,⟨(R u107 Z2238 107),Z6298,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3351,(R Z7778 u94 94),(R u65 Z232 65)⟩,⟨Z1159,(R (R Z4740 u8 8) u72 72),Z1159,Z1159⟩,⟨(R u16 Z1633 16),(R Z5342 u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z6610,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z3608,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1278,(R (R (R Z4832 u8 8) u72 72) u90 90),Z1278,Z1278⟩,⟨Z1858,Z5476,Z1858,Z1858⟩,⟨Z2652,(R Z7138 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z907,Z3820,Z907,Z907⟩,⟨Z1414,Z4946,Z1414,Z1414⟩,⟨Z2035,Z5657,Z2035,Z2035⟩,⟨Z2832,Z7441,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3104 u128 128),Z7647,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1063,Z4232,Z1063,Z1063⟩,⟨Z1582,(R Z5235 u90 90),Z1582,Z1582⟩,⟨(R u107 Z2270 107),Z6350,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z340,Z3465,Z7803,Z340⟩,⟨Z1179,(R (R Z4775 u8 8) u72 72),Z1179,Z1179⟩,⟨(R (R Z1673 u94 94) u128 128),Z5372,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2515 113),Z6789,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3656,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1315,(R (R Z4854 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1883,(R Z5509 u90 90),Z1883,Z1883⟩,⟨(R u120 Z2673 120),(R Z7218 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z962,Z3864,Z962,Z962⟩,⟨Z1430,Z4967,Z1430,Z1430⟩,⟨Z2076,Z5708,Z2076,Z2076⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z7459 u94 94),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R Z7699 u94 94),(R u65 Z116 65)⟩,⟨Z1096,Z4384,Z1096,Z1096⟩,⟨Z1601,Z5262,Z1601,Z1601⟩,⟨(R u45 Z2307 45),Z6430,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3519,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1196,(R (R Z4793 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1755,Z5421,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6833,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3713,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1331,(R (R Z4876 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u109 Z1936 109),Z5546,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,(R Z7282 u128 128),Z2731,Z2731⟩⟩,⟨⟨Z990,(R (R Z3983 u8 8) u72 72),Z990,Z990⟩,⟨Z1459,Z4997,Z1459,Z1459⟩,⟨Z2155,Z5765,Z2155,Z2155⟩,⟨(R Z2971 u62 62),Z7502,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3037 107),Z7573,(R u1 Z8 1)⟩,⟨Z1016,(R (R Z4019 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1506,Z5048,Z1506,Z1506⟩,⟨(R u43 Z2225 43),Z6006,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z188 u72 72),Z3283,(R Z7753 u128 128),(R Z188 u72 72)⟩,⟨(R Z1143 u94 94),Z4632,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1621,(R Z5314 u90 90),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6540,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u43 Z522 43),Z3575,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u120 Z1236 120),(R (R Z4817 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u107 Z1828 107),Z5447,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z6873 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z3793,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1394,Z4931,Z1394,Z1394⟩,⟨Z1997,(R Z5616 u90 90),Z1997,Z1997⟩,⟨(R Z2810 u56 56),(R Z7425 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3077,(R Z7600 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,⟨(R (R Z1544 u14 14) u62 62),Z5217,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨Z2242,Z6306,Z2242,Z2242⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3388,(R Z7783 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1163,(R (R Z4744 u8 8) u72 72),Z1163,Z1163⟩,⟨(R u16 Z1637 16),(R Z5347 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2492 49),Z6735,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3619,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z4838 u8 8) u72 72),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1867,Z5485,Z1867,Z1867⟩,⟨(R u120 Z2660 120),(R (R Z7144 u94 94) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z925,Z3830,Z925,Z925⟩,⟨Z1418,Z4952,Z1418,Z1418⟩,⟨Z2044,Z5669,Z2044,Z2044⟩,⟨(R u120 Z2869 120),Z7445,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 (R u109 Z3134 109) 126),(R Z7654 u94 94),(R u65 Z70 65)⟩,⟨Z1068,(R Z4263 u90 90),Z1068,Z1068⟩,⟨Z1586,(R Z5244 u90 90),Z1586,Z1586⟩,⟨(R u107 Z2274 107),Z6384,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z346,Z3489,(R Z7841 u128 128),Z346⟩,⟨Z1183,(R (R Z4779 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z5376,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨Z2522,(R Z6797 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R Z617 u80 80),Z3675,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1319,(R (R Z4860 u8 8) u72 72),Z1319,Z1319⟩,⟨Z1887,(R Z5515 u90 90),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R Z7239 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z970,Z3880,Z970,Z970⟩,⟨Z1434,(R Z4979 u90 90),Z1434,Z1434⟩,⟨(R u120 Z2083 120),Z5716,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u49 Z2902 49),(R Z7467 u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3220,Z7705,(R u65 Z126 65)⟩,⟨Z1102,(R Z4432 u90 90),Z1102,Z1102⟩,⟨Z1605,Z5269,Z1605,Z1605⟩,⟨(R u45 Z2312 45),Z6442,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z475,Z3525,Z475,Z475⟩,⟨Z1200,(R (R Z4799 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1771,Z5426,Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z6847 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z724,Z3719,Z724,Z724⟩,⟨Z1362,(R (R Z4882 u8 8) u72 72),Z1362,Z1362⟩,⟨Z1955,Z5554,Z1955,Z1955⟩,⟨(R Z2757 u56 56),(R Z7402 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z994,(R (R Z3989 u8 8) u72 72),Z994,Z994⟩,⟨(R Z1463 u90 90),Z5004,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2178,Z5782,Z2178,Z2178⟩,⟨(R u126 Z2983 126),Z7516,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u107 Z3045 107),(R Z7577 u128 128),(R u1 Z16 1)⟩,⟨Z1020,(R (R Z4028 u8 8) u72 72),Z1020,Z1020⟩,⟨(R Z1513 u94 94),Z5196,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2229 107),Z6110,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z193 u72 72),Z3320,(R Z7769 u94 94),(R Z193 u72 72)⟩,⟨Z1151,Z4708,Z1151,Z1151⟩,⟨Z1625,Z5328,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u107 Z542 107),Z3582,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u120 Z1245 120),(R (R Z4823 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1840,Z5454,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R Z7073 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3799,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1403,Z4938,Z1403,Z1403⟩,⟨Z2018,(R Z5631 u90 90),Z2018,Z2018⟩,⟨(R u120 Z2818 120),Z7430,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3093,Z7608,(R u1 Z39 1)⟩,⟨Z1036,Z4120,Z1036,Z1036⟩,⟨Z1574,Z5223,Z1574,Z1574⟩,⟨(R u43 Z2246 43),Z6318,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3434,(R Z7788 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1167,(R (R Z4750 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u16 Z1641 16),Z5353,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2505 49),Z6758,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z589,Z3635,Z589,Z589⟩,⟨(R Z1306 u81 81),(R (R Z4844 u8 8) u72 72),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1875,Z5491,Z1875,Z1875⟩,⟨Z2664,Z7192,Z2664,Z2664⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z3848,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1422,Z4957,Z1422,Z1422⟩,⟨Z2049,Z5684,Z2049,Z2049⟩,⟨(R u120 Z2876 120),Z7451,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u109 Z3143 109),(R (R Z7659 u94 94) u128 128),(R u1 Z90 1)⟩,⟨Z1082,Z4332,Z1082,Z1082⟩,⟨Z1590,Z5249,Z1590,Z1590⟩,⟨(R u107 Z2278 107),Z6406,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R Z350 u72 72),Z3496,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1187,(R (R Z4785 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5382,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2526 49),Z6806,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u45 Z638 45),Z3684,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1323,(R (R Z4865 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u45 Z1892 45),Z5522,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R Z7247 u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z981,Z3884,Z981,Z981⟩,⟨Z1445,(R Z4986 u90 90),Z1445,Z1445⟩,⟨(R Z2097 u72 72),Z5738,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2928 113),Z7480,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z139,Z3236,Z7718,Z139⟩,⟨Z1110,(R Z4468 u90 90),Z1110,Z1110⟩,⟨Z1609,Z5280,Z1609,Z1609⟩,⟨(R u109 Z2322 109),(R Z6458 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z485 u14 14),Z3546,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1206,(R (R Z4803 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1778,(R Z5432 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R Z6851 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z767,Z3735,Z767,Z767⟩,⟨Z1377,(R (R Z4888 u8 8) u72 72),Z1377,Z1377⟩,⟨(R Z1969 u6 6),Z5578,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2763 120),Z7411,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z998,(R (R Z3996 u8 8) u72 72),Z998,Z998⟩,⟨Z1467,Z5018,Z1467,Z1467⟩,⟨Z2201,Z5810,Z2201,Z2201⟩,⟨(R Z2996 u90 90),(R Z7532 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3063,Z7586,(R u65 Z21 65)⟩,⟨Z1024,(R (R Z4040 u8 8) u72 72),Z1024,Z1024⟩,⟨(R Z1517 u94 94),Z5208,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2234 107),Z6160,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3328,(R Z7773 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1155,(R (R Z4736 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1629,Z5335,Z1629,Z1629⟩,⟨Z2456,(R (R Z6597 u94 94) u128 128),Z2456,Z2456⟩⟩,⟨⟨(R u107 Z551 107),Z3598,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1261,(R (R (R Z4828 u8 8) u72 72) u90 90),Z1261,Z1261⟩,⟨Z1850,Z5463,Z1850,Z1850⟩,⟨Z2637,Z7101,Z2637,Z2637⟩⟩,⟨⟨Z898,Z3813,Z898,Z898⟩,⟨Z1410,Z4942,Z1410,Z1410⟩,⟨Z2025,(R Z5644 u90 90),Z2025,Z2025⟩,⟨(R u120 Z2822 120),(R Z7435 u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3100 u128 128),Z7633,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1040,Z4208,Z1040,Z1040⟩,⟨Z1578,Z5229,Z1578,Z1578⟩,⟨(R u43 Z2250 43),Z6332,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z300,Z3460,(R (R Z7793 u94 94) u128 128),Z300⟩,⟨Z1175,(R (R (R Z4771 u8 8) u72 72) u90 90),Z1175,Z1175⟩,⟨(R u16 Z1645 16),Z5363,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2509 113),Z6781,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z606,Z3644,Z606,Z606⟩,⟨Z1311,(R (R Z4850 u8 8) u72 72),Z1311,Z1311⟩,⟨Z1879,Z5498,Z1879,Z1879⟩,⟨Z2669,Z7200,Z2669,Z2669⟩⟩,⟨⟨Z957,Z3860,Z957,Z957⟩,⟨Z1426,Z4961,Z1426,Z1426⟩,⟨Z2060,Z5695,Z2060,Z2060⟩,⟨(R u120 Z2885 120),(R Z7455 u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u109 Z3151 109),Z7694,(R u1 Z101 1)⟩,⟨(R Z1091 u81 81),Z4352,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1594,Z5257,Z1594,Z1594⟩,⟨(R u45 Z2300 45),Z6418,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3503,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1191,(R (R Z4789 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1731,Z5411,Z1731,Z1731⟩,⟨(R u49 Z2530 49),(R Z6820 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3707,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1327,(R (R Z4870 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u109 Z1918 109),Z5531,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R Z7258 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z985 u81 81),Z3892,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1449,Z4992,Z1449,Z1449⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5754,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,(R Z7488 u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3258 u128 128),(R Z7736 u94 94),(R Z164 u8 8)⟩,⟨Z1125,Z4556,Z1125,Z1125⟩,⟨Z1613,Z5289,Z1613,Z1613⟩,⟨(R u109 Z2326 109),Z6472,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 Z496 78),Z3555,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4807 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1782,(R Z5436 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R (R Z6855 u94 94) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z775 u80 80),Z3759,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1385,(R (R Z4895 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u70 Z1976 70),(R Z5588 u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u126 (R u120 Z2774 120) 126),Z7415,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z1002,(R (R Z4004 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1487,Z5029,Z1487,Z1487⟩,⟨(R Z2206 u110 110),Z5903,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3011 43),(R Z7536 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3031 107),Z7568,(R u1 Z4 1)⟩,⟨Z1007,(R (R Z4012 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1503,Z5042,Z1503,Z1503⟩,⟨(R u43 Z2222 43),Z5992,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z176,Z3270,Z7744,Z176⟩,⟨Z1134,Z4596,Z1134,Z1134⟩,⟨Z1618,Z5302,Z1618,Z1618⟩,⟨(R u45 Z2334 45),Z6502,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z512,Z3570,Z512,Z512⟩,⟨(R u120 Z1231 120),(R (R Z4814 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u107 Z1818 107),Z5443,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z6870,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z796 16),Z3765,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1391,Z4926,Z1391,Z1391⟩,⟨(R u70 Z1988 70),(R Z5611 u90 90),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2807,(R Z7422 u128 128),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3074,(R Z7597 u94 94),(R u65 Z28 65)⟩,⟨Z1029,Z4065,Z1029,Z1029⟩,⟨(R Z1540 u14 14),Z5214,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u107 Z2239 107),Z6300,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3353,(R Z7779 u94 94),(R u65 Z233 65)⟩,⟨Z1160,(R (R Z4741 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1634,(R Z5343 u90 90),Z1634,Z1634⟩,⟨(R (R Z2486 u80 80) u128 128),Z6612,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z559,Z3613,Z559,Z559⟩,⟨Z1279,(R (R (R Z4833 u8 8) u72 72) u90 90),Z1279,Z1279⟩,⟨Z1859,Z5478,Z1859,Z1859⟩,⟨(R Z2653 u56 56),(R Z7140 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z908,Z3821,Z908,Z908⟩,⟨Z1415,Z4947,Z1415,Z1415⟩,⟨Z2038,Z5658,Z2038,Z2038⟩,⟨Z2833,Z7442,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3105,(R Z7651 u128 128),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1064,Z4236,Z1064,Z1064⟩,⟨Z1583,(R Z5238 u90 90),Z1583,Z1583⟩,⟨(R u107 Z2271 107),Z6356,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z341,Z3471,Z7805,Z341⟩,⟨Z1180,(R (R Z4776 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z5373,(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2516 113),Z6790,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3671,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1316,(R (R Z4856 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1884,(R Z5510 u90 90),Z1884,Z1884⟩,⟨Z2674,Z7227,Z2674,Z2674⟩⟩,⟨⟨Z967,Z3866,Z967,Z967⟩,⟨Z1431,Z4973,Z1431,Z1431⟩,⟨Z2077,Z5709,Z2077,Z2077⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7460 u94 94) u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7702 u94 94),(R u65 Z117 65)⟩,⟨Z1097,Z4404,Z1097,Z1097⟩,⟨Z1602,Z5263,Z1602,Z1602⟩,⟨(R u45 Z2308 45),Z6434,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z455,Z3521,Z455,Z455⟩,⟨Z1197,(R (R Z4794 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1756,Z5422,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6839 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3715,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1333,(R (R Z4877 u8 8) u72 72),Z1333,Z1333⟩,⟨Z1939,Z5548,Z1939,Z1939⟩,⟨Z2734,Z7399,Z2734,Z2734⟩⟩,⟨⟨Z991,(R (R Z3984 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1460 u90 90),Z4999,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2175,Z5767,Z2175,Z2175⟩,⟨(R Z2972 u62 62),(R Z7503 u94 94),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u107 Z3041 107),Z7574,(R u1 Z9 1)⟩,⟨Z1017,(R (R Z4020 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1507,Z5050,Z1507,Z1507⟩,⟨(R u107 Z2226 107),Z6008,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3290 u56 56) u62 62),(R Z7758 u128 128),(R Z189 u72 72)⟩,⟨Z1148,Z4648,Z1148,Z1148⟩,⟨Z1622,Z5316,Z1622,Z1622⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6552,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u43 Z528 43),Z3578,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1238,(R (R Z4818 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u107 Z1830 107),Z5449,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2612 113),Z6875,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1395,Z4932,Z1395,Z1395⟩,⟨Z2003,(R Z5620 u90 90),Z2003,Z2003⟩,⟨(R u120 Z2815 120),Z7426,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨Z35,Z3078,(R Z7601 u94 94),Z35⟩,⟨Z1033,Z4092,Z1033,Z1033⟩,⟨(R (R Z1545 u14 14) u62 62),Z5219,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u43 Z2243 43),Z6312,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3417,(R Z7784 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1164,(R (R Z4745 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1638,(R Z5349 u90 90),Z1638,Z1638⟩,⟨(R u49 Z2495 49),(R Z6739 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3620,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z4839 u8 8) u72 72),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z1869,Z5487,Z1869,Z1869⟩,⟨(R u120 Z2661 120),Z7189,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z3835,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1419,(R Z4953 u90 90),Z1419,Z1419⟩,⟨Z2046,Z5671,Z2046,Z2046⟩,⟨(R u120 Z2870 120),Z7448,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 (R u109 Z3137 109) 126),(R Z7655 u94 94),(R u65 Z71 65)⟩,⟨Z1070,Z4276,Z1070,Z1070⟩,⟨Z1587,(R Z5246 u90 90),Z1587,Z1587⟩,⟨(R u107 Z2275 107),(R Z6400 u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R Z347 u72 72),Z3491,(R Z7842 u128 128),(R Z347 u72 72)⟩,⟨Z1184,(R (R Z4781 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1678,Z5377,Z1678,Z1678⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z618,Z3680,Z618,Z618⟩,⟨Z1320,(R (R Z4861 u8 8) u72 72),Z1320,Z1320⟩,⟨Z1888,(R Z5518 u90 90),Z1888,Z1888⟩,⟨(R u49 Z2688 49),Z7240,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z971,Z3881,Z971,Z971⟩,⟨Z1435,(R Z4981 u90 90),Z1435,Z1435⟩,⟨(R u120 Z2087 120),Z5722,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2916,Z7474,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3232,Z7706,(R u65 Z127 65)⟩,⟨Z1104,(R Z4448 u90 90),Z1104,Z1104⟩,⟨Z1606,Z5271,Z1606,Z1606⟩,⟨(R u109 Z2319 109),(R Z6446 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z479,Z3536,Z479,Z479⟩,⟨Z1201,(R (R (R Z4800 u8 8) u72 72) u90 90),Z1201,Z1201⟩,⟨Z1772,Z5428,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z6848 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z732 16),Z3721,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1365,(R (R Z4883 u8 8) u72 72),Z1365,Z1365⟩,⟨Z1964,Z5561,Z1964,Z1964⟩,⟨(R Z2759 u62 62),Z7405,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z995,(R (R Z3991 u8 8) u72 72),Z995,Z995⟩,⟨Z1464,Z5006,Z1464,Z1464⟩,⟨Z2179,Z5791,Z2179,Z2179⟩,⟨(R u126 Z2984 126),(R Z7522 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3047,(R Z7579 u94 94),(R u1 Z18 1)⟩,⟨Z1021,(R (R Z4031 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1514 u94 94),Z5197,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2230 107),Z6118,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z194,Z3321,(R Z7770 u94 94),Z194⟩,⟨Z1152,Z4728,Z1152,Z1152⟩,⟨Z1626,Z5329,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6582 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u107 Z545 107),Z3585,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1248 u72 72),(R (R Z4825 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1841,Z5455,Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R Z7086 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z883,Z3800,Z883,Z883⟩,⟨Z1407,(R Z4939 u90 90),Z1407,Z1407⟩,⟨Z2020,(R Z5638 u90 90),Z2020,Z2020⟩,⟨(R u120 Z2819 120),Z7431,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3094,(R Z7611 u128 128),(R u1 Z43 1)⟩,⟨Z1037,Z4192,Z1037,Z1037⟩,⟨Z1575,Z5224,Z1575,Z1575⟩,⟨(R u43 Z2247 43),Z6320,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u70 Z292 70),Z3436,(R Z7789 u94 94),(R u70 Z292 70)⟩,⟨Z1168,(R (R Z4768 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u16 Z1642 16),Z5358,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2506 113),(R Z6763 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z594,Z3639,Z594,Z594⟩,⟨Z1308,(R (R Z4846 u8 8) u72 72),Z1308,Z1308⟩,⟨Z1876,Z5493,Z1876,Z1876⟩,⟨(R u120 Z2665 120),(R Z7193 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z3854,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1423,Z4958,Z1423,Z1423⟩,⟨Z2050,Z5688,Z2050,Z2050⟩,⟨(R u120 Z2878 120),(R Z7452 u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3145 109),Z7663,(R u1 Z91 1)⟩,⟨Z1083,Z4348,Z1083,Z1083⟩,⟨Z1591,Z5250,Z1591,Z1591⟩,⟨Z2294,Z6410,Z2294,Z2294⟩⟩,⟨⟨(R Z351 u72 72),Z3498,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1188,(R (R (R Z4786 u8 8) u72 72) u90 90),Z1188,Z1188⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5385,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6809 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3690,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1324,(R (R Z4867 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u45 Z1898 45),Z5525,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2713 113),(R Z7248 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z982,Z3885,Z982,Z982⟩,⟨Z1446,(R Z4988 u90 90),Z1446,Z1446⟩,⟨Z2102,Z5744,Z2102,Z2102⟩,⟨(R u113 Z2934 113),Z7481,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z141,Z3237,(R Z7732 u128 128),Z141⟩,⟨Z1113,Z4484,Z1113,Z1113⟩,⟨Z1610,Z5282,Z1610,Z1610⟩,⟨(R u109 Z2323 109),(R Z6460 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u78 Z486 78),Z3547,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1212,(R (R Z4804 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1779,(R Z5433 u90 90),Z1779,Z1779⟩,⟨Z2575,(R Z6852 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z772 u80 80),Z3739,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1381,(R (R Z4889 u8 8) u72 72),Z1381,Z1381⟩,⟨Z1970,Z5580,Z1970,Z1970⟩,⟨(R u126 Z2768 126),Z7412,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z999,(R (R (R Z3999 u8 8) u72 72) u90 90),Z999,Z999⟩,⟨Z1468,Z5023,Z1468,Z1468⟩,⟨(R Z2202 u110 110),Z5829,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,(R Z7533 u94 94),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3065,(R Z7587 u128 128),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z4047 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1520,(R Z5209 u90 90),Z1520,Z1520⟩,⟨(R u107 Z2235 107),Z6182,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3335,(R Z7774 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1156,(R (R Z4737 u8 8) u72 72),Z1156,Z1156⟩,⟨Z1630,Z5337,Z1630,Z1630⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z6598 u94 94) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z3599,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1267,(R (R (R Z4829 u8 8) u72 72) u90 90),Z1267,Z1267⟩,⟨Z1851,Z5473,Z1851,Z1851⟩,⟨Z2648,(R Z7109 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z904,Z3816,Z904,Z904⟩,⟨Z1411,Z4943,Z1411,Z1411⟩,⟨Z2026,(R Z5646 u90 90),Z2026,Z2026⟩,⟨(R u120 Z2823 120),Z7436,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3101 u128 128),(R Z7634 u94 94),(R u65 Z63 65)⟩,⟨Z1041,Z4212,Z1041,Z1041⟩,⟨Z1579,Z5230,Z1579,Z1579⟩,⟨(R u43 Z2251 43),Z6336,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z315,Z3462,(R (R Z7795 u94 94) u128 128),Z315⟩,⟨Z1176,(R (R Z4772 u8 8) u72 72),Z1176,Z1176⟩,⟨Z1647,Z5364,Z1647,Z1647⟩,⟨(R u113 Z2511 113),(R Z6784 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z607,Z3652,Z607,Z607⟩,⟨Z1312,(R (R Z4851 u8 8) u72 72),Z1312,Z1312⟩,⟨Z1880,Z5500,Z1880,Z1880⟩,⟨Z2670,(R Z7201 u128 128),Z2670,Z2670⟩⟩,⟨⟨Z958,Z3861,Z958,Z958⟩,⟨Z1427,Z4963,Z1427,Z1427⟩,⟨(R (R Z2072 u8 8) u56 56),Z5697,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7456 u94 94),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z3189 126),Z7695,(R u1 Z102 1)⟩,⟨(R Z1093 u81 81),Z4360,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1596,Z5258,Z1596,Z1596⟩,⟨(R u45 Z2301 45),Z6420,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3505,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,(R (R Z4790 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1742,Z5416,Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z6823,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3708,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1328,(R (R Z4871 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u109 Z1925 109),Z5532,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7263 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z986 u81 81),Z3898,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1456,Z4993,Z1456,Z1456⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5756,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2960,Z7489,Z2960,Z2960⟩⟩⟩,⟨⟨⟨Z165,(R Z3260 u128 128),(R Z7737 u94 94),Z165⟩,⟨(R u70 Z1127 70),Z4572,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1614,Z5291,Z1614,Z1614⟩,⟨(R u109 Z2327 109),Z6476,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u78 Z498 78),Z3557,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4808 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1784,(R Z5437 u90 90),Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z6857,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z776,Z3760,Z776,Z776⟩,⟨Z1387,(R (R Z4897 u8 8) u72 72),Z1387,Z1387⟩,⟨(R u70 Z1979 70),(R Z5593 u90 90),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7417,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z1003,(R (R Z4007 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1488,Z5031,Z1488,Z1488⟩,⟨(R u43 Z2211 43),Z5972,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3015 43),(R (R Z7538 u94 94) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u107 Z3033 107),(R Z7569 u94 94),(R u1 Z5 1)⟩,⟨Z1008,(R (R Z4015 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1504,Z5044,Z1504,Z1504⟩,⟨(R u43 Z2223 43),(R Z5994 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z182,Z3271,(R Z7747 u128 128),Z182⟩,⟨(R u70 Z1137 70),Z4612,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1619,Z5304,Z1619,Z1619⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6530 u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u43 Z519 43),Z3572,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1232,(R (R Z4815 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u107 Z1819 107),Z5445,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z6871,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z3767,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1392,Z4928,Z1392,Z1392⟩,⟨(R Z1990 u110 110),(R Z5612 u90 90),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2808 u56 56),Z7423,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3075,(R Z7598 u94 94),(R u65 Z30 65)⟩,⟨Z1030,Z4068,Z1030,Z1030⟩,⟨(R Z1541 u62 62),Z5215,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u107 Z2240 107),Z6302,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3357,(R (R Z7781 u94 94) u128 128),(R u65 Z237 65)⟩,⟨Z1161,(R (R Z4742 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u16 Z1635 16),(R Z5344 u90 90),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2490 49),Z6620,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z565,Z3614,Z565,Z565⟩,⟨Z1292,(R (R (R Z4835 u8 8) u72 72) u90 90),Z1292,Z1292⟩,⟨Z1862,Z5480,Z1862,Z1862⟩,⟨(R Z2654 u56 56),(R Z7141 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z921,Z3823,Z921,Z921⟩,⟨Z1416,Z4949,Z1416,Z1416⟩,⟨Z2041,Z5662,Z2041,Z2041⟩,⟨Z2839,(R Z7443 u128 128),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u45 Z3117 45),(R Z7652 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1065,Z4244,Z1065,Z1065⟩,⟨Z1584,(R Z5241 u90 90),Z1584,Z1584⟩,⟨(R u107 Z2272 107),Z6364,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z343,Z3473,Z7806,Z343⟩,⟨Z1181,(R (R Z4777 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5374,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2518 113),(R Z6792 u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z615,Z3672,Z615,Z615⟩,⟨Z1317,(R (R Z4858 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1885,(R Z5511 u90 90),Z1885,Z1885⟩,⟨Z2678,(R Z7229 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z968,Z3868,Z968,Z968⟩,⟨Z1432,Z4974,Z1432,Z1432⟩,⟨(R u120 Z2078 120),Z5712,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R u120 Z2892 120) u128 128),Z7462,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7703 u94 94),(R u65 Z118 65)⟩,⟨Z1099,(R Z4424 u90 90),Z1099,Z1099⟩,⟨Z1603,Z5267,Z1603,Z1603⟩,⟨(R u45 Z2309 45),Z6438,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z459,Z3522,Z459,Z459⟩,⟨Z1198,(R (R Z4796 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1768,Z5423,Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z6840,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3716,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1360,(R (R Z4878 u8 8) u72 72),Z1360,Z1360⟩,⟨Z1943,Z5550,Z1943,Z1943⟩,⟨(R (R Z2755 u56 56) u62 62),Z7400,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z992,(R (R Z3987 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1461 u90 90),Z5001,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2176,Z5769,Z2176,Z2176⟩,⟨(R u126 Z2973 126),Z7507,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u107 Z3042 107),Z7575,(R u1 Z12 1)⟩,⟨Z1018,(R (R Z4023 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1509,Z5194,Z1509,Z1509⟩,⟨(R u107 Z2227 107),Z6012,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R Z190 u72 72),Z3317,(R Z7762 u128 128),(R Z190 u72 72)⟩,⟨Z1149,Z4676,Z1149,Z1149⟩,⟨Z1623,Z5317,Z1623,Z1623⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6568 u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u43 Z531 43),Z3579,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u120 Z1240 120),(R (R Z4820 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1833,Z5451,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6877 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3795,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1397,Z4934,Z1397,Z1397⟩,⟨Z2006,(R Z5622 u90 90),Z2006,Z2006⟩,⟨(R u120 Z2816 120),Z7428,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3082,(R Z7602 u94 94),(R u1 Z37 1)⟩,⟨Z1034,Z4100,Z1034,Z1034⟩,⟨Z1572,Z5221,Z1572,Z1572⟩,⟨(R u43 Z2244 43),(R Z6314 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u70 Z283 70),Z3418,(R (R Z7786 u94 94) u128 128),(R u70 Z283 70)⟩,⟨Z1165,(R (R Z4746 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u16 Z1639 16),(R Z5351 u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2496 49),Z6742,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z579,Z3632,Z579,Z579⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z4840 u8 8) u72 72),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1870,Z5488,Z1870,Z1870⟩,⟨Z2662,Z7190,Z2662,Z2662⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z3843,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1420,Z4955,Z1420,Z1420⟩,⟨Z2047,Z5677,Z2047,Z2047⟩,⟨(R u120 Z2872 120),Z7449,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z88,(R u126 (R u109 Z3139 109) 126),(R Z7656 u94 94),Z88⟩,⟨Z1076,Z4296,Z1076,Z1076⟩,⟨Z1588,Z5247,Z1588,Z1588⟩,⟨(R u107 Z2276 107),Z6402,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R Z348 u72 72),Z3493,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1185,(R (R Z4783 u8 8) u72 72),Z1185,Z1185⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5379,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z6801,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3682,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1321,(R (R Z4862 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1889,(R Z5520 u90 90),Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z7241,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z979,Z3882,Z979,Z979⟩,⟨Z1439,(R Z4982 u90 90),Z1439,Z1439⟩,⟨(R u120 Z2089 120),Z5727,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u113 Z2921 113),(R Z7478 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3234,Z7708,(R u65 Z128 65)⟩,⟨Z1106,(R Z4451 u90 90),Z1106,Z1106⟩,⟨Z1607,Z5272,Z1607,Z1607⟩,⟨(R u109 Z2320 109),(R Z6448 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z480 u14 14),Z3540,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1202,(R (R Z4801 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1774,Z5430,Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R Z6849 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z750,Z3722,Z750,Z750⟩,⟨Z1371,(R (R Z4884 u8 8) u72 72),Z1371,Z1371⟩,⟨(R Z1965 u6 6),Z5566,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7406,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z996,(R (R Z3992 u8 8) u72 72),Z996,Z996⟩,⟨(R Z1465 u90 90),Z5007,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2196,Z5795,Z2196,Z2196⟩,⟨Z2986,Z7526,Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3052,Z7580,(R u65 Z19 65)⟩,⟨Z1022,(R (R Z4032 u8 8) u72 72),Z1022,Z1022⟩,⟨(R Z1515 u94 94),Z5199,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2232 107),Z6120,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3322,(R Z7771 u94 94),(R u1 Z206 1)⟩,⟨Z1153,(R (R Z4734 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1627,Z5330,Z1627,Z1627⟩,⟨Z2435,(R Z6584 u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u107 Z547 107),Z3589,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1254,(R (R (R Z4826 u8 8) u72 72) u90 90),Z1254,Z1254⟩,⟨Z1847,Z5459,Z1847,Z1847⟩,⟨Z2626,Z7090,Z2626,Z2626⟩⟩,⟨⟨Z894,Z3810,Z894,Z894⟩,⟨Z1408,Z4940,Z1408,Z1408⟩,⟨Z2021,(R Z5640 u90 90),Z2021,Z2021⟩,⟨(R u120 Z2820 120),(R Z7433 u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3098,Z7623,(R u1 Z44 1)⟩,⟨Z1038,Z4196,Z1038,Z1038⟩,⟨Z1576,Z5225,Z1576,Z1576⟩,⟨(R u43 Z2248 43),Z6326,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3437,(R (R Z7790 u94 94) u128 128),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1172,(R (R Z4769 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1643,Z5360,Z1643,Z1643⟩,⟨(R u113 Z2507 113),Z6779,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,⟨Z1309,(R (R Z4848 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1877,Z5494,Z1877,Z1877⟩,⟨(R u120 Z2666 120),Z7194,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z936,Z3858,Z936,Z936⟩,⟨Z1424,Z4959,Z1424,Z1424⟩,⟨Z2051,Z5690,Z2051,Z2051⟩,⟨(R u120 Z2879 120),(R Z7453 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u109 Z3147 109),(R Z7684 u128 128),(R u1 Z92 1)⟩,⟨(R Z1089 u81 81),Z4349,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1592,Z5252,Z1592,Z1592⟩,⟨(R u45 Z2297 45),(R Z6414 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z352,Z3500,Z352,Z352⟩,⟨Z1189,(R (R Z4787 u8 8) u72 72),Z1189,Z1189⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5389,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3691,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1325,(R (R Z4868 u8 8) u72 72),Z1325,Z1325⟩,⟨(R u45 Z1904 45),Z5527,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2714 113),Z7255,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z983 u81 81),Z3886,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1447,(R Z4990 u90 90),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5746,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7482 u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z161,Z3252,(R Z7733 u94 94),Z161⟩,⟨Z1122,Z4496,Z1122,Z1122⟩,⟨Z1611,Z5284,Z1611,Z1611⟩,⟨(R u109 Z2324 109),Z6462,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z489,Z3551,Z489,Z489⟩,⟨(R Z1222 u8 8),(R (R Z4805 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1780,(R Z5434 u90 90),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z6853 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z773 u80 80),Z3756,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1382,(R (R Z4891 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u70 Z1973 70),Z5585,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7413,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z1000,(R (R (R Z4000 u8 8) u72 72) u90 90),Z1000,Z1000⟩,⟨Z1471,Z5026,Z1471,Z1471⟩,⟨(R Z2203 u110 110),Z5831,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3005 43),(R Z7534 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3067,(R Z7588 u94 94),(R u65 Z24 65)⟩,⟨Z1026,(R (R Z4048 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1521,Z5211,Z1521,Z1521⟩,⟨(R u107 Z2236 107),Z6191,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3337,(R (R Z7775 u94 94) u128 128),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1157,(R (R (R Z4738 u8 8) u72 72) u90 90),Z1157,Z1157⟩,⟨(R u16 Z1631 16),Z5339,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6599 u94 94) u128 128),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u107 Z556 107),Z3601,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1275,(R (R (R Z4830 u8 8) u72 72) u90 90),Z1275,Z1275⟩,⟨Z1853,Z5474,Z1853,Z1853⟩,⟨(R Z2650 u56 56),(R Z7128 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z905,Z3817,Z905,Z905⟩,⟨Z1412,Z4944,Z1412,Z1412⟩,⟨Z2029,(R Z5651 u90 90),Z2029,Z2029⟩,⟨Z2828,Z7438,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3102,(R Z7643 u94 94),(R u65 Z64 65)⟩,⟨Z1042,Z4216,Z1042,Z1042⟩,⟨Z1580,Z5232,Z1580,Z1580⟩,⟨(R u43 Z2252 43),(R Z6346 u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z320,Z3463,(R (R Z7796 u94 94) u128 128),Z320⟩,⟨Z1177,(R (R Z4773 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1656,Z5366,Z1656,Z1656⟩,⟨(R u113 Z2512 113),Z6787,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z611,Z3653,Z611,Z611⟩,⟨Z1313,(R (R Z4852 u8 8) u72 72),Z1313,Z1313⟩,⟨Z1881,Z5502,Z1881,Z1881⟩,⟨(R u120 Z2671 120),Z7215,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z959,Z3862,Z959,Z959⟩,⟨Z1428,Z4965,Z1428,Z1428⟩,⟨(R (R Z2074 u8 8) u56 56),Z5699,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7457 u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R Z7696 u128 128),(R u1 Z104 1)⟩,⟨(R Z1094 u81 81),Z4368,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1599,Z5259,Z1599,Z1599⟩,⟨(R u45 Z2303 45),Z6422,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3506,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,(R (R Z4791 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1745,(R Z5418 u90 90),Z1745,Z1745⟩,⟨(R u49 Z2532 49),Z6824,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3710,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1329,(R (R Z4873 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u109 Z1930 109),Z5537,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R (R Z7264 u94 94) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z3975 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1457,Z4994,Z1457,Z1457⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5758,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2962,(R Z7492 u94 94),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3261 u128 128),(R Z7738 u94 94),(R Z166 u8 8)⟩,⟨Z1128,Z4580,Z1128,Z1128⟩,⟨Z1615,Z5293,Z1615,Z1615⟩,⟨(R (R u109 Z2328 109) u110 110),Z6480,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z500,Z3559,Z500,Z500⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4810 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u43 Z1789 43),(R Z5438 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z783 16),Z3761,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1388,(R (R Z4902 u8 8) u72 72),Z1388,Z1388⟩,⟨Z1981,(R Z5595 u90 90),Z1981,Z1981⟩,⟨(R u126 Z2777 126),Z7418,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z1004,(R (R Z4008 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1489,Z5033,Z1489,Z1489⟩,⟨(R u43 Z2212 43),Z5976,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3016 43),Z7541,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u107 Z3035 107),Z7572,(R u1 Z7 1)⟩,⟨Z1009,(R (R Z4016 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1505,Z5046,Z1505,Z1505⟩,⟨(R u43 Z2224 43),(R Z5996 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z187,Z3274,Z7749,Z187⟩,⟨(R u70 Z1140 70),Z4624,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1620,Z5306,Z1620,Z1620⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6532 u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u43 Z521 43),Z3574,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u120 Z1234 120),(R (R Z4816 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u107 Z1827 107),Z5446,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),Z6872,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z3769,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1393,Z4929,Z1393,Z1393⟩,⟨Z1996,(R Z5614 u90 90),Z1996,Z1996⟩,⟨(R Z2809 u56 56),Z7424,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3076,(R Z7599 u94 94),(R u65 Z32 65)⟩,⟨Z1031,Z4076,Z1031,Z1031⟩,⟨(R (R Z1543 u14 14) u62 62),Z5216,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2241 107),Z6304,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3359,(R Z7782 u94 94),(R u65 Z239 65)⟩,⟨Z1162,(R (R Z4743 u8 8) u72 72),Z1162,Z1162⟩,⟨Z1636,(R Z5345 u90 90),Z1636,Z1636⟩,⟨(R u49 Z2491 49),(R Z6649 u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z567,Z3616,Z567,Z567⟩,⟨Z1293,(R (R (R Z4837 u8 8) u72 72) u90 90),Z1293,Z1293⟩,⟨Z1866,Z5483,Z1866,Z1866⟩,⟨(R u120 Z2659 120),(R Z7142 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z922,Z3825,Z922,Z922⟩,⟨Z1417,Z4951,Z1417,Z1417⟩,⟨Z2043,Z5664,Z2043,Z2043⟩,⟨(R u120 Z2867 120),(R Z7444 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 Z3121 45),(R Z7653 u94 94),(R u65 Z69 65)⟩,⟨Z1067,Z4252,Z1067,Z1067⟩,⟨Z1585,(R Z5242 u90 90),Z1585,Z1585⟩,⟨(R u107 Z2273 107),(R Z6368 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z344,Z3488,(R Z7814 u128 128),Z344⟩,⟨Z1182,(R (R Z4778 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R Z1676 u80 80) u128 128),Z5375,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6794,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3674,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1318,(R (R Z4859 u8 8) u72 72),Z1318,Z1318⟩,⟨Z1886,(R Z5514 u90 90),Z1886,Z1886⟩,⟨Z2681,Z7238,Z2681,Z2681⟩⟩,⟨⟨Z969,Z3875,Z969,Z969⟩,⟨Z1433,Z4976,Z1433,Z1433⟩,⟨(R u120 Z2081 120),Z5714,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2893,Z7464,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3211,(R (R Z7704 u94 94) u128 128),(R u65 Z125 65)⟩,⟨Z1100,(R Z4428 u90 90),Z1100,Z1100⟩,⟨Z1604,Z5268,Z1604,Z1604⟩,⟨(R u45 Z2311 45),Z6440,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z469,Z3524,Z469,Z469⟩,⟨Z1199,(R (R Z4798 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1769,Z5425,Z1769,Z1769⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z3718,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1361,(R (R Z4880 u8 8) u72 72),Z1361,Z1361⟩,⟨Z1944,Z5553,Z1944,Z1944⟩,⟨(R (R Z2756 u56 56) u62 62),Z7401,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z993,(R (R Z3988 u8 8) u72 72),Z993,Z993⟩,⟨(R Z1462 u90 90),Z5003,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2177,Z5771,Z2177,Z2177⟩,⟨(R u126 Z2978 126),Z7514,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u107 Z3044 107),Z7576,(R u1 Z14 1)⟩,⟨Z1019,(R (R Z4024 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1510,(R Z5195 u90 90),Z1510,Z1510⟩,⟨(R u107 Z2228 107),(R Z6028 u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z192 u72 72),Z3318,(R Z7768 u128 128),(R Z192 u72 72)⟩,⟨Z1150,Z4700,Z1150,Z1150⟩,⟨Z1624,(R Z5327 u90 90),Z1624,Z1624⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6572 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u43 Z532 43),Z3581,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u120 Z1242 120),(R (R Z4821 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1837,Z5453,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7070,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3797,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1400,Z4936,Z1400,Z1400⟩,⟨Z2017,(R Z5627 u90 90),Z2017,Z2017⟩,⟨(R u120 Z2817 120),Z7429,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3087,(R (R Z7604 u94 94) u128 128),(R u1 Z38 1)⟩,⟨Z1035,Z4104,Z1035,Z1035⟩,⟨Z1573,(R Z5222 u90 90),Z1573,Z1573⟩,⟨(R u43 Z2245 43),(R Z6316 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3432,(R Z7787 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1166,(R (R Z4748 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1640,Z5352,Z1640,Z1640⟩,⟨(R u49 Z2499 49),(R Z6755 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3633,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z4843 u8 8) u72 72),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z1873,Z5489,Z1873,Z1873⟩,⟨Z2663,Z7191,Z2663,Z2663⟩⟩,⟨⟨(R Z932 u81 81),Z3847,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1421,Z4956,Z1421,Z1421⟩,⟨Z2048,Z5682,Z2048,Z2048⟩,⟨(R u120 Z2873 120),Z7450,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 (R u109 Z3141 109) 126),(R Z7657 u94 94),(R u1 Z89 1)⟩,⟨Z1077,Z4324,Z1077,Z1077⟩,⟨Z1589,Z5248,Z1589,Z1589⟩,⟨(R u107 Z2277 107),Z6404,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z349 u72 72),Z3495,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1186,(R (R Z4784 u8 8) u72 72),Z1186,Z1186⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5381,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),Z6803,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u45 Z637 45),Z3683,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1322,(R (R Z4863 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1890,Z5521,Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z7246,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z980,Z3883,Z980,Z980⟩,⟨Z1444,(R Z4985 u90 90),Z1444,Z1444⟩,⟨(R u120 Z2092 120),Z5729,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2924 113),Z7479,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3235,Z7710,(R u65 Z130 65)⟩,⟨Z1108,(R Z4452 u90 90),Z1108,Z1108⟩,⟨Z1608,Z5276,Z1608,Z1608⟩,⟨(R u109 Z2321 109),Z6456,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z484 u14 14),Z3545,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1203,(R (R Z4802 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1775,(R Z5431 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2557 113),(R Z6850 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z764,Z3733,Z764,Z764⟩,⟨Z1374,(R (R Z4886 u8 8) u72 72),Z1374,Z1374⟩,⟨(R Z1967 u6 6),Z5572,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7408,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z997,(R (R Z3995 u8 8) u72 72),Z997,Z997⟩,⟨Z1466,Z5011,Z1466,Z1466⟩,⟨Z2197,Z5802,Z2197,Z2197⟩,⟨(R u126 Z2989 126),(R Z7531 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3057,Z7582,(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4039 u8 8) u72 72),Z1023,Z1023⟩,⟨(R Z1516 u94 94),Z5207,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2233 107),Z6140,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3326,(R Z7772 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1154,(R (R Z4735 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u16 Z1628 16),Z5331,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u16 Z2455 16),(R Z6588 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u107 Z548 107),Z3591,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1255,(R (R (R Z4827 u8 8) u72 72) u90 90),Z1255,Z1255⟩,⟨Z1849,Z5461,Z1849,Z1849⟩,⟨Z2628,(R Z7098 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z897,Z3811,Z897,Z897⟩,⟨Z1409,Z4941,Z1409,Z1409⟩,⟨Z2022,(R Z5642 u90 90),Z2022,Z2022⟩,⟨(R u120 Z2821 120),Z7434,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3099 u128 128),(R Z7629 u128 128),(R u1 Z45 1)⟩,⟨Z1039,(R Z4204 u90 90),Z1039,Z1039⟩,⟨Z1577,Z5226,Z1577,Z1577⟩,⟨(R u43 Z2249 43),Z6328,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3439,(R Z7791 u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨Z1173,(R (R Z4770 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u16 Z1644 16),Z5362,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2508 113),Z6780,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z605,Z3642,Z605,Z605⟩,⟨Z1310,(R (R Z4849 u8 8) u72 72),Z1310,Z1310⟩,⟨Z1878,Z5496,Z1878,Z1878⟩,⟨(R u120 Z2667 120),Z7196,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z941,Z3859,Z941,Z941⟩,⟨Z1425,Z4960,Z1425,Z1425⟩,⟨Z2054,Z5693,Z2054,Z2054⟩,⟨(R u120 Z2882 120),(R Z7454 u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3150 109),(R Z7688 u94 94),(R u1 Z100 1)⟩,⟨(R Z1090 u81 81),Z4351,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1593,Z5253,Z1593,Z1593⟩,⟨(R u45 Z2299 45),(R Z6416 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z406,Z3501,Z406,Z406⟩,⟨Z1190,(R (R Z4788 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5403,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z6814,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3694,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1326,(R (R Z4869 u8 8) u72 72),Z1326,Z1326⟩,⟨(R u45 Z1905 45),Z5529,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2718 113),(R Z7257 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z984 u81 81),Z3891,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1448,Z4991,Z1448,Z1448⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5753,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2942,(R Z7485 u128 128),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3255,(R Z7734 u94 94),(R Z162 u8 8)⟩,⟨(R u70 Z1124 70),Z4536,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1612,Z5287,Z1612,Z1612⟩,⟨(R u109 Z2325 109),Z6464,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 Z492 78),Z3553,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1223 u56 56),(R (R Z4806 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1781,(R Z5435 u90 90),Z1781,Z1781⟩,⟨(R u49 Z2577 49),(R Z6854 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z774 u80 80),Z3758,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1383,(R (R Z4893 u8 8) u72 72),Z1383,Z1383⟩,⟨Z1975,(R Z5587 u90 90),Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R Z7414 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z1001,(R (R Z4003 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1477,Z5028,Z1477,Z1477⟩,⟨(R Z2204 u110 110),Z5856,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3009 43),(R Z7535 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3070,Z7593,(R u65 Z25 65)⟩,⟨Z1027,Z4056,Z1027,Z1027⟩,⟨Z1524,Z5212,Z1524,Z1524⟩,⟨(R u107 Z2237 107),Z6296,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3339,(R Z7777 u94 94),(R u65 Z231 65)⟩,⟨Z1158,(R (R Z4739 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1632,(R Z5341 u90 90),Z1632,Z1632⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R Z6600 u94 94) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z3606,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1276,(R (R (R Z4831 u8 8) u72 72) u90 90),Z1276,Z1276⟩,⟨Z1856,Z5475,Z1856,Z1856⟩,⟨(R Z2651 u56 56),(R Z7137 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z906,Z3818,Z906,Z906⟩,⟨Z1413,Z4945,Z1413,Z1413⟩,⟨Z2032,Z5653,Z2032,Z2032⟩,⟨Z2831,Z7440,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3103 u128 128),Z7644,(R u65 Z65 65)⟩,⟨Z1044,Z4220,Z1044,Z1044⟩,⟨Z1581,Z5234,Z1581,Z1581⟩,⟨(R u107 Z2269 107),(R Z6348 u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z321 u8 8),Z3464,(R Z7802 u128 128),(R Z321 u8 8)⟩,⟨Z1178,(R (R Z4774 u8 8) u72 72),Z1178,Z1178⟩,⟨(R (R Z1672 u80 80) u94 94),Z5368,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2513 113),Z6788,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3654,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1314,(R (R Z4853 u8 8) u72 72),Z1314,Z1314⟩,⟨Z1882,Z5507,Z1882,Z1882⟩,⟨(R u120 Z2672 120),Z7216,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z960,Z3863,Z960,Z960⟩,⟨Z1429,(R Z4966 u90 90),Z1429,Z1429⟩,⟨(R (R Z2075 u8 8) u56 56),Z5701,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u120 Z2889 120),(R Z7458 u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R Z7697 u94 94),(R u65 Z115 65)⟩,⟨Z1095,(R Z4372 u90 90),Z1095,Z1095⟩,⟨Z1600,Z5260,Z1600,Z1600⟩,⟨(R u45 Z2306 45),Z6426,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3517,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1194,(R (R Z4792 u8 8) u72 72),Z1194,Z1194⟩,⟨Z1754,Z5420,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6830 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3712,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1330,(R (R Z4875 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u109 Z1931 109),Z5541,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z7271 u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z989,(R (R Z3976 u8 8) u72 72),Z989,Z989⟩,⟨Z1458,Z4996,Z1458,Z1458⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5763,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2968 u62 62),Z7495,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z3262 u128 128),(R Z7739 u94 94),(R Z167 u8 8)⟩,⟨(R u70 Z1131 70),Z4588,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1616,Z5298,Z1616,Z1616⟩,⟨(R u45 Z2330 45),(R Z6492 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u78 Z503 78),Z3564,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4812 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1807,(R Z5440 u90 90),Z1807,Z1807⟩,⟨(R u49 Z2590 49),(R Z6868 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z784 16),Z3762,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1389,Z4922,Z1389,Z1389⟩,⟨(R u70 Z1982 70),(R Z5598 u90 90),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2787,Z7419,Z2787,Z2787⟩⟩,⟨⟨Z1005,(R (R Z4009 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1490,Z5036,Z1490,Z1490⟩,⟨(R u43 Z2213 43),Z5978,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z7552,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37066 ok37066)
