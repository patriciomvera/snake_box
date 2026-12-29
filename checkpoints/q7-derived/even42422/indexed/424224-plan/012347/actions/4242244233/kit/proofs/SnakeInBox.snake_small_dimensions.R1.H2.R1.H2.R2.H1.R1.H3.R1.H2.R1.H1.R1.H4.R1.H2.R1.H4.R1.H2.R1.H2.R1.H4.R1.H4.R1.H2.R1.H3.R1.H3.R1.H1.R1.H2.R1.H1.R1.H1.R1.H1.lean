import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30843 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209815) (lf 15968178829360) (lf 3589)) (node (lf 25440785) (lf 45162512) (lf 25440785) (lf 25440785)) (node (lf 17062194719) (lf 26887622696) (lf 17062194719) (lf 17062194719)) (node (lf 58983) (lf 14522670142502) (lf 58983) (lf 58983))) (node (node (lf 4758337233298133508) (lf 207165) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 22726658697) (lf 11565298372632) (lf 22726658697) (lf 22726658697)) (node (lf 14112033289) (lf 17478134054958) (lf 14112033289) (lf 14112033289)) (node (lf 33481411273) (lf 15972895871026) (lf 33481411273) (lf 33481411273))) (node (node (lf 23526186631) (lf 213919) (lf 23526186631) (lf 23526186631)) (node (lf 32128196267) (lf 17065010286620) (lf 32128196267) (lf 32128196267)) (node (lf 10892384841) (lf 66123872) (lf 10892384841) (lf 10892384841)) (node (lf 16808995413) (lf 17624990548084) (lf 16808995413) (lf 16808995413))) (node (node (lf 14588969297028) (lf 26219692084) (lf 14588969297028) (lf 14588969297028)) (node (lf 93751) (lf 17340435068958) (lf 93751) (lf 93751)) (node (lf 23374361) (lf 29967802382) (lf 23374361) (lf 23374361)) (node (lf 66975475) (lf 8596276678510612) (lf 66975475) (lf 66975475)))) (node (node (node (lf 99975) (lf 211225) (lf 9020281221839932) (lf 99975)) (node (lf 24338844293) (lf 25807601680) (lf 24338844293) (lf 24338844293)) (node (lf 66944687) (lf 34135407656) (lf 66944687) (lf 66944687)) (node (lf 117349) (lf 16383598976038) (lf 117349) (lf 117349))) (node (node (lf 7047339141565572) (lf 214357) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 23533541003) (lf 7471476811786264) (lf 23533541003) (lf 23533541003)) (node (lf 8177645701663880) (lf 17478939361332) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248619) (lf 31733897272) (lf 62248619) (lf 62248619))) (node (node (lf 6581132813) (lf 13423691717656) (lf 6581132813) (lf 6581132813)) (node (lf 40815054864) (lf 14042147085340) (lf 40815054864) (lf 40815054864)) (node (lf 28105609360) (lf 14522125405192) (lf 28105609360) (lf 28105609360)) (node (lf 33484557013) (lf 14311925768200) (lf 33484557013) (lf 33484557013))) (node (node (lf 48049799) (lf 52528712) (lf 48049799) (lf 48049799)) (node (lf 16930540709014) (lf 24469072926) (lf 16930540709014) (lf 16930540709014)) (node (lf 63059) (lf 14521860114452) (lf 63059) (lf 63059)) (node (lf 6849983639568037948) (lf 11429457447972) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 39129733) (lf 204071) (lf 9023580025183294) (lf 39129733)) (node (lf 24606232199) (lf 34129116176) (lf 24606232199) (lf 24606232199)) (node (lf 104131) (lf 14595954616396) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 15971283161130) (lf 62245573) (lf 62245573))) (node (node (lf 44906123) (lf 202083) (lf 44906123) (lf 44906123)) (node (lf 31855037069) (lf 8740313239693336) (lf 31855037069) (lf 31855037069)) (node (lf 31863445189) (lf 14595959859276) (lf 31863445189) (lf 31863445189)) (node (lf 31869737645) (lf 16795921606716) (lf 31869737645) (lf 31869737645))) (node (node (lf 19499129481) (lf 26219669532) (lf 19499129481) (lf 19499129481)) (node (lf 7664330277) (lf 98332) (lf 7664330277) (lf 7664330277)) (node (lf 32941386389) (lf 15972884860936) (lf 32941386389) (lf 32941386389)) (node (lf 65400551) (lf 8599298724896776) (lf 65400551) (lf 65400551))) (node (node (lf 8141339) (lf 11840188854288) (lf 8141339) (lf 8141339)) (node (lf 49637035) (lf 17338547093534) (lf 49637035) (lf 49637035)) (node (lf 128715) (lf 16246155302932) (lf 128715) (lf 128715)) (node (lf 6886012574028586078) (lf 8175715625236516) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 43848327) (lf 197939) (lf 43848327) (lf 43848327)) (node (lf 7663276583) (lf 5921852599843864) (lf 7663276583) (lf 7663276583)) (node (lf 8036632260609156) (lf 13218612800558) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64872167) (lf 29981968432) (lf 64872167) (lf 64872167))) (node (node (lf 11839114384516) (lf 209263) (lf 11839114384516) (lf 11839114384516)) (node (lf 14914708015) (lf 14589757504540) (lf 14914708015) (lf 14914708015)) (node (lf 14918915599) (lf 66683006) (lf 14918915599) (lf 14918915599)) (node (lf 34288291503) (lf 15971293122640) (lf 34288291503) (lf 34288291503))) (node (node (lf 7400970914441363) (lf 51199006) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717386773) (lf 66123804) (lf 15717386773) (lf 15717386773)) (node (lf 111303) (lf 29967282188) (lf 111303) (lf 111303)) (node (lf 34559355625) (lf 8597924872222732) (lf 34559355625) (lf 34559355625))) (node (node (lf 25677346447) (lf 6344063994313744) (lf 25677346447) (lf 25677346447)) (node (lf 42428819484) (lf 23397948456) (lf 42428819484) (lf 42428819484)) (node (lf 114271) (lf 14525353983012) (lf 114271) (lf 114271)) (node (lf 17347441249) (lf 8386822127777830) (lf 17347441249) (lf 17347441249))))) (node (node (node (node (lf 5639) (lf 206089) (lf 16791473516594) (lf 5639)) (node (lf 26147) (lf 11976541494288) (lf 26147) (lf 26147)) (node (lf 50691759) (lf 8950871865464872) (lf 50691759) (lf 50691759)) (node (lf 6381115388755739682) (lf 14523743888422) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 22722974343) (lf 198981) (lf 22722974343) (lf 22722974343)) (node (lf 22726396040) (lf 12530070088728) (lf 22726396040) (lf 22726396040)) (node (lf 31325523593) (lf 8883527583068206) (lf 31325523593) (lf 31325523593)) (node (lf 17073763371208) (lf 16795918985266) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27829019279) (lf 213375) (lf 27829019279) (lf 27829019279)) (node (lf 32123997839) (lf 24472742940) (lf 32123997839) (lf 32123997839)) (node (lf 10892382737) (lf 33887942776) (lf 10892382737) (lf 10892382737)) (node (lf 6705727369736931380) (lf 7328125834763272) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 14592728181380) (lf 27700068430) (lf 14592728181380) (lf 14592728181380)) (node (lf 8470687271) (lf 7259959066123294) (lf 8470687271) (lf 8470687271)) (node (lf 31765065) (lf 14525079779342) (lf 31765065) (lf 31765065)) (node (lf 128747) (lf 12251945788436) (lf 128747) (lf 128747)))) (node (node (node (lf 13351210519684) (lf 215327) (lf 8387374836385852) (lf 13351210519684)) (node (lf 15691170269828) (lf 17480554707984) (lf 15691170269828) (lf 15691170269828)) (node (lf 34275679903) (lf 25815504942) (lf 34275679903) (lf 34275679903)) (node (lf 27576869) (lf 17620549566502) (lf 27576869) (lf 27576869))) (node (node (lf 7048439728771716) (lf 212315) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 45962891) (lf 12527371054104) (lf 45962891) (lf 45962891)) (node (lf 54368971) (lf 50424886) (lf 54368971) (lf 54368971)) (node (lf 61707947) (lf 32807643192) (lf 61707947) (lf 61707947))) (node (node (lf 10876100105) (lf 14044985595928) (lf 10876100105) (lf 10876100105)) (node (lf 5516420680164066322) (lf 17340694551580) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 109267) (lf 28355616776) (lf 109267) (lf 109267)) (node (lf 34021419701) (lf 14311925772296) (lf 34021419701) (lf 34021419701))) (node (node (lf 14955029) (lf 27700019278) (lf 14955029) (lf 14955029)) (node (lf 7664855577) (lf 13765126950942) (lf 7664855577) (lf 7664855577)) (node (lf 6237280849675981850) (lf 15347299144724) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34560404157) (lf 6626366291203108) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 43326085) (lf 199979) (lf 43326085) (lf 43326085)) (node (lf 31050256007) (lf 10878086297624) (lf 31050256007) (lf 31050256007)) (node (lf 11427678725) (lf 55662676) (lf 11427678725) (lf 11427678725)) (node (lf 60132005) (lf 16385210637354) (lf 60132005) (lf 60132005))) (node (node (lf 10342375949) (lf 202089) (lf 10342375949) (lf 10342375949)) (node (lf 16241060825228) (lf 17062862831640) (lf 16241060825228) (lf 16241060825228)) (node (lf 31867642573) (lf 54100046) (lf 31867642573) (lf 31867642573)) (node (lf 16317982808236) (lf 14527776727102) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 19498866824) (lf 51167260) (lf 19498866824) (lf 19498866824)) (node (lf 7126927893) (lf 14595931543580) (lf 7126927893) (lf 7126927893)) (node (lf 8600134121530516) (lf 16385201724424) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973415) (lf 5850795049756684) (lf 66973415) (lf 66973415))) (node (node (lf 79507) (lf 20438855696) (lf 79507) (lf 79507)) (node (lf 50157211) (lf 34132786206) (lf 50157211) (lf 50157211)) (node (lf 25475669) (lf 16797521733652) (lf 25475669) (lf 25475669)) (node (lf 6885977045520137278) (lf 6626366559638566) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 52240007) (lf 207155) (lf 52240007) (lf 52240007)) (node (lf 14107824679) (lf 7258858749180952) (lf 14107824679) (lf 14107824679)) (node (lf 54366919) (lf 14044588709934) (lf 54366919) (lf 54366919)) (node (lf 60657319) (lf 31733897264) (lf 60657319) (lf 60657319))) (node (node (lf 14041895736452) (lf 202101) (lf 14041895736452) (lf 14041895736452)) (node (lf 14910510631) (lf 17338547059740) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853485730830) (lf 27432884296) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886587566) (lf 16248990390376) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 11422415381) (lf 51204136) (lf 11422415381) (lf 11422415381)) (node (lf 24340417173) (lf 6415121812836382) (lf 24340417173) (lf 24340417173)) (node (lf 126675) (lf 15972885909516) (lf 126675) (lf 126675)) (node (lf 9024343486091480) (lf 6626363338413070) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 15281266963598) (lf 10877029858320) (lf 15281266963598) (lf 15281266963598)) (node (lf 50690733) (lf 24203257896) (lf 50690733) (lf 50690733)) (node (lf 48671) (lf 14527769911332) (lf 48671) (lf 48671)) (node (lf 34560930497) (lf 12942094393386) (lf 34560930497) (lf 34560930497))))) (node (node (node (node (lf 34323) (lf 203021) (lf 14318905096248) (lf 34323)) (node (lf 10280713976038404) (lf 13218336499728) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25954184863) (lf 28498241576) (lf 25954184863) (lf 25954184863)) (node (lf 117443) (lf 15349719791654) (lf 117443) (lf 117443))) (node (node (lf 22720877189) (lf 206149) (lf 22720877189) (lf 22720877189)) (node (lf 31182899336) (lf 45166616) (lf 31182899336) (lf 31182899336)) (node (lf 31325522569) (lf 13769712373812) (lf 31325522569) (lf 31325522569)) (node (lf 17073762832552) (lf 28369779768) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 7258857692533894) (lf 221567) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16378768215182) (lf 45137948) (lf 16378768215182) (lf 16378768215182)) (node (lf 13040390673) (lf 58500656) (lf 13040390673) (lf 13040390673)) (node (lf 34022484723) (lf 7329775102217224) (lf 34022484723) (lf 34022484723))) (node (node (lf 40185491) (lf 100032) (lf 40185491) (lf 40185491)) (node (lf 5588619561984091158) (lf 8948808938970142) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385173) (lf 14526153525262) (lf 65385173) (lf 65385173)) (node (lf 17346914925) (lf 16787446984724) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 18092549) (lf 199973) (lf 8388199470112828) (lf 18092549)) (node (lf 7394316839) (lf 27686640656) (lf 7394316839) (lf 7394316839)) (node (lf 34410429628) (lf 12531149073460) (lf 34410429628) (lf 34410429628)) (node (lf 30722629) (lf 14523744937002) (lf 30722629) (lf 30722629))) (node (node (lf 11279883) (lf 211297) (lf 11279883) (lf 11279883)) (node (lf 25412589221) (lf 50409496) (lf 25412589221) (lf 25412589221)) (node (lf 105037) (lf 47759414) (lf 105037) (lf 105037)) (node (lf 25028547102796) (lf 14526165583932) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 6581131785) (lf 51195928) (lf 6581131785) (lf 6581131785)) (node (lf 47539859) (lf 14042952394780) (lf 47539859) (lf 47539859)) (node (lf 109141) (lf 29966233608) (lf 109141) (lf 109141)) (node (lf 8742593090398388) (lf 8316449356544008) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 20574972553) (lf 33337176160) (lf 20574972553) (lf 20574972553)) (node (lf 16255315481) (lf 27421874206) (lf 16255315481) (lf 16255315481)) (node (lf 128733) (lf 28358766612) (lf 128733) (lf 128733)) (node (lf 9024618900871388) (lf 12254093272100) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 51726981) (lf 208171) (lf 51726981) (lf 51726981)) (node (lf 15828877659782) (lf 25809664024) (lf 15828877659782) (lf 15828877659782)) (node (lf 28642218693) (lf 34136456288) (lf 28642218693) (lf 28642218693)) (node (lf 27577895) (lf 28366627888) (lf 27577895) (lf 27577895))) (node (node (lf 9434638161548292) (lf 200045) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 6589011495) (lf 33862776856) (lf 6589011495) (lf 6589011495)) (node (lf 31867640461) (lf 17345812691028) (lf 31867640461) (lf 31867640461)) (node (lf 122479) (lf 16385215880254) (lf 122479) (lf 122479))) (node (node (lf 27955370120) (lf 34142485532) (lf 27955370120) (lf 27955370120)) (node (lf 8202250773) (lf 55617564) (lf 8202250773) (lf 8202250773)) (node (lf 45639) (lf 17622152314888) (lf 45639) (lf 45639)) (node (lf 17345866345) (lf 6626088192068620) (lf 17345866345) (lf 17345866345))) (node (node (lf 7612941) (lf 11976528377872) (lf 7612941) (lf 7612941)) (node (lf 13081980261530) (lf 14591658600488) (lf 13081980261530) (lf 13081980261530)) (node (lf 24422989) (lf 14522669618212) (lf 24422989) (lf 24422989)) (node (lf 9024756340350174) (lf 12941557526566) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 70153) (lf 220471) (lf 70153) (lf 70153)) (node (lf 14105727525) (lf 8736602387921944) (lf 14105727525) (lf 14105727525)) (node (lf 8106588688450694) (lf 17343123617838) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12674634408839208) (lf 34418262064) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10611335695) (lf 213369) (lf 10611335695) (lf 10611335695)) (node (lf 14914706983) (lf 12392068042780) (lf 14914706983) (lf 14914706983)) (node (lf 32132404879) (lf 27702369356) (lf 32132404879) (lf 32132404879)) (node (lf 8953285932850350) (lf 16798746208360) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 4974933053049678340) (lf 33337202808) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32932981413) (lf 22590017566) (lf 32932981413) (lf 32932981413)) (node (lf 114327) (lf 14519711049742) (lf 114327) (lf 114327)) (node (lf 17625670865112) (lf 6909075267811342) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 8141329) (lf 11564224630800) (lf 8141329) (lf 8141329)) (node (lf 66419373) (lf 13769709228072) (lf 66419373) (lf 66419373)) (node (lf 25473617) (lf 16246159497252) (lf 25473617) (lf 25473617)) (node (lf 34560669888) (lf 7331291494119466) (lf 34560669888) (lf 34560669888))))) (node (node (node (node (lf 75397) (lf 206095) (lf 17617452562488) (lf 75397)) (node (lf 23264053893) (lf 8738250581634064) (lf 23264053893) (lf 23264053893)) (node (lf 34276212383) (lf 17339889270824) (lf 34276212383) (lf 34276212383)) (node (lf 124651) (lf 15971282112550) (lf 124651) (lf 124651))) (node (node (lf 27017945737) (lf 218447) (lf 27017945737) (lf 27017945737)) (node (lf 10492233332311050) (lf 7471064494922776) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8177645701663940) (lf 17480564145204) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29152811) (lf 28374507576) (lf 29152811) (lf 29152811))) (node (node (lf 7259959083209862) (lf 13423689620496) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 40815057960) (lf 34136456220) (lf 40815057960) (lf 40815057960)) (node (lf 28105347729) (lf 15343537888264) (lf 28105347729) (lf 28105347729)) (node (lf 34021435061) (lf 7330049980126216) (lf 34021435061) (lf 34021435061))) (node (node (lf 41758355) (lf 14045667956808) (lf 41758355) (lf 41758355)) (node (lf 25683644055) (lf 8738115021727774) (lf 25683644055) (lf 25683644055)) (node (lf 65385113) (lf 16247764342798) (lf 65385113) (lf 65385113)) (node (lf 16807934525) (lf 8597925945964564) (lf 16807934525) (lf 16807934525)))) (node (node (node (lf 9710085) (lf 208165) (lf 9023167439884348) (lf 9710085)) (node (lf 5299825683971458054) (lf 17336668045328) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 67207868) (lf 47274036) (lf 67207868) (lf 67207868)) (node (lf 64344805) (lf 14525355555882) (lf 64344805) (lf 64344805))) (node (node (lf 53287563) (lf 218465) (lf 53287563) (lf 53287563)) (node (lf 31859235499) (lf 7473263518194712) (lf 31859235499) (lf 31859235499)) (node (lf 14651005453) (lf 14595422988360) (lf 14651005453) (lf 14651005453)) (node (lf 34019333805) (lf 16246165788732) (lf 34019333805) (lf 34019333805))) (node (node (lf 12853769) (lf 26213891100) (lf 12853769) (lf 12853769)) (node (lf 63792787) (lf 47737884) (lf 63792787) (lf 63792787)) (node (lf 6128138514200037396) (lf 14526151952392) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31780407) (lf 7331836686534664) (lf 31780407) (lf 31780407))) (node (node (lf 29031214228) (lf 66684542) (lf 29031214228) (lf 29031214228)) (node (lf 10985778093516840) (lf 8740314044999710) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 114331) (lf 14526155098132) (lf 114331) (lf 114331)) (node (lf 8918858818762940) (lf 16789594468388) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 10228231) (lf 203057) (lf 10228231) (lf 10228231)) (node (lf 6587436581) (lf 39860248) (lf 6587436581) (lf 6587436581)) (node (lf 30791801541) (lf 6415948594047022) (lf 30791801541) (lf 30791801541)) (node (lf 62771943) (lf 28369254448) (lf 62771943) (lf 62771943))) (node (node (lf 27560057483) (lf 209261) (lf 27560057483) (lf 27560057483)) (node (lf 8468586023) (lf 23126883356) (lf 8468586023) (lf 8468586023)) (node (lf 8318657665534092) (lf 33873262688) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34288293583) (lf 16246167885892) (lf 34288293583) (lf 34288293583))) (node (node (lf 13383187) (lf 13424767036446) (lf 13383187) (lf 13383187)) (node (lf 15718443541) (lf 33317503004) (lf 15718443541) (lf 15718443541)) (node (lf 60951) (lf 15346760174604) (lf 60951) (lf 60951)) (node (lf 6777679273082794040) (lf 6909074999375884) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 5119330265992800268) (lf 37763088) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17205148865690) (lf 13217537481768) (lf 17205148865690) (lf 17205148865690)) (node (lf 58043085) (lf 28362960932) (lf 58043085) (lf 58043085)) (node (lf 8989227831901374) (lf 6909078489036838) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 4758336132710927364) (lf 198973) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 7663276553) (lf 6133646028722200) (lf 7663276553) (lf 7663276553)) (node (lf 9816541705) (lf 8951010109725742) (lf 9816541705) (lf 9816541705)) (node (lf 12674634408300584) (lf 14525357653042) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 21378702987) (lf 221561) (lf 21378702987) (lf 21378702987)) (node (lf 25681548967) (lf 14178781253660) (lf 25681548967) (lf 25681548967)) (node (lf 8389164252632206) (lf 54050894) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64874163) (lf 16799283079276) (lf 64874163) (lf 64874163))) (node (node (lf 24333593221) (lf 26218119214) (lf 24333593221) (lf 24333593221)) (node (lf 16792832795812) (lf 12530071661598) (lf 16792832795812) (lf 16792832795812)) (node (lf 8670640303869078) (lf 14522126978062) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66976507) (lf 9020137608869902) (lf 66976507) (lf 66976507))) (node (node (lf 25443857) (lf 12530067991568) (lf 25443857) (lf 25443857)) (node (lf 34006723245) (lf 50417704) (lf 34006723245) (lf 34006723245)) (node (lf 54885) (lf 16795915315236) (lf 54885) (lf 54885)) (node (lf 203659) (lf 31165804592) (lf 203659) (lf 203659)))))) (node (node (node (node (node (lf 5637) (lf 222127) (lf 16243057784880) (lf 5637)) (node (lf 18979) (lf 17065553489936) (lf 18979) (lf 18979)) (node (lf 17062190623) (lf 7473128226723880) (lf 17062190623) (lf 17062190623)) (node (lf 52803) (lf 15347303863334) (lf 52803) (lf 52803))) (node (node (lf 20573393543) (lf 201023) (lf 20573393543) (lf 20573393543)) (node (lf 31317118629) (lf 22588444696) (lf 31317118629) (lf 31317118629)) (node (lf 14114132489) (lf 33331671086) (lf 14114132489) (lf 14114132489)) (node (lf 33481411241) (lf 16246163167282) (lf 33481411241) (lf 33481411241))) (node (node (lf 27821153927) (lf 215421) (lf 27821153927) (lf 27821153927)) (node (lf 32123999887) (lf 17339889242140) (lf 32123999887) (lf 32123999887)) (node (lf 13040393805) (lf 66649184) (lf 13040393805) (lf 13040393805)) (node (lf 16808995381) (lf 6624300948789256) (lf 16808995381) (lf 16808995381))) (node (node (lf 14592728181394) (lf 26222881846) (lf 14592728181394) (lf 14592728181394)) (node (lf 8470687283) (lf 17477874023454) (lf 8470687283) (lf 8470687283)) (node (lf 25473609) (lf 14523737596942) (lf 25473609) (lf 25473609)) (node (lf 66975467) (lf 6626089265810452) (lf 66975467) (lf 66975467)))) (node (node (node (lf 75403) (lf 220441) (lf 7331843665856572) (lf 75403)) (node (lf 30783396517) (lf 50405392) (lf 30783396517) (lf 30783396517)) (node (lf 66944671) (lf 8883526777761832) (lf 66944671) (lf 66944671)) (node (lf 28627557) (lf 16385209588774) (lf 28627557) (lf 28627557))) (node (node (lf 7048438653193348) (lf 221525) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31587130027) (lf 12389932099608) (lf 31587130027) (lf 31587130027)) (node (lf 8177645701662856) (lf 13769712898102) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65920747) (lf 31999188024) (lf 65920747) (lf 65920747))) (node (node (lf 10876100109) (lf 13424497027096) (lf 10876100109) (lf 10876100109)) (node (lf 91699) (lf 14591904996380) (lf 91699) (lf 91699)) (node (lf 28105085072) (lf 15346759126024) (lf 28105085072) (lf 28105085072)) (node (lf 33484556981) (lf 16373517934600) (lf 33484556981) (lf 33484556981))) (node (node (lf 6414433838244998) (lf 17344202864712) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16929599868054) (lf 8949358694788126) (lf 16929599868054) (lf 16929599868054)) (node (lf 42523) (lf 14522128550932) (lf 42523) (lf 42523)) (node (lf 34560407277) (lf 11429459545124) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 43324037) (lf 207143) (lf 9023582441102416) (lf 43324037)) (node (lf 31052354215) (lf 8883523556536336) (lf 31052354215) (lf 31052354215)) (node (lf 100933) (lf 53565516) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 15972893773866) (lf 62245541) (lf 62245541))) (node (node (lf 53302923) (lf 209251) (lf 53302923) (lf 53302923)) (node (lf 31859235469) (lf 8881050729097240) (lf 31859235469) (lf 31859235469)) (node (lf 31863445133) (lf 27430797388) (lf 31863445133) (lf 31863445133)) (node (lf 34019318445) (lf 17620555333692) (lf 34019318445) (lf 34019318445))) (node (node (lf 28089589389) (lf 51216412) (lf 28089589389) (lf 28089589389)) (node (lf 7664330261) (lf 33336389660) (lf 7664330261) (lf 7664330261)) (node (lf 32939281045) (lf 16246152157192) (lf 32939281045) (lf 32939281045)) (node (lf 65400503) (lf 9021511193108488) (lf 65400503) (lf 65400503))) (node (node (lf 41760403) (lf 13214578389008) (lf 41760403) (lf 41760403)) (node (lf 50161323) (lf 17475986571294) (lf 50161323) (lf 50161323)) (node (lf 104091) (lf 16247765915668) (lf 104091) (lf 104091)) (node (lf 6886012574028577854) (lf 8386821859342372) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 52236935) (lf 199987) (lf 52236935) (lf 52236935)) (node (lf 6587436553) (lf 11840996260888) (lf 6587436553) (lf 6587436553)) (node (lf 8036632797480068) (lf 12530323844142) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62770887) (lf 28374507568) (lf 62770887) (lf 62770887))) (node (node (lf 14038137640068) (lf 218023) (lf 14038137640068) (lf 14038137640068)) (node (lf 14911036943) (lf 21231582236) (lf 14911036943) (lf 14911036943)) (node (lf 6020685853485732934) (lf 17350644529272) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32138698415) (lf 16246171031632) (lf 32138698415) (lf 32138698415))) (node (node (lf 76309) (lf 17068644167710) (lf 76309) (lf 76309)) (node (lf 25414690469) (lf 66649116) (lf 25414690469) (lf 25414690469)) (node (lf 126681) (lf 14525079255052) (lf 126681) (lf 126681)) (node (lf 34559355609) (lf 9020137340434444) (lf 34559355609) (lf 34559355609))) (node (node (lf 25677344399) (lf 13215383698448) (lf 25677344399) (lf 25677344399)) (node (lf 42445339188) (lf 8948810281147432) (lf 42445339188) (lf 42445339188)) (node (lf 49759) (lf 15349987703844) (lf 49759) (lf 49759)) (node (lf 17346916961) (lf 8597928361883686) (lf 17346916961) (lf 17346916961))))) (node (node (node (node (lf 9735) (lf 208137) (lf 9020142440708146) (lf 9735)) (node (lf 84517) (lf 23391656976) (lf 84517) (lf 84517)) (node (lf 50691743) (lf 14178785991720) (lf 50691743) (lf 50691743)) (node (lf 118501) (lf 28363485222) (lf 118501) (lf 118501))) (node (node (lf 27017941639) (lf 200005) (lf 27017941639) (lf 27017941639)) (node (lf 31182900388) (lf 14041898588184) (lf 31182900388) (lf 31182900388)) (node (lf 31327621829) (lf 8953896327770158) (lf 31327621829) (lf 31327621829)) (node (lf 17073763371176) (lf 17620552712242) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 27829018251) (lf 215423) (lf 27829018251) (lf 27829018251)) (node (lf 32128196239) (lf 26888671260) (lf 32128196239) (lf 32128196239)) (node (lf 13040392777) (lf 34156379256) (lf 13040392777) (lf 13040392777)) (node (lf 6705586425683814452) (lf 7328538151626760) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 77335) (lf 51216480) (lf 77335) (lf 77335)) (node (lf 8470160935) (lf 11978420542494) (lf 8470160935) (lf 8470160935)) (node (lf 23368217) (lf 15349713500174) (lf 23368217) (lf 23368217)) (node (lf 129661) (lf 8597238751192084) (lf 129661) (lf 129661)))) (node (node (node (lf 68101) (lf 218399) (lf 9020693538703420) (lf 68101)) (node (lf 15692244011652) (lf 26881331216) (lf 15692244011652) (lf 15692244011652)) (node (lf 8950050333482142) (lf 23399022638) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 30726757) (lf 17622160179238) (lf 30726757) (lf 30726757))) (node (node (lf 71179) (lf 215387) (lf 71179) (lf 71179)) (node (lf 61693611) (lf 24467500056) (lf 61693611) (lf 61693611)) (node (lf 53843595) (lf 17068247806006) (lf 53843595) (lf 53843595)) (node (lf 8812479994762410) (lf 34415116344) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 12853775) (lf 14182424550424) (lf 12853775) (lf 12853775)) (node (lf 10774258872239122) (lf 17478134029340) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 108227) (lf 29966229512) (lf 108227) (lf 108227)) (node (lf 8883537143515348) (lf 6909074462504968) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 7656974857) (lf 28505325652) (lf 7656974857) (lf 7656974857)) (node (lf 16255315509) (lf 26885001246) (lf 16255315509) (lf 16255315509)) (node (lf 114397) (lf 28358762516) (lf 114397) (lf 114397)) (node (lf 34560400061) (lf 22026412068) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 51714693) (lf 203051) (lf 51714693) (lf 51714693)) (node (lf 31052353159) (lf 11565283686424) (lf 31052353159) (lf 31052353159)) (node (lf 5840188786643076100) (lf 17070929539156) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8601235784829092) (lf 16795916888106) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 9431338016052228) (lf 207209) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 16243074880652) (lf 17337741787160) (lf 16243074880652) (lf 16243074880652)) (node (lf 31864494733) (lf 17070129475662) (lf 31864494733) (lf 31864494733)) (node (lf 17349179185324) (lf 15971288404030) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 14313150027912) (lf 99868) (lf 14313150027912) (lf 14313150027912)) (node (lf 15717393957) (lf 53516316) (lf 15717393957) (lf 15717393957)) (node (lf 8599858840176788) (lf 16795907975176) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66973367) (lf 10189285632012) (lf 66973367) (lf 66973367))) (node (node (lf 79499) (lf 10877012555792) (lf 79499) (lf 79499)) (node (lf 65896107) (lf 8883525435584542) (lf 65896107) (lf 65896107)) (node (lf 25475661) (lf 17620544847892) (lf 25475661) (lf 25475661)) (node (lf 34560925375) (lf 22294847526) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 43855495) (lf 210231) (lf 43855495) (lf 43855495)) (node (lf 14103629321) (lf 7469964983286808) (lf 14103629321) (lf 14103629321)) (node (lf 60658375) (lf 14594344527918) (lf 60658375) (lf 60658375)) (node (lf 8671741968485542) (lf 31999188016) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14041896524420) (lf 205173) (lf 14041896524420) (lf 14041896524420)) (node (lf 14914706987) (lf 17475986537500) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853350202382) (lf 27701320776) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16455422287022) (lf 16248993536104) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 4973805503337735172) (lf 51216556) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32930883237) (lf 13216729550878) (lf 32930883237) (lf 32930883237)) (node (lf 108183) (lf 16247763818508) (lf 108183) (lf 108183)) (node (lf 17625670871272) (lf 12938336296974) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 15281266961550) (lf 21244165136) (lf 15281266961550) (lf 15281266961550)) (node (lf 66421437) (lf 8738116363905064) (lf 66421437) (lf 66421437)) (node (lf 114383) (lf 15352403632164) (lf 114383) (lf 114383)) (node (lf 34560406209) (lf 12942094397482) (lf 34560406209) (lf 34560406209))))) (node (node (node (node (lf 4650039322884967428) (lf 204045) (lf 15968178829368) (lf 4650039322884967428)) (node (lf 5263726380768838660) (lf 12388858357776) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 34276212407) (lf 8740315387177000) (lf 34276212407) (lf 34276212407)) (node (lf 120551) (lf 15349988228134) (lf 120551) (lf 120551))) (node (node (lf 27015844485) (lf 209221) (lf 27015844485) (lf 27015844485)) (node (lf 87595) (lf 17065555587096) (lf 87595) (lf 87595)) (node (lf 31329723081) (lf 14182029237300) (lf 31329723081) (lf 31329723081)) (node (lf 120427) (lf 29980392504) (lf 120427) (lf 120427))) (node (node (lf 7259957204161670) (lf 13420736819216) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16380782793870) (lf 88092) (lf 16380782793870) (lf 16380782793870)) (node (lf 28105874121) (lf 55361072) (lf 28105874121) (lf 28105874121)) (node (lf 33484564181) (lf 11700577260552) (lf 33484564181) (lf 33484564181))) (node (node (lf 41759383) (lf 33337213048) (lf 41759383) (lf 41759383)) (node (lf 5588619561984085014) (lf 7471477617092638) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56994457) (lf 15352397864974) (lf 56994457) (lf 56994457)) (node (lf 17346914877) (lf 6909076073117716) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 5511685) (lf 202021) (lf 8599305704218684) (lf 5511685)) (node (lf 5298136284355380230) (lf 14587881629712) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 34410429628) (lf 25817077812) (lf 34410429628) (lf 34410429628)) (node (lf 30722597) (lf 28364533802) (lf 30722597) (lf 30722597))) (node (node (lf 37558923) (lf 213345) (lf 37558923) (lf 37558923)) (node (lf 23264578189) (lf 7472851201331224) (lf 23264578189) (lf 23264578189)) (node (lf 10354461197) (lf 17479207796790) (lf 10354461197) (lf 10354461197)) (node (lf 12815647313021004) (lf 14527776202812) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 10876099081) (lf 17068642594840) (lf 10876099081) (lf 10876099081)) (node (lf 63793843) (lf 47212572) (lf 63793843) (lf 63793843)) (node (lf 15726848581) (lf 14525078206472) (lf 15726848581) (lf 15726848581)) (node (lf 8883330578753716) (lf 9020136803563528) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 29165431433) (lf 33874049120) (lf 29165431433) (lf 29165431433)) (node (lf 16255314457) (lf 14177443814430) (lf 16255314457) (lf 16255314457)) (node (lf 113307) (lf 29969379348) (lf 113307) (lf 113307)) (node (lf 9024618900871356) (lf 8597240898675748) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 6907426824589445) (lf 220463) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 15829951401606) (lf 14176633763864) (lf 15829951401606) (lf 15829951401606)) (node (lf 30789702341) (lf 65099896) (lf 30789702341) (lf 30789702341)) (node (lf 31252071) (lf 29977240624) (lf 31252071) (lf 31252071))) (node (node (lf 9434638162336260) (lf 203117) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 8468586027) (lf 34131213336) (lf 8468586027) (lf 8468586027)) (node (lf 7754883078391948) (lf 17483251645524) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 17074789935) (lf 16795922131006) (lf 17074789935) (lf 17074789935))) (node (node (lf 75283) (lf 13422887981086) (lf 75283) (lf 75283)) (node (lf 15719494197) (lf 17345794844700) (lf 15719494197) (lf 15719494197)) (node (lf 61017) (lf 15343538936844) (lf 61017) (lf 61017)) (node (lf 16271069753) (lf 12938067861516) (lf 16271069753) (lf 16271069753))) (node (node (lf 16005653) (lf 25807566864) (lf 16005653) (lf 16005653)) (node (lf 17205419926698) (lf 23129538600) (lf 17205419926698) (lf 17205419926698)) (node (lf 32815701) (lf 15347303339044) (lf 32815701) (lf 32815701)) (node (lf 9024756340341950) (lf 13078997004326) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 5509485063) (lf 198969) (lf 5509485063) (lf 5509485063)) (node (lf 7661177353) (lf 8877339877325848) (lf 7661177353) (lf 7661177353)) (node (lf 102985) (lf 27426068526) (lf 102985) (lf 102985)) (node (lf 12673603213496360) (lf 28366630962) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10615529999) (lf 214393) (lf 10615529999) (lf 10615529999)) (node (lf 14910508559) (lf 12529507520540) (lf 14910508559) (lf 14910508559)) (node (lf 32132402831) (lf 14595934693452) (lf 32132402831) (lf 32132402831)) (node (lf 124531) (lf 16798749354088) (lf 124531) (lf 124531))) (node (node (lf 24333593235) (lf 33874073724) (lf 24333593235) (lf 24333593235)) (node (lf 32932981397) (lf 8878027877404702) (lf 32932981397) (lf 32932981397)) (node (lf 126663) (lf 15344344770574) (lf 126663) (lf 126663)) (node (lf 17625670340824) (lf 7331287736023054) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 25443869) (lf 22586347536) (lf 25443869) (lf 25443869)) (node (lf 25953659565) (lf 14044587137064) (lf 25953659565) (lf 25953659565)) (node (lf 33866321) (lf 16247770109988) (lf 33866321) (lf 33866321)) (node (lf 199555) (lf 8386822664648746) (lf 199555) (lf 199555))))) (node (node (node (node (lf 99973) (lf 198933) (lf 16380765699128) (lf 99973)) (node (lf 30781297317) (lf 13769702936592) (lf 30781297317) (lf 30781297317)) (node (lf 50163359) (lf 17477328748584) (lf 50163359) (lf 50163359)) (node (lf 120515) (lf 15972892725286) (lf 120515) (lf 120515))) (node (node (lf 27022140041) (lf 221519) (lf 27022140041) (lf 27022140041)) (node (lf 20492642436106) (lf 23393754136) (lf 20492642436106) (lf 20492642436106)) (node (lf 7614145052117128) (lf 8739767241971764) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62773995) (lf 31193878584) (lf 62773995) (lf 62773995))) (node (node (lf 74257) (lf 26222862352) (lf 74257) (lf 74257)) (node (lf 20897309675536) (lf 12530312829980) (lf 20897309675536) (lf 20897309675536)) (node (lf 28105611464) (lf 14519709476872) (lf 28105611464) (lf 28105611464)) (node (lf 34022484709) (lf 8385581150655496) (lf 34022484709) (lf 34022484709))) (node (node (lf 48049811) (lf 14183106911304) (lf 48049811) (lf 48049811)) (node (lf 33201942183) (lf 8878852511131678) (lf 33201942183) (lf 33201942183)) (node (lf 48733) (lf 16383592684558) (lf 48733) (lf 48733)) (node (lf 16805837373) (lf 9020138414176276) (lf 16805837373) (lf 16805837373)))) (node (node (node (lf 18098693) (lf 197927) (lf 9023442317793340) (lf 18098693)) (node (lf 24607806119) (lf 17474107523088) (lf 24607806119) (lf 24607806119)) (node (lf 35395) (lf 24472764470) (lf 35395) (lf 35395)) (node (lf 61196997) (lf 14526160865322) (lf 61196997) (lf 61196997))) (node (node (lf 40705675) (lf 220075) (lf 40705675) (lf 40705675)) (node (lf 31855040141) (lf 14176638508056) (lf 31855040141) (lf 31855040141)) (node (lf 14649952781) (lf 52527176) (lf 14649952781) (lf 14649952781)) (node (lf 31871310509) (lf 16247776401468) (lf 31871310509) (lf 31871310509))) (node (node (lf 21242377) (lf 26216517660) (lf 21242377) (lf 21242377)) (node (lf 16654588274322) (lf 17341768297500) (lf 16654588274322) (lf 16654588274322)) (node (lf 6128983214411523092) (lf 14527762571272) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33353271) (lf 8177086256685064) (lf 33353271) (lf 33353271))) (node (node (lf 14863981684872) (lf 17488621141116) (lf 14863981684872) (lf 14863981684872)) (node (lf 10985778092986392) (lf 8881051534403614) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 108235) (lf 14527765717012) (lf 108235) (lf 108235)) (node (lf 9024618093459644) (lf 6697971986495524) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 10231303) (lf 204081) (lf 10231303) (lf 10231303)) (node (lf 7661178405) (lf 17062862796824) (lf 7661178405) (lf 7661178405)) (node (lf 8036632798268098) (lf 13218344364078) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64869095) (lf 29979867184) (lf 64869095) (lf 64869095))) (node (node (lf 23257750149) (lf 197999) (lf 23257750149) (lf 23257750149)) (node (lf 6589009423) (lf 11978407427100) (lf 6589009423) (lf 6589009423)) (node (lf 8318658068973708) (lf 34141699168) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34288293551) (lf 16247778498628) (lf 34288293551) (lf 34288293551))) (node (node (lf 39660179) (lf 26222869534) (lf 39660179) (lf 39660179)) (node (lf 8201194005) (lf 33855422492) (lf 8201194005) (lf 8201194005)) (node (lf 6165082517612825622) (lf 14522663326732) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6777925770114281528) (lf 7331287467587596) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 81439) (lf 17336668010512) (lf 81439) (lf 81439)) (node (lf 17205417301146) (lf 7048854174194728) (lf 17205417301146) (lf 17205417301146)) (node (lf 66435797) (lf 29973573668) (lf 66435797) (lf 66435797)) (node (lf 131713) (lf 7331290957248550) (lf 131713) (lf 131713)))) (node (node (node (lf 4758337232222555140) (lf 199997) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14107828777) (lf 13216727978008) (lf 14107828777) (lf 14107828777)) (node (lf 14112034313) (lf 45662254) (lf 14112034313) (lf 14112034313)) (node (lf 33481412297) (lf 14526162962482) (lf 33481412297) (lf 33481412297))) (node (node (lf 23526186635) (lf 199555) (lf 23526186635) (lf 23526186635)) (node (lf 23533014671) (lf 14591099686940) (lf 23533014671) (lf 23533014671)) (node (lf 8389164252630158) (lf 17344989544526) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 65922739) (lf 16799286225004) (lf 65922739) (lf 65922739))) (node (node (lf 28628560517) (lf 51207214) (lf 28628560517) (lf 28628560517)) (node (lf 16792832795796) (lf 23126917150) (lf 16792832795796) (lf 16792832795796)) (node (lf 25473621) (lf 15346760698894) (lf 25473621) (lf 25473621)) (node (lf 66451187) (lf 6274108103346196) (lf 66451187) (lf 66451187))) (node (node (lf 7614993) (lf 25814966288) (lf 7614993) (lf 7614993)) (node (lf 97855) (lf 17068244135976) (lf 97855) (lf 97855)) (node (lf 58981) (lf 16797525927972) (lf 58981) (lf 58981)) (node (lf 205711) (lf 13081949796400) (lf 205711) (lf 205711)))))) (node (node (node (node (node (lf 9733) (lf 198921) (lf 16380497262640) (lf 9733)) (node (lf 20003) (lf 6345163505949712) (lf 20003) (lf 20003)) (node (lf 21869721578542) (lf 27424495656) (lf 21869721578542) (lf 21869721578542)) (node (lf 58987) (lf 28363481126) (lf 58987) (lf 58987))) (node (node (lf 22720877191) (lf 209815) (lf 22720877191) (lf 22720877191)) (node (lf 31317118601) (lf 8737289582694424) (lf 31317118601) (lf 31317118601)) (node (lf 31325523653) (lf 33868544046) (lf 31325523653) (lf 31325523653)) (node (lf 31332864681) (lf 16383602121778) (lf 31332864681) (lf 31332864681))) (node (node (lf 23529857679) (lf 210303) (lf 23529857679) (lf 23529857679)) (node (lf 25681546895) (lf 23398997020) (lf 25681546895) (lf 25681546895)) (node (lf 10892384785) (lf 17488066179168) (lf 10892384785) (lf 10892384785)) (node (lf 16271059509) (lf 7327988395808776) (lf 16271059509) (lf 16271059509))) (node (node (lf 7471476828873860) (lf 26220216374) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 7664854567) (lf 6415534129699870) (lf 7664854567) (lf 7664854567)) (node (lf 31769177) (lf 28357193742) (lf 31769177) (lf 31769177)) (node (lf 130811) (lf 8596414117465108) (lf 130811) (lf 130811)))) (node (node (node (lf 99979) (lf 220445) (lf 8176268602279996) (lf 99979)) (node (lf 12392635386500) (lf 17068237844496) (lf 12392635386500) (lf 12392635386500)) (node (lf 34275684015) (lf 12392904812590) (lf 34275684015) (lf 34275684015)) (node (lf 30724709) (lf 16795915839526) (lf 30724709) (lf 30724709))) (node (node (lf 7048439726935172) (lf 210263) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 45438603) (lf 24199063576) (lf 45438603) (lf 45438603)) (node (lf 104011) (lf 14182029761590) (lf 104011) (lf 104011)) (node (lf 62772939) (lf 32002333752) (lf 62772939) (lf 62772939))) (node (node (lf 4464137) (lf 13424765463576) (lf 4464137) (lf 4464137)) (node (lf 10770135703634962) (lf 23379074076) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 108115) (lf 14522662278152) (lf 108115) (lf 108115)) (node (lf 33484548789) (lf 7330599735944200) (lf 33484548789) (lf 33484548789))) (node (node (lf 78361) (lf 14183643782220) (lf 78361) (lf 78361)) (node (lf 16930540702870) (lf 25811271710) (lf 16930540702870) (lf 16930540702870)) (node (lf 63051) (lf 15346762271764) (lf 63051) (lf 63051)) (node (lf 34023009005) (lf 6626091413294116) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 51712645) (lf 208167) (lf 51712645) (lf 51712645)) (node (lf 31048683143) (lf 8953892301238288) (lf 31048683143) (lf 31048683143)) (node (lf 11428729413) (lf 17069855797324) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 16246161070122) (lf 64342725) (lf 64342725))) (node (node (lf 7118946179815563) (lf 199017) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 12942525941900) (lf 8951419473799192) (lf 12942525941900) (lf 12942525941900)) (node (lf 31864494789) (lf 53575756) (lf 31864494789) (lf 31864494789)) (node (lf 17349179197644) (lf 17622165946428) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 28089589385) (lf 27700010012) (lf 28089589385) (lf 28089589385)) (node (lf 15718443571) (lf 52465692) (lf 15718443571) (lf 15718443571)) (node (lf 8600134121530564) (lf 16247762769928) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973427) (lf 6624438924614668) (lf 66973427) (lf 66973427))) (node (node (lf 41760395) (lf 7469551592681488) (lf 41760395) (lf 41760395)) (node (lf 50161307) (lf 33327476766) (lf 50161307) (lf 50161307)) (node (lf 128667) (lf 16383594257428) (lf 128667) (lf 128667)) (node (lf 6886012574026480702) (lf 8597928093448228) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 39657095) (lf 202035) (lf 39657095) (lf 39657095)) (node (lf 14105727527) (lf 6344065068055576) (lf 14105727527) (lf 14105727527)) (node (lf 101959) (lf 8878992097569838) (lf 101959) (lf 101959)) (node (lf 62770855) (lf 31197024304) (lf 62770855) (lf 62770855))) (node (node (lf 7189451020506244) (lf 199029) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8468059687) (lf 41434140) (lf 8468059687) (lf 8468059687)) (node (lf 6020121941324106766) (lf 17488083483768) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288279215) (lf 16385220598864) (lf 34288279215) (lf 34288279215))) (node (node (lf 11415071251) (lf 17480961031198) (lf 11415071251) (lf 11415071251)) (node (lf 25414690453) (lf 11842340016158) (lf 25414690453) (lf 25414690453)) (node (lf 111255) (lf 15349712975884) (lf 111255) (lf 111255)) (node (lf 33484559065) (lf 6625951021549582) (lf 33484559065) (lf 33484559065))) (node (node (lf 15277104901262) (lf 7258857675439120) (lf 15277104901262) (lf 15277104901262)) (node (lf 21732013664284) (lf 13218342791208) (lf 21732013664284) (lf 21732013664284)) (node (lf 48719) (lf 14526159292452) (lf 48719) (lf 48719)) (node (lf 34560932601) (lf 9020140830095398) (lf 34560932601) (lf 34560932601))))) (node (node (node (node (lf 34311) (lf 198925) (lf 13081949796408) (lf 34311)) (node (lf 10277415441155076) (lf 8737700825816080) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 66945727) (lf 27692932136) (lf 66945727) (lf 66945727)) (node (lf 120549) (lf 29974097958) (lf 120549) (lf 120549))) (node (node (lf 27022135943) (lf 202053) (lf 27022135943) (lf 27022135943)) (node (lf 15965644998792) (lf 14591654406168) (lf 15965644998792) (lf 15965644998792)) (node (lf 28104297097) (lf 8954171205679150) (lf 28104297097) (lf 28104297097)) (node (lf 16042568028328) (lf 28369254456) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27829018247) (lf 217471) (lf 27829018247) (lf 27829018247)) (node (lf 13080233331854) (lf 27425544220) (lf 13080233331854) (lf 13080233331854)) (node (lf 10891858449) (lf 34157427836) (lf 10891858449) (lf 10891858449)) (node (lf 6705727163172169780) (lf 6625950216243208) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 14430743) (lf 98339) (lf 14430743) (lf 14430743)) (node (lf 5586648824694721558) (lf 23395327006) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 31765017) (lf 14525348215822) (lf 31765017) (lf 31765017)) (node (lf 16809519677) (lf 9019451219403796) (lf 16809519677) (lf 16809519677)))) (node (node (node (lf 3412485) (lf 220447) (lf 8177093236006972) (lf 3412485)) (node (lf 15692245060228) (lf 27418204176) (lf 15692245060228) (lf 15692245060228)) (node (lf 34544647869) (lf 45701166) (lf 34544647869) (lf 34544647869)) (node (lf 28625477) (lf 28364529706) (lf 28625477) (lf 28625477))) (node (node (lf 3938827) (lf 218459) (lf 3938827) (lf 3938827)) (node (lf 61691531) (lf 14594338760728) (lf 61691531) (lf 61691531)) (node (lf 54367883) (lf 17480564669494) (lf 54367883) (lf 54367883)) (node (lf 121453) (lf 34418262072) (lf 121453) (lf 121453))) (node (node (lf 10884489743) (lf 14594741413912) (lf 10884489743) (lf 10884489743)) (node (lf 48065203) (lf 25817016348) (lf 48065203) (lf 48065203)) (node (lf 124627) (lf 14523736024072) (lf 124627) (lf 124627)) (node (lf 8883537143515316) (lf 7331286930716680) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 14955017) (lf 55674452) (lf 14955017) (lf 14955017)) (node (lf 7664849433) (lf 7473126884546590) (lf 7664849433) (lf 7664849433)) (node (lf 113363) (lf 29969375252) (lf 113363) (lf 113363)) (node (lf 34021432029) (lf 12941289087012) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 43330181) (lf 204075) (lf 43330181) (lf 43330181)) (node (lf 12530342776454) (lf 23125309464) (lf 12530342776454) (lf 12530342776454)) (node (lf 5840189336398889988) (lf 88160) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118375) (lf 16797527500842) (lf 118375) (lf 118375))) (node (node (lf 9434636550935556) (lf 209257) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16243074877580) (lf 17475181264920) (lf 16243074877580) (lf 16243074877580)) (node (lf 31867640517) (lf 17345007384654) (lf 31867640517) (lf 31867640517)) (node (lf 8882779749193900) (lf 16246166313022) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 27955371148) (lf 33337176092) (lf 27955371148) (lf 27955371148)) (node (lf 15717393941) (lf 17344989535260) (lf 15717393941) (lf 15717393941)) (node (lf 8600133718083732) (lf 16797518587912) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64868023) (lf 6624851241478156) (lf 64868023) (lf 64868023))) (node (node (lf 16005659) (lf 11564209944592) (lf 16005659) (lf 16005659)) (node (lf 47011483) (lf 11980318465064) (lf 47011483) (lf 47011483)) (node (lf 32817757) (lf 14522132745252) (lf 32817757) (lf 32817757)) (node (lf 34291441343) (lf 12941557522470) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 52252295) (lf 214327) (lf 52252295) (lf 52252295)) (node (lf 7663276581) (lf 10878103600152) (lf 7663276581) (lf 7663276581)) (node (lf 52792967) (lf 50420782) (lf 52792967) (lf 52792967)) (node (lf 119401) (lf 32002333744) (lf 119401) (lf 119401))) (node (node (lf 73231) (lf 203659) (lf 73231) (lf 73231)) (node (lf 14910510607) (lf 23129509916) (lf 14910510607) (lf 14910510607)) (node (lf 32132931275) (lf 52478024) (lf 32132931275) (lf 32132931275)) (node (lf 17486886575278) (lf 16386429344872) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 4974933052512019460) (lf 51206240) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 32930883221) (lf 7259546749259806) (lf 32930883221) (lf 32930883221)) (node (lf 114375) (lf 16385202773004) (lf 114375) (lf 114375)) (node (lf 17625670871256) (lf 12938336301070) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 7824008685366414) (lf 6133644954980368) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 49638061) (lf 7190141419416616) (lf 49638061) (lf 49638061)) (node (lf 130783) (lf 15971281588260) (lf 130783) (lf 130783)) (node (lf 34560669944) (lf 6697972791801898) (lf 34560669944) (lf 34560669944))))) (node (node (node (node (lf 69253) (lf 206093) (lf 16243057784888) (lf 69253)) (node (lf 10280715586651140) (lf 24196966416) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 25954180767) (lf 44089384) (lf 25954180767) (lf 25954180767)) (node (lf 124647) (lf 14526159816742) (lf 124647) (lf 124647))) (node (node (lf 27022135941) (lf 210255) (lf 27022135941) (lf 27022135941)) (node (lf 20484589372426) (lf 17340433496088) (lf 20484589372426) (lf 20484589372426)) (node (lf 31327621769) (lf 14594346100788) (lf 31327621769) (lf 31327621769)) (node (lf 29153899) (lf 28371355704) (lf 29153899) (lf 29153899))) (node (node (lf 7259959083474570) (lf 26210220048) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 6589010449) (lf 33331146780) (lf 6589010449) (lf 6589010449)) (node (lf 28105874065) (lf 15343269451784) (lf 28105874065) (lf 28105874065)) (node (lf 33484564149) (lf 6626362533106696) (lf 33484564149) (lf 33484564149))) (node (node (lf 40185479) (lf 33874083964) (lf 40185479) (lf 40185479)) (node (lf 5588619561848556566) (lf 12390737405982) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 65385161) (lf 15972886433806) (lf 65385161) (lf 65385161)) (node (lf 17346910781) (lf 7331288541329428) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 9705989) (lf 204069) (lf 9021518172430396) (lf 9705989)) (node (lf 5299825684777029154) (lf 37797904) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 34410429628) (lf 14042977572916) (lf 34410429628) (lf 34410429628)) (node (lf 26511909) (lf 29975146538) (lf 26511909) (lf 26511909))) (node (node (lf 40704651) (lf 215393) (lf 40704651) (lf 40704651)) (node (lf 31855040165) (lf 7473126079240216) (lf 31855040165) (lf 31855040165)) (node (lf 14651005509) (lf 14045667170376) (lf 14651005509) (lf 14651005509)) (node (lf 25030561155148) (lf 15971287879740) (lf 25030561155148) (lf 25030561155148))) (node (node (lf 12853773) (lf 17343520503832) (lf 12853773) (lf 12853773)) (node (lf 32662447763) (lf 14592978742300) (lf 32662447763) (lf 32662447763)) (node (lf 15725791765) (lf 15349711927304) (lf 15725791765) (lf 15725791765)) (node (lf 8883537139837108) (lf 7331424369671176) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 20574709896) (lf 34142485600) (lf 20574709896) (lf 20574709896)) (node (lf 16255308313) (lf 27690310686) (lf 16255308313) (lf 16255308313)) (node (lf 114379) (lf 14525081352212) (lf 114379) (lf 114379)) (node (lf 9024618900863164) (lf 12941289091108) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 69127) (lf 198961) (lf 69127) (lf 69127)) (node (lf 15829952974470) (lf 14588952197144) (lf 15829952974470) (lf 15829952974470)) (node (lf 30791799493) (lf 66148476) (lf 30791799493) (lf 30791799493)) (node (lf 29150791) (lf 55341104) (lf 29150791) (lf 29150791))) (node (node (lf 23257750155) (lf 204141) (lf 23257750155) (lf 23257750155)) (node (lf 6589011471) (lf 8883524630278168) (lf 6589011471) (lf 6589011471)) (node (lf 8317833031813260) (lf 98400) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 12886153764588590) (lf 14527778299972) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 13380115) (lf 13423693290526) (lf 13380115) (lf 13380115)) (node (lf 7664323093) (lf 17483234322460) (lf 7664323093) (lf 7664323093)) (node (lf 60999) (lf 15344344246284) (lf 60999) (lf 60999)) (node (lf 17345860153) (lf 12938067865612) (lf 17345860153) (lf 17345860153))) (node (node (lf 16005645) (lf 14587878455312) (lf 16005645) (lf 16005645)) (node (lf 17205419926682) (lf 45174824) (lf 17205419926682) (lf 17205419926682)) (node (lf 24422941) (lf 29973569572) (lf 24422941) (lf 24422941)) (node (lf 9024756338244798) (lf 15965226037286) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 9804456457) (lf 202041) (lf 9804456457) (lf 9804456457)) (node (lf 14107824677) (lf 8947708622027800) (lf 14107824677) (lf 14107824677)) (node (lf 10890808901) (lf 14179591298094) (lf 10890808901) (lf 10890808901)) (node (lf 6489412817325690920) (lf 29977243698) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10615537167) (lf 215971) (lf 10615537167) (lf 10615537167)) (node (lf 14914706959) (lf 25813864476) (lf 14914706959) (lf 14914706959)) (node (lf 8389164252632262) (lf 8881057708419148) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 30729779) (lf 17623383081064) (lf 30729779) (lf 30729779))) (node (node (lf 28628560531) (lf 13424502794286) (lf 28628560531) (lf 28628560531)) (node (lf 32930876053) (lf 8948396622106654) (lf 32930876053) (lf 32930876053)) (node (lf 102039) (lf 14521858541582) (lf 102039) (lf 102039)) (node (lf 128635) (lf 8175712672446478) (lf 128635) (lf 128635))) (node (node (lf 8139281) (lf 11980312173584) (lf 8139281) (lf 8139281)) (node (lf 34007775925) (lf 14594342955048) (lf 34007775925) (lf 34007775925)) (node (lf 6345578553394901072) (lf 16383598451748) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 201607) (lf 9020141366966314) (lf 201607) (lf 201607))))) (node (node (node (node (lf 71303) (lf 202005) (lf 7331431348993084) (lf 71303)) (node (lf 24337795717) (lf 14182019800080) (lf 24337795717) (lf 24337795717)) (node (lf 66944695) (lf 33330098216) (lf 66944695) (lf 66944695)) (node (lf 124611) (lf 16246160021542) (lf 124611) (lf 124611))) (node (node (lf 27022144137) (lf 211285) (lf 27022144137) (lf 27022144137)) (node (lf 10492233332311050) (lf 13218338596888) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8177095005538440) (lf 8740316997789748) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65919723) (lf 31197024312) (lf 65919723) (lf 65919723))) (node (node (lf 2285640201) (lf 26210254864) (lf 2285640201) (lf 2285640201)) (node (lf 40815057936) (lf 25815440412) (lf 40815057936) (lf 40815057936)) (node (lf 14390073069712) (lf 14521856968712) (lf 14390073069712) (lf 14390073069712)) (node (lf 34022484693) (lf 12937530990600) (lf 34022484693) (lf 34022484693))) (node (node (lf 41758343) (lf 14595423774792) (lf 41758343) (lf 41758343)) (node (lf 13081309170838) (lf 7260508821941278) (lf 13081309170838) (lf 13081309170838)) (node (lf 47691) (lf 16385203297294) (lf 47691) (lf 47691)) (node (lf 6849983639570143324) (lf 8386957150813204) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 18106885) (lf 200999) (lf 9023579756747836) (lf 18106885)) (node (lf 23532490375) (lf 33323806736) (lf 23532490375) (lf 23532490375)) (node (lf 101059) (lf 47798326) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 15350794586154) (lf 61196965) (lf 61196965))) (node (node (lf 44899979) (lf 197987) (lf 44899979) (lf 44899979)) (node (lf 25412586125) (lf 27688737816) (lf 25412586125) (lf 25412586125)) (node (lf 28105348805) (lf 17069324169288) (lf 28105348805) (lf 28105348805)) (node (lf 34019330765) (lf 16383604743228) (lf 34019330765) (lf 34019330765))) (node (node (lf 10884489737) (lf 45123100) (lf 10884489737) (lf 10884489737)) (node (lf 92725) (lf 28504533020) (lf 92725) (lf 92725)) (node (lf 6128982939130169364) (lf 15352396292104) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 65400563) (lf 8317823746088968) (lf 65400563) (lf 65400563))) (node (node (lf 29031214216) (lf 10464695169040) (lf 29031214216) (lf 29031214216)) (node (lf 50166451) (lf 41467934) (lf 50166451) (lf 50166451)) (node (lf 128723) (lf 15971277393940) (lf 128723) (lf 128723)) (node (lf 130687) (lf 6909078220601380) (lf 130687) (lf 130687)))) (node (node (node (lf 37556871) (lf 207153) (lf 37556871) (lf 37556871)) (node (lf 5513169417) (lf 17337741752344) (lf 5513169417) (lf 5513169417)) (node (lf 7473132551373956) (lf 7190004785768494) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61198023) (lf 29980392496) (lf 61198023) (lf 61198023))) (node (node (lf 27552717445) (lf 203119) (lf 27552717445) (lf 27552717445)) (node (lf 14911036967) (lf 12528165338140) (lf 14911036967) (lf 14911036967)) (node (lf 106063) (lf 65110136) (lf 106063) (lf 106063)) (node (lf 32139746991) (lf 16383606840388) (lf 32139746991) (lf 32139746991))) (node (node (lf 40708755) (lf 14182426123294) (lf 40708755) (lf 40708755)) (node (lf 15719492133) (lf 34124382236) (lf 15719492133) (lf 15719492133)) (node (lf 111315) (lf 15347297047564) (lf 111315) (lf 111315)) (node (lf 33485089513) (lf 8175712404011020) (lf 33485089513) (lf 33485089513))) (node (node (lf 16530959) (lf 5921851526102032) (lf 16530959) (lf 16530959)) (node (lf 96829) (lf 7259960408300584) (lf 96829) (lf 96829)) (node (lf 66435789) (lf 14525085546532) (lf 66435789) (lf 66435789)) (node (lf 17347443321) (lf 8175715893671974) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 4758337233296296964) (lf 203069) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14105727497) (lf 7189177199251480) (lf 14105727497) (lf 14105727497)) (node (lf 14114132549) (lf 17065815621678) (lf 14114132549) (lf 14114132549)) (node (lf 33481412265) (lf 14527773581362) (lf 33481412265) (lf 33481412265))) (node (node (lf 27821153931) (lf 201607) (lf 27821153931) (lf 27821153931)) (node (lf 32123999911) (lf 22573764636) (lf 32123999911) (lf 32123999911)) (node (lf 8389164117101710) (lf 55623764) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8813030826419378) (lf 17623916806252) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28635902613) (lf 26222880820) (lf 28635902613) (lf 28635902613)) (node (lf 16791892478100) (lf 45169694) (lf 16791892478100) (lf 16791892478100)) (node (lf 23374409) (lf 14522663851022) (lf 23374409) (lf 23374409)) (node (lf 66451179) (lf 11289873106964) (lf 66451179) (lf 66451179))) (node (node (lf 25442841) (lf 14041896491024) (lf 25442841) (lf 25442841)) (node (lf 8470158879) (lf 17343122044968) (lf 8470158879) (lf 8470158879)) (node (lf 51747) (lf 17620549042212) (lf 51747) (lf 51747)) (node (lf 206083) (lf 13494268229680) (lf 206083) (lf 206083)))))) (node (node (node (node (node (lf 17925) (lf 201993) (lf 17617452562480) (lf 17925)) (node (lf 22051) (lf 13217531190288) (lf 22051) (lf 22051)) (node (lf 50691767) (lf 8739765631359016) (lf 50691767) (lf 50691767)) (node (lf 58947) (lf 29974093862) (lf 58947) (lf 58947))) (node (node (lf 27015844487) (lf 222127) (lf 27015844487) (lf 27015844487)) (node (lf 31317117577) (lf 11980314270744) (lf 31317117577) (lf 31317117577)) (node (lf 31327621831) (lf 34136980526) (lf 31327621831) (lf 31327621831)) (node (lf 33481396905) (lf 16385212734514) (lf 33481396905) (lf 33481396905))) (node (node (lf 27824824975) (lf 211867) (lf 27824824975) (lf 27824824975)) (node (lf 32128196263) (lf 24204306460) (lf 32128196263) (lf 32128196263)) (node (lf 13040393801) (lf 17488603052128) (lf 13040393801) (lf 13040393801)) (node (lf 16807930421) (lf 6624438387743752) (lf 16807930421) (lf 16807930421))) (node (node (lf 14592727393412) (lf 26894762056) (lf 14592727393412) (lf 14592727393412)) (node (lf 15986880051) (lf 13217534860318) (lf 15986880051) (lf 15986880051)) (node (lf 25473561) (lf 29967806478) (lf 25473561) (lf 25473561)) (node (lf 128755) (lf 12939141603348) (lf 128755) (lf 128755)))) (node (node (node (lf 99987) (lf 213279) (lf 8317006091683900) (lf 99987)) (node (lf 15692245061797) (lf 17343115753488) (lf 15692245061797) (lf 15692245061797)) (node (lf 34275683999) (lf 12530343767086) (lf 34275683999) (lf 34275683999)) (node (lf 27576901) (lf 16797526452262) (lf 27576901) (lf 27576901))) (node (node (lf 7048439728771718) (lf 214359) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 61692587) (lf 7471614250740760) (lf 61692587) (lf 61692587)) (node (lf 20748875) (lf 14594346625078) (lf 20748875) (lf 20748875)) (node (lf 62772907) (lf 32804497464) (lf 62772907) (lf 62772907))) (node (node (lf 6581132809) (lf 26222866456) (lf 6581132809) (lf 6581132809)) (node (lf 10774259140945442) (lf 45636636) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 43603) (lf 15347295998984) (lf 43603) (lf 43603)) (node (lf 34021427893) (lf 12937530994696) (lf 34021427893) (lf 34021427893))) (node (node (lf 6564361) (lf 53577292) (lf 6564361) (lf 6564361)) (node (lf 7664855593) (lf 50412574) (lf 7664855593) (lf 7664855593)) (node (lf 63003) (lf 14522665423892) (lf 63003) (lf 63003)) (node (lf 34560404205) (lf 8174203796737060) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 39131781) (lf 197931) (lf 39131781) (lf 39131781)) (node (lf 31052357287) (lf 8954167179147280) (lf 31052357287) (lf 31052357287)) (node (lf 13578310213) (lf 54089806) (lf 13578310213) (lf 13578310213)) (node (lf 64342693) (lf 16383600024618) (lf 64342693) (lf 64342693))) (node (node (lf 72205) (lf 201065) (lf 72205) (lf 72205)) (node (lf 16243074880676) (lf 39895064) (lf 16243074880676) (lf 16243074880676)) (node (lf 28105345677) (lf 14596228294734) (lf 28105345677) (lf 28105345677)) (node (lf 17349179197612) (lf 14526166108222) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 28089588361) (lf 28505319452) (lf 28089588361) (lf 28089588361)) (node (lf 15719492147) (lf 17344184225820) (lf 15719492147) (lf 15719492147)) (node (lf 7755433910044820) (lf 16383591111688) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64874167) (lf 5780426305054732) (lf 64874167) (lf 64874167))) (node (node (lf 81563) (lf 10464712994832) (lf 81563) (lf 81563)) (node (lf 65896115) (lf 33864349726) (lf 65896115) (lf 65896115)) (node (lf 8811378329097370) (lf 16795911120916) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6886012573489609790) (lf 9020140561659940) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 43851399) (lf 205107) (lf 43851399) (lf 43851399)) (node (lf 7661178377) (lf 13215385795608) (lf 7661178377) (lf 7661178377)) (node (lf 20746823) (lf 13769710800942) (lf 20746823) (lf 20746823)) (node (lf 64868007) (lf 31730751536) (lf 64868007) (lf 64868007))) (node (node (lf 14041896524426) (lf 200053) (lf 14041896524426) (lf 14041896524426)) (node (lf 6319525391) (lf 17063668104220) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485732878) (lf 17488620354684) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17486886587598) (lf 16795926849616) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 11416121877) (lf 26216546344) (lf 11416121877) (lf 11416121877)) (node (lf 32932981427) (lf 6133646834028574) (lf 32932981427) (lf 32932981427)) (node (lf 108231) (lf 15350786721804) (lf 108231) (lf 108231)) (node (lf 34559349465) (lf 6626088460504078) (lf 34559349465) (lf 34559349465))) (node (node (lf 15281266963606) (lf 7469963909544976) (lf 15281266963606) (lf 15281266963606)) (node (lf 50690741) (lf 7471478959269928) (lf 50690741) (lf 50690741)) (node (lf 65119) (lf 15350793013284) (lf 65119) (lf 65119)) (node (lf 34560932545) (lf 9023576803957798) (lf 34560932545) (lf 34560932545))))) (node (node (node (node (lf 34315) (lf 199949) (lf 13494268229688) (lf 34315)) (node (lf 10280715587439138) (lf 8878438315219984) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 25954184879) (lf 8951009304419368) (lf 25954184879) (lf 25954184879)) (node (lf 124645) (lf 14525086070822) (lf 124645) (lf 124645))) (node (node (lf 20573393541) (lf 204101) (lf 20573393541) (lf 20573393541)) (node (lf 31182900360) (lf 23125344280) (lf 31182900360) (lf 31182900360)) (node (lf 31329718981) (lf 24474840116) (lf 31329718981) (lf 31329718981)) (node (lf 17073763356840) (lf 29979867192) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 6132957785691270) (lf 219519) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16380782793894) (lf 28499290140) (lf 16380782793894) (lf 16380782793894)) (node (lf 13040392721) (lf 28355640840) (lf 13040392721) (lf 13040392721)) (node (lf 6705727369733253172) (lf 6626087655197704) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 14433815) (lf 98371) (lf 14433815) (lf 14433815)) (node (lf 5588619561984091174) (lf 8878440194268190) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 56994505) (lf 15349981936654) (lf 56994505) (lf 56994505)) (node (lf 16809515581) (lf 12939141607444) (lf 16809515581) (lf 16809515581)))) (node (node (node (lf 9703941) (lf 198949) (lf 8317830725410876) (lf 9703941)) (node (lf 85543) (lf 14175564766224) (lf 85543) (lf 85543)) (node (lf 50691260) (lf 17065829265454) (lf 50691260) (lf 50691260)) (node (lf 28625445) (lf 29975142442) (lf 28625445) (lf 28625445))) (node (node (lf 11278859) (lf 207763) (lf 11278859) (lf 11278859)) (node (lf 16103756617354) (lf 25809698840) (lf 16103756617354) (lf 16103756617354)) (node (lf 8247326714725514) (lf 14180665039926) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 25030561158244) (lf 14525360274492) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 4463113) (lf 26212352024) (lf 4463113) (lf 4463113)) (node (lf 32662973107) (lf 13768073439260) (lf 32662973107) (lf 32662973107)) (node (lf 108179) (lf 28355620872) (lf 108179) (lf 108179)) (node (lf 8883537143507124) (lf 8175711867140104) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 5047131659050690568) (lf 99936) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16255315497) (lf 14040004859934) (lf 16255315497) (lf 16255315497)) (node (lf 113355) (lf 14523739169812) (lf 113355) (lf 113355)) (node (lf 34021431997) (lf 15964957597732) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 51718789) (lf 207147) (lf 51718789) (lf 51718789)) (node (lf 15829952975015) (lf 11977602119704) (lf 15829952975015) (lf 15829952975015)) (node (lf 5840189336935760900) (lf 33868019808) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29151847) (lf 17620550615082) (lf 29151847) (lf 29151847))) (node (node (lf 9434638162336266) (lf 199021) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 89647) (lf 33325903896) (lf 89647) (lf 89647)) (node (lf 31863442061) (lf 55672916) (lf 31863442061) (lf 31863442061)) (node (lf 17349177612460) (lf 16383605267518) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 27955371144) (lf 33874049052) (lf 27955371144) (lf 27955371144)) (node (lf 8202250789) (lf 28479367196) (lf 8202250789) (lf 8202250789)) (node (lf 48729) (lf 17620541702152) (lf 48729) (lf 48729)) (node (lf 127609) (lf 6625950753114124) (lf 127609) (lf 127609))) (node (node (lf 8194897421) (lf 23123212304) (lf 8194897421) (lf 8194897421)) (node (lf 65889963) (lf 25814978600) (lf 65889963) (lf 65889963)) (node (lf 25475613) (lf 15346766466084) (lf 25475613) (lf 25475613)) (node (lf 34290392767) (lf 15965226033190) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 6977933276680327) (lf 219447) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 6587435529) (lf 21246262296) (lf 6587435529) (lf 6587435529)) (node (lf 54365831) (lf 17068245708846) (lf 54365831) (lf 54365831)) (node (lf 16267907625) (lf 32807643184) (lf 16267907625) (lf 16267907625))) (node (node (lf 6316368399) (lf 211321) (lf 6316368399) (lf 6316368399)) (node (lf 8468057615) (lf 11979749609500) (lf 8468057615) (lf 8468057615)) (node (lf 32132931215) (lf 17344184238152) (lf 32132931215) (lf 32132931215)) (node (lf 17486885526702) (lf 16386432490600) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 4974933053048890372) (lf 33331146819) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25414683285) (lf 11566103679006) (lf 25414683285) (lf 25414683285)) (node (lf 126687) (lf 16797519636492) (lf 126687) (lf 126687)) (node (lf 17144231350488) (lf 6697969033705486) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 8141337) (lf 13216725880848) (lf 8141337) (lf 8141337)) (node (lf 66419381) (lf 7471616398224424) (lf 66419381) (lf 66419381)) (node (lf 114335) (lf 15972892200996) (lf 114335) (lf 114335)) (node (lf 17695063011520) (lf 6909079025907754) (lf 17695063011520) (lf 17695063011520))))) (node (node (node (node (lf 71301) (lf 208141) (lf 16792815695928) (lf 71301)) (node (lf 24338846373) (lf 13218604936208) (lf 24338846373) (lf 24338846373)) (node (lf 34276212399) (lf 17065010315304) (lf 34276212399) (lf 34276212399)) (node (lf 118467) (lf 14527770435622) (lf 118467) (lf 118467))) (node (node (lf 22722978441) (lf 216399) (lf 22722978441) (lf 22722978441)) (node (lf 20492643227170) (lf 13217533287448) (lf 20492643227170) (lf 20492643227170)) (node (lf 31329718921) (lf 50423860) (lf 31329718921) (lf 31329718921)) (node (lf 28628523) (lf 29981968440) (lf 28628523) (lf 28628523))) (node (node (lf 7259959083474566) (lf 13421542128656) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 20897309675536) (lf 33868019740) (lf 20897309675536) (lf 20897309675536)) (node (lf 28105872017) (lf 14518904167432) (lf 28105872017) (lf 28105872017)) (node (lf 34021435093) (lf 6696731277808648) (lf 34021435093) (lf 34021435093))) (node (node (lf 48050839) (lf 34142519422) (lf 48050839) (lf 48050839)) (node (lf 25683650215) (lf 24200636446) (lf 25683650215) (lf 25683650215)) (node (lf 56988313) (lf 16246153730062) (lf 56988313) (lf 56988313)) (node (lf 16807942717) (lf 8316450967156756) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 18094597) (lf 207141) (lf 8319479992864828) (lf 18094597)) (node (lf 5299825134215644166) (lf 17061789089808) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 67207870) (lf 24204329012) (lf 67207870) (lf 67207870)) (node (lf 62247653) (lf 14525087119402) (lf 62247653) (lf 62247653))) (node (node (lf 44898955) (lf 217441) (lf 44898955) (lf 44898955)) (node (lf 25412589197) (lf 27420301336) (lf 25412589197) (lf 25412589197)) (node (lf 10891856397) (lf 14183106124872) (lf 10891856397) (lf 10891856397)) (node (lf 34019333837) (lf 15972898492476) (lf 34019333837) (lf 34019333837))) (node (node (lf 10884489741) (lf 17480959458328) (lf 10884489741) (lf 10884489741)) (node (lf 63794867) (lf 24452819996) (lf 63794867) (lf 63794867)) (node (lf 6128983214411523140) (lf 14525346642952) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33354359) (lf 8386955540200456) (lf 33354359) (lf 33354359))) (node (node (lf 14863981684872) (lf 66160252) (lf 14863981684872) (lf 14863981684872)) (node (lf 10981448363298840) (lf 28495620126) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 128735) (lf 14525349788692) (lf 128735) (lf 128735)) (node (lf 9024618898766012) (lf 15964957601828) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 3936775) (lf 201009) (lf 3936775) (lf 3936775)) (node (lf 86569) (lf 20426274840) (lf 86569) (lf 86569)) (node (lf 28641168005) (lf 66672766) (lf 28641168005) (lf 28641168005)) (node (lf 29150759) (lf 58486832) (lf 29150759) (lf 29150759))) (node (node (lf 27552717451) (lf 207213) (lf 27552717451) (lf 27552717451)) (node (lf 14911036971) (lf 11566088993820) (lf 14911036971) (lf 14911036971)) (node (lf 8318658068976780) (lf 33336389728) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 12885122300288046) (lf 15971289976900) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 13381139) (lf 13424498599966) (lf 13381139) (lf 13381139)) (node (lf 15718443557) (lf 49180) (lf 15718443557) (lf 15718443557)) (node (lf 36375) (lf 15346491738124) (lf 36375) (lf 36375)) (node (lf 6777925770117427256) (lf 16786373242892) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 8194894349) (lf 19352533008) (lf 8194894349) (lf 8194894349)) (node (lf 17205419922586) (lf 17065559781416) (lf 17205419922586) (lf 17205419922586)) (node (lf 32815645) (lf 14523743364132) (lf 32815645) (lf 32815645)) (node (lf 9024755801373886) (lf 6697972254930982) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 4757210232804084740) (lf 205113) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14103628297) (lf 11842338443288) (lf 14103628297) (lf 14103628297)) (node (lf 14112034373) (lf 27694505006) (lf 14112034373) (lf 14112034373)) (node (lf 12674634408824872) (lf 14525089216562) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 4866635141830415366) (lf 219513) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5444222897720151054) (lf 14041341775900) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 7825252091006094) (lf 53526604) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64349875) (lf 16386966215788) (lf 64349875) (lf 64349875))) (node (node (lf 28635900563) (lf 26222877742) (lf 28635900563) (lf 28635900563)) (node (lf 12943601780884) (lf 12392632707102) (lf 12943601780884) (lf 12943601780884)) (node (lf 126615) (lf 15346492262414) (lf 126615) (lf 126615)) (node (lf 33356411) (lf 8386818906552334) (lf 33356411) (lf 33356411))) (node (node (lf 25443865) (lf 12392629037072) (lf 25443865) (lf 25443865)) (node (lf 34007775917) (lf 25813893160) (lf 34007775917) (lf 34007775917)) (node (lf 52837) (lf 16385209064484) (lf 52837) (lf 52837)) (node (lf 201987) (lf 25248690224) (lf 201987) (lf 201987))))) (node (node (node (node (lf 75399) (lf 205077) (lf 8386962519522364) (lf 75399)) (node (lf 30783394469) (lf 14594336663568) (lf 30783394469) (lf 30783394469)) (node (lf 50159263) (lf 33866971176) (lf 50159263) (lf 50159263)) (node (lf 16661580728514) (lf 16247770634278) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 5921439234722948) (lf 212309) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 45963947) (lf 7049264343574552) (lf 45963947) (lf 45963947)) (node (lf 8177644761352328) (lf 47235124) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248651) (lf 31730751544) (lf 62248651) (lf 62248651))) (node (node (lf 4464141) (lf 26212317208) (lf 4464141) (lf 4464141)) (node (lf 20897309675536) (lf 13767268129820) (lf 20897309675536) (lf 20897309675536)) (node (lf 28105611408) (lf 15346490689544) (lf 28105611408) (lf 28105611408)) (node (lf 34022484661) (lf 13074970468360) (lf 34022484661) (lf 34022484661))) (node (node (lf 48053911) (lf 26894712904) (lf 48053911) (lf 48053911)) (node (lf 16930540709030) (lf 12528176360478) (lf 16930540709030) (lf 16930540709030)) (node (lf 63069) (lf 16797520160782) (lf 63069) (lf 63069)) (node (lf 6849983639570135100) (lf 8598063384919060) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 37032581) (lf 202023) (lf 9023992073611324) (lf 37032581)) (node (lf 31050257063) (lf 33860679696) (lf 31050257063) (lf 31050257063)) (node (lf 102083) (lf 98476) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 14527771484202) (lf 64346853) (lf 64346853))) (node (node (lf 53288587) (lf 200035) (lf 53288587) (lf 53288587)) (node (lf 31859235493) (lf 28494047256) (lf 31859235493) (lf 31859235493)) (node (lf 31864494795) (lf 17344202078280) (lf 31864494795) (lf 31864494795)) (node (lf 34019330733) (lf 16385215355964) (lf 34019330733) (lf 34019330733))) (node (node (lf 21258769) (lf 26218093596) (lf 21258769) (lf 21258769)) (node (lf 8202250803) (lf 50380828) (lf 8202250803) (lf 8202250803)) (node (lf 32940337813) (lf 15971274248200) (lf 32940337813) (lf 32940337813)) (node (lf 66974455) (lf 8388192490790920) (lf 66974455) (lf 66974455))) (node (node (lf 29031213192) (lf 5569595485728784) (lf 29031213192) (lf 29031213192)) (node (lf 50166443) (lf 17063668138014) (lf 50166443) (lf 50166443)) (node (lf 108187) (lf 15972888006676) (lf 108187) (lf 108187)) (node (lf 17347436095) (lf 7331290688813092) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 39654023) (lf 208177) (lf 39654023) (lf 39654023)) (node (lf 14103629349) (lf 17475181230104) (lf 14103629349) (lf 14103629349)) (node (lf 8036082504795268) (lf 24204830766) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61197991) (lf 28371355696) (lf 61197991) (lf 61197991))) (node (node (lf 27560059533) (lf 205711) (lf 27560059533) (lf 27560059533)) (node (lf 8468585999) (lf 25811237916) (lf 8468585999) (lf 8468585999)) (node (lf 14919441935) (lf 66158716) (lf 14919441935) (lf 14919441935)) (node (lf 34288291535) (lf 16795923703876) (lf 34288291535) (lf 34288291535))) (node (node (lf 47000211) (lf 26213924894) (lf 47000211) (lf 47000211)) (node (lf 15719492117) (lf 65073180) (lf 15719492117) (lf 15719492117)) (node (lf 114393) (lf 29967278092) (lf 114393) (lf 114393)) (node (lf 34559356649) (lf 8316449893414924) (lf 34559356649) (lf 34559356649))) (node (node (lf 5155429569463331854) (lf 11840994163728) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16793233949) (lf 11979762719784) (lf 16793233949) (lf 16793233949)) (node (lf 33880910028) (lf 15349719267364) (lf 33880910028) (lf 33880910028)) (node (lf 17347443297) (lf 8316453383075878) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 4758337233298133510) (lf 205117) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14107824649) (lf 7470652178059288) (lf 14107824649) (lf 14107824649)) (node (lf 10890807817) (lf 17340694577198) (lf 10890807817) (lf 10890807817)) (node (lf 31333388969) (lf 15971285258290) (lf 31333388969) (lf 31333388969))) (node (node (lf 21378702983) (lf 212349) (lf 21378702983) (lf 21378702983)) (node (lf 25681548943) (lf 44060700) (lf 25681548943) (lf 25681548943)) (node (lf 107089) (lf 65073248) (lf 107089) (lf 107089)) (node (lf 125557) (lf 16799551514734) (lf 125557) (lf 125557))) (node (node (lf 12389946041476) (lf 14044992935988) (lf 12389946041476) (lf 12389946041476)) (node (lf 16792832788628) (lf 17065557159966) (lf 16792832788628) (lf 16792832788628)) (node (lf 31765077) (lf 15347297571854) (lf 31765077) (lf 31765077)) (node (lf 129787) (lf 6625951826855956) (lf 129787) (lf 129787))) (node (node (lf 25442833) (lf 23123247120) (lf 25442833) (lf 25442833)) (node (lf 17062194735) (lf 7191378370007080) (lf 17062194735) (lf 17062194735)) (node (lf 54887) (lf 17622159654948) (lf 54887) (lf 54887)) (node (lf 207763) (lf 14318905096240) (lf 207763) (lf 207763)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7859e5a8479e093ffcd9e78c840e32383427908ffe79e8d2e4148596024a152115908e42586ea1b58fe63fc9e167949e4a42a919e43282aa18ea126195863208d87021c28bf613d9e223589e762588cbe071803a129505378c8ffe79e8d2e367840e1b8857a8589e0a79c815e25d8c5a400d05214c4fff1609e0a15f9e5a3679e3210383423ff86ea8479e15367de32790a0ce16a8d9e0339e113ffc582782857e7969e321038c8e0d0845600a809a785a11e367de32790859e83385ae1288cca79f43430d08d9d3a6d00246c4a8347d90750d0c67a103841278c9e4a2a09e523a684361589e5a1a886a67859e8237b854a15387861e7879a0d04e9b7948412792840e78c867a5189e16026845a3239e821e086a67964a831039e3219e8a82321856a1134a833ffa15a2a09e81367c67a3a68d9e321844e115857e0269e5a8579e15367c67a3a6a16279c887679e8ffe7a08c56367a15a2a09e3282a845601580920269e0a785815e25d945a83f853582ace9a3ff9e828568a8278c8d9e79e8c5619ea16279c8c1e85e9e0a15e9e5a1a386be3cb9e4a785a0aa823919e8598fe6423a15185ec15e25d905214d61630288c92115615b3ff9e8219e844a026a15a7854d9f3ff9e8279e867a7908d2634a8d2e79f9e322a0a0e61129e7200b80921579e0a26a860625d8d9d2a0c5622a04fff79e867a323844e115805602480a20269e0a79c9e163ff8d2e858502b32c8ec23454fff79e8c5a25d887635891a646b8ff23ff911a40a889e0b481a2057a1638589e313a6de4212b8e9a792a186794a17a8629e3284da15141fcff241f618f42891873049002461618b19e86861a29e1684f9e81861ce9a792867a8619e3283385067949e7619f86861a29e5a7859e820268c8e116857a15f9e0a79e815e3118d2e14d908e3f9919e358896225d8d4a79c6187794a17b19e867e1a1868a7969e167a0856284fc09a824cc8e1164a7f29f8a862bc893a034c87e03489e633188e13a6c67a790a13e785809a3a6a0921168c1e3218c8e8239e7a7a0a17a167a166157878605e9e6a16f9e1185ec4ae18c90aa3f9908e84e9e321e08a832a09e5984ecd2e14b4e9b7948e9a78ca13e78584ae19e9e4285ea08e37b9e821a99e5a15ea139860cd8a85fcd3a34f8b8d85ece9a78ca166854908e3f990aa12b863279061772269e7185ccd36374616778c9e4283385a61cb9e693a6e13e785856279684361e1879e1e6854a153a16637b8e9985bc63285ad07647d90a9859de5a19e83423a6de822a0c6a6794434382382be0269a7669e83422208b8e2a0830d0d0cc3e014849630f80523a683421d2613f84f946278c61631589e5a857c6a2794615b1ac9e51855d0aa18d614f3238dee116803219d613f84fa14e7946153850852e7828d2e1609e79853c43614984ae19e86a21ac9e5a7a0857a15f8dee7829e7a0578d2e14d908e3f990aa462919e852850679d8c463578d623c5896225d8e5a79c8e9e84388e633b614b12b9e428338631851cf523b08e5984fde521a886b2796a13e7a06143057852984fc4ae19e9e42323845a024a13b782877a0579e6a169852a84dd08e3f990aa18c613341ea12f47e909184ac02a00b84a2309855d849c2aa19250cf3fd90cd848c55e3539e7d847c3ae05787c214aa11b83f90f1845d1f6439611383f9019843c87a0288c9222f610b2988a6a79ca10721e80a232488c1840cb222a560fb7829e160eba0fa79c60ff47d908d83ede7a26a897658660f741e91fa431494710484d21c2894683cc01619449b700e855d26ac9b62d789a983bd15e40a60eb4769119839c0a23248451838c09207060df29a951979bc70a7945e474699e3f476906578dcc5e01c8429518de521a886867968782792545b406911206882d222754573fc918230453fb7849e7e05e8d4e1575053358908e47d919d367de0a784829609093f9365cd963068d9d286c40e02d85ce11b422f2ad905247a914d08ac22a00e822d284cdee1b58e61282ca0a284945a2809461282d4566748a0a6754a132868a126785e2f02c8ca211b5e277899e2e78f85d67915e2f16b85a679b5e277899e361709e2d836c51e1448c7a34460d72af8aba05d817e2e360d33328d363784d233489755833de2279085a278c4d235b88cde5e24d1f3488c16347491f17e9cc1242c91e2428af1730cd4e3755cbf7309cbe2bc60cb1eca0c73c48f0e30f60c30e2805182fc8d623684a9251cca211c493b2518ac224e4d4b21e8a8632288c5351cd4a3518b8d82ecb2e0dd60b72cb837933cd20244f4cef33c8bee33b60b32f588d22548a2627b60af3bf853e1f887ad377cf0a3ea4ddb3bf8f711e9cdde3098dd90dfcb320de436b0df8aca0da47a31e98b8a1e860ab34b8d5d829c3320e183d9828c61212a609f31c8d11826cd6e35e8c3d825cd7235f8c3d2cdc38e0f34a9f2938a9e2cd8a7505cde160d49e5105ac16a05c8b8d824cc1a0268459823c2be19d608b1018421) (ReplayFast.packedGroup 6 0x790834279f85ba62f50037909e520b784ae167900217d85fe7889e6a18ca16a4465003790856678282de10b834278482960909429003c59e44680b679a800e11b479f3218d8d1e6c3c6087400f32b860279f400b69d816e350900679c8c62157809211682de12b834269e800a3f99076430800e79286d21e7879a19887867859e6a3d9911a788850611e900279d80524638ea62208fea2e391ce2688e1e3c58d99446c59e102871211a846632b80b679f860678450030b784ae14185fa79d9e7e3a98c9e338400f1048dea400864d002da7605b8d424019e723188876024845a157859e00282de12b834269e90e644481d225889a22618ece2279e162988d8e1b48efe7928b8e0ae87920c09e6a0d287061db400b0b784ae0d08002002800e01d9e161ba86d27a09e4a7948c6237a865643090c63f98fea472907a4118e123a99e761419e221c28465411cf163635007024899e07450031c1870a79a85f27884fff0598f770959e113d9ca6229a9e723c9c87a26788c53b3c8763188a6a227499b02686de116498326689822e34d9f3f990c21944d6b47d90c1315d00641142df0b79e512fed7d24304a9b3d98b623dd42df0b79e5a3ff9e820d09a7669ea0aa7828c563218a9a2fc8bf62fe8c4a3189e7679ca0e6858856a78c8d9e057853242390963f98ff240690ca3659e161b49e4a35a8f261939e861c0870a3b39e21365de0a0579e5a79083ae019a0f92a6da7679083423ff9e82400809a78580a279c8a6a46c9e7682a9e0a0b79e5a0eb8876015979a3c58c563218a9a1309e2232f8d1a239889a4468ff243e87c12a6c09a0288a9a11095e12a6d7a23658bb22a651b302680a213d8ea65f3844246c57cf5f3a1025f550030b79e5a315a0aa7828342400856a78c8d9e103a1524238fe643ca15b0ea87c13b3ccbe1298d1603580da3b38ebe2bc60fb09a81955e6cc56321a0aa78282de7968ffe7a0834235a979a400845615a86d278c8d9e785840e05783ae01987ca43c90fa43f8fe63fc8ff642391d240985320688c0a2588e1a2988a6a79c98bb21e88c55e6e0aa78282de7968ffe7a0834201580a20269e7278588760eb8a6a1f290fa3fc911a474889a38788e63a78ea63479e7535acc5632182de3ff9e4a35a9002113809a1bd4d6b1048c560b79e5a0d0856a78c8d9e62e4c5782a9e0a0b79e5a3ff9e820d09e7a3158f2e83e979a856887a0288d6a858615f0368af135acd6a25888c68438a622c7a15e1b49e4a37a8e1a4748ff243e87c585ecf96374615f2989e823cb8c5669d9e162a483ae0198bb61f2960643e8ff240e91d20b8876a3874d6b0b79e5a3ff9e8279e8f2e82a9e0a0d08d6a846d1aa3fda11935acffe7a082de7969e7a3cb8c5635a615b0b79e5a3ff9e8279e8f2e315a0aa7829e7225da15a3fd91aa35a615b82a9e0a79e8ffe7a082de7968f2e0d0a11b43f83aa1f251d732c8d15447d11e46f91d583ee0aa0b79e5a8399002026a0f982ac2de7968ffe7a083420249002159858278c8d9e79e840e3cb98bb854986b84687c55f4d1f643c57af25881c55ead45a468579b0d09e4231e844679d84f65f45003790845231e9e7613d97a90b7cffe7a09e4269d90021b79e1679482de024857a114a0e631e9e7279d8a6a13d8ea646cd7a284097ad0b7d00279486c679286de7858ffe7a08342782806646ca0e679c88763188a6a414889e25882de25d9e7a3218d421f78d990b7de0a46ca0e679c8ffe7a08c6240086de785806621d8a6a0d086c67929e52414889e0aa8dea7909e32367979a3f9903642a91ca0b682de38581921da862d5e6d0021b19e4a104908e85050530aa8dea10491124478fe63fd90c240f91d6414865146cd0021b79e161b19e4a0aa8ffe7a08dea1048342158857e78c8d9e79e8d2e05785324258ff24328655414ce161d882d9400cffe7a083428589e7231890523219e7a46c9e0a26a897661a856278c8d9e40051b3024857a112500334b840e057897640050533ff9e828589e7231888761138456158857a15f80560269e323679e0a79e9e16103815e34b897629a8532227908e47d91113ffcc8e3ff905279686e2158844d414cffe414856a1599e0a46c98ba14f979962ec34279086ea1b59e167949e4a0eb806610482aa1f090f243d90fa3f98fea3fc90c242b903a84986321d682d55e6de0a79e83428589e7226a897662e566303384a1518d01e516d1fa42b51b31678ffe41485667828c8e15a834246c84561ba86d67859e5279283ae01984120aa87c243c90f643e8fe63fa8ff2430918e40ea12619582d61c0870a2fd8c021d687627888ce21278cbe79d51b37829e7a0d080a2110809a79c89aa78589760eb9661414cffe323834211384521ba86d601580927859e527929e0a0eb84121f0905243c859e3f9a12a4309e221c2a125414c4120aa87c243c90fa3f98ff2430903a84982d61c1875a79a979a204979d3ffcc8e0d09e321038d9e3ff844e11486ea1b88092)) (q (ReplayFast.packedGroup 6 0x3fd400f4418c022319e4a003802e002a0ce78882de12b9e421478c7a11686d21b186d67859e5a7a093ea4238fe642a90f246791ca18b823650291062fb8cae79f9426784824278281d62588e1a79e8f2e3594e1b0d08d363d9904638654270d0816678293fb0eb87c1441c8c6792802e00382de1478c7a11686c600284ae4fa908e3f9901a1b49e164419e224fe9e31502c02e00382de1478c7a11693ea4238fe640688c679286c61b49e16441800a7889e3212b8bfe4feca1a784816636553eb055800a8339e32460c40e14a51072319e4a003815600b800a8339e32103834241d907a3f98fea40691ca42485322fc8c0a3498d2e79e8c8611686d21b186d67859e824118d963d98e19231c156002a0ce78c840e231907a3fa909214a48c70558ffe002a0ce2314fff002a0ce7889e3210382de12b83422ff8c0214c90924258fea3fc9e5241e90ca441400f002a0ce7889e3210382de12b83420039e4a00690924258fea3fc907a4328ffe3009e52441c70a83c84653ffc00a833800e792801a4248fea41e88c77889e3210382de12b9e6e11a421748391dd006c00a78c840e854400f055800a8339e2278c840e0b784ae4fa82160039e7a1658d2e0598532784909641f8a19003c2164fa82de10b84360038156012804600b800a8339e2278c840e12b9a7669e8ffe11a846e28687020069e1219d817e05d8f0e1eb8c323798dee2e3852a1859e824259e7e3fc8d324608c123189e7226088c62ed8d893ffc00a78c840e202d07a3fa909285442170038156002a0ce7889e3210382de12b9e422ff8c9a32b853279f908e4248fe63fa9e5242a910618b8ffe79e858234d9e0a0909e1208586163739e6a3de87122024fff0b784ae002a0ce78c840e0558bfe14c908e3f990aa79093ea18b8d5a3ff85954fac2de055800a8339e3210384ae790857a15f9e0a79e8d2e14c908e3f990aa473c26a18b400f79482de003842e055800a8339e2278c840e12b83424739e4a1c298b24fa9e5a15f9e7a34b853242490963fa8ff241e90ca11a8466300a0f14fac7ba62d880e1e851cf0b7800e10b800a83383424fa93fa62d9e5a0b7842e10d8156011802e002a0ce7889e3210384ae0d09a7669e839614a908e4248fe63fa90f241e91ce11a8a1a1c09e1219d816605f8c323c39e0a1658b8e8478d8a7858bb20c353fb0b78156002a0ce7889e3210384ae15f9e7a34b85324248fea41e846a1c4877a79a53eb0b7800e10b8436002a0ce78883423268cae79f93ea79687d262d53f705c876d4fac00a0d087ba4fa98b54fcc82637453eb01280460e5a0c61eb880e4bfc81a19d911b30c8dd1003c156012800a8339e2278c840e0b78342612843e14a908e4258fe63fc90f2432800e3008c9a32b9e7e79491b279286c61b586667969e8230f8d361f18ff73cb9e79003c1560029e32103a0ce14a90923fa907a0d0984a78882de12b846a2869e120599006785800e79686c63fd50071b48ff779b9e49003de0a0029e321038342847400b3fd9e420029e6a0039e2217c900600e816e05e9e0a0a59e1209093ea4fd85c679f8cca20384a9401c00a79a800e78885f23fd9e421578d4e79f987e616880e17195e2784400f0029e6a794800e1c28786792400f0029e6a3fd9e42003816e05e9e0a0a59e1209085b64fa93f620793f1003c40a0029e6a79482de12b9e42401859e17f9e1285b800d401c00a79a8ff6790855e3539e7e16e9852203984d002cff679482de12b9e424bf8fe641d800a788840a16c8712446846a1198cae02d93f9002c00a401816e05e9429401cff60b79e4261e900611d9425401d85a11d9879002c2de1419e761fd900610f8ff679487021c19e4a1b186d67969e823a9940a578942a0029e7a3cb987e62998aa3f58861578c5f6033855e30984a950ade0a3fd9e4278482960909401502d0061b19e5a1b49e16790815605b817a5029e0a78490ae09080660eb8fea4078195509c5c284852ff42a92fe502c2de12b9e4205b817a7829e1216f93ef090862d4bfd0aa0b784ae79092fe3539e7e4f0c5c218c52ff42a82de3fd84ae790855e1678631473cf160d087d61f19e5946ade0a0d09e42784829609093ed401cff6400c34261c4ff715290027908562796856678282de10b84ae0d08ff67848296090940a190942216f90ae79a8fea43d881650987c20f993c13fdd0023fd9e2203383420b7842e790856215a843610c85664bf91aa64b9e7e62f85c279a881640151ab0338cca353a0a246a8c3e19b91cd4bfde0a79e887a79c89aa25d92fd473cc3a3c380520e487a946ac0ce332a0a220d90070a8821d3fdd0027909e521589e5a15a9e7a0b7842e0d0845e147900635391ce16c9e6a1e19e4a4ba9e863ca87c643c90fe3f98ff643091aa46c8bf63028d5d4baccb285e51cf79482de10d842e400845e14790063538cb20d092ea62d8c3e4739e4a1c298b22038e8e1cf51cf1e1866e79a871262c51b3102870a1935007) (ReplayFast.packedGroup 6 0x7842e10d800e1419e767949e3210384ae0d0885a15f85827969e0a057853642390963f98ff243990f243287721f1864e3a78ea63c58de63969e81216c2de0038d961208486002a16678c9e4216a9e121699e6a007842e10c84360d0880e4be885a15e81663dda0c9216cd960029e3279085a679a880e0b7800e1419e7679e8c46007842e10384ae0d09e0a0578536596908e3f990aa46786420648d61007c00e0029e320d09e420078d2e34c9e7a79f8c86332885a116802a02491aa184a0a261285a679a880e619485b0078bfe0029e32790885a1698d9679a87028599e4a33a8ffd216c00e0029e320078d3279f8bfe794885a79686c67928cea1c19e6a1839859216c2de12b9e4218c800a78c801e34b9e7a3218d260d090ae3fa90f641187c5007c00e00788c6796401f400801e3008bee0b7800e1419e76794800a78c840e12b83421b186de1b89e4a7859e820aa8ea62168d961c086524308fe646291ca4018ced216c2de0039e521419e761b89e823a986c6792801e3279e7e3679e6a183985e386885a6144e1b3b58ac63b94d9f0b79e520029e3210384ae0d0870614b8772845908d007c00a78c9e423869e5a3679e6a16990c61b1801e79250c70b7800e7949e423679e6a0029e32169850679d840e12b834261284766188706792a14e7a0852e5838ea64238fe642a90e618b83f61dd4d9f3869e5a1de9e4a4318d961c0900233ac00a78c840e0d086de1b89e167a082aa37a8d9e33a50c73869e5a1de9e4a0d09872007c2de003850679d800a78c840e1b786e27859e8237a8c4a33a8fe6423917a14c801e3044ceb0b7800e794850679d8ea631284ae0d0918a4728cea401ce16239a109386c00e231c8c64019e6a1cb8d96386501f4769191365c00e0029e323659e41401c00a78c9e421698e19231c8c679087ba0029e3238685a63ff9e69386c2de790800a78c840e12b8e193ffc2de10f843a003800a78c9e4216785ae16a9e7e7848cca03384aa20392d68328ff70e58f770e48051231de4200387ba0029e320d0986623187a220388123659849231de420b7800a78c840e12b88c679a85a6386e13614b48c7003800a78c834279088c61cb8d9716b85aa79f9e12202ccca033a0a1070c40e847417302a8051003c00a8339e2278c840e0b784ae0d09e5205c800e792870a11a907a3fa909243191b2302852d003c172794800a8339e2278c840e0b784ae0039e6a1c4846a41e8fea424a1520b784ae0029e321039e228338172794800e79a871211a907a3fa909241d8fe643c851e31e834207086c6796852e84e87c6349904679e41c30b784ae7949e220039e6a1c4800a78c840e833817211a907a3fa90921478c7a11680928509e09003c80a05c800e002a0ce7889e320b784ae0d09e421de9e5a231843a1b486d67859e820709e7a34b8f2e3dd8fe642a90f218b8e1a1f248c72319865070da7a0b7851e31e81c232c8d362028d8e3ff8d922ee877a3658ff63da4fff2e08ef63e68c3e3748dce21f861627b4ff71478cb23e592ea3f58dce185a0b28364d9720282de14781c231e8d360d08cb261992d61998c3d070c80a05c82de003800a8339e2278c84ae0d09e4279f8d321de8f763f9901a42a862e08d8d960709865365de7e790800a83382de20284ae78c9e2205c8d323dd8fe642a862e08d901a0d0877a00388c6070c43a1b49e160708d953ddc40e41d908e11b801214c48c72049849202c172002a0ce7889e3210382de12b880a79f8d32231846e00485324238fe642a800a85282dd231c2de12ba16e790480b0b78172002a0ce7889e3210384ae23187022028469231c00a8339e3210388c68544c0747e901d231c2de1478cb210b8172003800a8339e2278c84ae0d09e4242390923f98fea42a907a2869e1218b82363014173002a0ce05c801a4238fe642a9e5278888c61c49e6a1c29e4a1c082de05c842e32b9e7e326800e002a0ce12b8342790862e08d8f76301c61662d92fe00f881608748c70b78172788800a8339e3210384ae23180122028465231c2de05c842e10c9e223268c062ff8bee794800e002a0ce78c840e12b83423ff8532792908e4248fe63fa90e6444907a119800202a88c61dc876e7858e9e0d282be0c2a0da0148a62239887a85d48c70b1800a8339e3210382de12b8bfe14c908e3f990e679483424fd41737888cae79f8c9a3018bfe2fb82de1478c7a794800a8339e3210384ae0d081720158092028809a10e9e0a46a9e72785984a05786163ff853279a9e4a42387123f990e644487723a7a0da239889a2988a6a2849e8105ccbfe002a0ce78c840e14b9e5223182de1478c7a1169e22002a0ce78c840e12b834242390923f98fea439907a1db84660048ffe79286d205c48c70b7851e31e845a7888cae79f8c022ff8bee794800a833870a4019e4a78586c61b59e5a2319e813d9cbba3da4e1b08d83ae0709e09231c00a78c840e0d0a11e14b9e0a4238fe643c91ca1f18e1a))) (q (q (ReplayFast.packedGroup 6 0x44550f747e90f5418d1fa418515f47e91a12add1ea2ad515b47a91e53fbd2023fb510b44291c1455d10a4665127442912540cd15e40c5013457901143bd1be43b503f46f903d454d1f646d4c1345f8c112d4d1562d4514f4568b513fbd1522d44ab74538ab5009cfee00961e332884731028471851cc7285161df0c983cd3e3cbce3e351ef2f691ed861cb328614ecf01d8ecd14cc40e14c4a133238a11247ccca2474ddf2f68ddd22dc87a22d48c321e88c137eca5a37e42c329782c12a3ca522a34a972948a95257c88225748bb21e88b922fc87a22f49ef2f589ed238c87e23849f32f589f127acbd627a49f72f589f527ecbd627e4fb32f68fb13e8cbda3e84fab2f68fa9876c32e0df43d72f783d50f2cbde0f243cf2f783cd3e9cbda3e94faf2f68fad79ec83679e611f3bca11d516c826516584f3a2984d829cbde82961d70c8836d0f6cbde0f661d32358af1873c8d228b8941872c95226b61c70e28051870c20a0e3883e0f4cbde0f461bf01f813d47bce9247b61bb2bb837186dcbd62348af186cc6b21b09f6986bc3720de82ea828438b2f7838986ac9122bc51433839141869c132868c32682d51432938bae1ef9141867cc7a34651433cf82d245060ab2c68e0283ca0aa3ac619b07c81fe01460f32c68bae83c61972ba8941624d5220b398913becefa3bd8c3d443cc3e38d8e7a3b4504b4439049483ceb6477920b4838bce4828f85432d1da43261933a1a18b38f8ed9861ce863b8617b38f8e19439c75e39c8eb5394cb263944a8b2f7884e4394a7306e805122aca4e29c48a32a288a222a8d9161ecb2261e61773b88cba2bc61673f2913339f8ed93fec0264578ff9394ce5244c615331b8c3d2a4ca522ed8a9143fcbda43f512b4839129853ccb2373614b3bf87de57661431ffa11561eca5261e613b2938afe0b48e0a2ea8a75228ca5222861232b28aee3b6611f2f68fca39f8fa5464c8462f6919161ece3a61e5e432f791912cdcbde2cd51332948bb679050df0c98bde0f2837a0dc81f2436c2e682850a744390a53e4cbce43790da45d91ea44c92162738b4a3e461171188725842e0aa3ab60f329382ce83c5e7b2f7833e0e383d91cfc9522e3473b1ce8aee1cf545b3a59e79424d092516862d79ecbda3f39e79840ca4e83cce0229d50ff20e90fd833c13282d60ab33c91e1828c11e04180514bfcbde4bf5e873bb93f57a0c07e07250d736d9e7d085c216435514b483914a2ad5e7f3a28e9230f4a932c98a91471d21a44bd1c644b5e7b3bc8fa579dce522ed8f6979cc7ea21c5e6f20687d621a5e6b2bf8bae2938e023cf83a629d5e530c998b1792cbde2118b35790c2fa2a45e3319686f5788ca5a2e35e1732f8d19784c16a0145e0b3a18ed969ecc7a11358b32f798b162fcade2bb98b32058b3561ecbb62a45873084a0b1416d10e416586747a90d9618ce8239e8c3d474d1da474585b2f688323e98b8a0f358533c18f0230f584f2968f0237e584b176a0095f5cbda3c288463ec57d32948bb22a457cf2948a91228c8a22a257a728a895226957a32948a8945cd17645c415334d9075053c14e00a81515e7ccb25e6cc6e34656cb36d8dc230f560f38a8e4630f55db19687a953bcb320dc53eb2f788220cf83cd472cb32472438b0e281f20f250e344390e14bad3ea576513f4ba913d502cd4215753eb5e9940a4fa542b45894274839209502d7a650288165e7540b2f7919253b83fa57653f72f38e762008f85155c55630f520733d8cd547fd20247f5143481914229d53eb0f996c9450d1ea45052ff20d833e2cd52fb47f92eb48092114b5cf0a39f8bda3f4881a3e951ef32c8fa1472c32e0dc4e373888e3630f505745d905546ad17245d91ed464c3262cd517b39f91233928b223b6442301e8421334ccd23338af1441cd4e37450ff3c290e73a58fa5006ccd200650c730990c303084a1423cc6e345507731b8d91419d45a4184d9f1c48cae3674ff332f8ff1411d0ae18c50073a98ce1400ccca37441d731f8f69073c1ce00b81d53ffcb2a2bc49b73328d4e26d84a93fcc0ce12a4feb41991da43ea15914ccd32176816214c4fe702d85ce1018fe611b8bee2ff841e3658ed53f9c40641d907a47d91fa41790921078bf23b54f7746f90fd3b9ccb23744ed705885ce14c4d9f10184b61788469227c87625d889d365e0fe4174d5f00a821d352d15e4484ceb0ea8195268c9862688b8d29fc8da014489b21d8a6a226434316a81620d048c70eb8529216c2be0c347731018c661ae841d1cdcd2a357452b0568242065434310185290b7cb1e2bc401f0278a860c3401b03684a5003c09e352400b79082de00284ae84d800a006801d002c00a365a166792800e78c9e421699e6a1cd87321c085aa78485ae79f82de007842e10d850679d9e5210384ae0d09a7669e885a3028d2e1939e7a430857e1608fe67969e0a43990f21dc87c61f08e9e3a98f160eb9e827858a7e39a485b0028d968599e4a1c082de) (ReplayFast.packedGroup 6 0x3e88fa6332860e1cc84a98dfcdee19d59e301f82828df59d367599d228399e18f9d62e0fe9529675ca0628599d58f8cd3636263b702f83628ed63df2c88bb638e97a187acfba87a63db2488c7602288c18f5cc6e31f8ed18f4cb062838bc50aec2ba05d80518f3cb062e68bc55dfc0ce8dc56b3486921e44b91722718aa22f155cf2c9811e0bd836d564cdea46c48bf0228c7624888bd53acd42321856a36441d3159809207454e357583fa53a54df0fe94dd52dd4b65df95925ac54b752d95ce0fe94e18f2cbb62ee98b98f1c8e634463c323e99d1357cd5e07162d3353a2d18efcbba35e8f6d8eed61261d83fa54463b702081498ecc02a00f83018ebc4be1329f598eac04279f63a7021a3a332184518e7c4a6010a0958e6c5fa127444f323844d46ae2da3454eb746a8eb552dc3e60fb94b5804c3e659c5f67011830d7d8d85658283fa5435f173f3886d7c4d7a20c35ef77c49f167d986b27bd5f171ab86aa7c55f138049f121b09f618e5cc861136393023830d8e3c03679f5ec302780513a8dec23a89eb98e2cb962f1638720ca1998e0c0968dfc166071637b02680a22a3637730b8c3637552830fe92818dcc4aa3a48cca3ec636f048851a02482a18dad7a25f3809e0bf63672d88b661eb636333484a98d7c08e0258a8d866c332866635b3be8f6d8d5cc6e146619b866a0c30cc83d60f4833a8306083369a081080de7e3eb41f707d82020146353048810a014631f024a31d8d3c16608950d76148fab3e990d63ea634b339965f455907123ac8ea59763471f5881621a5f3b0e383d14decaca2ba893d081c8de08189ed0f3c3f24de43330e183320f3472337887fe3699f391a3c68e1c862af8ab889579bc38679b63430cc98b1564c3de564633f314a1418cecce603da33740491958cccf0a62f8fa578dc6423179e3642c632f2778a3d82ac94e273542b0fe946547cde7e3e951e314f87a1477c39219d514b08283d1410c07e8894eb339ca0a92a7cc323644a7b78f902123dc2b60d148ef29388ee44e914633c914a31591e20d788f63ac48f302798b923bca4e2a78a7a23c835e4108c5645291f223b48f323c890245291de3ac49273e3942a2f1490f249890e2bc632b32e8cb62bc63238c889ed8c9cb9229d632318589e98b6cc728b643130c48bc58c7cc8616084598c6c20e0f263172e4a1098c4c88a22a4eaf3ab91ab46a8bc58c3ce6e39c99658c2c16216a91818c1c256190630315d94098bfc8128bec53e1eb50e343892218bdce0a381958584be12e42b62f304e832e82d62ef83f8539482c7d68b7431348291610c1c31200c83055bcc7625bc62eb32f84a98b9c81e21855e305e95e18b8c9ee73062df20388618b6cc6e2a662d73bb91411e7cd421e762d305b855d8b3c8822e348ef23b8eb18b2ccb261462c732c8c7230f614b0e3a149342c0921164cff33f8d0a30f62c331fa2bf34d8c3d8acce9636fa2b18aec61237562b73438ee18acc8266148fa58abd12641c4db336f8db230f62ab32088bd238c8e22bc62a738382d21ef9f318a8c31e7a18e762ad92158a7cc2a396629b3c28fb18a5c8d227a62930e291b58a3c606730628b04c83698a1ce7a37e628302588b989fcc8a230627b23391f587bcb922bd8a16222a1ed89dc2a20a781ae89cc206014626f2308c8226b50e733790e589ace7e3b8626704b8369898cfca3bca25f39f8fa1896c12e0de466f19b8df9895ce7687962533418c3d893cc9262e624b2bb837945bd12e45b62472348a3d890cd36364623f030851588ec84e0f3610b8428a7588dc09622f62332e089b188bc0e224f622b3438d0622f622702e8141888c846887cf0a3e9621b24fa2172b98ee1197ce8e1978df9884cb4a3e0416b05a81c9883cd2a3118ce6358a20b457918d881cd46278895d880c8d227b61ff3be8f6987ec8ce2724c133388c1246361cf04d8b2a343a1cd87dc9d24718f8987cc85284761ef22a8cf24598bc587ace6e879ceee2f461b30e383c986bcc8a22f4e6b25489e9397ce6a3078e5d850e08a849d0661905e6f0cc82c178dde3e8225e2f3bc8fa9480c0a2324845947ecef23e851f725389c547ac09e22f51e725489ed476c02640851c3234893146fc0820228a8d031c0c62bc48b322c97a146dcb2686b48a329488a1414c68a41451a339da141466c5a607046bf1afa1b145fcfce79b442331a84211cdcc461cd4ed71028ed5227cc5a2275177104a1253e1c4d678b4beb1019e35119c40a11946531048651193c41219346571048655192c412192446f102846d11ac40a11a4537103853514bc40e14b453b1038539225c8762254a7b2938a79107c406107442b1018429272cbca2724a772938a7529bca4e29b4bc72f18be92f4cbce3e143bf2f483bd3e2cbce3e24f832f38f81275cbca27549d32f289d1271cbca27149cf2f289cd109c406109441b1018419453d1764534027476802540ed1da40e500f476900d43ad1da43a4c1347e8c11445d1fa)) (q (ReplayFast.packedGroup 6 0x6a29b8677d9db6161ca868f6456f78f841d078d2766ab81e216193da6fb97c615b58376ff8bda607d9c266f8fbe66a57c732c8bd62f68d3637357b741f846d595c35a03b53db4f6859e6ea9ba634ca13614b53db1f69ba62f58bde6ea858e28e9bee34c85ae4f6822a6bb8162902825a6f5899628f53db16b8d322f58bde08d81aa902862e004816242c9aee41f82320339b9e454ccae11b4a3b2f58bda1e9458749d9bde0789ba66ab858628e91521f996566e98bde2f5822a6bb81622f693da1459baa163a0d209585aa6fb8d3290253db2f78bd608a9aee6ea825616a93d9595cae22af81be833837a0dc9baa04b82820a382fa6bb9bd68a085aa6f388fa5ed515345487da5b951532dc8b6e2f68bde21587da1eb4a3b28e87da4ee9ba62f58bda6ea858e1458522595a0d208d82826fb9aee34c85ae058a40928edba62f58bda2f787e64ee85161489baa163a0d20309bee34c85ae18c90aa83f853214e9aee0558231161d2760789aae4549be628e858690f4a3b49d9aae0788a3a6e956572f791ba595825609c9aee02e9a3d28edbaa1679bde5fb8516148847a28e965608d828218b9aee42a816283f9181595cbde2f591ba0959aee059822146ed3864f183de4e94a3b01f9baa2b88abe04b813a0dc82e60be8a3a06c93220144a3b01f8bd66788a3a22e9aee6f59bce09588fa50d5153356856f15b87da6ef456f1ee858d078d2766ab867a15b85766ef9be66ea81e2454854646e85766f79baa151859e15b9be618c90b24078c466ef8b6e2d596563388e9e5f19bfe3db8f2a604cfc268057c718c90ae43d8bda3f696eb3c587c5595cbd62f68c9a3278dce6fb51bb167867a46e9b9e17e85f26fb9bc63df86326ff90ae43d87c62f68f163cb9bf63b08fd946ec59e2f58bda46e9aee595a14e6fb565732b965546ec59e05b8bd62f786066fb8cae18c90b241f846e02a80b2088828268f51536ea816e2f58bde45497ba6fb91ba6e785ba32b96566bb822a08c823602aa3f5595c0b685b846d46ed7ba6fb9baa2f7a42e6bb85c690ea42e6bb850a5ee9bee6ea85c66ed9a3e2b88abe0de835a54d51536ea85766f99bde46ea42e6bb8daa6fb8d2a1718c9e59596ea08d863642a915236b89be6f5828e14856eb6f79bee3279baa1719be634a94163118bd60969bd618c90b242b901e4578ce635888e62588a39595dbaa6fb85c69114dab2f58bda36a51bb2f58ae22f78abe46e9aee08a8282146837a4ee51bb6e79bde6ea83bb095a3fd078d2766ab9baa15d9be605b8bd62f683ba5ba91ba90b9aee5959bde0789bee36acd4e3328de1078cbd62f68bde34a85c6327972263c8daa0789152855565790b9aee6ea8bda2f797ba6fb85c65c899020f9965546edbaa6e785165ee9bee34a85ba46e57bb2f58bda3538cb237856eb2f58bda2f796ea60d981e5f181ea6bb822a06f82866048a066f543bb49d9aae15d83ba2f68bde5e443bb1679baa6f99aae05b83ba5ee9bed46ecbd62f791b90eec60218183b95eecbd62f78d2a5ee9b9e46eccae36a91ba454907e42a846e18d80aa02d82360889aed5eec5f217d83bb6f183ba6bb56e72dc8b6e19687b1530cbd62f796ce07897b94b3c0ba088527710b93ba530842e2db8ae22f78b562af92ce1ee83721ba92766ae9ade15a9ad63dc8f2e58198320f996e5540dc5e53cc5666af52cf2b88abe4b38371530c42e2b88abe53c92ce4f8c3724eed3ba4f8a44a57e53bb2f793ba56b52cf1b79aca49dd27610b92ce4ee93e30f795014eecbde5b783fa53052cf10b8ae22f78abe0de82e64b392a65b783fe6b993b94b3c3e60f892ce6b993e149dc42e2b88bde2af95fa56b92760fb83f2525939a0de82e66b9c1aa82855030f9950153cc52610b8b722db8ae22f78abe1ee9ae691085ae1ec97ee1b4a2fe0dc96ce57783de53c644f57e95ae912c3ee52564472f7a43b5b3a43a5ef5ae71499ae6910c7ba10b8b722db8ae22af87b21b483726d69cae0e99b930d494956b9c52610b97ee6e48236095a44616087ba10b8bd62dc8b6e2f7a2fe1ec822a1b486d66b95b93149864242b90f6910a44616087ba19e8b722db87b21f087c61b486d60e99b923cb9b856b9cb6e2d587ba3dc9b326b99b3e0e98f2e581644710b97ee1ee9ada6a98bd62f6885e18587a5910d0aa83fa3095fbcbde57ad7ee5b583e657a643f2dc8b6e8bf643b0f995dd90dccca598643301a841990bcbd62f7817a03382311c7c71e74e9cae1389bb57e2cb323b84ab31a886aa7e2471f1c79cca13a9ba91c7c4da13d9bdd1c6c71e2ac871990acb2a2cc8149909c36223d642305e85f6157641f017a089906c0da03389ed791cc5e9049e463586417057a40d8aecd3633289de8ae641301aa089903cd3216ba40b18da12e14e63ff02da3fd901c606157640318d946206663ff328a3fb16da3f718da16a11b63f32fb8bfe358501744990158fbc15e1688539452c82a45263eb3f5a189272c8ce28389c91cccaee) (ReplayFast.packedGroup 6 0x4f6867a2f58bda4e894d21e98ce95b6c2421904ceb0569bee7369d7e01aa432090906e83b8ce9534cbd62f698425f08da660653a36bb9b02411e43241890ae5b4419f4f687da001818e19e842e166858a41193a2067a43241890ae5349b025b4c26a19054d3067a43241ba0ee01a94d25b4852a17196d70ea9d7d5b4c19e55de43241a8f768569cb5534c15a067a43241890ae41ba0ee01a93ee72d83aa08f8195067dbaa6fb9aee171819d4e8d2a605e8806144419f6ea93ee42b8c060909bbe0ea819e4e841e708e80ae03b41df2f58bde07981de5b653db1f6a43e4f6419f056824214a819e015805a01b896268f9bce04da2a9517cec23954fe73f9945d411d7c66594fe73f985c24114fe73f99cb9517db3a76885be73653e32c199714f6cae22af97ee4f693e259f83ee0fc94a289693a54f8cae22af83e60f883de510a25a55753db2b88bde2af95be5d283fa0ff94ce89693c54f2ca7a06552cf2b88abe4f852b7128804230f52a717da42d49dc0b2454504716785ea1789b0290b9c0d3f9c59e17185ba6c7a42e709456f1c1864d0d0c71211a40071f68005078d06242b8635003c3fe5d24007078800e001834219e805e106906242b8bd62f68bde4a9859e15b8236093822a1e99b39161c0b211c456f003834219e81e2017a1261064343001800e078927619e8bd62f78586163858a0d0859e15b81663c7823269380ce1689a4515bc59e2f58bda15ba0d21dc9afe1689af51dcc5aa16d9c0515bdc9216a9b390d0c7727249a923c79b3a058834208d862e90290b22fc856d0d0cf1e6ce8fe6711807e4119dde314841e0d0905d411c0c2142814624a9dca09693e53c7cbd62f78f1d1dccbd62f797c64119c866a087723c79b291dcd7c63f9877270d434383f83413c7c1663c75047314841e23cd062411477334d8bd62f68cca3734587001800e078867a16185766b69a2a5f19ad2314841e4178a821dc88f26ac85fa36a48f32f58bde328846e02a80b66a9817a18182311dccbd62f68bde167a0d26ac85b66a9817a1dc4587001800e078927619e859a05b858641890ae18c859e23c9a92201a3066ce48f31678a39201cbd62f7877302e8231161c41e1dc8c5e75d400700381e219e858600188f215d92b64b386311dcc406108841a107877201c8c5231788054b3c16e19e859e16e85c64b39a326cc807e3178d2a190841e08d90723a697ae35852cf2f58bde08aa42e0a09a454adc57619e80062f58bde4ad859e17192ce08a823619052cf017841a41c8e9a2f59b323178d2a1908d6208d92ce2588a3d4b3cbd62f7823609e822a6c952b719e800618c52a709c863523cc67a078800e23c8585453cd3214e48f300188f13c7c2824b348f323c8631310cc52327a34a10749c33278ce523ccbd62f7859e16b85ba1719c066bf80ce0598231001c40642c90aa78fa0fe108841a107800601780723108bf23148c66317880615d88f216b853923cdc7a6d49c9a2678a8623c48074f69dd5161c00e078867a16188061074587161841a201d06242b86321678805161cc666b78c526b48c6a6b3805e01c9a2a1619aa9201cbd62f7863219085c608d822a6a9470f02d85e6454439b2f68bde5b98855003c806078927619e8bd62f79abe72d9cba0e6858e717800e4178a8283f870e28e9cda14c9b02059823203380aa70385d2454470f1c39cda18386167038fe66c0470f1678d3214c853a6c080121829152703439b2019cba6af81e249d867a15d9cd2317841e4178a820e6859e17f85f21809b027039cda02d91510e6c67a7348c5e107906a3dd905e35a9cba0e689c272d867a1f087c63cb9cde1c383a66d686da729880e0239cae05b8ae22f78abe3c796d24ee92a61c2837a0b99c0e3cdc0c20144f1f72b8bda2f78f1e3cd9c0e145870a5ee97463699cd93cdcbda2f78daa7368da65e44f1f2f58ae22f78abe5d983fa0ff94d289693c92f0c65600891851c3cbda2f796d64ad870e21549c30e6867a7348c5e107906a3dd90ee72e9cb627087861f09ca619e8bd62b88abe0f783e272b876e1c29c0e90b9b0207a9576605a25a51749c372d867a63c470f1c09aad0e6c67a7348c5e107906a3dd9cba6889cb62f08bda2f7970a1e187c21f19ca63cd8f1e3ca9cae0e6870a1c39c0e90b8daa6c09cda5c489c2453921e2f497220f999015c4cbd62f797120f998e95c2c67a7348c5e107905e35a9cba2f7973a5c292aa5b39aaf05b867a2b78ae21e19ca61d186ee192848202382a6014573b19e9cd2317841e41a90ee72b876e0f7970f0fb9649201c1e249d867a2dc8b6e1fd87ae1ea853e1969abe72d85767348c5e107906a3dd88065c3885e630570f72d867a2f6970e20098f2640570f1fd8bde217970d201c80672b8712703a42e36a9b0217a9cd9201c67a2f58bda2f788065b4973a5d18da673697ba659cdaa14548072f6880665998f30f987c1003c4062b68ade2b88abe108841a1dc9cbe01c9cde267800e6d653db)))) (q (q (q (ReplayFast.packedGroup 6 0x159856a1528f7206783aa19293b64a790da0de44972b88bde2af84960dc83a61da47c70fb94b10a9c2a657685320018daa3ca8fde1ba84962b88abe1f14fdf2f781de5768b722db8b563f787b215a8f7263f971e0f996513f7c00614c95da0a98daa3ca8ae22af86d212587c70dc83a61f14dab12b849e1268cbe0308fdd0e6c4ae17185aa0e68daa3329c6a12884f20309a4d0e6c4ae752839a13c95ad0a9c2a64eec80e21747c72f794a6527476b57294b20fb96ad192cbde52e95d20fb96b5125db661309b490e6ddde13d9d490a9d5f21c095da111844214c81de00184ae19e8f2a1da839a1e1854a1538daa1f190fa43282a612592b637993ba1938e3254b9d0d0a9c4ae1288c2e32f80520a9864a73a84f674055f32b78ae21d287461e18399576d576001552f2f58bda63899ce3699999540ccca12754d324a829114cdcb653481de001867a6c0957657c9cda54b9cca14c9c5e540856a5769cd154bd5f2736800655d94d26c0952e07784ae19e8cbe12880c26958532540815a016823a0ea87ca065a0ee440453361a853157cd52e00184ae36a8cca5b9849d576e11a1cd55af5309a9154bd4d20019b0272b9c0e1349cca54b85e61739cda5ee9c5d54bd52e28e9cd954bd4d26c0800655d81de19e986a14c9c5e540856a54b9b5a0eb964d54bdc0e72b8b6e2b78ae22d586d21ba9ca61d18f721c298c9534c1de001867a0769cb672b8fe670384ce6958f1e2019abe055817a0ea9c5e28e87ca73690f234c85d28bb41df0018bd62f681de54b87a65349b027368fe67039cae1339a563c788066af817a0ea9c5e174964d534cbd62f687a607780063f994d256b95da13085ba75255db7119c1a16b84f27019a4605e880556bd4d200181de54b8fe65769c1a13c9a463c795ae6ac55db13084c66988f1e6b095af0ea964d534c0060778fe6534552f3ca800553cc0ce12654d36bd84c26c353bb2db8ade4a9c66637e4fe712b92a63f99b014a9c4ae4a993ba6ca8cbe12880c26c384f268c53bb13d9b0d4a9c4ae3f9d2a603396e61264fdf3f793ba6a04fdf13e84f274e45df6438fbe63d41df0778b722db87ae07781da3f78fe636a85de70985be70345df17785b672e4fdf077876a00181de55d856a5348fde53c8b722db95ae7479d423cb952e75455af2dc8b6e1309c225c4952f1b587a953cc00655d856a72d9cae53c9c0e73487123cb963673783ae1ba9b59534d57612b8b722db94d2127849a1ea8cbe03086d65b593ba72b84fe69553bb13d84fa6984fdf12b9cba74984c213c84f64ee9c251dccfba63e476b2dc8b6e57641eb6ef9cb612c9c21077c7720e68bde2f688561968f160018ade2b88abe1d18daa07a95f21bb83721bd81de3f794d256b8ec213d9dde1da85c654b55f32f78bda215865a2b88ade1d1839a153800655d8f1600184ae2db8ade2f68abe11181de1ba8fde197970a3b741eb1dc839a2f78bda215865a2b88ade1d18daa752800607a95f255d41eb74781ea1719cad1dcc00655d87727479cae5b39c1a57c81ea17185aa7528daa71a55f357c9d1d5b3c77272b9d1e001957616d81ea57cc6d21ba95f27548f2e75041eb2b88bde2af9b660dc83a607a94a75c395b51dcc0065b384c21dc94d2708477300196ce13d84f2130957612b8ae22af87721ba83725c8880e4ee41eb07a949d1dacbde1da835252d8ec26df41eb2f58bde52981ea52457236d28a3a0d483a671185c6527477300196ce13d84f2130957611184ae2b88abe5c886d20dc973a5c49b4a15a83520e98772527573b1cb93b95c8cb6e2b78dfa57c96d65c4970a4319a8a3cb9a995c4dc3e3cb9c4d5c2ccbe4ad56d77758f2e77955f32dc8b6e57c56cf00195762dc8b6e72d95ae1b486ea7378f2e73495f315a87b156bcbd62b88bde2af83726d683520e994a652481ea52755771c795f256b957672b55f31c784ae6ea9bb613084f26e794c268f55af12b84b213684de70694c2698557712d84e612b871e70394c269553bb127849a32f80c26a052cf03084993cadd1e72d94d21309c2133ae12e18e41df001856a4ee81de5348cea4b384ae13c84f655d80c21288cbe7758f2a77a55776a28f2a6a854d312b9cb674784f213d9a6a75b94c303093db32f84a14eed3ba72d84c274753bb33a84c24b3dd423ca9d5933adce23ca9cd1077dc227158f2a70f419f6b084c26ac40074f68a3a00187da4f6819e33a92ce07793ba53096d54eecbd62f793b9530d4c217183aa72d54c32f796ce0f997bd4eed5ae57781ea57c53a31b487b14b3c7da2dc93da0678cea2db8ae22af93ba4b3837a1b4880605e87b143dc7da21c50eb43a8fbe3ee982d43ad8463f09831077c1de6c0864242c90ae43a90f66c5867a6c393ba0ea92ce0d282fa1f286ea1dd95f63809b3d077cbd62f78236077822a09a9b01077c1de5304ceb4f687da0018bd62f78cea08a82364e8864219e90b242b9e3e43da4328569bbd4e8c67a55d9ba933ac7da001819e) (ReplayFast.packedGroup 6 0x28c9db5852c2063fd613f10ba01d84bc0ce129611b6ce8051845d6820f999a91fec31e1fea115479ca2a479610b0c783bd840ca1665c5c1b87a913e70660d302e8051439c11e0da4b132c490e56ccc3926cc602f89b89a5807c12e0de8522144832a8ba5eab0bc836977dc98e8a05deb0419b3e0a65de73088051777c95228a89ad775cc5210a51bf526842e52548af033821d029c8ae46fa35e8de80a5772ca0289e5c1b2e99c1976dc1be0a85da305982a175fcb9a3abcb0a3ab5d77028893d75bd9461d797e1756d9521d5992d0b7c32a0b7483b3a5883a8a65d5332088b56c3c8d228b9b0d752e0a20da5d4304ea0b9393ce4e38c8c3d257cd522575d3b81189767ad4a7f21f8a7d74bc54a1655d273a58fa1743c136740cc6e3444f3f3808f3d73ace4e38c96c9738c2a22778291737c0926ea5cdb305a29d1ade02e1ad9f71396cc2230e8e59734ccd21295bf73059bf5732ddbe25d9df172fc5123fc8521698cc2e21f8c362209a6172ec5666b45cb72bfa10972bc166729c0ba0875c9b246891614880a3028a24d724c8ba22da10e0228c761484b532ad8b51721d1ee46a5c7b026845571ac6461ec5c5f24a8d1d715c1660875c4f31b8521236c49a12780d633442df23682dd2a7cc1e2a75c47148851232fa09d70fc7861635c3721c885e2068fd9709c42e1665c1b2bfa101703c42e6069c071e185896ffcc861155bf73098d896fbcac62b287416f9c0ba04f4bfb2fe87c1322cc8a02598b96f7ce963eb5bd72af8b8d30ccc1e30c8d896f3c94e2818da65ac8f8d6f1ca068e25bbf32184596edc1fa89c5bab32384556e9c81a3775b9f148a23e0505b8724fa24624e5b7f23489596d9c9f227e88d22915b5b20b9f15228cb1e228591f6d687621d9991d6d6d54a1d595556d4c02a00b821d6d2c87e2958af1337d68a33795fd6cfc1aa06d80516cecb260baa1d56ccc6626c95b2b2ae8ad60db5b270c882c16c7caba2b583716c5cac686e5a937fe9ffe25aa005688c1326a49a216c3c94224d8c7662e528f02e807e05141034a3805103fc0fe00081014acc32e8964b374ac805120fc83e2cd5b033bc88523e95aff28ba2012e8cba28c44c431388c416bdc4ca8ff5ac32d79ac140acc7240a55931a295912acc6b22ac5aef211a3316a8c7ea6a857bf2e497bd2a1cc8a2a15ae732c908d6b7ccca8e6473303587316b6c0be90941d305b81d16b5c33e88e442320da149101c406108489f01b889d26dc5fa26d4df737c8c3230a8dd637d8fb16b4c6ea84f5acf39b8bd11cec65a10f843a1ce42df29482dd271ca0e23389c56b2cb8e6b0c17e8815abf0e38bde3bf8bba2e35abb0c9837a0e2a0a16ace02a7aa89768075aaf0a49aab04d8a356a9c9fa28d5aa33f59a9b38f8a996a4cc2e3088d156a2c12e3465a8348491fe3ce586b28c98690d8c3622bc5a6b7bd9f221a09f01698cdd227e5a572e28f6d693d37236992f5691c7d62175a3f0f9929568cc8122175a2b4a583e64d75a2321e887e2cb893d4ded37a82d5a173f587d621c5a1368483e60f89239684d2920fc9229659c3e648a58fb1fb887163cc3f64a458eb1e48b8d632cefe2e3534b7fe9ee216a9fdd4cdd34a2818a164cd534b4d28a0e4cc586b21e887e04c8b2e24d58474c98fc24cb58370f9929960ccb32295887e3a1832e2bc582f10b85211eacb2a8ad473b1ce84821218ff683187a9606c7da605c42e1bc495b07e895a27b57ef8f88d8a34e8fa15efcaf62f14a872a188c15eeccfa89457af05e8d4e90157673ed88715d1d6f6588d51e0f796215cec3fa5bd57230fb94995c7c02a00e81c93c9c0963208f254e1c3f24e1571300a802e08c570f64398f63f099055c2c352526537f4df83fe52443cf0f983ee0f356e767f9a123ef9a155b5c16e8c056cf37e8c3d355cd5630f567f02da3f93e1c40a3e15637030813d57cc0928e855db5838edd56bcc7a54bc09211440df0378051529ccbe12754a337a8655527c4e24ba53cb31e850e4edc08611442a714282a53f9cfe641b50db25c96193f9d01203b4fdf404906d36acc263644b730eb8a6a5874b6f2dc8b6e8be4adf0fc967d231c0c21daccca129471f01988c5067c3de56540072db8b721f6819e8bf800514cc92a051452f4f28429001c7da0678b722db853e1ec80061b48ae22af83721da839b0e6967e0fb94a10e6c3de0f9955d001cb6e1f68b72067853e1ec86665b9859e00184ae19e8ade2f68abe1c7858a163839a31b8daa32fa39e129802a0108c3e3498fe23458eda3928f2614c983631a807a10a905e83f852e71784de6934dab3c797c62b686222d5ccbe1294adb03080ba188476b2f7864b5d295be0fe94cd14ccada2b78ae22af9bce72f84da74b44970e885290e6c39a72b9baa12d9c0d0e6c39a6e784da706439b13084b26ed42a732f80c212941df34b8539067c7da00185320a9819e0e68fe5067c00614c8f2a0a9862a57681de2dc8b6e12593a21ba80062db8ae22d58abe)) (q (ReplayFast.packedGroup 6 0x43743930e4a37d5d0d7427949951804e32a34655af0c9838a56ba0a15d0d9628049741389ce2639096c9924c12e0dd648f2ca8ee1922c9de1e95c7b3239c79921cfc260a5f1f3139f1d920c38e3c288461eb4ed70979655286ca8283f8a1a2ff8ed572dcc6e362548b3829cb551bd48a3ef946d91fc3220b994ed5e5c58a61f577703385f6126577366e8fc666f573b531973a56c57275dc97255cdc3260f257335dc97315c9d7265cd57735dd979638397715ddce0638297755c9ce025c940c70ca80c514bcc5e14b5e130c89e11623cda66234fff3468d163a18ffd721cb222ed8cb51afc4e61339f491aecef272146b71ae86be1ad647b203a08d8a1cb328ad60c730f8d168318e2a199a28550fc5ba36b53cf44a942647d8aaa3e053ab1f393b94e2d43e4ea938a79493cd91dd1ca87680820c361df3058cbe3998edd616c8320c9a1de61683d550ac81e21b53ab50a93a96b5c18e91a4b8b2a28b8a6b5647310ba46f5ee851591ac5961b78591519c0da12853cf4f394660f993a9919c8664584cb73da8e1a3b68cb63be41170ca811682d646379f91f9917cefe1f88f6d3fecffa427645b3919f0f31b8e197a5c8121574faf39f8fad7a4c5f632f9661355ca562968b762de8d557a3cc762305a2325a88fe22548b724588b5447ca6a226911e38555bf68899b94f1c15e4e9cd2e14d4adf00684a60358af1003c00e4f18ade4e953c70f883e6510400f56f800e4f1548f15a93c951dd48e51d83a20e99ea212c9ea5523d48e7a383aa7bf548f52383aa7c384b27c1548f7a584b27a454770e883a67a7547351c8fc23f1948d51cd4763ee9471915dffa7de84b27ec42db0aa82d9914cdea19446c331986c201c84253f7c0623f780f5912c03a00b84a21508451911cc5210945871c2858590ec4b610963838e099e224d634f2e283d929fcb2e29f8052045893586ec8327c55b8702ea34d56bc28a0e183c907fc32a07f83c9557c57a56b42d70aa82d5533dd7e6e18a454e1d4ce4e1955d868de66240a055235c8d624f613f1b6a08d75fcb2a2915a236708fc266a4f4700ba439029c0a62d1c8122d140a704ca0b60c8832a84f9a226cf8292868836a029a14e86e802e05d817a0c387e643d858a16586d211198ba75f9bf63d187b184fc1320daa0b60cb83220298b2e911a13e910a01d911c0a6912a4460ae644b04c836a029a0b60c881b60c387e668c644704c829282d832a0c8a1a20da8b2e4ac87ee217a44684fa1ba00b830d911c60a144842e910c4320c3643f2e48b962e7969160fd83a3f1983d90ec17a8ff62470f9979175fc1323459379029c132029a1a22734fdf3f78405029c1326ce80a68919b3d3adcb0a3ad58cb3f18e0639c9d7d029c0a60aec7d270d40a704c82a228b82926ce8a522ed80a607da0b60daa1a22b8832a08c82ba05f98c990bc52214580c212a621f211838e8878dde2bb97ae0f645872a08d6a1618c021945017313890203f901622563733f18fba681444b6ff8596112585b6168ac60de837202e80820ae5de777984558c9c0862abcc7a11547272ab87258c5ca5e294830d71ec6ea71e423b02b805a08e80f55dfc38e3c297d65eb87ad27ce3725df833a0f6455b1568c3d1cec80e1ce43431308341273da2a4b0486744a942627348232088865237c9ea27c88de08761b32cc8ed97dbc0660eb81957d5c4e29045efb0568199471c0b616d846d470df567db84ca7d14bd37be869a7dc48e333488e12d1c7d22174a2728991c12d0ca522968e652adc32686c47fb39c875e1fe49cf27489ce2aaa21108bc22e2f492164878ab64158b460ef422f2d38b4208b83bd275cf8e47189d589ecf0a3e85f1f24088956b0c72e20259a315a9bbd288c23628899a91aedf1e7c886ba7be50df43783866ae4d53354855d33dcd0233d98514a3d9a23ef99a522cce422c888b12e1cb866b04e8f2bda3252e8caf689e466f3a3866d2becafa2e84b170a0928d23bcb1623b4bc31048bc12bfcafe8c562a32f3a2a1909c6d637b8e65885cac2885640733d88d624c63ff1659bfe16263fb01380360c263f71de87493c4cf0e3c497ba8318e823b763a33ce86a63d0639f2978a5a19d639b5ee851d8e2d9c23ef99bd8d2d9ca3ef99c5468c75a468620788199758ccd7ba148631328a82955f4cb225f46303010804a21f821e27b62ff321842e3645b7f28b9b7d8bec42e1bb62ef42f86358b3c1da272629f25581898a5ca568b34a2365d8a2251162833618f7189ecb9229b473f2f5873d89dc99626189e989cc952289a295788cc3e8319e2189bce962098fad894c3962e3624f28aa275784cad60ca9e11892c7e261f62470caa0cd6f3cb966f3623f45b8bc588ec1368536207283999162ecc8262e61d70178c5e10951e31f891e186bdb3e0a44a870278a85442cac6892508b44290892a3ca8e86b97cd483ce6e4835ddf2ee81be3619ddd6ccc2e66cc61bb0a482a228b8231029cb2e0bd80a5855c4c649d614f) (ReplayFast.packedGroup 6 0x4c583b74b0932279488160408e9e62c8aca2e688167ce83b64bf9a46012804208981024988c3a3a78c22395803601386768fe8b4611686924a092450edc8167ce81da62f838e2e581023a7914a37883b64b681023a78c3630b8fda375a2990edc38e45283b649588822959abe86ea43e69389cd378d8b22b288162e6caaa4988b992e5c1022e58e9e2aa8b1e2d28b9b21e803601382fe3968a952e5cb960fe92952e5c8160408e9e21e887e30b923e2e598b27ce8aca0ff922628c893624c828204d908e26a4b9748f925a0ed81022c292564949bc64598cf284e92462d2c7ce2c3c8162174aab2ed9289273c1022c289ce4cda23d1a5c6965f549cf495933682a89d223393310edc1023a78fb60ed9846219e2221a5caee79243b70408fc23f18fb65cea3464dd410304083b668a92bd0edc1024c583b60409e5249798f248e43b704092664958c3630b93160e39e5220592d64fa914a497936a4c292f23788da61ffa03621787521f39301040d2660ed89ce04093728709325040d26604083b6273934e49586963ed92da4c846971a5a1c24bd46972818b9636986963bb8aaa6f389c61fd87fe7ce81da2198b4a4588b9a6f18b2a2c39b4a79092492aaca062e58aa62aa8bc645b91f5273da3e4b043b70ed93111a5cb9625396b24f38f824588aa62f143b70ed922a1a584020ff89ce4934697794922a100869548ad23648b9e5248a4103499926a040926e48bd96648b526f040804a010936e48a526b0fc84020ff923e273d2727949285040c9ce49588822959abe8709326040929a79492a20fe926a3ef926d4a8d29e3ef92a1040d2fe4a581024c19e520fe9249040e1c24a581024cb9e524d652631f3885d040c1024bb9e52490c3fa490410339d810227183fa498986a794930d4c9ce7e8dd97d54a6d32a3ef932d499d8364b1929a4d883fa4c99e52499583760d93614dbcab620f82254d6c3fa49b534792198410cfc84e2a2833e8d34bd318482251a5c3fe48f46931a49ef61a286962f4533b2838b4948ad2260fe92294c4da124af922e0ff9271040c1024a48bae2ea93112e6c87a4cea3de4d141032e68b9e2e481014d4c87a4d6a3de4db531321e93668f79355040c87a00d804e0128042040a3de4a7528b3bf92894b9d0fe8889f954aece4a4b9525749593114a2cbde0e3a295495d28a4d483e60fe92ba794925569ac7e670952e72c992e51a4def669a86861a49f7182dc50e8c95b4b3a18bde0cf9b497e9c1ba04982a1695cd429085a0b2d99a5566dd9b68d29a09673cbb65e859b76738fc666d5f6382d8b2e865591b323a425645c26e190591334ba3ed63bde3a5dfc256783552b1b89ba9548ce0e3a351874618fc23f19919461d9163ef9911102c40a32b918537dca0e63b47b71ed9e528709f611edde524ba87021678462205952a84f9fa6548881616787fe83683321c09f3a083838e62f97d63c2977e5eb87b61f38df619d577f62f977d548de52548613f1d69521836e4aa58c5ff3144a2ea1485f1f0148c2e12aa0d97b0c3260df58af1ff9bcd627ce3a3da53834e083e27b0570312d9ff1197ce321974e0b6278e0a8f952e70be8a95382d8ae5c092e66274aff3828e721d58afd5f4c2fa5f4483f0c9883d7b0c3ea52656ff1d896114e0d39e0f793815bcd6fe5bc94c5238e15e23858ab24a8a4545fd87e45f87d662a54c314294c162bde5261f58ab3ed91a321c987d37bcdee84f517f626917e468576720790c1468d8aa3ef98ad0c6c31a46852db205886d3d9c7d65d94a9f3bd8f662a7517f45f92d9588c13283381160da83227b052db4b698a9547c0627c7517f45f987d4b6d6223c592da92d951e3f1a4a661f973b3ed9aed58bd62e5ce5f97010804e0d19b495bdcb223b8562361f8fb621b88325bd92da588585b7ea84e27e552e31af9e1d4b6d89a92d8fc63ed8f1661f92da61692e192dd2d661f62cb39f8fae8b28fa592cdf9a7b585ce7f464af33189e637560c318395015c8d4f20a7562f0f997214b9c3e658b52e35bf83e658a4e9312795023a491f94b6d2da4b98fc64b8552b12794f21268c2e00aa0c1547d51e54a8fc6549444f8e5844e2a664ab0fe98a1929c3ee5bf64a331b8d8d8f0c96e8f048df2378229927cc7688d40f30d280f1926cb265e8489b01d8899161c2aa16154a30aa94a1414ca6a01b90522276467022a2a98adc97629a956989ad01e425621b1b8a0910dfc12e0df4fcb3f2a269884cb2a88661f72ca8e868ad5acf2339acd44ed13a2be5dcb3a58749702c12e0a45acf369a1f52d2e4665ef4b3b39d89c5272cfc22c28a0e2ce89ca44a912e458921a2f18b3e6b34b3b2c28e6e2d28b3a0c4596339b89c5509dcaa728870a702465f3bd865d271e3d2369916244a942688489c561ecbba361a45d5d0c2ce22a56732ed8a5261e8e3a8f78f6202789828aa55575d09556658967144ed13a44a9dc9658c3fa65857d339297d1925c07e050803a071637f2ed8b8d654cb32))) (q (q (ReplayFast.packedGroup 6 0x3e90466ad469f7169ab609a84da007a43241890ae18b859e41b901283b906a43b806a0159c02692835a1a7876e03b8cbe1c080aa12a40fb71684da03e8ad62ae8722692837a0d6827210994f61f992e9109da4a0179c5a136801e10585221099c8a875906e22e901202a80ed109c0567008cbe017801e2948f2631b9c7631a842641a906e43b90121dd80fe3a7a3c522ec4da105841a41a906243b90ae1db862e1c0859e7fc472371684da03e801e0159c0203092a26be82561c8850a7208c52849841d1c8ca5629792ea1f99b3e4f746db23989022419c7677d9c7d1b2c05e00784da106906e40480567008c421aa9c8e3789af91aac0ae09380f51a7dc827169ab601a84162949a4a148826252780ee03f859200488e6240819a71d896275440fb03e9b4e0d480fa6c7801e55240fb29483062b58aba297830e0208379007c67a1a786aa1ab868271b9b4e7259c6203e9c8213a808e6ad8a5e00786da71d86ca692408f023a3151b2c65272280fa720890239646533d78fb903eca5a31ca1462d09c9e1f8917d015c05603e869e1a09c6e1de9c6103ec4b6294865241b901203e8c6a3178c663149c767229c967208f268f69ab6692806a02c825e03d80ee23983562a19b4d0b5c99629140fb194906e40480fa71d807a0b59ab61c892a269280b21b28272716472319480fa71d807a6be9c5a16d87211b2c4b659542d701586524178d6a03e9c7601e86ca41a903e0b58f7685646db2948a5e02086da0c346e72de8b7e1ec42d771b88ba725877a71886e66d383520e882d51b9c0821b9a31522edc6e1de959271842e30d483a229a82e11b2c65203e9c7601e906e40484b622e9a491b0cf2e38240fb41b901203e9ab61b2907245584b629486c22fb9a4a8f6891a720a27e32890067254bef01a84b622ec0b23b546cb022809e6929b4e02c825e49f46c303e9ab601a84b671f86c2022809e6929b4e02c826649f46c371f9ab641c915641b90122dd8a522d686c27208ca233988e680b88b91b0ca528f69e8e69288e602c926503ed072455906e40484b629480961b09c828f69e8e69288e601780b20d680f91b0ca520258ca23398ce22398ea689f9c95194c4b610784b629486c9015c4b61178a522b48ad61d286c2194907a41880561b2cc6a3179c767228f2690c9ab5015c65242090ee41e90622b48ad6117874a1b09c721c484b62948a5e90e805601c9b4e1db834a0c046532b48ad6117874a1b09c721c484b6294865235a905e1b2a1e211c9c822fba43a01e805e71da3da69246cb12d8a5200080b290ea4466928c6a720a3da71d46c319e86828e79c61194dc721c484b619492be11a46534aa9c6e71c871212d8c021b09c6219480164b646c33289c8271c8d9e72387122b48ad6117874a12d8a5a29786761b286ce1f787da6d39c9649186c2722906e35292b24b6c4664afc5b271652b329480b602c9afa692a3da4a89c766ad89763b352ab2df8b7a1ee87ad4a8c07e2958a5e059a0d14a6db6e0d59a6d4a2db6a0d59a654a1db560d59a514a0caba6f5527f12e805e1aa83563f9a43936bd08a36b4fbb31f8b412accc163068dd11adc97276c421f3a786b5012c042012821d1add9b63f08fba66c46a71ad86a62ac9efe1ab9f311a9c6b62ac869e1a99f01396c976396527334c85d249d926f84c853949ac79663a526709980f5498c2be0c0524336ca26148cd2ee48c92aa4bc83e649f523348c92f2013820e20583d649f832649052334bc92320ff927d497ca325004bd3059828627780ce2f447373118c9e1cda20a339452f01a852d125c066125501701890153d1c1663d14e5b01e8e59079c05a0794bcb1858bc9495ca327e952530cb9dc9493cb025d0524b3169a211e7c56a1e7469b1a694a1491cd36928523f0a09cad226cc62226516f220916d48eda620134b872dd8b85257c58257c4187061895d354c18635448b32ec88b148bc5f65988c26908522b1f5a249489d2b280751f78aca26d470dc9a724516f8c0804d3e5ccbe14297660a94f833a08cbe7e24eb33058c2a3a08cfa5bd8e6519bcf0e19b4e5b31aa2ae1014de3184a435315cc5e8224c2316a81620774bcb3e5a489273c9ce51a958e0fd96ad273c9ce4e483fe52c49cf10089cd2e6d6c256883fa6804b97318911d2c6cec212fcb1a12f91c213084d27d74b1b2c6985a13684ea7e74b1b7d19f4213d9f4d12fc4b212f97012aacc5e90749cf51a83fa4ec48ef4d198391c8c4b2095862e42c9e3e41fa08a2fb91c51a4c3a283e464b18ca16a11a43b73a998390e6c39a192435f205820e7ce41030c380520ca91b5013da2a0ed93160ed869249792924b081022aa93560b3803601383024958c3630b881686e936a4bf930a0fd923a87087224bc41030ed92921a4925e4b081024958bca4d989ce4d582ce380a0f24518c564c58b1a21e887e4bf98b24c28aca0c58e721d88eb223b835e336a22e4cf49cf0ed931604086924b08e9e37846934b09e52) (ReplayFast.packedGroup 6 0x29a9cb20eb8a525a8425708780fa038850e3188876007815e1038256258896e11b9cd66d59cc634c86d224a9ca25e68dea326a18e14d446f143801e057840e1928d3215e909611b9b6a75986d224a9cee5e68dea326945511bc01e057857a4268f76143808619e846e1b49b7624a979a5ba9bf511bc01e057818e2df8b762958a5e2b48ad611b8cbe03090c20a980521d0860a062446f15e909641f90a234c85ae10386523008dea7399c1273e84c224aa40a11b823602a8145194d4561028c9a70b892a5e6464b03e845b2df8b7a4e89b89095c21e03e850e0218c620078256116457b16b914d116c06e0579b8a6d585ae34c853a425909e83aa0ee225819a2398236090814602e9ae1095c0e2192421f03893ca0638595038c50e4f288860638b762948b5a1b786c615f87e626c821e0389ce67419b5e7049ca225d8a6a1309805038cad22b5821e1d1818e2d688862dd89b214380e229a9b626d59b8225d9b46130870a5f6421f1438c7a2b48ad632f90c20a98d561838741038c18e2d688862dd89b229499821438a522b48ad625b89767339dc674f892a038874670e84c21c297dd038c50e31e9e15023ca52660401f294801e6e8821e038808e4f2a0b68f6857a15f86e21b786c671d9ab67229c967199b4e7188c62414408f0079ba208780e20959c961ac865271d9c827168a522b48aba7198ede13d8ea6023845a1b79b4e29a938a609812e0d49581023c01e6e8821e0959c967209c663a99c5a13d8aba2b48ede0239ab61949c762dd8b5a3219c8a26c89766038436622445b0079ba208780e20959c967209c663a98aba2b48ede0239ab61949c760218b762d6845a115857e1409c8a26c867625d9c621a29935095ca5a2948ad22ae8c8e1b882551acc08e6ad826a71642573998e623d48ee1023c0e271692a26be808e09586c9023c01e6e880e2021821e15ea21a725865271d9c822948ad22ae808e6d39c663b78a6a1ac8ea664e46cb0079ba20388086087857a8869c96720865271d8c4e294867a1b786c67199b4e7188ea629a807637a938a447828e23e9c7d194dc820079ba203880860879c5a2948ad22b58aba8418c922469c7e1b2857a4a88d0a114a21a6be86c614081367258ede09686511b2ca520079ba284180e22469c7e32480a272080860879c5a2dd8ad22b58b5a2ae9ab626b826e15f9202114a21a1b1850204d9c963b786537199c621d19c023a9870a50c40e37199a4a087801e6e88ad62ae86ca6d383760d588ba720898e1949ab6024857a1c880e2886953e1ac9c95194c8ba692801e6e8821e1b29b4e0d58aba2b583767168a522b3826219480a2841894228c9391194dc5a692826226388ba720801e6e8821e1b29b4e0d58aba2b5837613c8ace71d893e405890225d953e72286b21949c95263c8ba7209a4a0079ba208786ca6d383562ae8ad60dd9c5a13c8ad21b89c963b78ea6542842e54948bb692801e6e8821e1b29b4e0d58aba2b5837671684f22dd8a5a2958a522d68c7a22e9ab6263850632f94fe30f8b421b89c9629a9c76028a106839891635d89ad2d0dab6087801e6e88b762d69a7a858857e71d89b2722897653e46cb2948a5e2b58aba02686de1b2498f70080b20169c5a09884f2087835603b900a2638676718868616146772968a5e2b48ad68fd8675263dc5a13c821e0079ba219e86c61619c6122ec01e6e88c7a692821e2b48ad62ae809215e955e116899a14186c66d383767008746718830b0d5870a544421f0079ba20c2864a087477725880a11dbc376546421f6d39c660879b1e0d494b11b6c7062fe9175087c21e6d3434f0d391bd192cb7e2de93a10c2c01e6e88a522978ad62ae830a1b68a5229780860c3430b71b8a5e2968b7a2df87b219d87021eb880e1cb9c020c29ab67199b4e1a883ae596430b7169c66130801e6e8830a82d92a27209afa32885b6192430b0079ba20249c662948a5e692876e0c29b4e0d586a254e476f2b58aba0de47232948ace2ae893e250898e02846db02686cb0de83091a7c8e6841442732891c5087c3a671b415716ea15503eccb21c8401f0079c65038ca521b6407b29a89766204057087a34a66b401f1058056700801e03e9c5a13680e232f807a41a906243b90ae055862e16786ca6be85c616f9c8e71c8722163987e4ba8f96692869e0d684251c8ca5a2958c6e8af46cb32f8ff25988702142876e0d69a49055dc5a0559afa09c826a69292a26ad415708d8242093825a6ad9a4a71f807e030850a14c407b71684da007841a107807a3179c89038dc5a13680fa00784167208c52107906242b80e216392ea19085220959afa4a89ab601a8155038dc5a136801e7208c52107906242b80e2692807a05592a28c19af9055dc5a136801e03e9c6e314841e41ba0ee1058a562979ab6162826a0ea949e4e78196055a35101eca5201e806a71d8f266ad40e37209c5a13680fa1058a5203885224ba86ca16289023c99c7503ec01e71684da)) (q (ReplayFast.packedGroup 6 0x57852619e8b7e2de87c207090fa43c91021ec865a16785ae16a9e3e83fa0ee6cd85367db94f22fc826210a9a8e1409be9127cb7e1ee852619e8b7a12787b219681c216785ae16a84aa0339b35127c7ba0579b8a16b857a83f90aa0089b5e1498b7e2de87ae19686d220484aa12780ce12b93ee6b846d30089b5e19685262df8b7a1eb818e61f979610b849e1299b6218280c26b89a3613c93ed008c5262df8b7a19180221ee87b11b2c4468af85951acc4b2705469b1838cca12b84de4309a5d1a4cc6603c842919dc39e03cc0f241b4657332860e12a46537679d9a332864f2968a568b0464b14090c111ac77670a445b130870a32b8469102c4ca6f6421f1028579008c0226d8815e019821e0aa8066057867a1958c0a14d840b03c909d008c15e19e8022102901a11680661a4445b19e815e008840a417839e2968a566da9b421b8845a433909a4e985364609b8234985a23219b4615bccca30f445b6e38dea19e815e10290aa564864e15b9b461c09b6e202a0c26b884ae16a93ed102e0fe35a8536460a30a30285a219386561c082aa6b8880a6d14023008815e19e9b8a75e82aa1029bea0e7905e83f8d6a14d8c0a195440b019815e1b89dfe1a6821f43480f383b8691008c15e149818e19e8b762948b5a16b857a425a0fe78f90ca42a802203c9b6a0e79b421b89b8e00595926dc9b46028a1068f68916141821e26b439f01a84da10640f34329e3e057840e19e80660aa869a45d86561c0870a1c18bf6303842a00980aa03c84ae2d582b37079c4a1b89b9903cd3ee03c9aea6e69bc21828ff1008c5ae057857a83f90aa0ab90964329e3e34c840e19e80226de9d6a77880660aa86e21959bda2fd84da82242af13d8631008cdea1a686566de802213d8c9e3128ea630442572968a5231c8f5251740f303c850610b843a707a21a71240f34ba8b561109c1e54a9c49038cc7a2df8b7a038801603c850610b825626693a1095dcaa2948ad22b58aba0dd839e6d592861b18a6a509874655340f300580e20078c7a03c8256114809a2ae8ad60dd8a5272a9b564a1a0dd095c0fa318806e21d815e19e8c7a1038a4a15f9cb26899cd634c839e1b49ca237a853642590ca83a91d251586563268caa32982ae0ac8d163468e9e2398e1238588963cc8f1a29982550e7dcaa72c8a522b58aba0dd9b564a18a6a0eb94a903cc0e2005818e2d688862dd89b22948ad62ae80f20dd9b5672a9cce4a1a2b503cc0e20059ad631e8ad62ae845202683760239b56039c18e2d688862dd89b22948a6a54698820d5897674f408f0638b5a2218b7626c8a526a1807a68d401703888860638c7a2dd8a522d6801626c80e603c9a8625d808e11498820268a6a68d408f6a189760638b5a2218b7626c859691a87e60239a3503cc18e2d688862dd89b22948ad62ae80f2165a46a1f983760e784f21029b8229a835653f440b25d97e50e7c18e2d688862dd89b274f9b6225d808f29a808d03cc18e2d688862dd89b229484524ba809a13c9b6201e9d3d039c01600780e201b815e31e850610b80e609880f274f9c1625d9912844819903cc01e31e80e2005850610b80e62948ad62ae80f20b18a6a0d5876d03cc01e31e850610b80e612b8c6237f88762de8a5a2958b5a03c8cb230f8d260e79c3a6d1899a3dc86c2707439f098815e168a409039c18e2d688862dd89b23188a526a19a4225d8d2e64498824288a6a3a69a36359899a3cb9a65005c01e0388c6221d815e2948ad62ae80fa00584ae141842e03980f20b18a6a0dd835254640f314184ae007815e03c86de6e29a3649c9b4503cc50612b801e057845a34c857a42880f268d9a421b4840a37a9a5903cc15e098a40d039da5e7519272705401703e801e0388c6201b8876057867a31e840e2948a5e039839e6979b62751826202686d234c857a739909637a90ca40394561958c9a0058d1a23980f20c0439f038801e03e80e6087815e0e7846e098864a1b4a40e6e2464b03880fa00780e608786e511bcb7e2de93a268d439f03e8c6201b815e19e8c7a29284f21309a1e6a39a366909a6634c857a1b48cbe42590a24269a5a34590ca83a91d23dd8dea3468e9e38487c21958bc238588e63cc8f1a0e782ae32a8ca62998896095c9662d4421f1b7857e6d89a3613c92e9039cdfe01b88760578a522b58aba0b18a6a0dd821e1b1857e54692ea0d4840e6979ce675180e60aa8ffa15e421f2ae8ad60b18376057867a29486f608783ae46695f652a82566979d46098857a8449f6d095ca5213c929a130875a690872e59a421f2ae8ad60dd8a527469a664a284f253f40e3318801e057867a021850e038821e03e825629a846e192896225b82e275e9d6615e892a717979a4258e9e6fd91d23c58e1d0b8ca6a01b801e0578a520eb8652449889a23986767db9022406903a83f857a0b89d4519dd5f608d862a0518ada5914653057902e1a4464b01b815e3b39112449a0fe40b857a06883ae75e446f) (ReplayFast.packedGroup 6 0x22caba2b48ede05785260638b7e2dd8a562948a5e13d92ea1458522724877a030808a04d80520628612070826e50180e23a9849d070ddce7648ea6169985d005c02200086ce1b181a2057867a03e801601982ae0709dc10abc0fa0578a522b38aba09b82ae6f69d360e7906e83b819a258896e11b9dad0abc2ae138853713d9bb10abc26e0ab9bb2775906242b8636169877a74842af0ab826e05780e21278ea614d9f561de9bc114dc26e0578a5241b9072418a0ee45590ae0668cee3388636258896e2398ca216a9d526c89d8e6b09c29127c77a76942af3148c4a6fc40e3169a40a2ff8bf219090b2407a1424019bf1005db766d09b7a09b806a31484e28504003068815e0638b762968a562d680166dd826e0388d3603e9b7a0ab89622698c8230f8c9a3329b4616884ca18da40242c80025ed42af068801603880fa6dd85260638a522b38aba0ab896e6dc846f62e9d5202289410abdb7603e9b7a2948ace2ae9886162842e0289b626dc893213d88fa5ff40e36dd9b6a0638b5a1498b761659b8226b89720ea9619005c5260638b762d680e216589ae00583ae7599d72087c97262140172d6818e2dd80e226b8526165961a0059d6625c9d71005c18e2d6852603885962dd89ae586802219e8a5208782ae1b580a211a9dc2773801676a446b25b86b50abc0660578a520ab826e25b89727db9be276c9dd2408a3da78f9a8613784190abca527709dc66f4852e25d826276aa3da69d421f19e919a0638b5a14980e21658b7626b961a008821e0ab82e374f897274c42af33680220688da213d86fe4ba851614880c20ab865225c9d910abc72e195421f336961a294961e2b38ad22ae86d60288ede24c857e58a96163a9888a76f40e300881a2057867a2b48aba03e80e27599dc20eb821e1b59d323b79dce13d8ea658a842e580421f01981c36f480f303c9dd5038c02206880fa0638526294826e03883ae75a81c21629bba5279892500812e6ca41c303e9d6a34d8a5a2958c861b98c3e7468c4a3a98c9a33284f63389c1e45585a28bb40e3057806609b819683b90ba06380e258940ff03e8d3619e9d9603f9bda0e7841a12c869a70c40ff19e8c863638f161f240e303e8d361498a5a295858a1118c3e33280e274d9c3213085a218b40e319084ca13d9c15008c1a2008815e149818e2968a566d780e273b83ae03f9cfa09b9f6e83b90ba0708d36589858a1118c3e03e8cca73f9c1216884ca18d41c373e818e2dd8b5a741859626b90d903fc02219e9b5e06880e273b919a73c83ae019815e149818e09a9f6e408901a83ba0fe42e80fe7418596308917e6c18bca74540ff83a852603f81c2258898a73d80fa73f951e696828a6c185aa73984f618b41c307080fa73f41c341f9e3e19e81c27759bad070cd362968a56321a2fe30f8cca70485a2132842657786166c140ff34d8a5a295939e162842e11180fa30f939a73f8cca1329c11038c06605785260389bae03c867a0e79ce5038ca522b48aba1b89ce674480fe73d80e229a8ede73f84f63a9982610b989503fc06629480a2841896223981c20669022407900e0879a5a13c835603f421f2398a528f69cfe13d8ea633b41c309b826273e891a69641a3008815e14d81a21b181c1068c02205781a2070dd0a0879b5d068c536127815e149867a29486d61ac842e11086d20709b627519c1675380660eb857a425909e41fa0ee05581a269789620b880a274a41c312785361b4867a07087066e241c312785361b486d6057852629485ae15e909e83fa0ee42a82ae0709b467129c3201983ae005846a06841c312785361b485ae057857a83f90aa0ab909641f86b2110842e149867a1308156903915208d826e02a81c26de846e14c9b751b4c6d605785262949c1e75e9d8274684c21b4927275a9a66005a3da75846b314d86d6127815e1ac9c1e75e9d8274684c21b492ea49c9d6a1439a651acc49e057867a1ac9b8a6d89b4616b8d32130826a90246b31ac870771085a207046b316b81c115fdd4e29a9d2914dc15e14d9b426fa821f019821d14dc49e19e806a14d905e0e786b21064537057a0fe15e9c421689181127c022057867a12785366da9b5e6e29b621b1857a1c19b4114dc022127857e057867a14d86e61d686ce77f9d4e1c89bf11d6c15e75e9d1a6ee872315e8707365839d1b9c6d61b19d8114dc022127857e1498a5a2958a521b985361b19d6a32f850631e80163558c3e75880a235da0e514dc02212786e6019815e19e821e0578a5a2959d466fa9dda0e78cbe417a0fe14d8d2634b8c3e31b9ded1b9c06615f815e19e86d21b186e675186766fa46e7312857a4259e3e407842a1b79bb11b4cc4a75e9d1a15ea26a1b7457f057852619e9d0a73b857a4259e3e4079ce60e79bae1b89d1215f9cfe3278c4a1b4457f1b89d1232f850631e80163559cf615fa0e51b7cc9e1b4c4f6401449f057849e32f86d26e29b7a16b857a83f90aa0ab9b611b4c3ae01987ba))))) (q (ReplayFast.packedGroup 6 0x9425703e86fe1938cca078db9a1389c31077c19611b802219e9b0a14a9022068de3e90c9bb1005c022065846e000801e353801612c867a106906242b81a26c240170639aea14a902241f80166f684ca10940171ee8b7a2d680fa005859a3dc9be21b09bf1068c5b64fb408b02280221f69d19022c022000801e0689d1a705878202241a30658022000801e1179d1a1e0917e07886fa0959d5503dc0f61a79d61065c0020078d4e065802219e9b6274d81a274881de74685621e086e25eb808a7399d4e6c29c160aa8716132842683da451077c0220689b62000801e1ee83ae03f8d4e0659d362968a5610b844630f8cca70584ca57f41a3000801e35381960089d366d88a5a2958a5e2b58aba180877e74683ae068842e111844230f8cca70584ca57785b66c2817a01480ba69783760d341a31df86023538a5a29597ae5829b0a1e185b61bd9c16323856d065ca5a2958cb231e8c3d008c022000801e0658562057408b2b48ad6022419700880020078d4e2968a560658cca30f843e3239e326b7419700880020078d4e2968a560658c3e10f844631e81de4ba41970088002007867a2958a5e32c81de0659c1e6d181a20eb80664408f7683b90b614a9af205e97ae110805202e86420989a41065ccb20778c9a0088002007867a29581965eb92ea0b880f20eb87c261f90fa1ce907e58481c2471870a6c687866c142e36b882af090967d065c1de000801e19e8a56297856a10b8442152853e01480aa06580ba0ab83a26de9b8268d8c46098805a19090b2407907e4038ce211c876203b42af2ae8ad60dd8ad2577949616c929a1e18746579870a6d7835669641970b280f24fe83ae43e9102577907e83b85b211c81961c087860ab40f36c480f275a42cb6b880f26de42af57995de1c285b66c1421f0779c1e6d19af201983ae14a94625b641df13084f670c41977579b6e1c79b19008c0020078d4e063802206586fe16680161938c9a332851612f86ee000801e19e865a1e181de0e79bba6d09b9a6f083ae1c495e5077d05e41a8a823dd81a20709d5e4fe9b6d070c5b20d041a370793fa6d141971f6802103cc2426bd40e36e089766dc4023000801e3538ad22b580261e086fa008808b26d877e1d04027000801e35386ee1bf865a26d802307880172968a568b1400300881a20708cca02280e200086fe193818e149858a19e962606583ae03c9d720e78d96005400306881c233280e2022800200885260638a5a29586d61b28025070c18e038808a000802206885262b48aba07786d6009842e16580fa3b781c20ab84f608795fe0eb86e50abdd6a70c83ae13095fd087c4f60ed41c32ae8ad23b79b8e6d19b7a13283b5009cad22ae81c203e80263b79b8e6de8ea662941c3149818e07080272ae8ad20878ede00998a67608ea675a421f2948ad62ae93ca589837662441df06380e202281a2149867a2948ad61bf858a0788cb203e821e589819640a8ec26249d4282740e3022800200881a219e86c61b3846e0b880e207741e314584be4ba41df1b18526063815e16487e603e851612f97f1057c7ce61f40e3078826a057863a42c90aa78fa0fe0e781de6f880fa6f684f603841e31de82ae6f082ca0e784da09081e10b8c0221b1808a00081a2294859e16a85a60b88cca1de82ca6f09b1a76684da5988d2e791896225d91c276342e316880221b1846e022815e19e9b4619d9b990b2e2ba1de9b190abc15e6f09d9a0e78d96077421f149818e164917e6fe9c5277e839e3659911070db8e6da8b7a2d69b823dc85961b0419702281a20578526063867a6d086fe162839e45f905e6e5a0fe06593a66e0419734d8c7e3d38d8d005c15e64481de30885a6005417313d9b1e6e4402745f8b5a05785261038b7a2948ad22ae83ae58780fe0098f6a7808eda3828e0258a40ff217987d009ca520eb961e49e80660638b7e2dd8a562978bca09a9b1e0629f6e4e7949a40882920b2808605c802503cc18e1499bba16283ae6c79709022c02206885260229b6203c818e7469bb20eb96262968a5610b84461658d3603e8c3e57f9d3633284ca70540f31b19bb1022c00206880f20229b6245f806a057867a7469d5646683ae7488bca6c2824214a852e408902674f9e3e3dd9dd603f408b01a8022057867a02240f301a8416068815e149818e19e859203e9b6203c9d35022c6ce6d8869275340177579c1e6b09b11000c0220688526063867a2dd8b5a00086c61b3801626b859211b808a07081960b89885070cb5a0638b7626b9be20879bd1065c39e136905e41ba0fe83b92ea2d6818e2dd89ae0578a522b593c66e09dc609b819a065846a624a3da82e9c91022c08a7749bda74d9dc234b89721369e45022caba2b48ede149818e1648b5a2dd89ae0578a5a29582ae13d808a4ba8c961458cca1de8c3e349849e775905e83f853a16785a60709d9a11a9e45127c4f60579bd26f0826e038446f01a80666d042af0b89d3e6ec8d2e1389e45) (ReplayFast.packedGroup 2 0x5c0160089b61005c022000801e00597ae1f69d1a00583ae065800200797ae06387da16680fa008846e0228026077867a1f081a243e41df12c8409009c67a0099b9a3fa8419022ccca19386fd009c4ae37881e1005c08a1ee83ae00581de065818e095859a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,7436360613123597),(1,58550957),(2,14315832778760),(3,50412688),(5,8423589071053325),(6,26757124263),(7,55399466),(18,13423693340815),(19,105667),(21,17488635068545),(30,1959035868875972684301),(35,1116427725150204898581000),(40,28507736741),(41,8739562842305169),(49,4439367835569164935),(52,32130567823),(55,936820893461200104919172),(56,4258835439650351117),(57,1116427725289630261844489),(60,2143629975063993011725),(61,167592833574478641247841400654852),(62,32140284627),(63,49903788),(64,1792582160349298758788),(69,52769415),(83,13766483845257),(84,16455825725612),(85,20218437193225),(87,49638060),(90,1182643179880025184868996),(92,1949163133236228143125),(97,27702433451),(103,8876923795029533),(112,10351223251427879),(115,27425579149),(116,27425327757),(117,4620604876304791740),(121,9291426235685385),(122,7859056560601129),(125,6837813727534724),(127,10947106513543),(128,4620674420012319934),(129,14321487258247),(133,193335),(135,561939736618623566373735437),(138,14179607584911),(139,310085840419024365858597902),(142,9293627406424585),(169,31320526473),(171,3592178586361357),(172,3807417879866919972),(174,33887978157),(176,12252775786643),(178,2143628567687630432269),(181,16314619994253),(182,4974933056136686084),(183,8670639898833543),(184,997786948583716579715085),(193,28501422229),(194,1681757539199623113225),(196,605636479971047367548990),(198,10915890115400217),(204,49888915),(207,17626459618958),(215,27833745041),(216,2272956331817456446089),(218,40183944),(223,17133872688273),(226,21380014731),(228,16860746704539),(230,50412696),(238,7222132231695),(239,10066995192540174),(242,21381065870),(243,20438893087),(244,25543128206),(245,25543126158),(246,13078081645710),(257,39209685029),(262,20073077033476),(263,20079522631717),(264,34005150367),(266,20079522630148),(274,3393051811661551748),(275,4620600608031854757),(278,5300142550957710375),(281,10347922430381574),(283,14521860102661),(293,18423401946637),(330,9432782736202244),(332,4204719950711295108),(333,7435186610655780),(341,8530454177734315),(342,8530454177732235),(351,8599512928251925),(353,3588920376148969138697),(375,17478134856238),(402,15828877396617),(403,16868412083411),(405,16449638321798),(407,34020880053),(411,64087735),(419,1465024077460194977409558),(421,66968735),(425,16792828323893),(426,4758337853920645636),(430,4620675452684826792),(431,3392558803611570697),(438,1137057276797663253),(439,6489307676928930353),(451,20218434833935),(454,10911423485731878),(457,5588620181264952870),(460,17626477186711),(461,4370504658227240),(463,8811239547181722),(474,16448426692230),(476,4473701792985956398),(477,28505885261),(486,3446882592060413062),(487,33885083301),(488,25550742698),(489,34154060974),(490,17625670849193),(493,6802426153476663),(497,20426538524),(510,10915477798539807),(513,15347834754185),(514,32125832847),(520,17618139442847),(526,66968759),(527,45956761),(534,14592735259268),(537,67239583),(551,22279762250253),(552,4403868042440053420),(554,11969020535539732),(555,6133578140294794),(556,33480354509),(557,8213655246444741),(559,31326309001),(560,15696547383940),(561,16448426692233),(565,8178677567555720),(566,4006810749039628455),(567,2198916658883004014218),(568,2272956331818542517910),(570,3609218464697575452),(571,17488077193768),(572,39338662952),(573,6414433838246534),(578,4439755275991616150),(579,4439755275993715350),(583,32132126375),(585,605636407631978352910398),(590,15970888681608),(593,2827652094680976352807),(598,14321486209675),(599,31853726349),(608,4511953607518947994),(616,4511953607518925965),(618,16245767637132),(621,16448427742887),(624,12674015933009960),(625,1182883607762180018735),(626,2292092596138572814),(627,77968),(628,11759150178274318),(629,605636407630738981682190),(634,16383207118022),(635,14321487285390),(636,2356470166586377715354),(637,16383207115918),(638,16383071587470),(642,14183645126737),(644,17075369240229),(646,26737658318351),(648,26893918737),(649,8177645568496324),(654,62766766),(667,11970670340647492),(668,3699787515171247238),(669,11970670340647444),(670,150285),(671,1922089187255280800900),(672,199463),(673,32935873173),(674,17626477194911),(675,3970782161138690180),(676,17418832654996),(677,16796599290004),(678,17626207213756),(679,4620604464795318444),(682,20080727443977),(683,16035841395332),(684,34154072750),(685,41759374),(694,16378768200327),(695,2273100658525699920039),(702,23376050819604),(703,2310106995448637972),(707,50690207),(708,13238136257932841),(709,13766481484425),(710,9059527703480361),(717,1681505132091699915806),(718,1182882868545022357039),(721,50683565),(722,50686623),(725,16036109831814),(731,15349994053293),(732,3825112245465262605),(737,16453804856975),(738,34426678943),(741,1108916345023677606404),(742,66138236),(744,23380216818244),(753,12393708111573072),(756,16452050296461),(762,20080730589717),(769,201485),(772,567737355584182770225186),(776,20493046666767),(780,33886689996),(789,20080727443972),(802,16864779537037),(813,1211263826925866708993212),(820,8142874722520726),(823,13766475698716),(826,40143969296),(827,24755145314344),(828,213845),(829,8989296952709826),(831,8530729728574633),(834,15692245060237),(839,33347178664),(840,8739490763428382),(849,8425243860378778),(852,27291900075),(855,3681070253720017546),(858,199475),(874,16317580155052),(875,10387031881980974),(876,8988677133934274),(886,17418838718652),(887,34426707134),(888,32122162831),(891,32931145365),(893,7259950879642158),(894,17212950832818),(898,66148476),(902,34425137384),(905,4602449396973798575),(909,8918790232984770),(915,8918513877615797),(916,34013014681),(919,17350658468020),(922,16383207119558),(931,23380216818196),(932,4620675443810980007),(934,208749),(936,2254688741746790397964),(939,1182775522677467684920),(940,4620569624287471785),(941,1182775521852833964088),(947,22280833894933),(953,17486886589102),(958,17419776673986),(964,4530391732740785321),(967,29968112265),(969,31865277069),(970,15349721888809),(973,6837263969882756),(975,3507191623460580272700),(977,6627054722293387),(985,66421377),(989,204605),(992,17625666899609),(993,20217631100425),(994,13449243308645438),(995,13449243307596862),(996,2870760691398346570766),(1000,17626477227246),(1001,17626477227198),(1002,4620675243831819439),(1003,17626476960958),(1004,17557085609150),(1010,17557489045720),(1015,1299467168106156550),(1017,5279627789579062276),(1019,7516303143849202714),(1021,26078940292),(1023,1102436881185352412123286),(1024,17486886558887),(1027,203529),(1028,207625),(1031,203625),(1036,207631),(1040,7047339143142025),(1042,221981),(1045,219935),(1046,221983),(1048,201509),(1049,156453),(1053,16317984118956),(1055,203559),(1058,188199),(1059,17074301029544),(1060,20553712291856),(1065,221999),(1072,15828877659785),(1073,16172475043465),(1077,4620673869442284719),(1079,7613180284842641),(1080,196407),(1081,20574184069),(1082,8883526779076136),(1085,34410425005),(1087,67239607),(1089,17486885510315),(1090,64828040),(1091,1211263826574299211346114),(1093,201541),(1094,17487424769198),(1096,17625670855349),(1098,211791),(1099,217935),(1100,17626476964056),(1102,3876132708717076),(1103,196437),(1104,2310249451334429213),(1106,13286388872337),(1110,215929),(1111,201581),(1115,14319869312144),(1116,220001),(1118,17626476948149),(1119,88193),(1121,4584540748992791086),(1124,66928281),(1128,67205292),(1130,4620604738329213096),(1132,10774259543598631),(1133,7507623408116362),(1134,13215385853968),(1135,6379730473334808),(1136,14596634151593),(1137,10351221367918095),(1138,33468265108),(1139,20897309675533),(1141,17074569463976),(1142,4848197706489269252),(1143,16654588274331),(1144,17411575733933),(1145,14252498297486),(1146,15695473642133),(1147,17626477220583),(1148,4620675244646040766),(1149,4620673729184760503),(1150,17626478013678),(1151,213885),(1152,26488166565),(1153,4494256970687417510),(1154,34426159799),(1155,1182883750150548782136),(1161,7611804286005905),(1162,129725),(1163,11842745355919),(1164,51207214),(1166,34142510222),(1167,11978432912009),(1168,4602590409746652866),(1169,17349448422060),(1170,11407237869474308),(1171,11969020128410137),(1172,17549015993497),(1173,27567399557),(1175,14389938051088),(1176,14592593963652),(1178,7826077127376555),(1179,20286484796938),(1181,10351839440555529),(1184,17209454072986),(1186,3807662936205324825),(1187,4584538277507547732),(1192,28357499529),(1193,17212950832821),(1197,4367733418490417319),(1198,17139789556377),(1203,12530342776457),(1205,66974401),(1208,1736990112672211292710),(1209,4620674968154375832),(1210,45174824),(1214,196477),(1215,93855),(1230,1182883326286263783950),(1233,17477329547816),(1234,3537448471198988335),(1236,33471395924),(1246,15969947824776),(1247,5569595503295512),(1248,23125368863),(1249,13215385853976),(1250,28491950096),(1258,50687669),(1261,15691170269833),(1262,50690231),(1264,20905635635752),(1266,31317904009),(1270,16035036089990),(1272,7472856573456980),(1276,4313690218268815022),(1277,13449243308617247),(1278,21723555572237),(1282,16309915047562),(1290,34410426031),(1295,6597182617747481127),(1301,7155734524663464994),(1302,34291942071),(1304,156429),(1305,15832234676391),(1307,4584392858638020624),(1308,8954167179932176),(1309,3392558815444488733),(1314,1182775521026580179476),(1315,16317833628297),(1321,16036111405223),(1325,33327493240),(1328,31318429321),(1331,4493762392988131464),(1332,8212348083182732),(1335,10878103862301),(1336,8947708622062110),(1338,31863166629),(1339,33460399252),(1340,12530342776463),(1344,16448428265639),(1352,11971289486223892),(1355,15691170269837),(1365,93238),(1373,29976250409),(1387,7366886725853833),(1391,34156413057),(1395,14657823253125),(1398,2301059428327085933749),(1400,12530075127439),(1402,25813924904),(1411,8777776389260469),(1416,7085622605193866),(1419,23126945889),(1421,5922471102452356),(1429,4757809466641222660),(1431,185125),(1432,15828877659791),(1436,2365749697491745738906),(1439,3592178586361871),(1458,8988677133927599),(1459,2310283152345103697074),(1460,40815054861),(1461,31855302285),(1465,17488635036280),(1468,4473986227067974174),(1471,6415391725467673),(1475,17488078766638),(1476,14179607584389),(1479,14041896524423),(1480,3753410425473802888),(1481,2328764795595381860894),(1484,2328764795595381598750),(1485,21381067406),(1489,23126945888),(1500,17350644531809),(1501,12529940123279),(1503,3391712454533980680),(1509,13219417114764),(1511,16455825723560),(1512,16797136956100),(1513,7754814357316236),(1514,187185),(1515,32123213455),(1518,8777570231616681),(1519,24206461151824),(1521,32140284639),(1523,16797136956052),(1524,17139791915673),(1531,4620675383697983692),(1540,17334655580281),(1541,8597930391460521),(1542,16791892482729),(1543,34157461633),(1547,15967257449096),(1548,17140997254809),(1551,8883526779060776),(1553,8953899163648609),(1554,4294045636832810511),(1555,34289608370),(1556,17557215627458),(1560,17144362944706),(1561,215863),(1564,14252499099281),(1566,34426165933),(1571,14179331005999),(1575,4620604877913041596),(1578,16039743135881),(1579,1182883607760434654767),(1580,50675350),(1586,2256063799249366581),(1595,6624438387745288),(1598,34426159789),(1605,20901605429261),(1606,17350247147173),(1607,12531143864889),(1620,8774264563774097),(1624,1182883713315296285231),(1640,16310720088708),(1651,17418833472196),(1652,14183645102673),(1653,14183081222733),(1656,27417975433),(1666,17626205091995),(1669,66450113),(1674,99871),(1676,50690223),(1681,66421438),(1685,16309646347919),(1690,8316799010820748),(1696,6904026835098589276),(1698,4205462953214157449),(1700,4258729891902814256),(1702,9024618764531893),(1704,17419509793461),(1705,4294794424961043598),(1706,7367717403566729),(1707,3772271310626167948),(1708,4258307123239483448),(1710,7613177330476177),(1714,2310156276534588028047),(1715,605636478632801720622606),(1716,32928516757),(1718,12528190827145),(1719,16448427479207),(1721,17074570515112),(1723,34426684063),(1725,7222131957775),(1727,14252096430734),(1728,9024756742971039),(1731,1996074709655453241476),(1733,64828052),(1735,55390868),(1737,12252776573075),(1738,28360124552),(1740,47526547),(1742,28628559496),(1743,6837676288580230),(1748,11978433175173),(1750,34291942063),(1753,8388132922269838),(1759,27835835019),(1761,7259957204163209),(1767,4186388964260782212),(1769,34426707137),(1770,16860475116164),(1773,7296516234747524),(1775,16310720350852),(1783,17626474052791),(1785,5921439236297348),(1787,29175148210),(1789,33885114060),(1791,16310719302276),(1793,6733158401001612),(1794,11634164964492),(1795,4402246394983043724),(1798,4477021452532756),(1805,33887978172),(1807,8316662512966308),(1809,8742587437762696),(1811,16317296232584),(1813,6132957785692806),(1818,17205146760243),(1822,32927468181),(1825,2365749661964581569724),(1833,6132957785691273),(1837,17349179200204),(1838,16859266361997),(1839,6415535634980488),(1840,16454879108267),(1842,4403831274273282573),(1844,2051487103507484191878),(1846,17350658477748),(1847,16860475116173),(1848,16451776092296),(1850,4602590134457166511),(1856,17074301029576),(1859,4475925569089118857),(1865,17626477223095),(1867,16243074865291),(1870,1921998830070982023740),(1874,6836302167745162),(1876,16315023724741),(1878,13218614407737),(1883,3609647630862553145),(1885,2143720895761041934984),(1887,17140329846928),(1896,14313150289544),(1901,14321211220616),(1911,17413864512145),(1913,3248514064563375236),(1914,1921962274406718053513),(1922,17625670332599),(1924,2309849959596811950724),(1928,2162420405603339437210),(1929,8386960110411272),(1931,17626478009534),(1932,16792833321620),(1933,3838469190459396),(1935,203557),(1936,49888921),(1938,66928278),(1940,50675353),(1946,3511010781704006969885),(1947,23932512403),(1948,34426159797),(1949,9024618892720309),(1950,48053902),(1951,17556679805122),(1952,7189451020506249),(1953,13449243309403679),(1955,16040144767620),(1956,16034633436815),(1957,8246431608559242),(1962,24333586565),(1968,17133874262673),(1982,9434636551461380),(1987,17625670343397),(1988,2254473557982238286980),(1989,34291942078),(1991,600573361619602258400447620),(2008,15970888659592),(2009,14592727389828),(2018,17625670865049),(2021,4439367833563511960),(2044,6415535634976902),(2052,2153160793249573589142),(2059,2032968233056112547972),(2080,2365477362123935611951),(2083,16654588274325),(2084,16860476164740),(2085,8918308121838765),(2086,8918308121844418),(2087,17075374771400),(2088,6836301899043977),(2089,25543124622),(2091,17411574946458),(2092,27836912270),(2093,31320001161),(2095,13839371951271),(2096,16449638322343),(2097,4223583046047722152),(2098,4151347050875278490),(2099,27017948305),(2101,17209454042763),(2104,11841933744778),(2105,26486067365),(2106,203589),(2107,207629),(2112,3826102565608661581),(2113,28506688165),(2114,10066998415078414),(2115,27432946341),(2117,98335),(2118,3843903183342603396),(2119,34291970750),(2120,34425137303),(2122,6133923488812677),(2123,15829951401615),(2125,40143969320),(2128,3521809841659908),(2130,3754291962407887492),(2131,14114515919496),(2132,8530936029629634),(2134,42428819469),(2136,26488164517),(2137,17557489051864),(2139,39607098408),(2140,17486887373998),(2141,2365677497923269665942),(2142,17626208522421),(2143,8354875116201114),(2144,2328567203056293877914),(2145,17625667169945),(2146,9024618767167669),(2148,9024618759286453),(2150,13357121610372),(2151,16042560671909),(2152,2364720687567690043964),(2153,27019522705),(2154,2273154701721233337481),(2155,3500890259753341062),(2156,17625670871193),(2157,8670227180917398),(2158,34291942047),(2159,5921439235773062),(2160,45956753),(2161,3500397953557007492),(2162,8318658069502604),(2163,17138985554577),(2164,4439684908055106198),(2166,33468265096),(2167,1192337413392882056915111),(2169,13449243309435966),(2170,26267918594622),(2171,4510276845343252),(2172,17557489016479),(2173,17625659043497),(2174,11757088458445326),(2175,2365749485080650286268),(2176,14321487286926),(2177,14183106134609),(2178,187241),(2179,2003440560365408296),(2180,9024341595752584),(2181,34425131207),(2183,17626456741535),(2184,34426711199),(2185,7047339143139972),(2186,8776947720344196),(2188,8847524772546700),(2189,15695473642125),(2190,14114515931793),(2192,16455824414892),(2193,17475986571805),(2195,3736206638953336964),(2196,8811378329097355),(2197,13449243309407287),(2198,14866129955985),(2199,17626477228782),(2200,34291970798),(2201,22722979985),(2203,17626474054327),(2204,31998188233),(2205,8390194910039181),(2206,34426711278),(2207,16864778488452),(2208,4566455713055209645),(2209,9024343474786969),(2210,27017947281),(2211,16454879106703),(2212,7507624214211729),(2213,17209723291290),(2215,7224499296082059),(2216,1182883853432964804127),(2217,4402138085548386845),(2218,16313948932740),(2222,16455819415183),(2226,4620675175792346302),(2227,11761420202710089),(2228,16447354001037),(2229,2310320026237037085),(2230,17626204326588),(2231,34410428599),(2232,2208536560722821863054),(2233,17618139442863),(2236,27025822361),(2237,4547097972903799320),(2238,6627124114182804),(2239,8354803970560677),(2243,17479206497888),(2244,7297272013985928),(2245,28367202948),(2246,14246312750225),(2247,31856872077),(2248,7332601490144943),(2250,8213862748890262),(2251,16452059996303),(2252,4494115953346693256),(2253,185097),(2254,496791068624948602080260),(2255,3697731702104068),(2256,50675347),(2257,34426159775),(2260,6837401410671753),(2261,8354455671621768),(2262,2365749203605673575612),(2263,15147331820165),(2264,2051487103508289498246),(2265,29712021674),(2266,4403268670215762066),(2267,8177090702156421),(2268,34125183609),(2270,15147331832453),(2271,4566454200288515226),(2272,1996002546301737705101),(2273,8985372406915716),(2274,17488620356193),(2275,17556679805061),(2276,14592727393421),(2277,16310720352421),(2278,4494115953346694280),(2280,3507191623458835427893),(2281,16309645560457),(2282,17556679805063),(2283,6625946055496231),(2284,28494080647),(2285,13766483585673),(2286,24472793142),(2287,9024618896923324),(2288,7191369915599373),(2290,17416687291012),(2291,12393711870976073),(2292,12393708111568457),(2293,9024343484254936),(2294,31328406153),(2295,34022468292),(2296,17349448419532),(2298,8918790362464949),(2300,48883879500),(2303,3393052018089203844),(2305,8776811894903492),(2308,20079519484429),(2309,3908838338076685),(2310,14321487269511),(2311,20079519484425),(2314,8775843361131652),(2315,8178604277584548),(2319,28507685469),(2320,3825397582181771922),(2322,4151345467640072843),(2323,11566118359068),(2324,10774465299375634),(2325,3537448199273871401),(2326,17625668504245),(2327,17626205108397),(2328,4620675451342932162),(2329,16313948932745),(2330,8315973302561420),(2331,4494115953346694308),(2332,2300987368115119936166),(2333,8775501788295826),(2334,8527906587371157),(2335,33467740819),(2336,34274890911),(2339,17625670865097),(2340,7611458537466001),(2341,7191376240384649),(2342,16797136160921),(2343,16039071025805),(2347,16455414144143),(2348,3392699689545523247)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30843,get4 s30843 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30843 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f397f5038c08a1b8800200787821588012009801619e80e27749b8277b9d0677c9d3e0aa8dea31286de46291962a08d6a404a452251870270e95e21409b2e6a1835607940e3000801e1f7879d02bddf23a99d3d022c00200785620638b762948b5a356808a028a10626b826a497408b3568aba00486e22b48ede000801e1e085621ee8026005818e2dd8b5a26c808a02b897676e9dae73d9dbe74a8d2a3278c461048dea3a992de30440af4ba8aba2b48ede1058a52620988a15f80ae77f9de276f9d1234a8c9e311a20e35889024679a962a0850203d82b102bcea6068408b0638b5a2dd89b22ae8ad23b79b7a0389b8e6d88ea662240130098016000801e063867a2dd8ad62d68aba02281e226c801215887821b893ca0dd80ae4ba85060659b8a68d9b720388d2a0398255065cad22b587460659a7273d9d2a0c29c29065ca5225d98825458a6a15f83566a540af2ae8ad60dd818e0788a526e09a8676c9d0677c9d3e0198a6a0d582da53f9036141858670e4013063808a0788026005801202b80e20eb815b57f842e58940af005802602280ae004c18e2d68b7607889b275c9d620048976143980903dc5ba11640af0638b5a0228b7607889b200983aa02b40e7016826246791ae3a68a8283b90be055819a18d9b46056859e1418cbe5989ae102bd5ee10b9619004dd726999b6a75e9d62098805a316897601e91a646ba0ea403a0ee227819a06980120b380ed022c00200781de32f948e15a8ad22b580ae03987ba022917e1b59b2a7149a9e7559b9674587460c240e702b8002007879e0778cbe1f78b7a2b48ad62d68f6a70786d673b8746746870a55540af000801e53a89621e781de32f948e00980162948f563d3808a7079a666da9d7a7608262016815602c907a42191164048ece03d408b000801e0778cbe326948e15a8d420098a5a2958a524ba8cfe6caa1060229b460b8817a61f9e96217408b29483ae58791be0d4857d009c00200784ae00984c213180ae039856a02240e700984b21309bb102bc02612c84c26ec802613284c61308016000801e0638b762958a5e2d680ae6d89d4674f9a5e74d80660eb85ba02193ca07889b274a8c5a25d807a59091ae150a0ee014852a02e9b0902bc02613284c613080020079a5e74685624f29d35022e3a6697402702280260638b762948b5a02b80e6028a10607889ae70c891a13e9a41039c02602b9c3a02284166d180660059c4270a8c5a25d807a46991ae83aa0ee3b382b20eb826a06940af02280266d184ae000801e294856a839917e70a9c521e787de3d39c1e2dc9c49022c0266e684da705407b34a8976358402712b8016000801e19e8a52009806601e808a0399e9232f802202b84da1379a5e8f69d3e2fa819641b9b3676ea0ee056824225d8199065ca528f6867a3178bea34a906e41ca0ee3a68d6225d84966c840af32f802212b9e922949bea6ba80ae46b9be234a81ee6f2a3da06541ef07b82573168d61008ca5a295802102bc242056806683b80ae6f2819a07bc96225d9be2350857241d40af40ca0ee17182420568a528f68c7668e80ae07b89be0669bd225888b5039c07a039408b01e808a32f80e703985366f640e713684e274d408b01e84ae02290c2039819768e84f26ec40e713684de697408b01e8b7e00984ae00580020078b7a2b48ad617d85f23ec83da03984a6030819614f82560eb808a6ee4257584963220095b1065dbc21379a6d039c07a19686ed023dbba1369d19022c4de699407b00984ae000801e0638b762948b5a02281de065808e19280c20e785f21298542912a0e632389b20399d72760807a75840e72b48ad61e08741023c196000801e02281de12b82560399a666a58562839808e69c40e70658256000801e02281de00984ae2b58aba13c9d1a158a0e675383760399d29095c6e269984f27464197000801e02281de00984ae005818e19e8b762d683ae09581961b58c8e912839e6a39a866969a5e13d9a7e1b69e920789a6e68b89b269c85f2171897659041970eb87ba0778b7a2968a562d68f720d38c3e912839e6a39a866a581963cb854659896521719a2d0e7ca5629780863cd434f2d68b7a1ee8f720eb818e2dd8a52324844626c961e382961a7328a6a3cb9db10d0ddd23cb9de1095c1de12b84f213e82560eb806606386d67399d3610482aa7a481e26c2834274a42570959d4d0d0c15a02b852a21d91d9095cb5a2de87ba3dc818e2dd8a5274d81e226c9d2a74f857e3cb897667a41e32dd8a522d680a2841891626b41df2968a563508c8630f408b32f808a13c84fa74d41a329a9dad022ccbe0229a7e13d9a5d065ca52839961e29a9a71022c4ae000801e30580861148a5629780c21528051009c02632f9b7a13d9b61009c67a000801e009808a68d84f26d8408b2958a5e021864a0308552014402712b8a5a2958a5211b9b4213884de6de9a367a48cbe8f69ae26dc815a0908c6a10a906e83b819a0388023350a151) (ReplayFast.packedGroup 6 0x19d94aa55695424969586553868e56292d6397958238187567c884de0ff83a24e29eae06ea3851a3ce762e7925a13783fe0e388164e2a19a452835e54c925655c89c65594113044967a04483fa556411304484d71f58b0d044c4d61378111135c4d652a467f887a48119dcfb619d867e1a388664a3468f19d867e1a38fb66bb958a0fe96a91a3cfbe5a983fa561467f19f955a1a1c3fa59e467f19d8fb68d146775db83e65a8465b5a4998267983e65d69e52196439314f88128d987a23bf8fd63da839282b465b0fe9569061c18649a46533bb8e760c788024fd921248591fe6198f3a3d0a3a21a3464b0bd8101173cb2a050459338d8a99161c04e2f5a29502bc58619f80ad161e0161a89f1915fd4f24b3829115edbbe8248a9915cc0b2328a33915bdeca7d685aa7d445637f985c67b4455b3bf87b1154c50632fa12d12fc87e22089ea01341a706984bd151cbb63bd8e2e3da449f8c7849e6ef453b16d9f9114dcfc20d9452f294a37d14ad4aa57083ee5a744df0fe84d70f994d512fd62e5d1449f02182910d9d4e20f9849d0d8c3668c583610c3c03e00a830d127c3ee52f44976188ed9120c0864f2a092386447334d8ee511bc02e7d9446b2cc9e09117c826494445b39fa48d110cc2a446443f3bf843b2eea28110ad0ea610442760e93467c5983e60a441b28c8d8626a441728b8dd5104c02a10e9ff1103c8e21d143eb4e191ba10083ea5d2440b0c192621bc43db1578d5289443b72cca1890ebcc1636a43ab0fe80ed0e7d9da22299f90d3ce2237e434331d890a2bc8d122c888c10c2c7865b342e308383990b6cb222bc417732c8d363748f9e3e697c631d82da0f182b26d481762e389828f2a3e10b6cc762428af23448b222309d526d483c226042cb2eca1c90acc0ca1e642af2ee89a50aacb2a24d42570138dd64358dcd087c24e16a90923084217163917d080cf023c196ca08041e307894d907bc3fa0f79779069c7b68ee41a306981a1079c3de078c3e60f8938d069c3de0f99545068d4ca0fe9729066c3f64f441970c981fe871417308587f9057c44a5e5415b3f4886d044c3ee57040ff0fa93ad03dc3ee57440f30f79781039c3e653940e3162917d02bc6867cd408b828836d019e1625e8402717385da7f0401f321a355005de3a135a001000c002004c7da0574003004800200780161e186ed005c67a009801211b8066106906a3dd80168569d5d005c67a009801211b8066106906a3dd801602285c26e293fa75e408b19e8026004846e019841a41890ae47340670049b42009808a01987da03c9bb9019c08a1f680120059bea0199b4211b8026000801e6ee83ae02b9aea1bb85161e185f66f085c2593408b0049b42057808902bc24204440670049b420e8801201980ae58987e65a040af6d0818e166808b0389bb9019c0120059b42000801e0199bba0eb9bea008962632f9b9a16e853e593406731b8d4215c917e6fe8f563634013056842e019808a004802600580020078ace2b480f675e80ae0778cd611f9a5614080e66c49b2a4a285c654340f7056842e2df818e0048016000801e2b38ad22b580fe0778cd669585026ca83ca09a829203d93bd03fc15a10b8066009801605c80fe5894173056842e00480e26de415b019808a0048026005800200792ea15a80ae05680f26de415b0058026004808a019800200792ea15a80ae57f80ff0eb9b8a6e080fe3278c4601ea20a33840ff2949b8a6e09b7232780a28418962239a20d02bca5275c9d7a75a8d2a3278c46338918e457807a35887767584067019808a009800200792ea15a80ae0569d7102bc02601992ea1118002007856a3a7808a0048a5a29480fe39580ae6de9b8e3a99b6102bce9e2948a5a39580ae0eb95f65818e020d0817275340ff2d6808a000801e00980664ba856a3c58016004818e2dd8a5203f815a75a8736239a10626c9d6225d9809056c3aa05640ff6e29d7a03cc3ae57f40e30eb9625019c06602280e210b843a000801e2de8a562978ad22b58b5a03c8e0a3dc86d61d18502120805205e818e09a829250040f3019808a10f8e9e2968a523c58e5678c406710b843a00480020078a56297806605e95e201480ba14740670228012009801603c80fe6d89d466979d1a6c280660eb8262044c5c614a946218d40ff1409d466c29d367058c9e0ab40f310e843e0048016000801e2968a562978ace2b48ad62ae80f20dd81121408052335855903cc08a10b8e9e2df818e00480262b583ca5bc80f6140821e0b280f20eb96fe46f40f70a49381039db627519d1a6c283ae1719609038c42e10f8e9e0228a5a29480e23958f4e46840e3022800200786f61e180fd02bdd6a7468ea6760408b0048016000801e2df8ace2b48ad62ae85621b8808a03880ae07780f63359a5614083761f3877e03940af02b9dd103dc5622df8ace2b48ad62ae8c860778452335808684a922e0dd85f21f380e70f68399038caba00486e22b48ede00980e2)) (q (ReplayFast.packedGroup 6 0x35283563394d4b7cb9e9a25d9f2534bd5be47e8c71345c17a17f82b133fc6ba56f4ce77819e6225d9e55002de0609b8009336de067989e5625d9989335c59645f4caf2b089f932ad47251b9485329ce366188ee22b08cd531dd90663d8fc664240c7051814e2cc80c531cd77266a44fb13e84c67ee4c6b1309e4d319c4f27e8477346199021dc98fd318d46a51e8fc25204c575b9a3726049a19313d47e51a8fc651e4c4b3129e5e13ca025312c4fa13d9e4d310c2725df456315885ae16a9eed304e00213a9fed303cbe666a4c0b5058a1e63d4c033e88bff33384a922bc5f622b4bfb09e824e7b94bf717c88612fcc59a45f4bef32b8dae49d4beb05585ba85b4bcb7b89ed67bb9ede10190664f04bc340396552a1c712119466f38d866d2a0c8725a04923130a0311abc92a2d446830308cbe0a9814604f89120cb8ffd107ccca35385fa12a81c343f8dd101cc96280c84b231781c23158406107807281586ae7cd89222a1a07d070cc5e41790722a08d6a3a6a3f235881c2302a0421e1a0161a091b12e1c60e09545b316c8b852e5c86261f4b8749aa0412dfc0a279d9201270df622dc46ab799a056868806231386aa8cd89c114cc07e0a385312dce03221c835a558499b055908a2664b6f286905e1014b6b136a0312d4ccb2143a19d2d0cc8288d4afb81c84f680c4aef063a0761668976843a05521dc9de8a3473f01f9be51b1cb321b241e339f9d7e1b1419b06681e11c7dbb626c465301f9b9d066c3de066464b0f797850f8cbba0f8440f55d840d0fdc28214443e328a8952852873d0cace0e8bd95a90b7d976222998905fc3f60f7989a2bb8a6a64f8aee05f83f6681958e0ae87d268c8b320ca83e20b795550f8e26689692260c8a4410b7d82a0b7874e746432b55582ba1f488723f59a322cc83e2899a25a0ba82f60ca9a024d78bae19481026cf8d5a74b43e32948b320b7d82a21d874e3ca871d0aec3e251a417f6268aee05f86b229a99fe64fa30e19d955505fcaee0fd958e29a83e20ae993e67f9a2a55582de3bf8b261f48a521d59d1e51a8afa192812e00e80460e5a1ae05f852d2bedd1e23688767e842df3bf87d2204853e0b78c3a1e842df3bf8bb62c987d20b74aef84583f5269c976812469b6648da663643f766a83f65ca8b0e1f4986d0fdc9a666a977a2bb8a9e0fd93fe4bf98761d48816870835e61587a662386992bbd8a22a7c7d22c34a733f598f90b7c53e20491e282b8b6e1e88c1e37c8e2e10f97ce67382f60b791e929ac7d24ee49a766a958e794977919dc75626942072548a2a0818675299de3a7ff88fe7fe466738c8665192c12e6ce864a8994a57013820e48e4a4b573a11926fe2aa16649af00b89ad1f7c17a165466719987dd26cddea0a749af255a02d269cbaa0b49489266ccae50f407701d8b9522dc8b65cc441b06f8419263cf0e4a9434f39e834d259cbaa4934947018924924fc6b259e49372da8b85246cc2a877491738e9c8508bcbce08b490b21e9621238cae278448c32f692e522eca9e2a648b73a797250b7c2de3fd40eb03a9e5919dc6760a548a379b80891ebc94e1eb408b0c9838a022489f0c9a29106ec87e22081b9080c2023ea48672cc8e4a0be97d24ae836a6c588651ebca0287e47a31e891de1eb486722f8edd1f8ce3a2ed8a522f7838e3bf88663da8f621f8a17e22848972258051226d83246d48970ba9b2521dd55663d846260a486f27b804d219cbde0e38efe59c481b28ca4051fec4be61847f3321a42d1facda64ce43870838ab50afc3262f78b326ae82be0e1a3190ddce860cb8375041c32a04183791f9d75e2be97511f7c7f260546932ee97a5103caf233494650afc3262cc8e861a491ca91da1a629782be10347db4bf83991f5c3e65e247cf2b18aee92447cb2ee8ef28ef8f6e3da8d6e73aa4611f0c55e00b84511ede352144479b47e8d7279f47837b5984a7f4477f2118ddd1ddc852189476f88888462bb83d51d8c58e73785951d6e2220e6474b2c094d91d1d34e36c47430b491391cecdca01396c91cdd85289747232df83c91c7c8da7e847172ca8ed11c2cac2859470700a84320489ff11c0c20e47946fb1ac999d1bbc7da8be46e712c9f7d1acc6b25a846e32cb81326c346b31ac9e525db83e667e46df206885d1b6cb323f59aa28fa90f685e83ae916868e44246d7768829d047c11e7aa46d310b92251b3c08616246cb39f86c78f597ed1acc6b25a846c339d98ad1addb6628f46b355f83fa67e46a32d78b823da469f1fa8bba38f9aa235e8cb51a6c7fe80d46932f7983265443772cc8ede0dd94c21d2468f04c9a891a1cfd650a41135a88112667443f1f8843d06ec9fa013411306e811114ac80e69144df28c813276d41bb79483e65db411304481ba4bf85290e8cfb643f95bd06ec1124bf84dd044c11206e83a21a1467706b8a710e8c3a206e465b2ba83d50e8c7ce0fb83fa2c395c106ed55a1f394aa2c384dd044d6a20fe8306044865a) (ReplayFast.packedGroup 6 0x7308a2a0b2419306b83562a080be064851e66293222fc8cd633e8d06343a10e1768ce628d89ba164981e7388735164d3222a68e3a3b385926678d260b79ffa266a051064d98a2fc94460649ea6336851d0d5cbf202f95be31c8ef23db8bba2ed80a20d5850e66e89a666243572fc8a8233580be33a851e31c95be3bc8f6e2ee8bb6028998a66e99aa4c88a9a47b9ab20d583e6352974e02686ea866884e75643574c88c7256f8ef23db8bb61be8bba2a682c60b4835664b87ce3938d4e34b41af06b8a8202f99aa33a812e38941af33a8e2a02f932266a8512147809233e8d063438f6265d894606f81ae34291227a39a9a60787366148fa603797ae18598da2f9828629985a27f840df1cd8dba30f960e6139132848866a2b080dd36ecd4e36d8f41251ce2a02f851e3438cfa144932233a8236074894628d828614e98da1888dca36e85926074e270fe9561251d98a66a932212b8cfa3418d0e92799766a48a16796a05e8118c5a0b78062667a3de60799be1cd86428508f2242c9f7e819a0ea0748e2625185a26364f633ae8e7e3dd424b09298ed38aca8231c9a0a33a8e2a0a08f0e66a4e2b02f851e33a8c7256f8ef23db8bb62ee8a9a3229a0a02f84ae47ba09e38a8f5f6828ef23db8bba0748bb62a68a121564f4314e98d938aca8266a8e2a0a18f0f0f983fa5d397365584e2b23982362f99e5a7dfa04602c8fdd33ac96a2a049a76ac8eaa81b89a67ae425f0979e39251dfde2519fe1248c9227864c4314780bd094c2527ff48f316e88f2101424b310824a7b54c6b2a68e1a31c4c672f9a0592bcd44666a83fe5a04aab2f9a02129fc05e3f98aa9248c40679540bf02f9fca803892213249ab32c887681a453b14ea4b1136c0866ea425f0979ea50b3df9a7ef82ce7d240bf02f84cb21c97f10b3c05e78d40c78509f7d02fc0be7e68f7221c84c613280863198ed682d93ca31e80be7e69fbe7089c1e2a0981e4c899be45e8f228f6999e7f19fb271e8e2a7c182ce55880c604c8f621a382de3d091ed031d81e39f8e1e031873a33da25d132c4da02fc0be3c384c313284c280940bf1318f5e02180be1308c663b58a8280a8a7e21ca0b66078e7e45ea3da6ac998a26a8f421ab8fa129fd3ca33a887225ad9aa133c3fe51140bf1318f5e02180be3198ed621c9ea6801a0b6607917a8f69ffa25d84ce1aba25e3d09989133e0067a99ffa25d89aa66240bf80184c63d793ca82d80863198ed602f8c6a43d99a902fc87202f41b33ae8eca13340bf72c80066078e7e45e80c68f68b2a24a89127fe9ffe2bc896a02f998a4c8a1be06c832229f4c6721c86b912dc4b67d644cf86a80c5131c4ce319401700584ca1319e5d3ddca9a6074f737ee84f67e84f630a381be43d9fb622f8be638c9985319df9a3199e1d33ac23615982827f5853a7b68cea3084c6b0a38be67ff44cf31a9e3a1339fed31ac4c631a44db7e69f4a1369fa13d7c4b67d684c27da44b712d84b27fb423f08f9e8a0929e053b5ced62a64f573df990d3d4cb222caa1053d0cb6288c4f3b0ff99a93cdc3ca0e64f3351294523f094413cbc85200346bb56f86ba31c4f2b0358ffd314d0fe6b74c0b3e0814f3b88b2a05348ff39fa2791afcc0a63944bb12e92e27e844bb23f84ba1af9f6923fde1a12d9e4d179c95290645e317988fd13ac5e213aa02612d9f8123fc90679545e723e88fe79744ef7a29ece7ba85d27b244eb8eb85e1139c4e67e09e1a13f9f69139c4ee13984ea79744ef80984ee793423f08f825e78345db176a05e1799ebd175df867b285ea7dd45d33288c52338965e90442db29482d9172c5d21759fc21729fe5174dfda80f85d27eb49732b188d9178dfba7d284ea7e845d717885d67e445e725ba04d176dd3a25c896a7ac40270099fc27e485da7b3402717980261749eed179dfe61799ed13c6c60208044d38009fee21884d21839f990b2c2ca26a4db34c88db13c3e0021349fed09dc27678e42530949ed53c1dea63bdc23e7b5444f1138a993b9d6c65af8fc25ab4ed738f9ba9113c2161d8844d3b3cd4e1644eb33b28af13a9cdca01386028b24e7b39e81c50b2e10e0b2a1053a6c76e0e6400b36b800939ec07e1444e6721c95bd396c13a0fa4e5732c8cc23b84aaf0218aae386960e6ea4aaf0218aae2d4892e583913138cdfb625a9fb1387d8da5fc862a511435766283565584e177f885a27ed4cdb343850e8438a465118dae33645a77f585a68064e1321c981d383cc7a4754e0b3ac8e190d5c3566ac4e078129ee26bd9fb1380ca168114df3159a2d137ac17a0f1823116ad0fe26d422b888822914ec53a7b485a27b3453b16a8539377de0e16a9e2936bc27a0989eb52fecbfa796825a7834dab1458cca90b46531948521367c08658d4d978588bba2a68f6e737a23135acbba8d64b7b520947e3ef94692b4cad22de8fa1359d41a5078fc65044d6320b8fad177c5de642484b2129bdd22bc17a22b4d5743da161000c0026b14357))) (q (q (ReplayFast.packedGroup 6 0x2a09f8e81da00e61f859a07d84ae317809281e99aa14f98da1719ef20ffa142511805e0a09e6507dc06221c81f50b9cbf65f041f707d9f8d0b3c5fa0b341f75fc8b6a803409321c809102ccc7a0b994a5024c0627fa807202484ae0f28506140a072799a03261f80b2165842e7bc81f62f4a06a24189c265d41f781da072311a00e12ba07a16b8c9e18c98da42c84764079d5a33840930f2806261f859680c8092018987e8039d8a76180724c897f213d84f281c9e6632f8c7a34680c21a082a62449b3e0cd81f50f2c58e61f406321c8061074ccbe46a40632a0807266a849a01881d239f83ca14185d90f2c49a0748e7e01c83ca3358c5289e43cb074849a01c83ca31488fd0f2ca82074849a66a846601c83ca378844e540833e085444f01c8a8211999aa1268062074809211383cb5fc8fae0f298da15880ce0a085a10f2c85208541d3018849a01c8c7266e8a9a6828ef23db8bba2ed80a26628a120f2850626981d215643cb0188c722a6849a3bc8f6e2ed8a122d680721cc9a0a2f6932211997f21ae9c7a0b083ca3358c5204e8d2e74985f225c43cb323952e6cf80c211a40631268a8266a807201888fe0d4876e085c3e65d3406316d84ae2fc82161268a82119823601c8c722a69a0a3bc8f6e2d78bba2ed8c8a0f28cca107891e0d480aa0309afe1dba09e01843cb31c8ef21cc99aa04e8d2e74985f233384aa03383e60f2974d16dc216126807231488fe01c82161268c525fc86ba04e8d2e13985f233390c1126ca8266a846656f83e65d385b62a0846666a95be6078a9a6a68e3a667992e0b48072682849a16e8d9671ea162352998916ec3e65d39cde16ddec2389449b0f9974e4c882160fe8f0e55885f603382be7b0849916ccc526e945a34f68469164c24a511457333285fa4414563158878113fccbe3338f821ea8651113c07217e82161838cca5fc93221138ed66078db60808aae31e8469113c07217e82163838c7256f8c6a73a844d133d70e23b8c6218a878111acc4a8009fee13f9e39119c87233a440f4b384e50eed70e23b8c6218a8c127d643ab20389b50d2e2de6b7408f103808e72c40ef0e6834a29f40630ea864242c9e3e40389220e6834a03b80620179f790eadf5a78e9ffa3f79ffa240a0010d5cdde78e42532fe825278e435343f88090b9ccbe4f680da3ca42cf3328c5244142cb861814d09ec5ea3d5421f876839907dcc7a3ff41b390a8ee1064ce963a4415706c846904ed5be037de2e31c40bf8618f8212a407321c80de7f2a07602f84ae01ca0723288c46803813a7b1987e166859610b815664ba03209a864251190b204b901e558876633841577629d867998262016864215c90b2239a1a2241907e841a10e81a8f862ec897a16c413b04e80de01ca0728039fca02f84ae0ee9ef20a08af104ec07231040b72588aed02ce00e81d821e7fa4073037a00e02f813a2a09fca12b99aa01c9ec661f859a1439e6602c8262016864242c900e0ea407334399768039fca81d84ae02d80727bc850e80c9e66055856616497ae0a1a07a81a85ba34a8a0e2fb415702ca00e7fa85a22fa8632636a07a42c861641f8a86810413b0379fca02f84ae803813a7b1987e16685961439e660988bea81e8cb205590b2645862e81a85b621d9ef1055c0de8039fca04e9ec602f84ae61f859a1439e66016826202c8bc280c413b03780be8039fca81d80b67bc8072024850e31e9e6680c80b24c899ba04e85661648d0a5eba07a2dca26616e82e607d98d904ee00e12b9fea168987e18c842e42c992e41f8756119407381d9fca80380b67bc84ae7e3987e163813a7998072678413b317805e2faa14281e827a26a40b712b80b616d813a7e3850e799a032087824e7fa863e42c907e055846681e871237c8602810413b16d8c5e18c90b242b9e3e41f915e90784064719e66815a3f225888bd037c87204e8e9e0649fbe7e680be12b80de2fc9ea20b29fba5b48c460d542cb06480de7a88bf2335813a7ef8a8202f8d0e0b2866a66240df0649fbe2a080be12b80de1ba99aa7e88c6a14583520b3828213343531649cba04b9f060d495611bacc42037c13a0649fbe02f80de01f8cea0a3917e06f86e9037c1922a080de25a82863039fb51bad98a88a8e31037c0be04e81927ef851202493223418cfa12b82ce05b85660748d0a35a80de607435742c90ae407915e33b8ce2239866a8fc42cf7e69f927b3853a84d8c2104ec8720d582ce0649fbe02f95be31c8ef22a68f6e2ee8bb666286fa3229fb238c82de0a3813a27342cf0b3835519ac96225da10e7ec42cf0649e1e2a080be12b95be31c8f5e3ce82cd164c16e159a0e106bde9621a419321c8a8202f81ae2fc8356064850e66a859219a9a9a2eea45e12045931438c6a66a859219ad81e39f85db7e28e25164d98a38e9a9a66780a264b82d20ff8d4a511812e0c1419306b83562fc8cd62a080be064851e0b2d32233e8d063438f3a5118d6a607a2ca1cd8602) (ReplayFast.packedGroup 6 0x168072257823e1ab807501cc05a0098d3632c8dce5e7a0b251197f212e98aa12c807107ac05a0099ae623b84ea3218c561159e7256f406f01b9efa25b9fe22869fb501dc07607a824512dc582145427f09f9ea5115c4ea005808611541c707184d1113deb27ec9f7a174a049107c41e7a9425b8298399073c87e220886d01dc25a7a2402721c80762b48bda009805a073856a03794ea1e78bba210825d073c076016802603781ce05e85fe5028f0a8978221073c076016802635081ba11381ce31ca25e3c0a46d073c1ba073444f01d844e126c8fe31c444f01da262102ccfe101c4ea5fc41633508161091ded60919ffd0f6c12e0e6407721c807507bd4b607b8536563425f35083d901dc076016802635095be6079322097425b7a9825a7ad426f07d8d8d097c1f609b40b7097844e02d427f13a9f9a7d685d2800426b09a8ef509bcca63864077016802601d856a45f407721c8075090df5a1079ed67fe806a1018a7a7be41eb09b82427b94077119805a31b802635095be607917e36188be12d81ea3438cfa04b812201d8a360a2827d01dccfa343981e8f78e9e0168c6e12f98625ee8e363be998a3798eda3da8ac22d789ea66a840a675999e7ca86a6811a066222807507ac4b6119981e016917e36188be009857656f8c6e5fc81ea915849a130892a28d828a3468e8232e89fa2d78b762e08f6a3b2a1768ed94765a044c301c896e66244b7119981e016917e36188be62a944612c80727df9ffe8189fb623ca04512cd98a28799a9126dea67a884b27a7416f05b9e81119c87212e85125fc444b6078d4236483364c8a0990f6cefe0f6426711282667ff8dae7964267099826e78e444f09a825d112dea636b9e0509fc1ba3be8e366188f6a3b68b5e32b421f4b49861009c87200940b302181b1009c02609f80af23f981d009c27e016802632180ae02c80863868e3e8248d724c88ca5072c0860eaa17a11240b302b801614797f1005c0160729f9902bc27e898802601680b245f8d8602b850e343844e1198a36084820e63685ca0878855119c02609f917e02b850e343844e01685820a8444f0168d861608a460f2c00a51140af016917e35c802602c827e321844e0f2808602ba0b60a2a42a38f84be125444f016917e35c8d8602c827e0098c860f2808682d9be662a87fa0ed441f7fe896e7ff439f28d9eb27ad99d20e743cb13197f10eae17a8c7427f21c8e66016917e088cc724c88061000c00272c41cb00581c9073c06245f41cb13e9e1d071c4c23dc400b0029e3a7a982667ff416379fa27902dc272781402721c802603880b60fd80b1009c87205880268978f020168d3a89880e202d80b2071899612fa46d071ce7e1b286c65fb8b2a410801d009c162038805a071827e009898626581ca14e85ca059883223741cb01682e631d402705881c609f80e20098c7614e85ca0598832357402705881c609f80e2016a1ba00981666d4804a01881c9009c162071827e02d853a505824a145853a12b8025071c1622b48bda038805a02c8c720599e2e3bc91fa2b981c635b8d7a268a2768ea83c208841c703880b202d81c66788519071c05a31b816231c91fa03880b205981ce35ca38e071437f7408ae62b1a38109fc82e187427709f8275009d8aa1af8025058c872058981e0d2c05a0b9cd8645f416302d80e202c816639e40270099fb67f8a0627b98d321c3816249b40df3eb80dd075c6b60b98b5e2e081d50cdce2222e42e7364826334f86b5093e09a073423b26581e102dc87202d41f731f9f0d06bd5360fe964d03bce3632d40b75fc80e202c816601681ea12e84ea31b807e02b853212f82822c59be624b80b660792a201483228ca873642340b7024805902cc53a18898d902bc0ba2b68f41024c4ea12e853201c99aa61f94462878d86662407b12d9f9901cdffe1b99fb5018cd7e1e6405f38da1fd016c0720188092017a00e01e84ae1409e6602b85fa37c9ec6098864242c90ae4038c0602c9ef2016987e0ea8b9502cc35215c405b016a00e098823a7be88e602d40af21c8062017807201e850681ca07a327a07634a8092311a00e80c850279984ae4c899aa4c7931a02c9ef217d80ce05e98da170a0421e1a01603b843610c842e159805264b9ec61a280ae098a07e0ad944619090b25158b72379837e46d8e6103bca82578883608540b34c6931e4c8850681ca07a327850279984ae80385c609386aa636863e324847e42c9456379855501ec072024805e01880b20d28072017809201880b2803a07a01e80ee7bc85f65dd97c2170880e81040ef80385c60b9407b01c8062024a00e01e9ef27a48af901ec062017809201ca07602ca07a03b85667b1a00e01e8d5681540ef803922e8399ef2815807a7b1816e54b8c1a06b407b31685c6090807a5ea863902ce00e7629d865fc987e14f80b22be405f21c81f612b80627e3a076803809201c805e33285fa441841e0d4876e02a80c27bc9e6609380ed017c062)) (q (ReplayFast.packedGroup 6 0x2e3807230e8ff5090d4463d6826a3a899b900be11e343825a3d6864e107402321c987e000801e21c805a0098d8615aa32e3d04003009800201680221204003000801e21c98da0028ef2016802634d802e3758cb2331824211397ae127cc0e0f5444f361856a0f583e204d893a2508b1e02843e367499da67b8a0267c43d73859ffd090c29614e812204d94ea15a99a22ee8d5279da02d077c1ea21e8e4d00bc026016800a3bc801e21c98da0008dbe00b820e0f682a100bc1ce0a5853a04894ea07783e1000c01e016802634d82423758cb2127800a3bc80260168d3600782423758cc23e98cb221c98da000853a0a2851d000cef234d94ea15a8bba25f855e3da841e00b9ad2000a091090c01e21c8022636800a016802636f8a2a2778a2e14e9d0253a8515042c3d60e640734c8a095008c236007800a12b805a0098d363a7a11e008807203884fa3758cb2146810a04d82e6090817a2118231090cc9a919824211384ee59f9fba7a8a3c27ed44fb01c80e2008800a8478ef23c58bda016802634d8dbe873853227897ae1e187923618d7e0d3852e4909d5213e45330738e361a8870a27b4073008800a0078ef2016802634d80723758cb20a685322ee8d863da8e3e8db857914ccd363758cb28478ef22f682a20428fca3868aba3d69aca83583c208c40730168c86008800a0098d3636f807210c8bba1a4887a01744338738dbe3218e7e3c58d36890a10e10c84fa38d924213c86726ed44fb4d393524d0935e2228e0101cc1ce0a58e361438e19008c01e016802634d80720088dd632c849f14681360b98a35008c07221c800a0098dbe27689de0088291119c67e0e6402304b80e20028516016a11e008841e2d98f5a8488f3501cc00a0078ef2016802634d80720138dd630a8cb20e78bba3618f6a38f846501cc05a321800a39f88720098d3636f8a2a87389de8bf94ea890a10e14e84328f7923238d84f263398b663498d658e888a0b4885a7c9401f21c800a009805a3728dc200794461278a3e01c8076185806d127cdc23728d3635e82563618dca0138616180823e03880861f29bbd007c0260028dca0138dc23bc805a007849e3e98e8a132e09645f449f1858299007c0260028dc2372805a34d849e03886020958d7a6aa801d127c0260028dca0138dc20168c8601b8616132a2421f2849d132cd866ab44c334d8cb25e78dd627982a9120c5161448cb274342430909ea5119c4828e6441f2f692690e7c45a28d42e307d8d89096ce7e1c54073038860601d406f34d8c86095400b21c981e096800a3998072016802634d81f6147851638684ca04b810a04d81223d68f4a38e8e3e841848266883b63618cc23b88aba2af8466662841e01b87a663682e214e406f30b823612b859e37186360e790aa42b8c0601b8ff66b2406f381896e01b9ee5119c872607805a096807214785163998e1a38f8482361802634d8f5a07d83b6002812266881360a28a3614e8dc6636425b21c8466016802611c800a34d8cb2373821201c8e6631b84c204b850e0388602112821a1508c3a096a351130c46601680260028d3632c9ce23734467607805a00984720028d3632c8dce0848e6601c84660a3917e15d861a1308ae63ae86a28c844c3399981e016802634d8cb211c800a373821218681ce31b805e38d8b5e3b68ac28c8446760785121608336086400b3998072016802634d800a11c8dd23308466130851d13dc266130c5163b89f8a0218b2a88944670168026002847201c8516130805a009800a11c8072399851e145808634d8dd233087aa119a17a12099a2361853a29180765054467009805a0028472399807221c84ca607400b21c8e6601c805a0098d36607944613d860611980e2321800a02e80861438e1a3d683b63308ee27e285cd002cd3600289de8cb8dce290898a32c8b2a235446713d981e016917e36199e2016917e160846513dd4466078e66016802634d84f608f807613e8d7e36198aa75f8a3e371932244344fb51184f608f8e6601c805a009981e07d84fa1458e1a38f848113eccb23438b5211280e113dd81e3998072016802634d81f61328cb2343917e36185822918512073a4962cc849738d8495132c3aa14543b76079322017421b4c897b907ad2020aba24104fcf4a4a0407321c8071024d80a6089802754888a113407301c81ea009805a60797f20248c8604f8016021845215a81c904fc05a2578c866078d3611c8cb2373821208689de511826682d808604f83b64c89861024d7f26078d3613a84ba11c8cb202e860637380e2084809101cc07213241c738e8f2501cc07207a802601684ea0058c860218456114856a14e84f685e81c617744f785e981d13ccefa37ea095134c04e28d98621c5407301c81ea016802634d8c6e11c8cb25e78dce61c8a2e6bf8d8a07384c72d7805d130c79e14e85dd087c21e3b492d238d407321c8071091c24a4f9407307a805a60797f201c84ea321a17a11540735118026) (ReplayFast.packedGroup 6 0x8f402f00b801700288720038c7239f80025fc805a0098d3613a80161e780b201080ba14e98da3708aad00bc02601680025e78d360039cb628c887205e8cb20028c7200b8dd6234870231b815228c82a100bccb231b8d36372816e3a9804e0a58aae038400f00088720168092257840a0348096016800a21c8002024a11e39f802634d8cb25e78b2a0038dd600b81660ac80fa86d400f0028872025a1f2003409701688720008092257809610140d321c800201680922578405025c05a002887200080928478ef20098c6e03481760a086161308f26025814505dc05a009800a21c800202480d2073979e32c8c6e34d817637584c66bf4177024805a0098cb231b80022578872002a1f257a84ba054c68e0e640d3257828e03484ba87c95e9051e3ca627412b2d98f35034cd3632c84165e740930028ef20008872016802634d80920348cfe5fc84ea0058c8602184561149e76361856a028812a05ba32e02e9be60518b2e92b893104ad44601d853a28f8dca63640d3024800221c800a009805a84782e603489368cb816e39f8e9e0468e1e09f812a02e80b104ac26600593e5046c16e39f8d3632c979e03e8dd62ca89e686d81760aa8d160f180e245b8aad034c05a009800a0b9a11e39f80920348c163218c7e8f580e21a88ac275f86028b840d301682e60248872034811a0028e7e000805a0098d3628f9d7e36f821e3b48e3e11540d3009805a002800239f809221c8d3632c979e03481ce38d86a20039b028808dd5034c026016800a00082e6890809221c8a3e62a8dca08f940e14e856a12e93dd024c00a0008872009805a024812a33f97f213a80163218086114856a034816e12798d904ac0920168026002887200082e6034816e04a8e7e05480ba02c8405054c0920a8412b24da11e39f8bda34d8c6e32c979e0548dd62ca820e03e82a21a3812604aa3fe49a8786230822904ae1927e5a0c5034c29a024c00221c800a01680260248cfe5fc84ea0058c86021828a1148d8615a853a6368dca186885228d81320e64093002805a0098d360b9809205b89de375812a28d40930168026002887239f8092890a3d62cc8465024c05a009800a00080d20e7805a009800a00080d234d8d7e0778dbe28b8292096805a919a3de3a7800215a84ea024425b0028002016802634d80e214e92322ab41df372873a38884d1034d4d25e74003016800221c8c7203481de0098d3612d826d077c05a002800221c8c7203481de08e94460098d3631b8cb24918d0e15d81e209098da28883d5090cdca1858255078c05a31b887231c800a073853a8b28f2e63641df03488720008c72016802634d81de06f826d077c2e231c417b34d9cb606f924504accb211640d300288720008c7239f812a05e80d207784f651141df0008872034800a31c8e7e077851a04b8759077c17a00088720168026002812a05b98da1e7849d034c05a009800a04a816e21c800231c8e7e2f68d3631b8cb203e8d0e37580d236c8c3a3c0a2ca07781e20388d163ac8309078c1de21c817a143826651141df002805a21c802632c8d3604a816e375820e07783da14441df1439ce105bcdca05b417b04a800a21c800231c805a0098d36277804e05b8dd63058c2a32c8d8e91c8e0905bcdc2185860601b80e104ac12a01d887205b944504ac8720008c72016802634d826e05b805a002800221c8c72078897e2648e7e0098d36360812a636853a05e8db22908dd62ca8e5505eca5a3c0841e3e9412b05b800a000887231c8e7e0098dca04a861a29088528a183e905bc872002829204b8e99008c93a1789975000c00a21c805a00980020088cb236f8dc25b598da14e851e0a09b85008c34a008412b372804e3c6402304a800205e8872008816e6369446678805a5b582760f5416f016800204a96d621c8f4104ac17a016802634d88720028ef2000812a077851a678805a000851a05b88720028f2e186416f15d816d077c0260028dca05e805a34d88723bc800204a802205485760778616847837e3e941df12b861a21481de5118e5a09441df9278a0a7eda0467df9ee62db9fe105ec05a0098d3605e80025b588720028ef204a98da0fd853905ec026002805a34d88723bc800204a8482009800a008887287ca11e18583da0a7412b8c7801e2ee8f6a4c88e4d008c05a000899621c800a009802228fa32e372802f5b58f41008c05a0098d360008996007828e144401f8bfa31d000c00a21c80260078002008802e36f8cc204a402f00b80e2009801e008800207797ae05e8872002805a51180720998e8a8889ca508acf5a13c41df008800221c811900bc022000801e0028872016802634d8c8600b804e79f812b08a811b01d944500bc05a32180220028ef20098d3636f802e2ee8d862548f6a07782ad00bc05a0088002007887253a98da51184b20f54023000800a3bc88722f6805a009802203882e628fa32e2918dbe276802e511823e62a812a04682423da8c7e193a242)))) (q (q (q (ReplayFast.packedGroup 6 0x1c873602e82520238b7902ec0020168c6e32f805e423a2e62d5804201c87360a9800e02e8b7a08f89960988d8902ee2e6023c07232f815242340732d5804232f908e31b8d1a2ca8d3603e97c66188add017c872000850a003805a01781ba00b95be5118c7208f806f094806226581d500bc002142805a0038d0e511802e08f405f21c8002142805a31b8cbe0038d36025932256f981e511849601782522ee9d7d00bc2d6094401b01c8e19003c05a003806e257800200696d600b80ba158818263697c231da26e023840d02ec01a016800e01b895e0008d363328dd643084a200f804208180ee139814a5fc80ba109414b34d82e2332800903bcd3631b80ee05e402f01b805a00696d6000923a01e802d023ccbe31b93da5298d1a0358e862ca808d006c05a003806e257801a046814a06e816e6e98c7105bc002052805a2578d628978e7e5fc816e13980c201f81b105bccbe31b8cf6346414b016895e0468002183814a21a8c71052c0020168d3607d8095046cbda0009b5a3bc87320468ad2212a26247e97f233f8ac613980c2734411b3bc9b5a000805a34d860e0258fa68b697f23a588c6139401b45f8e1201b805a15d81be003895e00081de06e8626078811a207882a006814a23b8ee6139828e05b80a607b414b01681e235c8d7e6188149046d7f266a84e60a38be6046414b06d805a25786867e2801a08784e6030828e90a814a3b481c624c421f60a95060fe95fd078cd7235f810a07441df0168d7235f806e06d800e2578002332860e37380ee077886a56f41df0008cca0168d7235f81de4c897f244384e6030a429077c68685e839103bccca6b980ee5e741930e3839905dcbf6038410b32f8d1a2ca849501bc06e003800221c810a05d849a060c19247e417721c800e5fc981e56f805a042806e636856235081ba00081f6054986211a9f8a4b39e7a0e6410b016800201b887204280de17c80e206e800e45f82225fc80aa39f849232f80b211a410b21c800e5fc981e56f806e06e800201681f60548e1a11a8e3e13680e235085f200298623e08ee22b2810905bc11a27d83e1054c1f606e8cbe3468b2a125814735c917d04fcd4215a8c861f0411b7ff9f7e138a05901bc00200382ce332805a34d80e2321811a01b813e02595be60793222ee805d04fccca37590c28c4406f0b380e23218d368f8a24201b8cca54084a24ad865e00aa3fd01bcc863328d36183809601b95be03b979e04ad32200240ef28b9afe2ca81ce2d780ed046c002003805a34d886a02eccca830860e4fc407304f8ee101ac06a7ac40177ac9f7a81280167fe406b814a4167f7401701aa33d003c072003801621c849902ac1f61cd4073005800e06e80020168ef247e80627498cce21c807200ed8da12a856200e940901cc872000801600391fa78b85f21dd839a04b9109003c016000805a0038cca34d807231c81f68f88d8e06f80963758a2a254829627b850a88540973328dca2e140733328d36218860e2098dd6195803e01080c20818d8a72d87f1007c042195400f0168d360008cca00588720258dd63bc8bda02e932200396d616a8d7e15a807279f8a5a3e9811a3d6926a27690fe0a580c2195400f0058ef20168d3645f8d7e47c801621c809602e98da0168d360008cca08d8d8601c8546003801e3c9934a04680260cf839a04ba2f2711402715b8cca12b865636a80aa0309d022398025046cd363328dd61a8984e6bf872e7408da9003c00e03840d30b7999d02ec0160258002332805a34da11e07d80ba16a8786024804243f84a902ec05a07d8d360008cca0058096375a1ce3c580ba30e887a073923228a934a1d19352222934102ec05a07d8d360008cca005887239f8ef21cc8e36017a1b204a40973bc8002332805a34d8dca17e860e0958c7e8d98f69009cfde0d54017384805a000801648e807a00996d600bc56221c98d9009c05a000801648e807a21c95be6368562009802e5028d5232f8cce0eb8efe0608bba4a08ee1009c05a000801648e807a21c98da158856a35f8d8635095be12b891602e85d60098c2a8cc813691980962f240bb3508d7e618856a1e1809230a8cbe1228f828cc8e1a3b8812238f8aca1e4854a01483060b04097025a00a09e9ff5025c5c616fa03d024d86238d84f101ecd363328ab21108c3d005c01645f402f60795be00b80e207d844900bc1ba0cda09a32185061408c3e3be829634f8b7e884a2166a94017000847e11e805a005802e06e9b3e21c95be6078d7e3bea09619c834d00bc016000805a34d860e21a95be60793220168d7e15d800211fa3660174017000847e01680160388d4217e85f206e886256f981e009c00a1428291005c002003c5020a4400b38d8e19000c016009800e016924634d8cb231b802e00088725fc8c720028092257823a15d807a07882423874093009805a000979e34d800e72d8cb231b887200b944631c800a024816e37589de36c895230e811a8b2409301d892a) (ReplayFast.packedGroup 6 0x16940276078d42086932219b401f607805a07d800a00780e20a184be66a99762458efa6678f260d3a09a66282de380401f6078d421129322024401b21c800e000805a141801a39f8ee23d4801e009802f07d8c2600b8e09009ce7e01681f65fb800200280264c880a9009cd368ae9db6363401f0008506002805a0eaa26234d8cca8ae8dd61a48431006c00200280ce003850602f8e1a21c805a60798da38f801a007848655599c2558992e1ff8752806401f4c88506386981e3d68f4a02f84aa38d8e8634f8ee20649281006c05a000850638688726078f5a0ea8236003800a0078cce1218ee22158b2a08383c20a8801a25f8a35007c002141805a003801e4c8981e38f8e2238e83aa12b800a03384aa38da096826a1f63509202034802500bc42e363401f34d9001003c00a000805a17d8612182847e007800e142850203888623c7807e4a8813a3eb8e1a60793223888f4a3d6a0968268169003c00a0008612182800e04e8002002800e00785f6016802e14880e234382d65118a2279682727ff402f0008506386800a184860a3eb800e007847e016981e4c88e3a0ea8e2282680ba0f2400f000800e002401f000800a17d802a084804e182805a00782023219c4d007c002002801e00395bd00ac28214080e1007c002002860a1848fae003801e607402701a9ff9007c002002860a1848fae0038212013847e11d85f601681f63be801e3868e2238f87a1007c20a084847618285f61548d0e038828655599aa670974e881880280e400f1828869002c00a007805e00080264b3802a00390fe015400f000801e01780264308cce03093da4b3800e0b2402b000801e01780264308cca4b3800a003805a89b802a1dc842a32a856218a96d63c1402b4308cce03093da02f814d009c00a054805a000805e007800a009887202b4027140850a009400b000801e030805e003805a002802a43093da3328182133813e0ee402b002805e000805a00a81ba21c95be3bc806247e9d26333803900ac01e0008502142805e016802734d8cca0708da9002c00200780c2017800e016800a43090c64f68c2e05e400b000801e142805a003805e00981ba07d802a00298da1588d425b5986201d8ee22ae8b2a023400b000801e030805e14280be140800e00284fe194a1f612a400b0078002017850a016800e009802a06e81f614080e201d8d4200298621ea4027030850a02f8e1a1408d363328daa38da1f600d8141007c02e01b801e009805e0008c763158c7216c856101bc01e009805e00380020168cca540806e6b9a1723138c720528826109406f017801e0008cca1288042540805a34d80263758dd201c81f647d401f009805e003805a00796d601b856201e824a359407b017805a00796d601b8562009800e01e812a505407b017805a00796d601b856200985dd01bc05a00780260038d3600b8c4e094899603b9cb6148402f009887201c402b0038079009c05a003805e00b802600081d201b823e00a814a54088ee51697f101bd446318945a3a44027007800e00a8026164402b017805a5b5802e00381ba158970e01b9415009c05e016801e5b5802e003800234d8cca3758dd25169f163bc8732195802600a971e26585e500ac582148402719580da00a8d363328dd23e78a3a740850603e890e0d0825250580264d2407b21c944500bc05e0038002016887200b811a48e98da511807a08f96d6158411b84781823a48ef234d8cca375872e12881f60d38042490402f00b88720038252511402f21c801e00b800e0168996533887a32089163c9401f21c800e08f9445002e2162918a4235b897e27e8cca374800a847882600740bb47094cd023ca462908bba3618bd6097405f02e887231c805e016808e046895e02e88725fc8096139411b02e887231c800e02e8872511823e0238097000805a56f811a32193b635c8096088408f02e808e054c87231c40ef3218582366408f00080ee140847e02e800e016887256f8152038816e06e91fa3a2808d05bd5be34d80964c88c1e023415317e85f278b40ef02e800e01680ee56f9446094823e2658a3e37281ba01881d503bc0ba0039b5a0928c6102ec176000800e01780ba03b816e054981d05bc16e0308fae39f85f202c80e27e2a1bd05dc002003805e02e80ee030817686fa1863e084a505dc05a000800e01780ba03b817605b81ba0388d4205ec1f600298623024177021a17a6ff416f03085fa1daa18686f8d9e038415300080ee03080ba017800e8b984a63339f8a02ca1be05d414b08f895e13940ef02e805e016814a08f895e13980ed052c05e02e800e11a93e504ac23a09440ef02e800e09140bb0178002386805a11f887202e81ba02a981e38884c902ec1f634d809604a981d023e0960934073003805a6079446094823a08f405f016805e0008cbe4238c6e01c808e06e873660781e261f408f32f908e31b8d360259322042981d01cc05a017800232f908e31b800e8b98b560a98042)) (q (ReplayFast.packedGroup 6 0x513809a0058386512938a02680160029e420e987f670640770268b9e01d99c6638997e658999901dc09a0058eee006921e01d917265c804a8f3401b79092fe1fd801901dd2124878cf247f91725ef9e6a01d40e379a80e103ec8360dd40f720f801503bd8d665381121b0998d01fc3fe005883e02680ca511838e03b809a0058b320c99ec20258ab6790838607f807e07687f655599c21e980160c9838a0268fe28e2869a39d8f8e7f3921a44b80f62a88af62f8a08627495ae292998d03dce76026869a00583260e2a38a2e78926881813229298da11897ea5f2a2d65fe40ef0ff80eb005809a51180e72cc90de20f8a55038e1a651240df4e29422009942d034d9260099949031cebe86a40970c9838a2f7809660c82bd026de5200540870219de501fcbde53c8722236407b71ea1620269f1100ace8287440170fe83fe4e483fa55883fa4bf80de034807a20c815a86e80160d7807e555959e568991e63240174bf80de034807a20c815a0cca1ba3c28bde00a838e1a59e4a87089f22b28ad600586b20c18e5e0b480c67c895567cf87127c240172ec8d46005a36901fc07e55b40df034954901ec3fa55884d603788164bf835e87083fa1e995a655595a254d807a55e8fbe82040df0fe8a9e3f68fb64bf80de1ac8b220e388160d7a1c262ca3420f4833a07c951201381a656981ae55ea19a8d486c27fc956e2eca379037caf60348fb655295a68b595a1034c3fa2d29561033e10e26f40cb2959235031ca620ca40c30328de902fcb2a20640bb00486f502dc0121bf40b300486f102bc99e2d040ab04082fd028cfd61a740970cb8899020c0820d840933a08919023c98e5ee8edd01fca0655e407b56987fe54d40033ed8001003deaa014400b3bb8fbe79092fe1fd800e00683fe4849686002893d01dd97a283999501cc122104400f003944901bd73e0f7955101ac05e018c7c6572405f0f994dd016caf64f8404b840811100ed37e10083fa4e5403700d80e652e40370fe80f500bca4e2e98fed00ac20e1968701009ce7219d402364b99761d09991007ce7650b401b87aa256655400b47f8009005dcda375400f513938a3bba1ea4be800b2e98f3d000c002002805a003801600696624318c1630b887200880263788c726078d8e00781621624027000800e0028de2006818221c80ce4f694f256fa1861f640235988cce03393da37880b231c818256f401b0058002002800e37885f6182887200680e204e801f0a0873e4a8807e3c7801e0cb8156861401f0a0873e3e0a12d006c002002800e21c860a378801a037981d006c00e01680160219bfe000800a21c85f60338096072a42a8648551005c002003800a00680ce4f68015006c00a21c8002003801e378884a6078002002800e378860a21c813a000801e123800e016801a25788720028de221297f21398c6e3468b2a3a18eda3d681460ed401f016800e006895e000800a21c80ce2d584e65fc401b000800a17d88720038de2038801a123884a60788724c8805a21c800e00095be5fc8c8611a810a3468d722caa1928e5401b002800200380ce2d5801721c800e11a97f1003c002002805a0038016007850221c80ce31c95be3bc802200980e248f8a8a2028019009c02e22b402300a828a695835212f8061007c016003800200280ce0088026715801e31c95be3bc8a8a00d401f008800200280ce0038026715801e2089cbd009c01621c802631c40372028c01009c002005887256f8ef21cc800a003805a007852272f8cbe31b8d122e2a0ce0e64023005800a0008022009402f0d4877d009cc7231583526e94023002805a003801e038800269580160338d7e00995be0e883520088161009c00a000801e00380ce4829ff1007c01e016800a05985820008506005a0e2002828621c99aa66e8c663aa8aa9008cc2e12a401f0058152005800e000800a033887256f8ef200791fa7498bfd007c87200085060168c86003800a34d8cca8ae8dd620289e24c88c3e151865e07a8d86028893a034a04a008a045006cbfe47e4017000801a1428016003800a03380be2734017016800200681f61428e1a14084ae002823600a828a0a081360488d4221c932265d99aa6188c663b88b2289f999e005889222388fa0319ffd006c00e00288720079cbe00690fe607401b003800a0079cbe87d80021218522016801a21c81f600ba11e11c98da51180260389e260b584be2458f2609c8a6665d402f003800a0079cbe0068002016872e00ba2623bc884e34d834e012a33100bc00e002801e72fa1f60008486148805a0068872511802603882d68768a2265d80ea558401f0168002002800e00688720338506386801e607944600b8e7e12a8ee22c8991a6fb884e71580b5007c002141805a00688720ea80b6511401b003800a21c801a72f801e8768b8a0e6401f003800a0069cbe87d8002121852221c805a07d847260798da007872e00980e2789828612fa1da55899762458f26299835a) (ReplayFast.packedGroup 6 0x2ca80ae88ea14e28c857e0438132006829a3fd81da003802a6eda27219882c236880ba0c58dfe3b08a26221804601580fe03e8ba63bb8f8a4848cf22e8874a29b4047413804633c8ba25ad896656540570ef8b4e0e096ae0d98ba244f8f89011cba6413905a33c92222e88a6e2a98b02879959900ac10200182321e9804615289560d1859635d986200a8b5a2b39206788402b6188b2a031802a576400f28c801a06f810e3fda3fe3d1854e1e580522018232297800e8588055045cfb663e40672c98065044e37a8d78599042ce6e2c28eb62cf920d040ce4611188a63608d0232540e31528189035c19e5ad4093145809290b409b3fda0ca152889500acb2a00a40030358001009d556009993d00ec7d2026803a217409b02680e279482ba5de409b038809a0f983fe4f540c7031a011038de524ec80e25724067008806503fd78200495d103ed78600495d503ddc3e02c40ef3f3836503ac1722c440e757e96ba5ad966e59280a252b40af04982920a88a2e5c4409f3bf843a2eda49a2a48dda02b809e033403b2058039038c3f25ab40df1b3a3fd034c0d2000c00205f40db52495b656e80a30c687fe438a255022c17e028808a05f40d756587be55140d368387be65040bf02f95d1032c7be05f40bf0fb94b9023cdf658f403b0238039028d72a1ef9781025c7be068408f0f381e603f94ad022c08a068403b00e819a571408b1ef819d01fd23e0a381ce6cf4077162859a1538d89016cebe32f84aa03580da0b64057260859900cd86202340130ff83e600293d60048f66004800a00c92d60f9978e3f1978900cc01200283e6015978d004c3e600c86b2016801201d802655540770029789004c012002972d016c80e691805a29a880e00c80121ac8af60028b9e22d80760b48a764518cf241291662f189fe5e3a2d645097062d3883a117885e1ee83b2063829a0a8812e378407700296ed016c03214a80120c186b20028e5e0fe94ca539a2a61f494c500cda164b580121ac800a5e4800a5e38af6002a2d65cb401300c805a0f9801200286de5e4405b007800a0168fc21f5405b0f9801e4ea80121ac8af60028b9e0059a320479b325558e765e292c25c687fe01696e204ba2660b180765d581160149b7e1b5976a27f8da624940774b0a1ee27197628939769016d71a39d875e11884ae01680a65be405b3488d1e3ad9faa27f92ce5c8401f00780330f9800a4f5401f0f992d60028032015801e00540573ef979100cc6b200293aa00c8056007cb324b0801e5e340572cca47e0049a324b5800a5559792041811e2bd800a2e78eee39d92c25c680521ff831227f804a26c86d607e81325da89c65d5404b00296f900cc00a537402371e84da0da401f02886d9005c00a017400f89c987202f8dd1002c00a4648015002c09a67080160268f7a003800a00783fe3ed87e23cc9846227401f0ff801d002cf7a002401f005809a01f800e3f08f7a026944600799b9003c3fe003401b30b8c3637484bd003c09a00580e20068016026804e003401b3de8019007c01602680e6002801a0e19e421fd8ab6076883e0259ec20e3801e0088112653998e65c804a635992a5fa87ae39d8da63e4874e11891361c690a6191922a17b85261564023005883e0e1809a1a68022662401f3ed987a61f401b005807600680320e1801d00cc09a51292fe037401f005a1a602680162e78ab679092fe20f81da1fd80ee01580d227299220099945006c0ca006801e013801601d809a0259e4220f80321fd80ee0b19992016955663686c2662405b2bd8016025800a0268b9e0168da65558e763e3921233c88aa221841a61f405b02698d9007c07602680162e7808a11b830e016943620f943a50382262719e7a007405b005809a0258ab6790883e07687f603b99760168b9e63687ea6528e76881869a249408b013809a0058b9e00c938a50e942250d82d28f4916633c8e8e37f883e50380fa00789c500ccb320c99ec22ad9e42228808a0db877a1e180320a0815d01dc09a0058076038c38651140cb00583860064077005800a03a809a01d807f869944501dc04e0059b32108838e0268b9e03d805601d8e6e0bc819650e9436271940d01dc0166cc84220268b9e0158e6e01d80ca01f89c68f498d24588ab6253912a8b3407f013807d032d8ce65b996a1b0994501dcb9e02684220158e6e3bf80162ee807603289c68f4940e630916a456a2662c497b1032c04e6cc807f0c9943a0e29d4901dce6e0139b320e39436633996e6518ab602287fe369a26607692823e39d6e5f8894a485846227598661c94057655999665e8b3a637400b0ff801620f8009006c09a511400b02680ca005800a003c89e511400b005883e026807e01580160c980ca00299ca51499a60e3838a4bf81fe656802664c9b32828800d002c09a0058076002809a00580ee006a1a6513401b0268016006921233c91fe03840ef02692fe03b40e33bb809a038801501dc09a0058076002c386))) (q (q (ReplayFast.packedGroup 6 0xb401f00c801e217880e00a9c3621c8fd23ed804500dc01e00e885e2038002001802a0039c3621c8fd23ed81be00c804601c842e162878602c8ec63b08e4a60b851690b83026b68a5e3344033013801f217880e00a9c3621c801e00d96ad007c03a21c8032007885e2038002001802a0039c3601c842e0c08b2200fce4a60680f61e19bf6162a42e06a8ebe0169f961ed40373ed8fd200d4033007803a217880e000802a0039c3621c8fd23ed81be00f9292039807269a830235d8d822c88e4a00c403f00e81be217880e000802a70d88723f48fb602f80d63929c0e021401f217880e000802a0039c3621c803e29782b619882ee00b801e5ab402f001842e6068ec63b0a362145400300a9c3621c8fd23ed802e017800201580f1017c02e013c02a017402f5ab806200adc362cc803a041800e21787f621c8fd23ed8812203802a0be82ea0bd802e01e804e4d7806d013c0d22948b3204181be2ec88b2137807e01d89fe28a828a076804e08c837a3fd854a2558f462b88b8e1658eea3c48d5a37f808263f99de6b399f5020cbae6a0810d01ec2f60ba803a217880e2049c362cc810621c8fd23ed808201b804e006923a28b8079020c4de01d807b01ea24501fc01a0a8805204b854a037407b2e783e655592c25c6975639d9bb6271976900bc00e00a803a217880e70d8b32041807a00b96ad01ec03a4a5806f0bd82ea0be80526cf854a162a3fe16584366fd8c32823809900bc00e00a82f60ba82fa00e885e203881270d8b3204187f621c8fd23ed84de01d81da5b1802e574929e59d968e6ed8e760c78b065a688ce08b402f572955600e84de06f885e1fd88723eda256487917200b812e0a889fe8f3968900bcf4668a805100ac02a0049a0200e9c3621c8fd22cc81062178812203802a004802e91f9a0604786b200382c61fd8fb6043921233c807e2ef806e1f9810e48790564848eee2f38baa29383823fb894a01e923a0149b3e3fd80e101fd21e415807601ec1da555977a0e0a10901dc1be02e829100bc02a0049c3621c8fd23ed9a02032993d00ad6ae5b0803a21c8fb670d8fd20038b32041885e204802a91f811e1ac8b925b1880e1fd802e2ef806e02589fe674801a1c7406f001a0ce1b88ad601381866cf8ff6162a46a111a18100bc03a21c8fb670d8fd22cc8106217881200aa47e04786d21ac8b925b18af620387f606f84de02b809627f955600689b20c780523fd81fa15289ae0238b6271a402b5ab96c21ac8af62e48a4e00e885e203881200382c61fd9c3621c8fd23ed96c600a8bbe00b80ae0259556895a2a24848cf222a952223a402f11b8b3204c890a024a0ce4de8322340807a8e4807500ac03a21c8fb670d8fd200386b25b18af62e4846e293885e20388122cc81061fd81be02589fe0a8829a04b80de2018232153802a23295568a880ad00ac01a0208e6a2ac9861003dc36003885e21c8fd23ed8812203802a00b96ae0228e4a02d842e011d58e03c864a01b83de028402f003802a017802d00ac03a217881270d8b22219a266439836a0dc810600a81320c8807e0338a96390802201d402f018803a217880e2049c360038b2221c886689990e60da8372041802a04c92ce0c8807e8ff80ce57f854a2a59de62c6400f2179c3621c8fd23ed8812203800e2ef804600b80c600796ae036819e03f40db04080f9007cfd23ed803a08d801e00dc08600d40c700e885e21c842e1bb80c602d86621e2878e06a8ec2161a35260b408791396c61f180d900bc04600e9c360038bbe21c885e20388121ac87f63f48fb62cca47e8a2811e53b836a6c781060c58aea01f80865ab9a066808bce1fd8eee043977a0e0802d043e256555402f00187f6484921e00b905625283be49a81da162859648e84463fda181021c236007a43e5b180865b080971ac8af63bb831239d9555021c9fe674801a256a0a1011dc360038bbe21c8fd23ed808601140932ca8136343851e024a0be75d408700e885e2048b3289990e60da8372041832201fa3fe15287961e48586828400f00e885e203881270d88723f48fb606f808600380c6043809603f410f035810e03ec0fa536973e028d71602896dd043d6ae040c3de56340d700e823600794b20fb80ad031c42e70186ed003c086003803a06f885e20388121fd9c3621c8fd23ed82362cca47e047a26653b836a041831602e81da0a2801a8288ff66ed854a26b8b621ec864603196c20079a01031c0c602b9779031c0c65ab83820ef905a4889a063bba2563e298c6369995d031c6b22e9801e2bd96c6555808f3bb8e767a18312485808e619872a11895fd02ec1be48ea0a23fd854a8a7408770d88723f48fb600a804701180fe02180af00495c9025c036035408701595c5011cb9a01196ae015c09605f404700487c500ac03a06f885e20488723f48b3289990e60da8372041a3fe0c8854a1e58792021a0a2161859a2648019003c03a06f885e20388121ac87f670d88723f48fb6) (ReplayFast.packedGroup 4 0x10b812e00680427fc401f5a2964e55580ea57f401b00e800263e8fd602987ee217866610b812e711852214480f632fa095005c01e005803a00098fa3f580a600780122c987ee2ed800a19e8a6a0278f4e38b8006044802a0baa08e00b801a0f992c602a401b00087ee19e803a29a801e00498fa3f580a60278e2e2ed8b263d3800600aa08e00b82ea68c80223de8b9e0028e6e0f9801900bc3961528559006cbb62c9809e3d3811237f81063ed8b361d58eae27f801a014402300098fa0088002007800a03b402b2c9803a4398a8d008c03a00098fa3f580a63f387ee217801e0048b262ed867a3bf809e3d381120018a8e0ba8022165854a1e4858602a402300281aa0f992ca02a400700e87ee68c885e06f9dde001859670280c2896401f00087ee2c3806a00e800263e8fd602987ee21787f63f38fb619e8a6a2d196c65af92965558756007a26604b87060b18afe1ac809e2c982ea3d381066cfa1ae1f780a9007d68a0018cde5a58a16042400f3bf8bb60278b260198f4e1d8859a044854a23891b5001c1be361843e0088599000c7d22c3885e2048002001802a003803a217887270d880e00d801e01c842e00b8b220bb803d00be3b20c0926223d8a5e)) (q (ReplayFast.packedGroup 3 0x2c380120409779001c01267f800600380021fb803a68c80a62c380125de98f6676955603a9829003c03a00087ee68c8019001c0020458a6a00480021fb8b0e5de80060048102005400700499fe007803a00087ee68c80a663e80122ed8b2602781063d38006044802a0ba8dee00b800e04b9f1d003d35e003401f005801200986b1005d6ae004c0021fb8b0e01a800200587ee00e98fa794885e3f580a600780122ed8e522c9809e0418f4e38b80060448a8e0baa47a00b83e64ab8051007c00263e8fd65af9e52572803a00098fa3f580a61fb8fb668c8a6a0059666007801b) (ReplayFast.packedGroup 1 0x180025a0800a0854003626800266a4007000989a001804a58940070f99625000c00229c80020458a6a005800600087ee))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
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
  have Z183:=zu 3 1 [1,19,35] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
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
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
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
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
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
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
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
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3178:=zu 61 0 [53,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  intro h16 h22 h32 h56 h78 h81 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30843 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 5 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk1.1.1.1.1.2.1⟩,⟨(R u16 Z795 16),(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1591,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1591,Z1591⟩,⟨bk49.1.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z167,(zb 29 4 (by decide)),Z167,Z167⟩,⟨Z1018,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1018,Z1018⟩,⟨Z1853,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨Z2668,(zp false [24,51] [46] 0 1 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z332,(m.conC 7 (by decide)),Z332,Z332⟩,⟨Z1189,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z2050,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z2050,Z2050⟩,⟨Z2958,(zp false [57,63] [40] 1 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1360,Z1360⟩,⟨bk43.2.1.2.1.1,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 11 0 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z926,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z926,Z926⟩,⟨(R u93 Z1613 93),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2522,(zp false [18,54] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z189,(zb 41 2 (by decide)),Z189,Z189⟩,⟨Z1071,(zp true [11,25,41] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1888,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1888,Z1888⟩,⟨bk113.2.2.1.1.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z356,(zp true [11,22] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [3,18] [40] 1 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2986,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1409 u92 92),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3182,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 3 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z970,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z970,Z970⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1140,(zp true [11,41,59] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1975,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z1975,Z1975⟩,⟨Z2779,(zp false [29,57] [40] 1 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z380,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z380,Z380⟩,⟨Z1309,(R (R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u56 56) u78 78) u120 120),Z1309,Z1309⟩,⟨Z2200,(zp false [3,51] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u93 Z1497 93),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.1.2.1.2.1,(zp false [9,53] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3232,(zp false [17,29,51] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z994,(zp true [11,14,19] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1781,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 54 5 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1157,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z2012,(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z2012,Z2012⟩,⟨Z2831,(zp false [39,51] [40] 1 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z455,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z455,Z455⟩,⟨Z1327,(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1327,Z1327⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3089,(zp false [5,29,57] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z764,(zp true [7,14,25] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨Z2382,(zp false [17,30] [40] 1 0 (by decide)),Z2382,Z2382⟩,⟨Z3270,(zp false [18,29,54] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 3 4 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u93 Z1600 93),(zp true [19,37,62] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u49 Z2505 49),(zp false [18,24] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,(zb 33 0 (by decide)),Z175,Z175⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1873,(zp true [22,59,61] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2675 u120 120),(zp false [24,57] [40] 1 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z336,(zb 62 1 (by decide)),Z336,Z336⟩,⟨Z1193,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z1193,Z1193⟩,⟨Z2056,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),Z2056,Z2056⟩,⟨Z2968,(zp false [3,6,39] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1365,(zp true [14,22,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,29] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 14 2 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z932 u81 81),(R (zp true [7,31,62] [] 0 0 (by decide)) u32 32),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1618,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u22 22) u32 32),Z1618,Z1618⟩,⟨bk49.1.2.1.2.1,(zp false [18,63] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z193,(zb 44 1 (by decide)),Z193,Z193⟩,⟨(R u93 Z1082 93),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨bk109.1.1.2.1.1,(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z360,(zp true [11,37] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1278,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2991,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1416,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1416,Z1416⟩,⟨(R u45 Z2312 45),(zp false [9,20] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3197,(zp false [17,20,29] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 20 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z981,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z981,Z981⟩,⟨Z1746,(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1746,Z1746⟩,⟨bk113.1.2.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z262,(zb 51 2 (by decide)),Z262,Z262⟩,⟨(R Z1144 u88 88),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1983,Z1983⟩,⟨(R Z2783 u120 120),(zp false [30,39] [40] 1 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1315,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2204,(zp false [3,54] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,9,18] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1506 93),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,57] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3237,(zp false [18,20,29] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 24 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z998,(zp true [11,14,38] [] 0 0 (by decide)),Z998,Z998⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,31,37] [] 0 0 (by decide)) u32 32),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 57 2 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2021,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2021,Z2021⟩,⟨(R Z2835 u120 120),(zp false [51,53] [40] 1 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z478,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z478,Z478⟩,⟨Z1341,(zp true [14,19,26] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3099,(zp false [6,20,29] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1547 93),(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3297,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 5 2 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.1⟩,⟨(R Z906 u22 22),(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1604,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1604,Z1604⟩,⟨bk113.1.1.1.1.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z179,(zb 33 4 (by decide)),Z179,Z179⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1879,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),Z1879,Z1879⟩,⟨(R Z2680 u120 120),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z348,(zb 62 5 (by decide)),Z348,Z348⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2067,(R (zp false [23] [40,46] 0 1 (by decide)) u88 88),Z2067,Z2067⟩,⟨Z2973,(zp false [3,18,39] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u56 56) u120 120),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1383,(zp true [14,22,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.2.2.1.1,(zp false [6,33] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3169,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z941,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z941,Z941⟩,⟨(R (R Z1673 u88 88) u92 92),(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 47 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1126,(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1126,Z1126⟩,⟨Z1943,(R (R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z1943,Z1943⟩,⟨(R (R Z2757 u22 22) u56 56),(zp false [29,33] [40] 1 0 (by decide)),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z365,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z365,Z365⟩,⟨(R u93 Z1286 93),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2155,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2155,Z2155⟩,⟨Z2996,(zp false [3,29,53] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z593,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z593,Z593⟩,⟨Z1423,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk109.2.1.1.1.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3205,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z985 u81 81),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1768,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),Z1768,Z1768⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z272 u22 22),(zb 53 1 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1149,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1149,Z1149⟩,⟨Z1989,(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),Z1989,Z1989⟩,⟨Z2787,(zp false [30,54] [46] 0 1 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1319,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1319,Z1319⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,63] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3063,(zp false [5,18,29] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1513 93),(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk45.2.1.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3258,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z141,(zb 26 5 (by decide)),Z141,Z141⟩,⟨Z1002,(zp true [11,14,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1833,(R (zp true [22,31,61] [] 0 0 (by decide)) u32 32),Z1833,Z1833⟩,⟨(R Z2650 u56 56),(R (zp false [23,63] [46] 0 1 (by decide)) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z309,(zb 59 1 (by decide)),Z309,Z309⟩,⟨Z1166,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨Z2038,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2038,Z2038⟩,⟨Z2839,(zp false [51,57] [40] 1 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z485,(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),Z485,Z485⟩,⟨Z1351,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1351,Z1351⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,9] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3103 u92 92),(zp false [6,29,33] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1554 93),(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u16 Z2453 16),(zp false [17,53] [40] 1 0 (by decide)),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R (R Z3314 u112 112) u120 120),(zp false [20,29,39] [] 0 0 (by decide)),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 6 4 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z921,(zp true [7,26,59] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1608,(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),Z1608,Z1608⟩,⟨bk113.1.2.1.1.1,(zp false [18,51] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z185,(zb 38 4 (by decide)),Z185,Z185⟩,⟨(R Z1065 u22 22),(zp true [11,22,41] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1884,(R (zp true [25,31,62] [] 0 0 (by decide)) u32 32),Z1884,Z1884⟩,⟨bk49.2.2.1.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z352,(zp true [7,22] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2088,(zp false [3,6] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨Z2979,(zp false [3,20,39] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,37] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1403,(zp true [14,25,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.2.1.1.1,(zp false [6,53] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3177,(zp false [9,29,57] [] 0 0 (by decide)),Z3177,Z3177⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 5 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z960,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z960,Z960⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 47 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1130,(zp true [11,38,41] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1959,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1959,Z1959⟩,⟨Z2769,(zp false [29,53] [40] 1 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1299 93),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,(zp false [3,33] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1435 u32 32),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk109.2.1.1.1.2,(zp false [9,33] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3209,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z990,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z990,Z990⟩,⟨Z1774,(zp true [22,25,26] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z283,(zb 53 5 (by decide)),Z283,Z283⟩,⟨Z1153,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),Z1153,Z1153⟩,⟨Z1994,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u112 112),Z1994,Z1994⟩,⟨Z2827,(zp false [33,53] [40] 1 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1323,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1323,Z1323⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,18] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3076,(zp false [5,29,33] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z696,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z696,Z696⟩,⟨(R u93 Z1517 93),(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3263,(zp false [18,29,33] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z163,(zb 29 0 (by decide)),Z163,Z163⟩,⟨Z1006,(zp true [11,19,22] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1841,(zp true [22,38,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2654 u56 56),(zp false [24,30] [40] 1 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z328,(zb 59 5 (by decide)),Z328,Z328⟩,⟨Z1185,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨Z2046,(R (R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z2046,Z2046⟩,⟨bk113.2.2.2.2.1.2,(zp false [53,57] [40] 1 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z499,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z499,Z499⟩,⟨(R Z1355 u92 92),(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2241 107),(zp false [6,18] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.1.2.2,(zp false [6,29,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1563,(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1563,Z1563⟩,⟨bk49.1.1.1.2.1,(zp false [17,57] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3322,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 11 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,21,59] [] 0 0 (by decide)) u22 22),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1592,(zp true [19,37,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.1.2.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z172,(zb 30 1 (by decide)),Z172,Z172⟩,⟨Z1019,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1019,Z1019⟩,⟨Z1856,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨Z2669,(zp false [24,53] [40] 1 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z333,(zb 61 2 (by decide)),Z333,Z333⟩,⟨Z1190,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2051,(R (R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z2051,Z2051⟩,⟨Z2959,(zp false [3,5,29] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1361,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1361,Z1361⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 5 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z927,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1614 93),(zp true [19,59,61] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,54] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z190,(zb 41 5 (by decide)),Z190,Z190⟩,⟨Z1072,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1072,Z1072⟩,⟨Z1889,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1889,Z1889⟩,⟨bk113.2.2.2.1.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z357,(zp true [11,25] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1254,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [3,18] [46] 0 1 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2987,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z559,(zp true [35,61] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R Z1410 u92 92),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,18] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3186,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 4 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z971,(zp true [7,59,61] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1731,(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 48 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1141,(zp true [11,41,61] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z1979,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),Z1979,Z1979⟩,⟨Z2780,(zp false [29,63] [40] 1 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z383,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),Z383,Z383⟩,⟨Z1310,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78),Z1310,Z1310⟩,⟨Z2201,(zp false [3,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1503 93),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.1.2.1.1.2,(zp false [9,53] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3234,(zp false [17,29,54] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z995,(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),Z995,Z995⟩,⟨Z1782,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk113.2.1.1.2.1,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 9 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1158,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1158,Z1158⟩,⟨Z2017,(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),Z2017,Z2017⟩,⟨Z2832,(zp false [39,53] [40] 1 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z459,(zp true [14,59] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1338,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1338,Z1338⟩,⟨bk107.2.1.1.1.1,(zp false [5,29] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3090,(zp false [5,29,63] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨Z767,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z767,Z767⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(zp true [19,22,62] [] 0 0 (by decide)),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,30] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3276,(zp false [18,29,57] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 3 5 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z883,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1601 93),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk113.1.1.1.2.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z176,(zb 33 1 (by decide)),Z176,Z176⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1875,(zp true [22,59,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2676 u120 120),(zp false [24,63] [40] 1 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z342,(zb 62 2 (by decide)),Z342,Z342⟩,⟨Z1194,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),Z1194,Z1194⟩,⟨Z2060,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z2060,Z2060⟩,⟨Z2970,(zp false [3,9,39] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z512,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u112 112),Z512,Z512⟩,⟨Z1371,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1371,Z1371⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,29] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3158,(zp false [9,24,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,(zb 14 4 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),Z35⟩,⟨(R Z933 u81 81),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1623,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),Z1623,Z1623⟩,⟨bk49.1.2.2.2.1,(zp false [18,63] [46] 0 1 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z194,(zb 44 2 (by decide)),Z194,Z194⟩,⟨(R u93 Z1083 93),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨bk109.1.1.2.1.2,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2731,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z361 16),(zp true [11,38] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1279 u29 29),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2993,(zp false [3,29,33] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z579,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z579,Z579⟩,⟨Z1417,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1417,Z1417⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3199,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3199,Z3199⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 20 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z982,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1754,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),Z1754,Z1754⟩,⟨Z2574,(zp false [20,57] [40] 1 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R Z268 u22 22),(zb 51 4 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1145 u88 88),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1985,(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),Z1985,Z1985⟩,⟨(R Z2784 u120 120),(zp false [30,51] [40] 1 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1316,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1316,Z1316⟩,⟨Z2205,(zp false [3,57] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1507 93),(zp true [14,59,61] [] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk45.2.2.1.1.1,(zp false [9,63] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3246,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z999,(zp true [11,14,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,31,41] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2626,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z299 u78 78),(zb 57 3 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1163,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z2022,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2022,Z2022⟩,⟨(R Z2836 u120 120),(zp false [51,53] [46] 0 1 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z480,(R (R (zp true [21,31] [32] 0 1 (by decide)) u22 22) u32 32),Z480,Z480⟩,⟨Z1342,(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),Z1342,Z1342⟩,⟨bk107.1.2.2.1.1,(zp false [5,53] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3100 u92 92),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1549 93),(zp true [19,25,59] [] 0 0 (by decide)),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,39] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3303,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 5 3 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨Z907,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z907,Z907⟩,⟨Z1605,(zp true [19,41,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z180,(zb 33 5 (by decide)),Z180,Z180⟩,⟨Z1042,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),Z1042,Z1042⟩,⟨Z1880,(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),Z1880,Z1880⟩,⟨Z2681,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z349,(zp true [7,11] [32] 0 1 (by decide)),Z349,Z349⟩,⟨(R Z1198 u88 88),(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u22 22) u56 56) u78 78) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2076,(R (zp false [23] [40,46] 1 0 (by decide)) u88 88),Z2076,Z2076⟩,⟨Z2975,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1385,(zp true [14,25,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.2.1.1,(zp false [6,39] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3171,(zp false [9,29,33] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 2 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z957,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z957,Z957⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u32 32),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 47 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1127,(zp true [11,35,41] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1950,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1950,Z1950⟩,⟨(R Z2759 u22 22),(zp false [29,39] [40] 1 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z366,(zp true [11,59] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u93 Z1287 93),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2169,(zp false [3,29] [40] 1 0 (by decide)),Z2169,Z2169⟩,⟨Z2997,(zp false [3,29,63] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨Z606,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z606,Z606⟩,⟨Z1429,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1429,Z1429⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3206,(zp false [17,24,57] [] 0 0 (by decide)),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z87,(zb 22 5 (by decide)),Z87,Z87⟩,⟨(R Z986 u81 81),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1769,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1769,Z1769⟩,⟨bk49.2.1.1.2.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨(R Z273 u22 22),(zb 53 2 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1150,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1150,Z1150⟩,⟨Z1991,(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),Z1991,Z1991⟩,⟨Z2807,(zp false [30,57] [40] 1 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z406,(zp true [14,19] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1320,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨bk43.2.1.1.1.1,(zp false [5,6] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3067,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1514 93),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3260,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z149,(zb 27 0 (by decide)),Z149,Z149⟩,⟨Z1003,(zp true [11,14,61] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1837,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2651 u56 56),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z310,(zb 59 2 (by decide)),Z310,Z310⟩,⟨Z1167,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2041,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z2041,Z2041⟩,⟨Z2893,(zp false [51,57] [46] 0 1 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z488,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),Z488,Z488⟩,⟨Z1352,(zp true [14,19,61] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,9] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3104 u92 92),(zp false [6,29,39] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u16 Z781 16),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1556,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1556,Z1556⟩,⟨(R u16 Z2455 16),(zp false [17,53] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3318,(zp false [20,29,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 0 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z922,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),Z922,Z922⟩,⟨(R u93 Z1610 93),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z186,(zb 38 5 (by decide)),Z186,Z186⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1885,(zp true [25,37,59] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z353,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),Z353,Z353⟩,⟨(R (R Z1224 u22 22) u56 56),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [3,9] [40] 1 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2983,(zp false [3,20,54] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1404,(zp true [14,25,61] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk45.1.2.2.2.2.2,(zp false [6,54] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3178,(zp false [9,29,63] [] 0 0 (by decide)),Z3178,Z3178⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 18 0 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z967,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z967,Z967⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 10 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1131,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1131,Z1131⟩,⟨Z1962,(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1962,Z1962⟩,⟨Z2770,(zp false [29,53] [46] 0 1 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1304 u81 81),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,(zp false [3,39] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z615 u92 92),(zp true [61,62] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1439 u32 32),(zp true [14,41,61] [] 0 0 (by decide)),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,39] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3210,(zp false [17,29,30] [] 0 0 (by decide)),Z3210,Z3210⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z991,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1778,(R (zp true [22,25,31] [] 0 0 (by decide)) u32 32),Z1778,Z1778⟩,⟨bk113.2.1.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z285,(zb 54 0 (by decide)),Z285,Z285⟩,⟨Z1154,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z1995,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u112 112),Z1995,Z1995⟩,⟨Z2828,(zp false [33,53] [46] 0 1 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1324,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1324,Z1324⟩,⟨(R u43 Z2225 43),(zp false [5,20] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3077,(zp false [5,29,39] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z724,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R u93 Z1518 93),(zp true [19,22,35] [] 0 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3264,(zp false [18,29,39] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z164,(zb 29 1 (by decide)),Z164,Z164⟩,⟨Z1007,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z1007,Z1007⟩,⟨Z1847,(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z1847,Z1847⟩,⟨Z2662,(zp false [24,33] [40] 1 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z329,(m.conC 0 (by decide)),Z329,Z329⟩,⟨Z1186,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z2047,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z2047,Z2047⟩,⟨bk113.2.2.2.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z500,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z500,Z500⟩,⟨(R Z1356 u92 92),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,18] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1572,(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),Z1572,Z1572⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3324,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 3 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,22,25] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1594 u29 29) u32 32),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z173,(m.conC 5 (by decide)),Z173,Z173⟩,⟨Z1025,(zp true [11,19,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1866,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1866,Z1866⟩,⟨Z2670,(zp false [24,54] [40] 1 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z334,(zb 62 0 (by decide)),Z334,Z334⟩,⟨Z1191,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z1191,Z1191⟩,⟨Z2053,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z2053,Z2053⟩,⟨Z2962,(zp false [3,5,39] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z509,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z509,Z509⟩,⟨Z1362,(zp true [14,22,26] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [9,18,57] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 13 5 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z930 u81 81),(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1616,(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),Z1616,Z1616⟩,⟨bk49.1.2.2.1.1,(zp false [18,57] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z191,(zb 42 0 (by decide)),Z191,Z191⟩,⟨(R u93 Z1076 93),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1890,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z358 16),(zp true [11,26] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1275 u29 29),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2102,(zp false [3,20] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z2988,(zp false [3,24,39] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z565,(zp true [37,38] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R Z1411 u92 92),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,18] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3189,(zp false [17,18,29] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z972,(zp true [7,59,62] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1742,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z244,(zb 51 0 (by decide)),Z244,Z244⟩,⟨(R Z1142 u88 88),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1981,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1981,Z1981⟩,⟨(R Z2781 u120 120),(zp false [29,63] [46] 0 1 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z386,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z386,Z386⟩,⟨Z1311,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1311,Z1311⟩,⟨Z2202,(zp false [3,53] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.1.1,(zp false [5,6,29] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,11,41] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1504 93),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk109.2.1.2.1.1,(zp false [9,54] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3235,(zp false [17,29,57] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 24 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z996,(zp true [11,14,25] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1784,(zp true [22,26,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z296,(zb 57 0 (by decide)),Z296,Z296⟩,⟨Z1159,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1159,Z1159⟩,⟨Z2018,(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),Z2018,Z2018⟩,⟨Z2833,(zp false [39,54] [46] 0 1 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z463,(zp true [14,62] [32] 0 1 (by decide)),Z463,Z463⟩,⟨Z1339,(R (zp true [14,19,21] [] 0 0 (by decide)) u22 22),Z1339,Z1339⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,29] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3092,(zp false [6,17,29] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,14,38] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1545 u22 22) u32 32),(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,33] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3291,(zp false [18,29,63] [] 0 0 (by decide)),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 5 0 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.1⟩,⟨(R Z904 u22 22),(zp true [7,22,59] [] 0 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u93 Z1602 93),(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z177,(zb 33 2 (by decide)),Z177,Z177⟩,⟨(R Z1038 u88 88),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1876,(zp true [22,61,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2677 u120 120),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z345,(zb 62 3 (by decide)),Z345,Z345⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2062,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120),Z2062,Z2062⟩,⟨Z2971,(zp false [3,17,29] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [31,55] [16] 0 0 (by decide)) u32 32) u56 56) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1381,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1381,Z1381⟩,⟨bk43.2.2.1.1.1,(zp false [6,30] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3165,(zp false [9,24,63] [] 0 0 (by decide)),Z3165,Z3165⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 5 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z934 u81 81),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1655,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1655,Z1655⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 44 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u93 Z1088 93),(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2734,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z363,(zp true [11,41] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R u93 Z1281 93),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2994,(zp false [3,29,39] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,(zp true [14,37,41] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3201,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z983 u81 81),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1755,(R (R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u56 56) u112 112) u120 120),Z1755,Z1755⟩,⟨Z2575,(zp false [20,57] [46] 0 1 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z270 u22 22),(zb 51 5 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1147 u88 88),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1986,(R (zp true [31,38,61] [] 0 0 (by decide)) u32 32),Z1986,Z1986⟩,⟨Z2785,(zp false [30,53] [40] 1 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1317,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2206,(zp false [3,57] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z674 16),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u93 Z1509 93),(R (zp true [19,21,22] [] 0 0 (by decide)) u22 22),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk45.2.2.1.1.2.2,(zp false [17,18] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3252,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 26 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1000,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1000,Z1000⟩,⟨bk107.1.1.2.2.1.1,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2628,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z300,(m.conC 2 (by decide)),Z300,Z300⟩,⟨Z1164,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z1164,Z1164⟩,⟨Z2025,(R (R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z2025,Z2025⟩,⟨(R Z2837 u120 120),(zp false [51,54] [40] 1 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z483,(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),Z483,Z483⟩,⟨Z1343,(zp true [14,19,38] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,54] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3101 u92 92),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z776,(zp true [7,19,22] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u93 Z1550 93),(zp true [19,26,37] [] 0 0 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,51] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R (R Z3311 u112 112) u120 120),(zp false [20,29,30] [] 0 0 (by decide)),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 4 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨(R Z908 u22 22),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1606,(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z1606,Z1606⟩,⟨bk113.1.1.2.2.1,(zp false [18,33] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z183,(zb 38 0 (by decide)),Z183,Z183⟩,⟨(R (R Z1063 u22 22) u29 29),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1882,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1882,Z1882⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z350,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z350,Z350⟩,⟨Z1207,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),Z1207,Z1207⟩,⟨Z2079,(zp false [3,5] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨Z2976,(zp false [3,20,29] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [31,61] [32] 0 1 (by decide)) u32 32),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1386,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1386,Z1386⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,51] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3173,(zp false [9,29,39] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 3 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z958,(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z958,Z958⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 47 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1128,(zp true [11,37,41] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1955,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),Z1955,Z1955⟩,⟨(R (R Z2760 u22 22) u56 56),(zp false [29,51] [40] 1 0 (by decide)),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [11,61] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1290,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1290,Z1290⟩,⟨Z2175,(zp false [3,29] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2998,(zp false [3,30,39] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1433,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1433,Z1433⟩,⟨bk109.2.1.1.2.1,(zp false [9,29] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3207,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,(zb 23 0 (by decide)),Z88,Z88⟩,⟨(R Z988 u81 81),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1771,(R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1771,Z1771⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z276,(zb 53 3 (by decide)),Z276,Z276⟩,⟨Z1151,(zp true [11,59,61] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1992,(R (R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u56 56) u112 112) u120 120),Z1992,Z1992⟩,⟨(R Z2809 u56 56),(zp false [33,39] [40] 1 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,22] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1321,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,9] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3070,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1515 93),(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3261,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z159,(zb 27 2 (by decide)),Z159,Z159⟩,⟨Z1004,(zp true [11,14,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1838,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1838,Z1838⟩,⟨Z2652,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2652,Z2652⟩⟩,⟨⟨Z320,(m.conC 8 (by decide)),Z320,Z320⟩,⟨Z1168,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z1168,Z1168⟩,⟨Z2043,(zp true [37,41,61] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk49.2.2.2.1.1,(zp false [51,63] [46] 0 1 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z489,(zp true [22,25] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1353,(zp true [14,19,62] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3105,(zp false [6,29,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,21,22] [] 0 0 (by decide)) u22 22),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1558,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1558,Z1558⟩,⟨Z2456,(zp false [17,54] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨Z3320,(zp false [20,29,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 2 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z923,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),Z923,Z923⟩,⟨(R u93 Z1611 93),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z187,(zb 41 0 (by decide)),Z187,Z187⟩,⟨(R Z1068 u29 29),(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1886,(zp true [25,41,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z354,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z354,Z354⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨(R Z2097 u112 112),(zp false [3,17] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2984,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2984,Z2984⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1407 u92 92),(zp true [14,26,38] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3179,(zp false [9,30,54] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 1 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z968,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z968,Z968⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,33] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 48 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1138,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1138,Z1138⟩,⟨Z1970,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z1970,Z1970⟩,⟨Z2777,(zp false [29,54] [40] 1 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z372,(R (R (zp true [13,21] [32] 0 0 (by decide)) u22 22) u78 78),Z372,Z372⟩,⟨Z1307,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z1307,Z1307⟩,⟨Z2179,(zp false [3,39] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨bk107.2.2.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1493 93),(R (R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.2.1.1,(zp false [9,51] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3211,(zp false [17,29,33] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z992,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1779,(zp true [22,25,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z286,(zb 54 2 (by decide)),Z286,Z286⟩,⟨Z1155,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z1996,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1996,Z1996⟩,⟨Z2829,(zp false [33,54] [40] 1 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1325,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1325,Z1325⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3080,(zp false [5,29,51] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,14,19] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1519,(zp true [19,22,38] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.2.1.2.1.2,(zp false [17,29] [40] 1 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3265,(zp false [18,29,51] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z165,(zb 29 2 (by decide)),Z165,Z165⟩,⟨Z1008,(zp true [11,19,37] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1849,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨Z2663,(zp false [24,39] [40] 1 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z330,(m.conC 1 (by decide)),Z330,Z330⟩,⟨Z1187,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1187,Z1187⟩,⟨Z2048,(R (R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z2048,Z2048⟩,⟨Z2942,(zp false [53,63] [40] 1 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z501,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),Z501,Z501⟩,⟨(R Z1357 u92 92),(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [7,21,37] [] 0 0 (by decide)) u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1589,(R (zp true [19,31,61] [] 0 0 (by decide)) u32 32),Z1589,Z1589⟩,⟨bk49.1.1.1.1.1,(zp false [17,63] [40] 1 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3325,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 3 2 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),bk1.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u93 Z1599 93),(zp true [19,37,59] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z174,(m.conC 11 (by decide)),Z174,Z174⟩,⟨Z1031,(R (zp true [11,21,22] [] 0 0 (by decide)) u22 22),Z1031,Z1031⟩,⟨Z1869,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1869,Z1869⟩,⟨Z2674,(zp false [24,54] [46] 0 1 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z335,(m.conC 6 (by decide)),Z335,Z335⟩,⟨Z1192,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1192,Z1192⟩,⟨Z2054,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z2054,Z2054⟩,⟨Z2965,(zp false [3,6,29] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1364,(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),Z1364,Z1364⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 14 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z931 u81 81),(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1617,(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),Z1617,Z1617⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,57] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z192,(zb 42 2 (by decide)),Z192,Z192⟩,⟨(R u93 Z1077 93),(zp true [11,26,41] [] 0 0 (by decide)),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨bk45.1.1.2.2.1,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z359,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),Z359,Z359⟩,⟨(R Z1276 u29 29),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,20] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2990,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1415,(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1415,Z1415⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3195,(zp false [17,18,51] [] 0 0 (by decide)),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 20 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z980,(zp true [7,61,62] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1745,(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1745,Z1745⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z247,(zb 51 1 (by decide)),Z247,Z247⟩,⟨(R Z1143 u88 88),(R (R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1982,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),Z1982,Z1982⟩,⟨(R Z2782 u120 120),(zp false [30,33] [40] 1 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z392,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z392,Z392⟩,⟨Z1314,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2203,(zp false [3,54] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1505 93),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2328 109),(zp false [9,57] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3236,(zp false [17,29,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z997,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),Z997,Z997⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,31,35] [] 0 0 (by decide)) u32 32),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z297 u78 78),(zb 57 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z2020,(R (zp true [31,61,62] [] 0 0 (by decide)) u32 32),Z2020,Z2020⟩,⟨(R Z2834 u120 120),(zp false [39,57] [40] 1 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z472,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z472,Z472⟩,⟨Z1340,(zp true [14,19,22] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,33] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3095,(zp false [6,18,29] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R Z773 u80 80),(zp true [7,14,41] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1546 93),(zp true [19,25,41] [] 0 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,33] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3294,(zp false [18,54,63] [] 0 0 (by decide)),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 5 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk1.1.1.2.2.1.2⟩,⟨(R Z905 u22 22),(zp true [7,22,61] [] 0 0 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1603,(zp true [19,38,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z178,(zb 33 3 (by decide)),Z178,Z178⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1877,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1877,Z1877⟩,⟨(R Z2679 u120 120),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z347,(zb 62 4 (by decide)),Z347,Z347⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2064,(zp false [3] [40,46] 1 0 (by decide)),Z2064,Z2064⟩,⟨Z2972,(zp false [3,18,29] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [31,55] [32] 0 0 (by decide)) u32 32) u56 56) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1382,(zp true [14,22,61] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3167,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3167,Z3167⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z936,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1091 u81 81),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1939,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1939,Z1939⟩,⟨(R (R Z2756 u22 22) u56 56),(zp false [29,30] [40] 1 0 (by decide)),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1284,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2995,(zp false [3,29,51] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨Z589,(R (R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u112 112) u120 120),Z589,Z589⟩,⟨Z1422,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1422,Z1422⟩,⟨bk109.1.2.2.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3202,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z984 u81 81),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1756,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),Z1756,Z1756⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z271 u22 22),(zb 53 0 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1148,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1148,Z1148⟩,⟨Z1988,(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1988,Z1988⟩,⟨(R Z2786 u120 120),(zp false [30,54] [40] 1 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1318,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1318,Z1318⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,63] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3052,(zp false [5,17,29] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z679,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z679,Z679⟩,⟨(R u93 Z1510 93),(R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.2.1.2.2.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3255,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,(zb 26 4 (by decide)),Z139,Z139⟩,⟨Z1001,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z1001,Z1001⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,31,59] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2648,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2648,Z2648⟩⟩,⟨⟨Z308,(zb 59 0 (by decide)),Z308,Z308⟩,⟨Z1165,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z2032,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),Z2032,Z2032⟩,⟨(R Z2838 u120 120),(zp false [51,54] [46] 0 1 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z484,(R (zp true [21,59] [32] 0 0 (by decide)) u22 22),Z484,Z484⟩,⟨Z1350,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1350,Z1350⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,57] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3102 u92 92),(zp false [6,29,30] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1552 93),(zp true [19,26,41] [] 0 0 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R Z3313 u112 112),(zp false [20,29,33] [] 0 0 (by decide)),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 5 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z920,(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),Z920,Z920⟩,⟨Z1607,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1607,Z1607⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z184,(zb 38 3 (by decide)),Z184,Z184⟩,⟨(R (R Z1064 u22 22) u29 29),(R (zp true [11,22,31] [] 0 0 (by decide)) u32 32),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1883,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z1883,Z1883⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z351,(zp true [7,14] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R (R Z1222 u22 22) u32 32),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2082,(zp false [3,6] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2978,(zp false [3,20,30] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1397,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1397,Z1397⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3176,(zp false [9,29,53] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 4 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z959,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z959,Z959⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk113.1.2.2.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 47 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1129,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1129,Z1129⟩,⟨Z1956,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1956,Z1956⟩,⟨Z2768,(zp false [29,51] [46] 0 1 (by decide)),Z2768,Z2768⟩⟩,⟨⟨Z369,(zp true [11,62] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u93 Z1293 93),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,(zp false [3,30] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,30,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1434 u32 32),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,30] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3208,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z989,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z989,Z989⟩,⟨Z1772,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u22 22) u56 56) u120 120),Z1772,Z1772⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z277,(zb 53 4 (by decide)),Z277,Z277⟩,⟨Z1152,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z1993,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u112 112),Z1993,Z1993⟩,⟨(R Z2810 u56 56),(zp false [33,51] [40] 1 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [14,25] [32] 0 1 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1322,(R (R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u112 112) u120 120),Z1322,Z1322⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,17] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3075,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z3075,Z3075⟩⟩,⟨⟨Z688,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z688,Z688⟩,⟨(R u93 Z1516 93),(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk45.2.2.1.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3262,(zp false [18,29,30] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z162,(zb 27 3 (by decide)),Z162,Z162⟩,⟨Z1005,(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),Z1005,Z1005⟩,⟨Z1840,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1840,Z1840⟩,⟨(R Z2653 u56 56),(zp false [24,29] [40] 1 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z323,(zb 59 4 (by decide)),Z323,Z323⟩,⟨Z1174,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1174,Z1174⟩,⟨Z2044,(R (R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z2044,Z2044⟩,⟨bk113.2.2.2.1.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z495,(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),Z495,Z495⟩,⟨(R Z1354 u92 92),(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,17] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1560,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1560,Z1560⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3321,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 3 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z924,(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),Z924,Z924⟩,⟨(R u93 Z1612 93),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [18,53] [46] 0 1 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z188,(zb 41 1 (by decide)),Z188,Z188⟩,⟨(R u93 Z1070 93),(zp true [11,25,35] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1887,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R Z1226 u32 32) u56 56),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2985,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z2985,Z2985⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.2.1.1.1.1,(zp false [6,57] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3181,(zp false [9,30,57] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 18 2 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z969,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z969,Z969⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u22 22) u32 32) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1139,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1139,Z1139⟩,⟨Z1972,(R (zp true [31,35,61] [] 0 0 (by decide)) u32 32),Z1972,Z1972⟩,⟨Z2778,(zp false [29,54] [46] 0 1 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1308,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u112 112),Z1308,Z1308⟩,⟨Z2197,(zp false [3,51] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨bk107.2.2.2.2.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [7,11,14] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,51] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3220,(zp false [17,29,39] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 23 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z993,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1780,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1780,Z1780⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z289,(m.conC 3 (by decide)),Z289,Z289⟩,⟨Z1156,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),Z1156,Z1156⟩,⟨Z2006,(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u56 56) u120 120),Z2006,Z2006⟩,⟨Z2830,(zp false [33,57] [40] 1 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1326,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1326,Z1326⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3083,(zp false [5,29,53] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨Z750,(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),Z750,Z750⟩,⟨Z1538,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1538,Z1538⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [17,29] [46] 0 1 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3267,(zp false [18,29,53] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z166,(zb 29 3 (by decide)),Z166,Z166⟩,⟨Z1009,(zp true [11,19,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1850,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨Z2664,(zp false [24,51] [40] 1 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z331,(zb 61 1 (by decide)),Z331,Z331⟩,⟨Z1188,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1188,Z1188⟩,⟨Z2049,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u112 112) u120 120),Z2049,Z2049⟩,⟨Z2946,(zp false [54,57] [40] 1 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),(zp true [25,37] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1359 u92 92),(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u109 (R u93 Z3141 93) 109),(zp false [9,17,29] [] 0 0 (by decide)),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z792 16),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1590,(zp true [19,35,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,63] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3326,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
