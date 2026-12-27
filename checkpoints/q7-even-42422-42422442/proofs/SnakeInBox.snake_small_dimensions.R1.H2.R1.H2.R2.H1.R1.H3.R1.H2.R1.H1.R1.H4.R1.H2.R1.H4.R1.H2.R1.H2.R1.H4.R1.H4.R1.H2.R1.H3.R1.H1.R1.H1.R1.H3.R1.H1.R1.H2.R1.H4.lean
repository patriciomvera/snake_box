import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s39357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 7010609514903689986084) (lf 57349)) (node (lf 3691307015) (lf 774702701744455704) (lf 3691307015) (lf 3691307015)) (node (lf 13893165191) (lf 9150449844055423057960) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 14966669354) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268778629) (lf 3211625) (lf 130853829984306) (lf 10268778629)) (node (lf 12684992653) (lf 9371810764144247308312) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929465358) (lf 7527136372163099492404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 81373255860236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14027071629) (lf 112161125400604) (lf 14027071629) (lf 14027071629)) (node (lf 99517816152213) (lf 13690830876) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023647) (lf 112163608428616) (lf 2023647) (lf 2023647)) (node (lf 13724918087124272316468) (lf 8560136005003482988558) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 972865490711134344) (lf 1080963973643681827) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139100905971885) (lf 8264961087021922041886) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 9372026976508780085344) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675216444) (lf 1044928582776586282) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597579) (lf 3277107) (lf 134151425392676) (lf 1597579)) (node (lf 57728185999399) (lf 7379409281792660979736) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 9298275998224501112872) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 14966882372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 3309941) (lf 15838576696) (lf 11476787339)) (node (lf 7449600015) (lf 9372080980121890029592) (lf 7449600015) (lf 7449600015)) (node (lf 62128917192783) (lf 9371873829932193398836) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 6936714439023520940044) (lf 8523735119) (lf 8523735119))) (node (node (lf 15944596496403) (lf 878307491057238046) (lf 15944596496403) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 927851479636181020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777817) (lf 138552290541646) (lf 1777817) (lf 1777817)) (node (lf 16980549813) (lf 6567779561946705330196) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960965571011592206) (lf 13825761358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 9371810767442782191646) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 1004392886252634124) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 130852622024760) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 129753513033766) (lf 11074084997)) (node (lf 15637749897) (lf 9150359763266782461976) (lf 15637749897) (lf 15637749897)) (node (lf 13893197963) (lf 113261241024556) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 801728703729385480) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 3539325) (lf 8707908141265799938108) (lf 112711552835723)) (node (lf 11289920812058490978322) (lf 864783491727163420) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132506252353741) (lf 131953610063926) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 103363488743436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 11544059948) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558569) (lf 1144046255204073500) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 9150485886046581620800) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 9002857866071852417044) (lf 17114783927) (lf 17114783927))) (node (node (lf 123705863954585) (lf 17046986878) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926223028280) (lf 9298275992726942973982) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 14966489108) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1044942876427747396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 8707908131370195288106) (lf 11208351879)) (node (lf 59926403964941) (lf 9371765728147973521432) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 7600878312461798129716) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 846751500763332616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892837519) (lf 878307490654584856) (lf 130857722298476) (lf 13892837519)) (node (lf 29140480991253) (lf 864790088797028380) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184308372) (lf 9371873831031705026614) (lf 134155184308372) (lf 134155184308372)) (node (lf 16175145169) (lf 87970460139534) (lf 16175145169) (lf 16175145169))) (node (node (lf 1253401) (lf 864790095440904244) (lf 1253401) (lf 1253401)) (node (lf 94300641405253634983526424) (lf 8264916051025648255006) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241755165) (lf 9371954901322555981888) (lf 6241755165) (lf 6241755165)) (node (lf 136905574121688) (lf 11007164452) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1466531) (lf 1144019866924638272) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 9150404808059149271080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 1004407181514620964) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 7674593222366639472676) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 8781496945983028166692) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 864774695634042904) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 8265042157312772997160) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 127550328823864) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13490135177) (lf 3309933) (lf 936852081955274808) (lf 13490135177)) (node (lf 130304812884133) (lf 9371846792941266337816) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 9150449850652492824628) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167084) (lf 801728703997820940) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1712265) (lf 131954482479132) (lf 1712265) (lf 1712265)) (node (lf 134702859460773) (lf 16643981340) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023575) (lf 136352864600136) (lf 2023575) (lf 2023575)) (node (lf 16712114419) (lf 129751902421006) (lf 16712114419) (lf 16712114419))) (node (node (lf 1946378251) (lf 1135014320695902262) (lf 1946378251) (lf 1946378251)) (node (lf 138551150149804) (lf 105563719991326) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401457348688) (lf 9298276037806919712880) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105067245757) (lf 97867272749106) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1089541) (lf 3506487) (lf 801731996895559718) (lf 1089541)) (node (lf 57727112224777) (lf 6641584554839210524696) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 7527082324569524437036) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 15973736558) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3424633) (lf 8560145037491505184828) (lf 1155085)) (node (lf 1581229) (lf 819741997224149020) (lf 1581229) (lf 1581229)) (node (lf 62128917192777) (lf 9371954894725486215220) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 90169349013516) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004465157) (lf 1134996726899245086) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 1144024264971190300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 138553498501216) (lf 16711885001) (lf 16711885001)) (node (lf 8523817079) (lf 9002749779680795328532) (lf 8523817079) (lf 8523817079))) (node (node (lf 86441664369572064459407374) (lf 15033172035) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 9298059819944828796958) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990887) (lf 1062972117002059788) (lf 1990887) (lf 1990887)) (node (lf 140204578889967) (lf 882808891795603516) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 846770192461004842) (lf 13221601413)) (node (lf 129204227498123) (lf 7084360455804573614104) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535388872717) (lf 138550008840236) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 1044923083607834632) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835717) (lf 3441023) (lf 130854501072956) (lf 112711552835717)) (node (lf 1089971177462849698) (lf 1116985074618007580) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 15101206729) (lf 7379562420672666271798) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792662171728) (lf 8560226075896518934540) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2080563207) (lf 918828892922937388) (lf 2080563207) (lf 2080563207)) (node (lf 66524279136297) (lf 6715371534432717832222) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827019) (lf 8855355995265201438784) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 130851816718356) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12953329817) (lf 918839888039215168) (lf 12953329817) (lf 12953329817)) (node (lf 12953575585) (lf 9150359772062875484200) (lf 12953575585) (lf 12953575585)) (node (lf 7852564549) (lf 14966587448) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 1062963872007028816) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3375457) (lf 846774590507515954) (lf 1122313)) (node (lf 59927477723149) (lf 113259898847256) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793800333) (lf 9297978767246163886132) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824868412175078228012) (lf 8560136001704948105224) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805698701) (lf 1144021517937393688) (lf 10805698701) (lf 10805698701)) (node (lf 33538930286613) (lf 1008905279020367900) (lf 33538930286613) (lf 33538930286613)) (node (lf 974937) (lf 9298239977124063477814) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 10738581518) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 1008913530995081268) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311925) (lf 98966650126366) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980386013) (lf 9298276011418640646208) (lf 16980386013) (lf 16980386013)) (node (lf 8389615723) (lf 846768000148668454) (lf 8389615723) (lf 8389615723))) (node (node (lf 88255274414891845003001860) (lf 1008918479804039244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 112161460944936) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 14966620196) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 8707628904894762926116) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 8560226089090658467876) (lf 1335429)) (node (lf 1035920284480454790) (lf 1080947480969052184) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 8855364989270316662824) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 936852082156765244) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1138699) (lf 3408241) (lf 1098981670956531768) (lf 1138699)) (node (lf 2886000655) (lf 8855446045267516456984) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125265038) (lf 9150485879449511854132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007367613317292) (lf 882793497290637324) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3422724115) (lf 878300893987373086) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675319574692) (lf 918839882200645660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120967257) (lf 123158993305676) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 801728704534691860) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537050976269) (lf 12886237248) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738356211743) (lf 131951999451166) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714764448) (lf 1004380791356112904) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104127525053) (lf 1062947379332612146) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 7231970444888118886438) (lf 4630585349)) (node (lf 92919941079177) (lf 8264898033328603856920) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 9371756731943835041836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 7674476113383164837896) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887652997285959254020) (lf 3539321) (lf 104466221613116) (lf 9887652997285959254020)) (node (lf 16174817449) (lf 918821190502694940) (lf 16174817449) (lf 16174817449)) (node (lf 14027448525) (lf 9298276004821570879540) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788374758) (lf 8707628891700623392780) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268876947) (lf 819747502097350696) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220161174) (lf 1080977167783411740) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 139654083887216) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 7674647256766074994708) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282383) (lf 16107044931) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650863194270) (lf 9371864810638310735902) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925315) (lf 1004392886386851854) (lf 1925315) (lf 1925315)) (node (lf 1148555359906676926) (lf 1071960076145508412) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 8560136020396645777450) (lf 7231862348606289805445)) (node (lf 1053936882281627786) (lf 9297969744653746339864) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344237589254090412032012) (lf 8855337969871575646252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 6936714436824497684488) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794827) (lf 107212584484888) (lf 134153170223166) (lf 43432789794827)) (node (lf 1482805) (lf 11543085084) (lf 1482805) (lf 1482805)) (node (lf 942163) (lf 8855301946572114755638) (lf 942163) (lf 942163)) (node (lf 132507192107217) (lf 127552744914956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 1080958479508570156) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023605) (lf 7527028273677414498334) (lf 66524816023605) (lf 66524816023605)) (node (lf 1663131) (lf 8265069192104676802624) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 801730904363253796) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1008911880453079192) (lf 1008913531800387648) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 8264952085320225423400) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 127558315409512) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 1062977066146562152) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 1098976173398360114) (lf 9740205152082650513412)) (node (lf 15906218155) (lf 138548666662936) (lf 15906218155) (lf 15906218155)) (node (lf 8117504253868195217548) (lf 112162266251316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 8560226073697495678984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026924169) (lf 107214597963804) (lf 14026924169) (lf 14026924169)) (node (lf 64325255864341) (lf 12214255644) (lf 64325255864341) (lf 64325255864341)) (node (lf 581655) (lf 109964048269376) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 7010510423617259749390) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929301) (lf 1144021519816441908) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661785629) (lf 8855247890182446678046) (lf 33538661785629) (lf 33538661785629)) (node (lf 794719) (lf 9371954905720602493000) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 1062940782262845478) (lf 16980599027) (lf 16980599027))) (node (node (lf 99517413499013) (lf 1135030262339436640) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 136350717116456) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 1071979318001647654) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 8781451909986754379812) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 127554355527716) (lf 1335431)) (node (lf 31338833174565) (lf 6641539518842936737816) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 9298167911833444024360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 1004417078864248894) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3506545) (lf 13153894456) (lf 10403029131)) (node (lf 7449436175) (lf 9298239960631389061144) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412365) (lf 9150503893848021368884) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 1071944681640542220) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 878301993499017246) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 1116998268757737500) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901657) (lf 139651667968076) (lf 8120901657) (lf 8120901657)) (node (lf 136905641205941) (lf 1044923084413141012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164998020038606860) (lf 13422362691) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823350956063) (lf 7527136360068471586846) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 122604673761288) (lf 942183) (lf 942183)) (node (lf 1139548160517701820) (lf 104464342564920) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 104464745218086) (lf 4630683653)) (node (lf 128104447402121) (lf 6641602569237720039448) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 9371765739143089799212) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 720657313366704136) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 8560226102284798001212) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 1116979577059786780) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 109963377180726) (lf 15101206735) (lf 15101206735)) (node (lf 1144045712696983758) (lf 9395699724) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12147957909) (lf 1008898686447255592) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558581) (lf 1117015860944044060) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007699) (lf 7527172407557188288576) (lf 1007699) (lf 1007699)) (node (lf 16712130743) (lf 936830091722686484) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140627843072142) (lf 16912449571) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047702584) (lf 9371954882630858309662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1004407180038225934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1044939577892864062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 7674728333653995716650) (lf 4764803079)) (node (lf 24741897609229) (lf 7527091320773662916632) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 100067638165556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 7231889363602151653384) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480971) (lf 878301993096364056) (lf 127557308317776) (lf 10671480971)) (node (lf 64325255864371) (lf 1080958476085461020) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482261) (lf 9371846809433940754486) (lf 16443482261) (lf 16443482261)) (node (lf 16175194321) (lf 134149814779916) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671546503) (lf 819754099167117364) (lf 10671546503) (lf 10671546503)) (node (lf 35737953443865) (lf 9150341752166807830558) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 9371873836529263165504) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 1044925284241702948) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 417827) (lf 1080971125838446656) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 9371756729744811786280) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1004393987374891044) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 15973220462) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10268778631) (lf 3195235) (lf 103366038880306) (lf 10268778631)) (node (lf 130303739125901) (lf 8265006119719660945432) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 136351522422836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 130851011411976) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10805682313) (lf 1597468) (lf 10805682313) (lf 10805682313)) (node (lf 64324987297813) (lf 1135007169977434140) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 131954281152576) (lf 1777863) (lf 1777863)) (node (lf 68727597867061) (lf 7010564466812788293646) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 720660063086346376) (lf 878307492667850806) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11658900736126696718380) (lf 100066161770526) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1843423) (lf 8855446074954330406990) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 93469226237994) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 1144046259834699888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893181639) (lf 7527136365566029725736) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 1004407181917274154) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 936838887815708708) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 7674692301558441803812) (lf 90117)) (node (lf 6912663591) (lf 810731499300290584) (lf 6912663591) (lf 6912663591)) (node (lf 15503777927) (lf 9298023796645367906344) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 14966734898) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13490004101) (lf 3309929) (lf 134152364916786) (lf 13490004101)) (node (lf 15906349229) (lf 7527172385566955733016) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644900102929432590) (lf 7600923348458071916596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 738678309214519308) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1712269) (lf 112163272884252) (lf 1712269) (lf 1712269)) (node (lf 134702322573477) (lf 13825064988) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826967) (lf 113263120072776) (lf 1826967) (lf 1826967)) (node (lf 13724936101522781798452) (lf 8781496933888400261134) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 972865490711117960) (lf 1080963973643788342) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105565801316524) (lf 9150404802561591132190) (lf 105565801316524) (lf 105565801316524)) (node (lf 12986944728738600517712) (lf 9298276029010826690656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 1062942981286101034) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335443) (lf 3309875) (lf 6936741474914936373286) (lf 1335443)) (node (lf 57727112241161) (lf 8264852997332330070040) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 9372080988917983051816) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 15571083368) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476885643) (lf 3252619) (lf 15972810808) (lf 11476885643)) (node (lf 12953428137) (lf 756691601501437980) (lf 12953428137) (lf 12953428137)) (node (lf 53331750395977) (lf 8855446060660679245876) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 7674584201973245181964) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465171) (lf 900827138461597726) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 1080973869248479260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 139651802185806) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 738671706507608084) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613777399830) (lf 13826023502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 7600959365160463040542) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876163) (lf 1004393985764278284) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 134151156957240) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 130853024677926) (lf 13221568645)) (node (lf 1044928033423917192) (lf 9371720692151699734552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 123156845821996) (lf 15772246155) (lf 15772246155)) (node (lf 16846266603) (lf 87970057486344) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988677) (lf 3359103) (lf 127555966140476) (lf 11610988677)) (node (lf 100617462112403) (lf 900812289282998300) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101206733) (lf 136351656640566) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695761) (lf 104463000387596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910023) (lf 11543273516) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558553) (lf 1135043453861691420) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 9371846814931498893376) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 103364025614356) (lf 16577781943) (lf 16577781943))) (node (node (lf 12953329823) (lf 17047249022) (lf 12953329823) (lf 12953329823)) (node (lf 175926223011896) (lf 9372062969021915398174) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852630117) (lf 122606553661476) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1062957274937262148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 127554758180906) (lf 11208417415)) (node (lf 33538124849165) (lf 105563317338136) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 8264961099116549947444) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 9127264264) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955787) (lf 1008889885857439768) (lf 134156391448686) (lf 113810124955787)) (node (lf 64324987412517) (lf 900818886352863260) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154915709076) (lf 9150593966940080570422) (lf 134154915709076) (lf 134154915709076)) (node (lf 1085498367919587536) (lf 846764700405825550) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759301641) (lf 864790088998453300) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 9150359766565317345310) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 9150666030031676768320) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 765703206855852070) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 1144021520621748288) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 9297978760649094119464) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 1044957720103157796) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 91270471270436) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 9002857874867945439268) (lf 1106053)) (node (lf 127005875298439) (lf 900803493189877784) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 9298059825442386935848) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 127558314950712) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13490266249) (lf 3342701) (lf 1044938474622779448) (lf 13490266249)) (node (lf 130303739076749) (lf 8265060162915189489688) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 9298023803242437673012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855504637150434525356) (lf 87970325921804) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1712289) (lf 138551552344092) (lf 1712289) (lf 1712289)) (node (lf 134702859460757) (lf 16912449564) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568620961942) (lf 138551887888456) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 136905641320629) (lf 738678309751390228) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671579283) (lf 1144014371850010678) (lf 10671579283) (lf 10671579283)) (node (lf 1135012671898681516) (lf 109961766567966) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457315920) (lf 9372063014101892137072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139105067180221) (lf 846774597218435122) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 872488965) (lf 3178809) (lf 846767993437749286) (lf 872488965)) (node (lf 57728185999369) (lf 92369177608216) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 8264952087519248678956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803241) (lf 16376389748) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42333143932939) (lf 3449251) (lf 8707718990081450033212) (lf 42333143932939)) (node (lf 16174817453) (lf 10603446300) (lf 16174817453) (lf 16174817453)) (node (lf 12396716465226540220488) (lf 9150666023434607001652) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203773485263) (lf 6936741460621285212172) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182836929063844724740) (lf 1135014319085289502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642841255) (lf 927853678659469340) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 139653010145376) (lf 14564270233) (lf 14564270233)) (node (lf 8121147447) (lf 90169885884436) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521357615247) (lf 15033983072) (lf 88521357615247) (lf 88521357615247)) (node (lf 105565935550622) (lf 9371846796239801221150) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892547) (lf 1071979316256817164) (lf 1892547) (lf 1892547)) (node (lf 140204578824383) (lf 936852087324147772) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11408965674) (lf 11074183301)) (node (lf 94569476931722) (lf 7379508360984463310872) (lf 94569476931722) (lf 94569476931722)) (node (lf 59928820162573) (lf 139649520484396) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1062937482117349384) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3473791) (lf 134153036005436) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 1134999473395925020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948553) (lf 7527136373262611120182) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662138960) (lf 8707800028486463782924) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3691241495) (lf 927836092177694764) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136281) (lf 92369580261406) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056415) (lf 9150503900445091135552) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 134150351650836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15100813465) (lf 918841539252813888) (lf 15100813465) (lf 15100813465)) (node (lf 12953559201) (lf 98967321215016) (lf 12953559201) (lf 12953559201)) (node (lf 7852564517) (lf 103364831109180) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 1071971071261786192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164743) (lf 3408225) (lf 855781789896474674) (lf 22541666164743)) (node (lf 11611234469) (lf 123155503644696) (lf 11611234469) (lf 11611234469)) (node (lf 130305886822541) (lf 9371765743541136310324) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 8781496930589865377800) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171597) (lf 107212987154460) (lf 1171597) (lf 1171597)) (node (lf 64325524332597) (lf 1080962874132037660) (lf 64325524332597) (lf 64325524332597)) (node (lf 729111) (lf 9372026953419035902006) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 6936714440123032567822) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 1080962877555081268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738221912093) (lf 7084360459103108497438) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810637) (lf 8855355999663247949896) (lf 1810637) (lf 1810637)) (node (lf 8523833459) (lf 855775199403425830) (lf 8523833459) (lf 8523833459))) (node (node (lf 99517413531813) (lf 1080987063388209187) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369576645) (lf 113260972589096) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 122606687027238) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 93469494558756) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 8707800041680603316260) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1116976278524887064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 9371873823335123632168) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 1062972120223285308) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1006739467) (lf 3441009) (lf 12616958008) (lf 1006739467)) (node (lf 7449436199) (lf 9298167903037351002136) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092016033906830) (lf 9298059832039456702516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 936836692819181580) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 819741997224189982) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 927847081589604380) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288921) (lf 131955086458956) (lf 6510288921) (lf 6510288921)) (node (lf 16980582645) (lf 87970862792724) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478020865789331144716) (lf 12885450816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823350956087) (lf 136350046027806) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714698912) (lf 122606285029384) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054703836) (lf 1098976176351641650) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8560136018197622521894) (lf 1409392645)) (node (lf 128104447402149) (lf 9150341748868272947224) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 100067101294636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063144) (lf 76974940848136) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 7674728343549600366652) (lf 9887797112474035109892)) (node (lf 1974441) (lf 927828389891653660) (lf 1974441) (lf 1974441)) (node (lf 132505178595529) (lf 9372062981116543303732) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 93467883945996) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12147925139) (lf 11275624488) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 1135020364117164060) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 138555109113976) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 9002812830075578630164) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191075032088930599054) (lf 16107724912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1144019871287656606) (lf 8855446048566051340318) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 1004393985898496014) (lf 1925283) (lf 1925283)) (node (lf 1148553160883421374) (lf 1098981673909780540) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1105927) (lf 3457357) (lf 8707709972986590625834) (lf 1105927)) (node (lf 128654337392778) (lf 9371756720948718764056) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827885064449117683724) (lf 9150485875051465343020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 90169080578056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080497671) (lf 878288798956634136) (lf 114362363281476) (lf 2080497671)) (node (lf 33538930286643) (lf 900814488306286620) (lf 33538930286643) (lf 33538930286643)) (node (lf 679955) (lf 9150449851752004452406) (lf 679955) (lf 679955)) (node (lf 16175194349) (lf 8781713105571002810380) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282175639) (lf 1080971124496269356) (lf 12282175639) (lf 12282175639)) (node (lf 31339638497305) (lf 7600815249972386922526) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056347) (lf 8855365002464456196160) (lf 2056347) (lf 2056347)) (node (lf 13872496543862660726840) (lf 90170691354660) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 303139) (lf 1080969471201902627) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 8855247895680004816936) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 129757338665068) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 1099005863165591656) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 11945836594) (lf 79791760605869319544422404)) (node (lf 103915460059301) (lf 139648178307096) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 113261777895476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 114358336749576) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1319055) (lf 286748) (lf 1319055) (lf 1319055)) (node (lf 33538661720085) (lf 864791188308672540) (lf 33538661720085) (lf 33538661720085)) (node (lf 974871) (lf 112163071557696) (lf 974871) (lf 974871)) (node (lf 66528306159669) (lf 6936741461720796839950) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 84122774184073) (lf 12215148598) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810925) (lf 9150395795362336374814) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 9298167931624653324364) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 1098969579281874982) (lf 16980599019) (lf 16980599019))) (node (node (lf 6641602578041397330052) (lf 1135030264486920288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 138549740404776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 14966636582) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 9002812838871671652388) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 8781713118765142343716) (lf 1597575)) (node (lf 22542605918217) (lf 6715326495137909162008) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 9371954888128416448552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915945) (lf 1044957721847988286) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3178869) (lf 1044949469739221048) (lf 11476770955)) (node (lf 4228177935) (lf 9372026936926361485336) (lf 4228177935) (lf 4228177935)) (node (lf 62127843434573) (lf 9298077846437966217268) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 1098966279404814348) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 10940039198) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 1135012667535654940) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843417) (lf 123159127523406) (lf 1843417) (lf 1843417)) (node (lf 16712114357) (lf 1062937482922655764) (lf 16712114357) (lf 16712114357))) (node (node (lf 85837127663780156267462668) (lf 13423370312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 7600923336363444011038) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 1044957718224109576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 114359947362360) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8560226090190170095654) (lf 4630814725)) (node (lf 11342749833) (lf 6715389545532692463640) (lf 11342749833) (lf 11342749833)) (node (lf 13893214411) (lf 105564659515436) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 738678308946083848) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887797121271134789636) (lf 3416479) (lf 8707800054874742849596) (lf 9887797121271134789636)) (node (lf 30240126951443) (lf 1144001175226662940) (lf 30240126951443) (lf 30240126951443)) (node (lf 16174948559) (lf 112162400469046) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 7674692288364302270476) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 1144006675268616232) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813353) (lf 1135030259721961500) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007691) (lf 7600959383852160712768) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 1098959680723943444) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140077751713934) (lf 16912769148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 9150666011339979096094) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1044957718626762766) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 1062953976402378814) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 8560226092389193351210) (lf 9597689991)) (node (lf 59926403964965) (lf 8264961083723387158552) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 7084369478396991160372) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 7674611221371986198536) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892706443) (lf 10200834072) (lf 129756331606096) (lf 13892706443)) (node (lf 33538661834789) (lf 1144008871808172060) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443285653) (lf 8855355989767643299894) (lf 16443285653) (lf 16443285653)) (node (lf 132507057856721) (lf 720657313769357326) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282224791) (lf 878301994975412276) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023593) (lf 9297915704756752678942) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 8855446067257749012544) (lf 8389402717) (lf 8389402717)) (node (lf 136905708437720) (lf 1062939682751217700) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1351843) (lf 1135014321366990912) (lf 1351843) (lf 1351843)) (node (lf 55530505183301) (lf 100066832859176) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 1004396186398179364) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 16375873652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520455) (lf 3260771) (lf 104465550524466) (lf 11342520455)) (node (lf 12684992677) (lf 8855301930079440338968) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806735) (lf 138550545711156) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 134149546344456) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155209) (lf 105564055535644) (lf 1155209) (lf 1155209)) (node (lf 103915996995749) (lf 1144014369366392860) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023641) (lf 136352327729216) (lf 2023641) (lf 2023641)) (node (lf 66528306044981) (lf 855761998687174670) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7969714099905612644488) (lf 918841538581725238) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115557138605) (lf 7084369466302363254814) (lf 106115557138605) (lf 106115557138605)) (node (lf 1827023) (lf 9371954909019137376334) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 846770199171924010) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412526040113556504708) (lf 1144052856904466556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 7600923341861002149928) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1044957720505810986) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 1071946878650089508) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 8560136017098110894116) (lf 155653)) (node (lf 88859811120682653817520134) (lf 819738698689249304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 9371810772940340330536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 103359663538232) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001325701) (lf 3342697) (lf 855787287454646328) (lf 92919001325701)) (node (lf 15906218125) (lf 9150485864056349065240) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644899552838074382) (lf 8265006135112823734324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 747685508469276684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1319049) (lf 123156241842204) (lf 1319049) (lf 1319049)) (node (lf 134702322573461) (lf 15033171996) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023623) (lf 123158724870216) (lf 2023623) (lf 2023623)) (node (lf 13724936103172250566708) (lf 103363622961166) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1269787) (lf 1116992774085738550) (lf 1269787) (lf 1269787)) (node (lf 138551351550132) (lf 9297978755151535980574) (lf 138551351550132) (lf 138551351550132)) (node (lf 12986944728738600517712) (lf 9372063005305799114848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088509751603462204) (lf 1098971778305130538) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597587) (lf 3359031) (lf 8560054953404329705510) (lf 1597587)) (node (lf 31338833158153) (lf 9297870665461944008728) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 6715425585324827770924) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 1071986468652433516) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624500363) (lf 3375481) (lf 16375513144) (lf 13624500363)) (node (lf 1417385) (lf 774706000279355420) (lf 1417385) (lf 1417385)) (node (lf 62127843418185) (lf 9150593965840568942644) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 8560027917512914272268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15944596496389) (lf 1080971123556745246) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 1117002666804314140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 131956428636256) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513076) (lf 6936714443421567451156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399822) (lf 15033172003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 8855337962174994251806) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876131) (lf 1004406080392364044) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 1310776) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 6936777505910978658346) (lf 10000375941)) (node (lf 3020251147) (lf 6715425574329711493144) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 131952938975276) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 846764700003172360) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472325) (lf 3383707) (lf 8781713131959281877052) (lf 13758472325)) (node (lf 133602945179827) (lf 1008898681950502940) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948557) (lf 138550679928886) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 7674728317161321299980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691192343) (lf 13087637548) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 1144052852273938460) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056413) (lf 7600977398250670227520) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363702) (lf 107762072190996) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15100813471) (lf 900825489529700416) (lf 15100813471) (lf 15100813471)) (node (lf 12953575613) (lf 9372080983420424912926) (lf 12953575613) (lf 12953575613)) (node (lf 7315693637) (lf 122606687879206) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 13154648132) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 129753781469226) (lf 13356032135)) (node (lf 59927477723173) (lf 109961363914776) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323533) (lf 8855256909476329340980) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630956) (lf 7231970428395444469768) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 927828394254614662) (lf 1008889885857701912) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412501) (lf 918833285130780700) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184144532) (lf 9298167919530025418806) (lf 134155184144532) (lf 134155184144532)) (node (lf 7852679219) (lf 936836692953399310) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 878307492533633076) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221977645) (lf 9371720695450234617886) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843421) (lf 9298239982621621616704) (lf 1843421) (lf 1843421)) (node (lf 8523849851) (lf 801732003874881574) (lf 8523849851) (lf 8523849851))) (node (node (lf 29140078370853) (lf 1144024267454660680) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758963909) (lf 9371765736944066543656) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 1062972118612672548) (lf 7047274535) (lf 7047274535)) (node (lf 3227925) (lf 6936741473815424745508) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 103365099356196) (lf 1138821)) (node (lf 819747502366670982) (lf 918817891967795224) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 8855355982071061905448) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 1826872) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 3285391) (lf 1062952873400696888) (lf 110512261243017)) (node (lf 8707709974640019669132) (lf 9371864807339775852568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 9371810779537410097204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368015970476) (lf 846764700271607820) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 936836692953890952) (lf 139651063988252) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 134702322458773) (lf 17046683676) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 139651399532616) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 747685509006147604) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671579275) (lf 1144021519950659638) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 112160789856286) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 9372081028500401651824) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104664527037) (lf 936846589766008882) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3244349) (lf 11140530214) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 7084306412609045069848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7969930299079227113608) (lf 8855247897879028072492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789159081) (lf 720652915320127496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42333143932933) (lf 3473785) (lf 8781505966376422457404) (lf 42333143932933)) (node (lf 1974445) (lf 864777994168942620) (lf 1974445) (lf 1974445)) (node (lf 114912858317001) (lf 9298239976024551850036) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452495) (lf 7674611223571009454092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182836931262867980292) (lf 1144003926154002462) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 1008918473160097820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711884953) (lf 136355548954736) (lf 16711884953) (lf 16711884953)) (node (lf 8523800691) (lf 93468420816916) (lf 8523800691) (lf 8523800691))) (node (node (lf 105014166282395) (lf 16107044899) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650863194294) (lf 7600977379558972555294) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892515) (lf 14966423564) (lf 1892515) (lf 1892515)) (node (lf 1148555360443678942) (lf 1044938478381236284) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 7010609518202224869418) (lf 13221666949)) (node (lf 128654404575394) (lf 8264952076524132401176) (lf 128654404575394) (lf 128654404575394)) (node (lf 59928551661581) (lf 7527172396562072010796) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1098966279136378888) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3506559) (lf 127556100358206) (lf 1171471)) (node (lf 1089970077883973778) (lf 1144006672784883740) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16175079633) (lf 7600923349557583544374) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792527921232) (lf 114358605185036) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10268893331) (lf 927848737165393964) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542185) (lf 7084306415907579953182) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826971) (lf 9298077853035035983936) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 747687708834709540) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123708011454617) (lf 927847087293972544) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115624304800) (lf 7084360464600666636328) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 122608164274236) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 1098992669026058320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 936846584397103154) (lf 40134926082057)) (node (lf 12684992683) (lf 131951596797976) (lf 12684992683) (lf 12684992683)) (node (lf 130306960629901) (lf 105565196386356) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 103363220307976) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10805698697) (lf 107213658325020) (lf 10805698697) (lf 10805698697)) (node (lf 31339638464533) (lf 1116991671687872540) (lf 31339638464533) (lf 31339638464533)) (node (lf 778263) (lf 9298276005921082507318) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 90169483231246) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988168) (lf 1116991674574110772) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723839311917) (lf 7527082316872943042590) (lf 68723839311917) (lf 68723839311917)) (node (lf 2072797) (lf 9371864833728054919240) (lf 2072797) (lf 2072797)) (node (lf 8523833451) (lf 936839992696242214) (lf 8523833451) (lf 8523833451))) (node (node (lf 99517145063557) (lf 1080987066810892384) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490495621) (lf 123156577386536) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 846767994981285926) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 801730897383931940) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 114360215797796) (lf 1138823)) (node (lf 1035927981061849222) (lf 1143997876691763224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 8855446054063609479208) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 1071979319478042684) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3457393) (lf 1098982770468175928) (lf 2885787659)) (node (lf 4228210703) (lf 9371954879332323426328) (lf 4228210703) (lf 4228210703)) (node (lf 1712209) (lf 9371846808334429126708) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 1044923083876270092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 819744752982736926) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319459988) (lf 1008911876090232860) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901705) (lf 136353133035596) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028021) (lf 846764700808478740) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164980977407000588) (lf 13087801408) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 138549069316126) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976446263456) (lf 1004392885984198664) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054703804) (lf 11946688562) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 8781496947082539794470) (lf 2483134469)) (node (lf 11342766217) (lf 9297915701458217795608) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443753096) (lf 8264961094718503436332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 720654014831771656) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 8560172059089269456956) (lf 9887797121270128132100)) (node (lf 1974465) (lf 1008893184392282140) (lf 1974465) (lf 1974465)) (node (lf 14027448521) (lf 9372080995515052818484) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788374734) (lf 97865930522636) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 99516071190661) (lf 13087604776) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 1144027563506122780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 139654620758136) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 97866467393556) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843104918) (lf 16644333688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139650796011678) (lf 9150593953745941037086) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990851) (lf 1004396184921784334) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 12617777212) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 8781496949281563050026) (lf 1006706695)) (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 8265069181109560524844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 6936723444023752441864) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794823) (lf 819738698689306648) (lf 129755526299716) (lf 43432789794823)) (node (lf 31339638579237) (lf 918828887084204060) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443449493) (lf 9371810780636921724982) (lf 16443449493) (lf 16443449493)) (node (lf 132507192074449) (lf 129751768203276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546515) (lf 1144008874291871788) (lf 10671546515) (lf 10671546515)) (node (lf 66524279119913) (lf 8264898036627138740254) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126021967398912154) (lf 9150512907644345892928) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 13872496542763149099064) (lf 846766900637040676) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9150395800859894513704) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1310803) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 15570567272) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152083657170950) (lf 3539297) (lf 7010609522600271380530) (lf 9740205152083657170950)) (node (lf 95119232770189) (lf 7527136356769936703512) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 123157382692916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 127552476479496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14027071631) (lf 1335324) (lf 14027071631) (lf 14027071631)) (node (lf 64325524299813) (lf 1008906378532012060) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038938879508502) (lf 113262583201856) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329415221) (lf 93468018163726) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88520954929289) (lf 13087719478) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570810909) (lf 9297969747952281223198) (lf 68723570810909) (lf 68723570810909)) (node (lf 1040479) (lf 9371954907919625748556) (lf 1040479) (lf 1040479)) (node (lf 17114816755) (lf 11141382182) (lf 17114816755) (lf 17114816755))) (node (node (lf 8412526040113757855906) (lf 1144037461594194016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 139649252048936) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 122606955462698) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 97867541135396) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 129753378816036) (lf 1204363)) (node (lf 57727112241189) (lf 86871619387416) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 9298239969427482083368) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 1062972120357503038) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624254603) (lf 3195253) (lf 1062963868517138488) (lf 13624254603)) (node (lf 7449600039) (lf 9298275989428408090648) (lf 7449600039) (lf 7449600039)) (node (lf 53331750412361) (lf 9371864822732938641460) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 10738565132) (lf 7584211023) (lf 7584211023))) (node (node (lf 801725406134829203) (lf 13087522846) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 34638441930791) (lf 1144019866924613660) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777865) (lf 131955220676686) (lf 1777865) (lf 1777865)) (node (lf 16980549861) (lf 1098966279941685268) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164998020038557708) (lf 13691543628) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523341879) (lf 8265006123018195828766) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1004380791624548364) (lf 1892581) (lf 1892581)) (node (lf 1139544861982818492) (lf 127554087092280) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8781695105466144456742) (lf 9463472261)) (node (lf 15637749925) (lf 94568200896536) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 109962706092076) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 747685508200841224) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988683) (lf 3441021) (lf 8781587031169715273788) (lf 11610988683)) (node (lf 11289650596080848748562) (lf 819747494782369820) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 132505178579145) (lf 113261912113206) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 8560136003903971360780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 810731505810817156) (lf 878300894926897196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813337) (lf 1144037459110920220) (lf 31339772813337) (lf 31339772813337)) (node (lf 614427) (lf 8265042170506912530496) (lf 614427) (lf 614427)) (node (lf 16577880247) (lf 9932570644) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805829785) (lf 16912449603) (lf 10805829785) (lf 10805829785)) (node (lf 1441187619047702584) (lf 9298239963929923944478) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1071979316391034894) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 12751994942) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 8707800044979138199594) (lf 11208302727)) (node (lf 33538124898317) (lf 9150404799263056248856) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 7379517383576880857140) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 93467615510536) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480967) (lf 10939990040) (lf 130855843250256) (lf 10671480967)) (node (lf 33538661834773) (lf 819754091852234780) (lf 33538661834773) (lf 33538661834773)) (node (lf 134155184308420) (lf 9298077847537477845046) (lf 134155184308420) (lf 134155184308420)) (node (lf 16175177961) (lf 738678309348737038) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282159239) (lf 12080930868) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 9371702681051725103134) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321693) (lf 9150593972437638709312) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 1071946882005975076) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368227) (lf 1144019866924613667) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 7084369471799921393704) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 122606552809508) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 747687701855387684) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13490004103) (lf 3309923) (lf 127555295051826) (lf 13490004103)) (node (lf 11611185293) (lf 9150449835259330035736) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465414) (lf 139650057355316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 720654015100207116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14026907785) (lf 107215269134364) (lf 14026907785) (lf 14026907785)) (node (lf 103915996995733) (lf 12885426204) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777815) (lf 138551351017536) (lf 1777815) (lf 1777815)) (node (lf 68727329300533) (lf 7010609502809062080526) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 972865490711134356) (lf 1008906383028650038) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139101174472885) (lf 7379517371482252951582) (lf 139101174472885) (lf 139101174472885)) (node (lf 2089183) (lf 9372081009808703979598) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 882798996190953514) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 711652306021744664) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 8265006128515753967656) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642343) (lf 1062972119015325738) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 1098968476816965668) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 8707709969688055742500) (lf 155655)) (node (lf 100616656707719) (lf 10200776728) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 7527172394363048755240) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 122608297689144) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11342651529) (lf 3244397) (lf 882808885621522488) (lf 11342651529)) (node (lf 103915460010125) (lf 9298059816646293913624) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 8855301945472603127860) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368016167116) (lf 765699906978791436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14027071625) (lf 123158389325852) (lf 14027071625) (lf 14027071625)) (node (lf 103915996881045) (lf 16107044892) (lf 103915996881045) (lf 103915996881045)) (node (lf 1630359) (lf 131954818023496) (lf 1630359) (lf 1630359)) (node (lf 139104933028083) (lf 127552879132686) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080612379) (lf 1135007172595253302) (lf 2080612379) (lf 2080612379)) (node (lf 138551351550124) (lf 9371765731446508404766) (lf 138551351550124) (lf 138551351550124)) (node (lf 1585320401457348696) (lf 9372081019704308629600) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067245805) (lf 11409817642) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 93469628776486) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 9371657641756916432920) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 98967589650476) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 15839518828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7674701321951836094524) (lf 7453250302387237781643)) (node (lf 16174653609) (lf 810734797835190300) (lf 16174653609) (lf 16174653609)) (node (lf 62128917192781) (lf 9298167918430513791028) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 8707601870102859120652) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004497941) (lf 1116982328389730334) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 1135017065582231580) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272217) (lf 136354475212896) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 7674584206371291693076) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 9150485867354883948574) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 1004407179904008204) (lf 1925351) (lf 1925351)) (node (lf 14093884494345342271550) (lf 855787294031331388) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 97867943788586) (lf 11074117765)) (node (lf 10994736873683535806474) (lf 98966247473176) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928820162629) (lf 136350985551916) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 936836692550746120) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758734477) (lf 3408255) (lf 129754989428796) (lf 13758734477)) (node (lf 819754100241744018) (lf 1080956277062172700) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132506252353737) (lf 139650191573046) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171752) (lf 107761535320076) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2080563219) (lf 900827139401121836) (lf 2080563219) (lf 2080563219)) (node (lf 31339772715033) (lf 6641584558137745408030) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 8265060184905422045248) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 114359142055956) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 900827140743299136) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 94569274638376) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693605) (lf 122606956314666) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1044949473497514064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 130853293113386) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 112160387203096) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 9150404814656219037748) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 7674692286165279014920) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722761) (lf 1144003925751349272) (lf 9597722761) (lf 9597722761)) (node (lf 33538930286629) (lf 927840484519739420) (lf 33538930286629) (lf 33538930286629)) (node (lf 729159) (lf 9371954895824997842998) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 1098966279539032078) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428896601853558792) (lf 1008905283517022260) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738221977629) (lf 6715425577628246376478) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101305037) (lf 9372026958916594040896) (lf 15101305037) (lf 15101305037)) (node (lf 8389615731) (lf 91270202982438) (lf 8389615731) (lf 8389615731))) (node (node (lf 88255274378863047984037892) (lf 1144024269602144328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 105564391079976) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1071979317867429924) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 7674611236765148987428) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 104464611000356) (lf 1204357)) (node (lf 1035927981128999074) (lf 1008889885857382424) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 9298077839840896450600) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 1004407183125233724) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 1071960072789655608) (lf 7379454317793297612932)) (node (lf 4228210727) (lf 9371873814539030609944) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125297806) (lf 8855337974269622157364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298226494919463764140) (lf 855771899526365196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 810737553727979550) (lf 1204243) (lf 1204243)) (node (lf 846776247694688404) (lf 900825483422728220) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288969) (lf 113263388508236) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 765699907515662356) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86871821664394) (lf 12885426211) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592311) (lf 123155906297886) (lf 4362592311) (lf 4362592311)) (node (lf 8302034753247350751392) (lf 9372081032898448162936) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664395965) (lf 1044932980823097394) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7010609516003201613862) (lf 2483101701)) (node (lf 11342766245) (lf 7379454317788934766616) (lf 11342766245) (lf 11342766245)) (node (lf 8560226109437932765320) (lf 9150395803058917769260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835670185) (lf 7231754255613330292744) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 42334217805837) (lf 3506553) (lf 9002866895261339729980) (lf 42334217805837)) (node (lf 1581225) (lf 900806791724777500) (lf 1581225) (lf 1581225)) (node (lf 132505178595533) (lf 9372026952319524274228) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 8560054939110678544396) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190675) (lf 1144021518340046878) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161190) (lf 1080976068271767580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761939) (lf 138554572243056) (lf 761939) (lf 761939)) (node (lf 8523800679) (lf 801722101290909716) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014166282391) (lf 16107462768) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287656606) (lf 9150503881753393463326) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 122606285078542) (lf 1990891) (lf 1990891)) (node (lf 1148555360443547838) (lf 1062952876890751036) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 7674692304856976687146) (lf 13221798021)) (node (lf 1053936882281627786) (lf 9150395792063801491480) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947140) (lf 8265042159511796252716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 10738532360) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080497675) (lf 3539327) (lf 130854635290686) (lf 2080497675)) (node (lf 1089971177395601554) (lf 810742494416699420) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609906966728) (lf 8265006136212335362102) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 8707908114877520871436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671562903) (lf 1008900885470511148) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542169) (lf 7379454321087469649950) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 9371864829330008408128) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 765702107344224292) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15101075617) (lf 1008911880586788928) (lf 15101075617) (lf 15101075617)) (node (lf 565315) (lf 7379508369780556333096) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 122608298491966) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 13959954512) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3473761) (lf 1071954575231483954) (lf 9740061028098481635332)) (node (lf 11611234445) (lf 136349643374616) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898132676) (lf 109963242962996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 8707745983091911983112) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171593) (lf 107214463729692) (lf 1171593) (lf 1171593)) (node (lf 64325255864357) (lf 1144013269854748700) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 9372080996614564446262) (lf 974919) (lf 974919)) (node (lf 1126035163149394098) (lf 6936723447322287325198) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 10330573028832560971784) (lf 1144013272338382900) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 68723839311901) (lf 8264952079822667284510) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353229) (lf 9298167929425630068808) (lf 16980353229) (lf 16980353229)) (node (lf 17114833147) (lf 1044926383753330726) (lf 17114833147) (lf 17114833147))) (node (node (lf 125906229469349) (lf 1080987063388209219) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369609413) (lf 131952670539816) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 1044957720237375526) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 7674647265562168016932) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 8707908128071660404772) (lf 1204359)) (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 99135754527523827993837576) (lf 9150593959243499175976) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404873) (lf 14966816828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 3482023) (lf 12751192120) (lf 2885804043)) (node (lf 7449600043) (lf 9150666008041444212760) (lf 7449600043) (lf 7449600043)) (node (lf 44535523156041) (lf 8265060178308352278580) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856897103) (lf 1062937482385784844) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013707411) (lf 819741998096760862) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1080969471201902620) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 138552156323916) (lf 5973286937) (lf 5973286937)) (node (lf 16712114405) (lf 936836693356052500) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478164998020038606868) (lf 13422362659) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 139648580960286) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 1004396184519131144) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 103364830920760) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 103365233573926) (lf 4630618117)) (node (lf 15637749927) (lf 9371702677753190219800) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9297978762848117375020) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 6936615357632695353352) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887797121271134789642) (lf 3375485) (lf 107764756545596) (lf 9887797121271134789642)) (node (lf 131954281644200) (lf 1080950779503951900) (lf 131954281644200) (lf 131954281644200)) (node (lf 132506252353743) (lf 105565330604086) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788341966) (lf 846753699786588172) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10268876933) (lf 864783498371137576) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 1080987063388209180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 139654889193596) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 846758097833099284) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191210140627843104910) (lf 16644595832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 9298167906335885885470) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 122605076414478) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 936853186835775550) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 103365502009386) (lf 2617319431)) (node (lf 33538124898341) (lf 7084369463003828371480) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939107644646129676) (lf 9150666019036560490540) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722712141) (lf 91268592222216) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301854223) (lf 819738699561877528) (lf 130855037943876) (lf 5301854223)) (node (lf 31339638579221) (lf 1008900880973791260) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832672917) (lf 9298059833138968330294) (lf 14832672917) (lf 14832672917)) (node (lf 16175194345) (lf 130851279847436) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282159251) (lf 1144021519279570988) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 8855193846986918133790) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 9298086860234290741312) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 936838893184614436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 352291) (lf 1080969471201927232) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 9297969753449839362088) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1826976) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 15839002732) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152083657170948) (lf 3162467) (lf 8781496953679609561138) (lf 9740205152083657170948)) (node (lf 130303739125925) (lf 7600923333064909127704) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 131953475846196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 129751499767816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1712271) (lf 548892) (lf 1712271) (lf 1712271)) (node (lf 64325524299797) (lf 1116992771199516700) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 123158187999296) (lf 1827033) (lf 1827033)) (node (lf 68727597867109) (lf 6936777490517815869454) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88520954912905) (lf 864791194952532022) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570745373) (lf 9371756724247253647390) (lf 68723570745373) (lf 68723570745373)) (node (lf 778271) (lf 9372081008709192351820) (lf 778271) (lf 778271)) (node (lf 17114816747) (lf 801734202898137130) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412490009117514285188) (lf 1144037463741677664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 7379562412976084877352) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1004406082405629994) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 846766893926121508) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 130852890460196) (lf 1335435)) (node (lf 31338833174537) (lf 7084261376612771282968) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 9372026945722454507560) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 14966833214) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403045515) (lf 3277173) (lf 15570108472) (lf 10403045515)) (node (lf 7449403407) (lf 9372062965723380514840) (lf 7449403407) (lf 7449403407)) (node (lf 62127843434569) (lf 8855364995867386429492) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735147) (lf 6272631652368769122316) (lf 8523735147) (lf 8523735147))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 918844280247222300) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 136353267253326) (lf 2040025) (lf 2040025)) (node (lf 139104664461493) (lf 10738630676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 9150449838557864919070) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 122606285062156) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 129753110380600) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 127554489745446) (lf 10000343173)) (node (lf 128104447385737) (lf 8264916047727113371672) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 112161729380396) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 765699906710355976) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758472331) (lf 3506557) (lf 114361826410556) (lf 13758472331)) (node (lf 92487031301390908245950482) (lf 11274616860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432137) (lf 123157516910646) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946257) (lf 8707709956493916209164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 11543085091) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 1117024657037197340) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007643) (lf 8855337980866691924032) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 7010609506107596963860) (lf 17114783975) (lf 17114783975))) (node (node (lf 106113677910169) (lf 16913031292) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223028284) (lf 9372026940224896368670) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 14966439950) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 936856485370658884) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 114360618450986) (lf 13355786375)) (node (lf 59927477723179) (lf 9297978751853001097240) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871693) (lf 7527091336166825705524) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 97865662087176) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706439) (lf 13087473688) (lf 130857453863016) (lf 13892706439)) (node (lf 64325524299827) (lf 12080021532) (lf 64325524299827) (lf 64325524299827)) (node (lf 120960776175764) (lf 9371864823832450269238) (lf 120960776175764) (lf 120960776175764)) (node (lf 16175177937) (lf 747685508603494414) (lf 16175177937) (lf 16175177937))) (node (node (lf 6715326495144419672198) (lf 13087703092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279021593) (lf 94568603549726) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369933) (lf 9298167925027583557696) (lf 8389369933) (lf 8389369933)) (node (lf 136905708339416) (lf 1098968479770247204) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1400995) (lf 1144019869408149568) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 8264961092519480180776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1004406082002976804) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 6936723459416915230756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261111943) (lf 3178857) (lf 129754318340146) (lf 110512261111943)) (node (lf 15906218149) (lf 9298023787849274884120) (lf 15906218149) (lf 15906218149)) (node (lf 100948774286038799349235726) (lf 7379562419573154644020) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 720657313635139596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1319053) (lf 109964249595932) (lf 1319053) (lf 1319053)) (node (lf 134702859460787) (lf 13422362652) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827015) (lf 139650862661696) (lf 1827015) (lf 1827015)) (node (lf 112434676557187077582389300) (lf 7231970431693979353102) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 972861642219094152) (lf 1008913531129298998) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472877) (lf 7527091324072197799966) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826975) (lf 9298240000213807661152) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347516) (lf 936842191719497770) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3691323431) (lf 756688302966538264) (lf 3691323431) (lf 3691323431)) (node (lf 15503843527) (lf 8855301938875533361192) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738633) (lf 1071979318270083114) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490077) (lf 11006312484) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p39357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157428991f902d6494e436925191561fba927c7370e6616e2926d0f723f5492e8e181a2a49322ec45c8782a48f1d941b79242a44f0e5c9135245906220e44628873100621c40d185350b0d490e1c991f323f946fe8df88c2a44f15d42ae9226a48315f41d381b50aa61eba909d2131005122624486b2a47f1ddc3ba85b8a47b011409e801d0195481e2b884a30b09202e4059207077d48ee070848ca47315ac270523787ca137291ac38d077d48ce258843b08e148c641883bea45f21cc438522d8ade48ae32086cf04f148a608b82c6a44f144c9058586a44b065c3f6c7f90fd946c60c381412362068a3f5c7eb02d5488e0ac83fd0a15476630f91d8a2c317a42e79160a44313ac2c3521fa0f2403416a9092a43b2204307521b8e161c642dc521986d23ed290bc6a30d4a16e290ac52d02f947862ba91e0a427231443452118afe0e8c0ad81b4a3c3161c43488c51006230c8f0520f8a5a475a8f7c57523dd478e2b191e2a3ef15e48fb520d831a03640d9520b877a4826438920790e620e2902c5290c521d7a901c8692403231446151ff8ade19e43cc51b586de46d28fec5750e620e4c3d151fb8aea1cc41cf87a2a3c70e648f151f98a26161a8fbc51f0aca16428fac7a323e7230c4628831077947c634d87a4a3df156c8da91e5117213a445d886b0b0d47b62bc91dea3d70fe421951e990b61e028f3c8bb117147962ba8765236a1e8c45c88bb118d478e2ba8765236a22e445d8805118e47860d184f30f45477e29291caa3bb17a43d651db8f02161c42dc85b1171476639a857d0c2a16e43bb86a30f59475e0a9817ca3ab1c5c88585b8a3a71bc43c047118e0e1c442dc51d190e6202a8e7c7390eb5473688481968ff322ec3fc51cb8ad216428e4c5090eb5471e4388873115d47161c8868123870ef48e0c803237f231441851bd82a646ee3a08330a3730e441a28f98a36f15f439a87aea36b1d943c051b3830e1a048d8c197235f200c8d6c8c50fed1a462bc8690a3571cd48d4c71b234f147c3ad51a5831a06d20f3c03b03cd468e2b583e509bd46861ae851902d9467e04d911e8beb17dc2fa850aa33b1934358519b8e821eba3b0c1dd0bee1d8208dc5af0b66046c16651998b66169c02e8210a32f01140655195915e1fce43987f2a327141c21651918b9e18ca8c7c5d10c6509e62e7868a84a3191c04d827904a146362f986b0a317028c2aa51898a52142a23cc5f30c9a11e410a51878c8e09328c0c1e1230146162ee8724a30717bc11b9142a303045c1829120a2ff1594270517d8e7245ee294862f0eb945e6050824ea27f0f3c89f51778aaa026422e80ca908f219c423445f88be11b42aa5175822e011409e51738bca183a8b8c63f0cd145be2f585b8a2db09bc128516b87fa009a8b4c09501710f861e783e0a2cf024c05851658a3a142a8b1c5d10c69458636786348ec3019410947598eb213ec3b0515f8c821a223ecc8b50fb145762b78796a2b70e9435851598b5e1ac23dbc7b70011455e2ed8688a2ab228c4435153913a22d44405151879e17241f1514f83b6012c18381fa8fcb1f9445187da88cf1474270445b88ce116c2aa481f9166207a3fac16d0f971f2c3fa514d8a9e11d23e1c703025a1e763e188a08f2b1e542a2879ca297019428551498bd218d28a3c5e90c6545161e783e30e06227e42287bf911a227a3dcc1110dca076441f88450f721efc40f87e7113e0afc380834b02550a1e0ed8047050e07ca8a1c0610421222e106820f002a169c12947c78f8e222a40bc8b3102d45060ed804f0bc207e289fc44d07c544f632186450aa944ee0ae8334a273076c2ef86e903f6003c16551378dd21c92898c22f03b644dc0fb859d0b3e44c289bc00b001a08442d3824ea26b191c127513382220af2410c7bf104120ae40f88b3105520761e9804f0bc20fca3f4c51f09c51f0e3e187e8886b22cc40e400783b2088418d8435000e0afa898c21108f30054127447388f2150c239512f887e11d2896c669017244ae44487dd90ce1f72894c7db224f228c421512583b6013c2f081f6a247221c408c8a31021194632880a504a1448637482cca23f193412746918aca146c2c7468d8d1a167c348478b8f160a0c344511d918a200a88dc5d90f25314e1a4835f14ad2f265e4860518a544666a08a85069e324288bc7290ea62eee1e08ba5915222ac41a463b8c762d3c5d3860317492d66456884d912e21325abc5790a4613242c7463b8c762d643008b568c7718143038bba8c7318ec2ce8638a22b15e428d850aa20715e42928590884b15ec881441f884a107c28551139b4e142a888c64f049d443e87a81bb221b063401344358bca0812217c43509f210ba885c64b0c921552309c52b02fd184629581808b2f184c2cb8610a2131fe442dc8bb10d51f263e4885aa20f04e40bf44ed89e613b43d151058af60fe421d84ad0919440e1fc8490a20310ec23750ff8dda0b3235bc64d04a51ad635b85a70d691fae40188c50fd543f63a083b0a1f714b40c050f98f4643de40588731199060e3a185b882f3060c27e8178a1eb05540c581baa1e7174431850f18cde19fc2dc50ef960a0dac62146818aee061c87546718ce21a042dc50ed8a320d2c3a850eb872243a60a581a2813b144c2c14099813202742aa50e7822e0b2a872c1d303cd) (ReplayFast.packedGroup 6 0x212e455884aa6d7494c0b3483d907a131c3b787350afa1eb435286a312822514388875aa6d316e438887330ead4ace33a937e907b4acc2638c3b178e18a49ad8383107a309c1a69092a697145c0b653298fde22ac41a83bca56730ec26392b3178e4ca49a54a3b86820d6498b936314754ca62b88a3d187a0d64036926710da22ac3f7816724d3047c93452b3898e30ec5e392b31886477e2bc81cb23bd4ace2ae8571189630f4287858710e221cc41c92f306820d346199363184d20f64a2894106c60d9c9758c26898f30ec5e384c7107a4acc291932918854ace5e38c3b098e20f43b7851b187a4da4621483d8a3a4aca400c83d10014ace9b3851b1885131e61d8bc725664dac2638c4326ea4ca6623876f2652466c9bd5375898e310c2b8934926ea311a9c1c3630f2d4e062b49286a6ef4d140b652b398762f1c9b5937725664e042638c42a7034ca4623537f8cd616e2994c5710ede4a2c43488c510060d6c2be8b5f0d0230cc3a093290f5d4ace9598c4318764dac9bb876f23362f1c9bd8c46a6fb053c0de808902f54dee2b8835b251621c4439883918664de61c783c0a6ef2f1c9bb84c78ad2131a9bbcc4718860d6c2b89375a51621c4439883925e6312a9b9c1cb23954dc6387871f242d4dae5e38c3b26d64d2e62185790ad24d2a9b7c753114a230e462857511861e8a9b6c57923954dae9b3876f187a4da6287857d0ae2311c1ad928b0c0e21a443888c510e6200c457875326ae1c9c2798c330f5e466c1c68b5f030e068a9b3cc3d0a1e15c46238c4b06b64a2c303872926cb471c3a953638e724d8638a875aa6bf14b43ad51f18aea47c28f0d1e109d613a487c535d8e721d7a9adc7150eb14a1e2bc81c5250d4d662be86a90f5a1ec43a083aaa47715fc1fc84b524754d5e1a493558e561d4a9a9c52125dd466e2bf83a923354d462bf86a901c21eb42829276a69f031401343eb89ba48dc1f5868aa69b15e49a5c4cd0b194d261ad835914814ade2bb92b6a68f15dc1e08831106a231445588031152068c9a2c4f30ea54d0e1b383c3032e4d063fc8832904f201c455882725c53146301860718a14cfe1fb8418a67b072c5ab533b823e4ce628f9268a45b48b43ca533786820f0299ac1db06214cce3af85ed0a154cc639a875aa65f151c3cd532186224c84189482390461f0600488670f814cb62ae818724c715dc93152ef8e424bba88fc1df223d4a7e2b6929ea65744942175329871a4b82993c4db085d4c9608f8196a1d315dc1cf90e8a64708ac7295321809607da947c577251d4c7e283817a8fe3106442687f0a63b14641cb9116a60b1d4c34c930511594c6e31c8fd4a62f0d641a68a3890ab231442a51358aea1ca498b416f83be44d20b3c16f09d6059a98cc39d25c54ace2b4857903824aca98bc69b0d961e9c900888ea62b209441853138a7e14cc0cb531182d64c3e9288834a61b13ac2748328a61720ec1e153098ae24a2c90492c4a60f21c4439883907854c163659303912e22528e4c4fd23914c062b786790f254bfe39b86150ead4bf628587570c52101297dc14524a94be62b78792a5c315c497052f787d61372233c56d0e42119a97ac87110e620e4979c39707814bae38a879525d61d6a934c71324d14bc61cb92eca5df15b494252e7829e15fc0de81b3030205f406c92e6a5db4a8493352eb8cea19ac92752e98ade1e62973c12f25554b961ad83c0a5c707fc19444b389661092970d2a125150c9e0a28327044605b296fc56f0f354b760a08395249715dc92552db8e521d941cb91f491731d44197c32f11714b668f388328fdb158c093926f0fda05aa87cc57521f14b0628c92c0a3eb15d48fa52d78eca4b4a96ac13b0266009a969c3750df2476a968c60108314b3e283850506614b362b6879aa59710ec2aa52c98e1a16e2963c43b0cf211d2962c35125870d9c1de52898ae2156c3b29288a58305ac8ca8750865f22ec453432d865a142419752bf8ffe21cc45f50f9a1f2068a95ec741252d4aee0a992b98a4205f294bc57d252d4ade0d191c1a3820f0295ac5792567149c2c852b1a37e0efa957c0890c214ab62bc9286a557020403c8026a3cb1ca48f251db8ae214442ad91da904b231441252a9a4022292953c3f710c3231443084f4a54b1cec951c73f0b714a8690483c0a3f714fc8fd529f8a421382263c579098e148c2c6529d85b63d4a41dc83d10754a6e4658859912e216294cc679098a11d294bc76f0f5d4a56390856d0f2d4a4e1c783bca523061c2bb9290a49b15dc1cf924ca52315742c38869118a200c947c39b21d14a3637c8750a51714442ae8586a5131e8c9018586a50f13342c9528582721382941c515250318043a9527f8aea0e848f845838a1e12a42c1527d81c2441293dc5ef0c6949e604c8026a4ef12ec248527589de1062939c56709821632938c61f24da16e2937c12706ea065a92ec5750e624972936c66b0ee61e4a935c5d503e946b60cb91ad118546962bf83a3242246940c58026a49b1d9492690e8a4d315b427052678aba47e2910c83110722314439880310e248840d15265873215d434d83bf1062231440188c3034613cc3d35263a3f2050443a81a3101b20f440652619f2e3ecc1778f54a4bf159c261858ea4bb0e743d1525b8aa61e5a92cc2f51fe9495e4558826a4ab)) (q (ReplayFast.packedGroup 6 0x48860ab8026909f21544274327868e0c9a8eac70923a9478e290938c90e314b443851b5a6a24d628d2c15b234946c62b89254a30f15c4922516d8aee46c28a2c571244144fe2e491448f730b643dc510f8afe443a899c52b25d9441e398931898a70dbc8f148bb8ac649ba45ac2f7272122ce2bd927683cf17340f348ab8ac646d2454c5712515228e2bf9222913b07748c3488b83be222a44bc1df230d22360ef916c910b171489f447983be11e23c5c6430f1521f61ad8c5290f70764899424d83ba0932439c521220d06962bb81a48b1715c42c542bf83b20afa160c1d905810af60ec82bc848f075c12343df879e0f7a1f1c3cf07c511fe2b9847e8b1315c42c447a38aea1e8a0d4c577035106862bb81a0834f15dc0d347a58aea1e923d0c5750f4112162b98484890715cc241447d8ae611f2240c573090107a60e981e88f8b21cc3e247ff90e61ffa3ddc8a30f751f4645187d090c722d44314879916a2272420c8b510811f8e45a87e2901f22d44074853912e214a27ac8ab09e9206e455881a90cf22ac454485191762142417c82f1109212641788488fa7219c3e947e7911a1f9a43bc8b310ed1ede45987b68b3721ec2cd487790ee166a432c87d0b35218e43c859a89eb218c27a47c590ca13d2004c7c500111ef63de80088f771eec00442058bca07560ea82048b0715c42c153c18296068e2bb81a2a77f144c2c2c5710b094ef69db85af04964eee00e82cca46f14742b59236a773053c0da47a78aea1e9a876c72b21d943ae2bb90eaa5ef15b497b51dd8afa477292fc57924bd4d76296935ca6fb14ac9be522983c248a28e5c57d2395454601c9150a2f3077c8bc514383ba450a8cfc1df233d44860f09120a2730c0c89c511183be444287fc1e121fd1ade0ef86b683f7076c0fd41f983b607e20fac1db03e907de0ed81f683e7076c0f9421383ba084a10ac1dd0429092e0ef824a8b2715e42c945918af216422c7c5790b1d16362bc858c84230774108420f83ba083a106c1dd04190fce1e983f2891b15ec24645958af21652202c3d50809094e0ef8252a76f077c126424f83be093a247c57b091d122e2bd848a892315ec24844938af6124a3dac57d0f691eb62be87ac8f6315f43d842cd83c20b32167c1e1059d0b2e0f082ca858f078416342c983c20b22873c1e121cd4ed60a990fa837315fc0dc41b38afe06ca0dac57f036906de2bf81b68f5f15f43d747b38afa1eca8dbc76f236d4ece1d292bc84a3077c128518383ba460a328c1df0ca144c61359130a1eb15fc87a53b1829a05ea9d7c5fb0eb149c63ad875925fe1ccc93853ad8eee1dd435291d924361d620ddc57f03754eae1fd850aa753129c32e90daa74f0fe425a8432a74b051404ec5130ae205b4929809c8feb1fd443a53a38a524e863148756a73f156c3f7539d828a0ca297bc71d25ed477639f91dca7371c743869216a7331dbc8cd53978cd64a929cac57b07f2142a9c9c39d25114e4617882f91fed4e3e0ff8f68a71b05f40c08131255548362bf920ca5f7056c19851558ae20d1c97d4843a2aa210a9c5c187249949ce2bc92728d8b1a4c36253498baa18d28fcc15302fd21c639a875b0ebe1c2c8ec47ef8ae247e4438886d10e622ac45787ef2691499e2b89266a6ef0f6437884dca6e7036406e8026a69314641af806d0c0e4dda98ec09f031d2316217842d0ba217b43194803918a200c94745878ae2161a977c187251d4bb6265808902f6141c21951958a320d7c036860702da46543a952a38e521d942b183750df222e43c05269914e1d3251dc1392575131e97684c7147614946214a3ba5de1dbc26391b70afa0e34976931d18762f1c51d8a3d188649a42b4858d25460ee441a88ab0fde4e2a951c36306ce1e5c38a8c26898f4bb498e92ef098e30ec9518bc6a5e315dc0a081a2a5474d243b7857d188e311451e8c430c0614642b492a3112a125428d858ca54725144a0876f0afa0f0c1e0836306ce0e343cb8799184e1ebc3d8870f0e3e190495148958afa20d441b88ab112e22a444a87530d961c9c34987aca5db4c74977876f098e30ec5e392f1236e0e3451e83590ae24bb451e531da5de131c61d93730a5a149c98e8c42a7132e941dd537b89521b2a935c1db24d54dce97793730e6a1c4c9af53739876131c977931d0afa4dcc621531d978e4bc6978835b188d4bc62b8876f0afa311c62285112516180c43892e110e60e3441c88af11320f0c3a9875506c61c9c378937b0d261ed2977c4c718762f1c977931d0a3e30ec9778bc7098e4bc498e8c4b147a310c1ac85790ad216349c483c3106a22ac3f792692717059c03684c918794e261b18367184e1c549b1879718661d8c1c991fd270f46fc1e052f18ae2312c51e835925e14e1608f84e0a63b4d246238c45189628f4301931ca5df4bbc9c2852718854e169778c430af24dca9b3c11f02f94bd63038752a5df30ec5e392ef0a5a14ac9b352ef98762f1c97a834d25de309a9bfc7730ee216e29bdc6cb0d8e129c32a92df187d4dd6258846ea5eb30ec2638bc725ea4dd4623855d0ae231149778c2706ce0f0c41c887310e2162425387130ada48dc61f53758ae21444945887110e622bc6228c4b0c061ca43a952f59876131c2ae8571188a312c61e92f50b0520f62a385530f35131e41e851f098d) (q (ReplayFast.packedGroup 6 0x164aabac5af0d1555ce8e88828aae31ddc3da556f90221f6aab6c6630f0555ae31684cb085d55a6089815eaacf012cab2c5df03f5558eaaf956187422de2aafc39b073a2e5a3f5c1410fd64bc2aaec73114b955362998586a4071e9c9018584aa8b17b42f5850aaa331744a8c5259aa8a553492c9078aa9b0b7c171900caa8b4084aa290caaa935524aa6554b8e6254aea958584aa93552416f954aaab7176c14581fa876b15fc2be83b4aab305140b5554d9f6655347c955578ea255568e38584aaa71ca43958a60aaa3146443392510ea613cc0b5554f801a093aaa6c2db1ebd552e17a8f50aa933e2c1718f54aa8f14d429990f8aa8b0b6c84152c1828a4b02aa1c4fd036955062078fc4aa7f1444a63553d8722052ca9dd187077954e62ae88a9221252b2a9bc1530c2154d609391b0aa671ebc3d8873b272e485ca98c71f0f29543e093950eaa5f19e488054038d52500aa96c739240954ae4618868aa5318543ac55278ade19e42375525a8fe120aa91c5290c5210aa9d6c7350f5e4eb43d953f387424fcaa90d0e923a223341cf873127e1547e8f38780aa3b049c1ab91b0aa37049c19e91b08013212400455198b9e1e52a8bc80310d1455e3239156aa2b0e8462555138bde05741085511830e4a3c88e886924cd541ea838794aa1f0cf40b5550d8136093aa85d43f10d15426257848eaa0f1b743ac55058876537c245550387ae1552a80c0d7034153fe354848aa9fb43dc3d353938e624e4aa7dc5fb0d9553e62f4923ea4bb1d9492e54f78f5e1ecc998875f0eee1dd42f485d10b7153d691f87aca3f723248fd54f3808e07eaa78c7290ea1189e30e86270b7153be32085b8a9db480493f54eb8eee1acaa74c35f0c061d52a73c62f0ebd53961d2923f0f5d538e0fb800b042153864248814a9bf1ab435585b8a9bb138426e8793026e536e2ec83f2901b1eb43d78693071a203424154d98c021454394857508720fdc34c847d10ae216442e88cb0a721e82874c18721d1535e1c681b8a9ab061c0d1484f880a142a22ac84f08a9217642584f5083204fca5d480d90ba20340d254d38f8a22baa68d11d0349533e2e890f3299b16a439254cb887e11da458c80d11615326a5694c7a212161aa62d22f0b0d1b9e3738724a98719e433a83f2a9830cfc3a854bf90ce1d42a5ec505086552ee0348180a973042c24754b782a60602a5ad20d23c552ce878937f0f2552c643594098ff2479ca0453e18ad648e426f86f107b24f82a57c53b08a952b60c38196a9571aa43d653978cea4e5aa54c50902f9529e2a88474a94b18ac9ad54a387ee4f5aa50c52d293f18ac3af549d81be009aa4dc061042952663039356a20312bc880460b90fe182a067c0cf0f6d525e9098584a92b021c0bc54938ede524639a87aca91f021c0c0548d830a06eaa45c4f90a0e05faa44c7312815521e31285b8a90b04fc0d054838a5a05fa9ffc3f727fd52062848180a8ff2164437547d829e0602a3dc49927ad51e6365838d0d261ed2a3bc6410d154d6628d9358a8eb14142495473875206d2a38d39b0dc551be02483f2a8db15d40a287310f8a23343d0546b88fa4a6c3d054698a1206d2a33c62b0eb150ce0ad874108370ea419844158a2e1bc427283d9083650cc20a54658a9e11daa31c74107521ed2a30c8530ff9517e317862507e551463b2872928a1517600b813ca8b71ebc3d6838d0d26069c2408859101151669bf8554a8af1d943d0545586ae05aca29c4f30ea1514634c87a0a89f010c01e847288a315843fc8851032a14f4228544d887a16e2a25c8552402511aa24d0f1087a11ba377c73d058a1bbaa23c47d288b14ec3d054438a7e1e8aa20c3ed085950fe88e920123f747ec874543d8a320d5c951543b8eca50e639487a0a86f007409e54358142447aa19c4f10e9605b2a18c51f26721c4c08f84dd02d20f642788414a85f1ca43d153858de24e129aac34b26a950b61fc848ca8574bfc9bf8796a85310fc2385427828a0d2c0b654258e524a22a11c3f708fd50862eb8688a83f10f42aa522182ba4882a0ec5250b19506e1d0932ca83305040c381a0a82f1d943be54158aba161c0c3941390d244740d05411811614a431793a68f931f2444c540f822a06caa06c155004d502e3b287a2a8134c4c3c054078a26162a9e9c5290c5e4f4c21854058bba0fcaa01c43b0915500634980cd07ee120a9ffc69d09054ff62928594a7f710e423f411d82aa04723f8c7f102d94fe61c681baa7ef139440e8314a7eb1dbc3d848658ec61e5a3e0c7c110c94fce97891d1119a4fc634d87a6a7df1d043d753ed8a461632204c40910c14fae2e983f2a277081c89d53e9a59e10b29f0d3e10e994f9e2b2851b0b194f7643393dd27be0f6437884e4a7cb013c2f081faa7c7471c2c553e189de104a9efc6010ea94f7642588670c02104c2778752a7b71dbc3d653d9a7361eb29ebc43908f94f563fc88baa77f15749df53d38a0a1d729e8c85508f94f3e26e84e102760fca9e6c53b0f054f2e02683f2a79310ec24653c78d360e743d353a587ca4e929e2c5670b194f0e34c847ca74b18bc217527f8eca49fa9c8c8130fba02ea9c6c7390eb94d662b28590a6330d1c9d252ed8de21df2945c03f0086137a93bc15d00be142a937c3ef09b949563789245823e138a911c04b09c5) (ReplayFast.packedGroup 6 0x6c2dc567d8eca4782b3dc39f171159e61d88330acef10d4123c63f012a091ab3ac2352ce70174b38c5f3042159be2be857f2cdb0e5cb35c395172d597602b81d49b4759746d156698bc618326dfce01053236fab33c57d0afe0ec2b31cb4b2cc62fd2b32c57b0afa1b4c35a55638afa15fcab146738ce616e2b2ec57b0afa1934b2e5663873e2f6ab30c1870aba0652b16c71b2c59597e2bf8b4aacbb17cc35c565b888e301a40cc82f103159662f99142acaf14b43af500b85d20bb4805432387422d7a190c32309e60c82894c03707be44a40595655805e4392b29c06500c21232b28c64704e245e2891c5c72c9e448c33344898c8217cc3688488ac9f00d4872506d8ada15527f6c07110921f52797d06d1e5e0bcc7f6506d85ba0b6c7914ff9824e0d4c8d84fef8a4e072c92f4f398d421e92798c3f7093a11fa165c6e905953c9e7938f391ff20b848364f279e4e3cc41768fee9e4f0b5416b8f26ac9b1904343564b9e3e3d841768fa4ac93147c2b6871309b9591e35383ff091519de2b5843b095e19dc1f7846ea8b315bca2c562d8a5a04e491c962d09c559162e785d70ead590e287849d0b09590608a809f004d58fe287858aa897143c1fb849d0d42162ca258868ac7b0184af0563b89ce13c42c29213034558e60ad83a3038606e2b1bc8cb119a2164917847d09ce1612b1ac521010204dc0bd5633a416161ab18c50f095254aab17c6250eb958b639c81530eba05fcb15c0430ba6109c1f94c098c061804604427584ea011c06556299212180447f5627867a338a954c72925515896981886eac3317642ee8794ac0b2c8c3018ac298a32b1c3008ac297a72f4c3008bce97932f1c6288bc918ad414e8298feb1d66098c82b5053a0a6097412b8ea8a0a758648064ea39d46400c12c8eba9d47097412b8ea29fd3413c75682631fcd3ac618a8eab822e0b3a750ceb11d7e3aac12d8ea09d7f0984b024eb19d7e401c12c90529d4f3a9c12e82631fd13a9e75882571d4d588e13090baac4303ac081848cac3f14442539556ac3b25cc4ba92a4ac371b3c8c855ff8042004c06555f98bb657e40fb55fd8bb607da799c56d1e654c760df81b4a52f0d24b044f3385524a5c3b787b11e661e6432084fb1fe657fc39f85050afa1b4c34586b3096210ec2aa848d2bfa4c72b0ccec104b2415ab0bc1cd26d958562ef81f4ac275464319560b9d0e095c741560584ce3f9288dc04703e53cce1e58f329fe715b438e911b09b93cce1578f332c163fcc1bf837d0ede1ec49d9960f18b2581414395fb2c1b3a747eb82611f0d58165ed81e506aa3ffaae9c2d51ec13cce7f995d3252e13ec1be850927665834b09909706363cccb029038ac270c647d2560daba64a5c39f93b32c195556aaa8752ac1b083cb08903906365832b08c31f063240b2b07c64d276d583684b831f2059582e7f9837f06fa4ecc6138c33067e3e92b04c5110c06581e9b28586ac0b08d40c04ff3a36e0df49d9876f0f624a5c2848ff318f2330c0dc819d2c020abc5f85601867607fc7b34ff3a76646dc1be95d3252e13ec9b68d27172658041b18b932c0a3e647f98a5d18ce2bdc16b855d22d93fce7cc8ff305ae31e2b02cb932c070e6c661560186c6142427d817d023e3fcc6615071847607ca7f9cb09100715740c394ad10061fda799cf3306ae0d2c62c4f33948e0cfc52a4f21a0e23ccc7f982f11e413cce17782ed1e6541c68388f2f05f23fb2ae9d3b306fa574c7ca55ff8046009495255fd81c21acaafdc5db03e957e600880132549526e2b080af033506762f9949a8327064c29a819caabb1e7caa9955cabef29bc37c8a70abeb14442c355f38ada19d438e8792abe312042988584abdf15642c255ed874e4dcaaf5c559094e1612903c559240d57a63789236abcf012c27255e58096013c26f55e38c62167c35955e1842a1cfc2f987b4abab0f94ab5554782961cac288839f2a8e542ea858586ab7f1e64adf8796a7c7219c92895d4a583144425493e32501468e28e923723461bc408f92c0abbf4c0c36455dd8a6e11f2aedc55b0b09576628c816aabab1464aea90eca88f1a641fb9446abaf14ec23e55d5a70a05aa960c72b2581573e26e95cf09c1574e16486ed0dd61ebaae8c4e109ba045cae7c04d027953f61cf94fd21d15736265862d08654aa63a892a90f41572e2838159091a57262208026ab8f124424785070aa206eaae2c51d2345570e022804909bd4dcead49372ab8350340d955bf8ede4e5c9ec5373a6e64436ad481b9036e0564886555b808e556aadec5130b0d56ee2a7846eab73028435b55b7a23a4bbaadac4fd0a0e10c2ad9c4bf085d56c687691c724cd56be20080df091956b6045842caad7022cab555ab8e624a22ad4c18b02aa06d2ad3c86d0b0d5696a7083de823b062c08e432f8ea20cbc3c255a3828254d2ad0c56f0d0a1e62acfc60d2b3b01c4acdc7d3110556660a29534ab2f062c2aa5595828a46c2ac9c4992b2310e4240558f8a9e1ec2a06c15928194f0e252843907ee4f0aabbc5672aed4a9e0a592a6ab1b51a42c8958b89f613f492054d3a9a61d4aac4c523099210caa34c5470a8a0e9ca349587874e1ebaac2c4fb0f5d560e2b992a6ab03148c2648594aaff12e4359557d8c023f52abdc18725e155e643387528d8b195436255778986)))) (q (q (ReplayFast.packedGroup 6 0x525203ac8210b35000603a800100ed0f6e252865b07b6113a3a7c74f09d21d5294dc7290d321e9c94d9590ad83054ca47492b862a0c3c37482ce925324a44958026ad7f12d4a1656bd89c236a437883d90eaa2d6420956bb8aea48044308539285d5ae625c858f09f213f424696998aa206cab47c1dd2d31448e1339122ac3b1d04b0e567b8aba542a94bc72b252d543e0a2950ea9d31464a7452818a1e4a029efc50f27bd36de3238db6aac30e4cb3d4c1398265a3a9e3c731278d3afe1348ebea0170bc4805555faac21e7caaf53558a324d52a13c519284d52b62ae94ac98a7061c62955158afa5452b5bc37d29c55ad63b291fcac3717a4b0d531d829e4c7213ac09b04e941c60209070ad3f028412554738a4a4cc20f3c15b28e5074e0e981e6913b09c444e567f84e2225a442c037110936a628d8da8ac2f149cb0b558d838e5632ab3c30d2acd50762b4941ca5ef147497b567d868a4712b39c6992bae1e92b32c76507324782b2fc80b03495726248848f08025722b0fc583095221bc98186cc8e7f07349ac473b8e7e1cec91f92170f6155a624e83f708f910860a9808d10e5017e02f84210809549e0de814f03024834955552388723cc2a8ac3d50a5a1cd4285504987a60f542d585a30a3a4122a71c7150f29521e27d8332a39716ac2d186371bfa18ca8cfc0870c69423e8f3877ca0ef146c2b284dca0df0f4c1eb8567098611ba291c3d307aa16ac2d1852309924126215842d2013022c319494d929a255c34c89529ff71cd4b2b4ff1897e37627f4c3d30b6a168c29084df09ba04e43924eb78eca26fa751cf211e760b547944e258d62124a70ec23b03ed384e2a987989c1f1cac19f8dff8ab2587a6fec4cb1bb137ee1e983d50a5610c26fcd5b50c2137de7518fe89beb1e8c6f9c4f3034537c62628dda9bcf078c75082651d4d37762be83d51b7b1d046de4ddb87a60f5ca934dd987a60f54044852b0859374e25d8dd187ae0f54a7f4dcf8cf60e043ca4dcd87a60f54a914dc9847a5ac26e3c51f09bd371629683d50e7236f60a9850a9b73056c19a4db784e21a2a6dac52d266136ce6d98db51ff60b6c8474db585aa0b4c8044db39fe241bc17390769b63096c13390491d6e223604d888c9b5f0d74aec4dab81b611042464643ac9a1a1c32187ac9b53159426f4da7aad2044c005813c9b43186ca434d9f8bd219242dc47858a4a1cd4a7b477f8efe14cc3c24d978cbe1b2262ac52723952d862bd85790afe2d8406b8c549b27061cb3e4b658b12484c0d246b98a6614fc931429b9b8e15ec2be829b1b260e34b3795632d3e367c35c82b10d6a36d235ccdc71b260a6c1c6966f2ac65a7c6cf81dd0a02140c19882c516ca597c35c8d91052a37d46ed82251bee089c6cb8dfb233259fa35ccd9305360e346e3966f2ac65a7c6cf86b91b69367e07782af2cbe367c8a191830b3a07dc6ca4d9f8af615fc005800d01c9364e14d8dab1b42369cb3383c91b2603ac6d74d939b26367c12e8dcc9b27371c6d78dc901de364c1578bc70456087c6e891831b89369e6dc80f31b9d36866d0829b1b8e36a46d382991b5737e46db96669b53368414d96651bb9369e6ff8e150522097412b825f1be236ac6f38e25045e57f26d0c29b1bde371c61d8da11c520a647004da38bde08bc2ea94e29b4315ec2be86b505621b5c5e38da31b420a446fa82211bf5368e6ec96731b2936866f986b98af615f42f982110d72002cb5a429b9b8e225c14d4d9d9b56098c6f3429d847a07da14dce171c4e0a746d08b651b8e09a4132829a853b36845b28da71b8e15ec2bf80a122f20394075859f055e002c0fb8d9885370a6c6d88d9d2262467c6d9829d1b790a6e150829b1b52467c6d14da99bce44c46f84da19b42387a5b2cdc70afa15fc6d4832316c936a66e3857d2a29369e6eb8dc71bde30ec6d080ff2cde4edc6d38e0f0c8e09a470e4da584964edc00696b49b4315f42bf8dd707920ec26cccd991b4a36841328da89b8737346e982651b8537de6fe8df704b6384a6fec25704ca37f2b42c3c1237e1e9a705d187078137be1db857d0afe0ec4b424deb83be093c2d880269bc700440654ddd9c2e380412f8e269bb337746ec8de3043237ba6ecc221044e37626eecdeb1c1608746ee55fd808e57f2b5ac59f03ed5ace04d824aad631754b57c04703ed5a861cc8a72a227444c6f0405d80ba0432889c4ff0a02140c27b96a122255ab62f7820ead571b9416056a9802a093ab3fc5ef0b9e59fab52c5d52d495a9e3ec80b4ad4b08fc6efc04103ed36666ef826704c6384a6cacd951bba36641148e0aad471f4c4094de58b4e1a2a6efcddf04d23792b50c2671c39084e02e8212aac715f42bf955f2ac6331a6e3c2a92cce0aa4b378e1e9b7717cc1074db78792371a6c8c2171b6e36c411382251b765a4c6c8569f8a02140c19a569d80c20832b37d66f0afa15fc5c4969b874233fa6cdc63d0ccd36566ca822b044a378a6cacd9b044e3652b4cc5ef2cfd5a5e02e8210ad2b0174106569380ba5a462f78210982715ec2be8c12ad1f15ec2be8c1f0d423042609c69d18255a3602a8070acbf15f4b2f968b87422fd26dad68b1b6a0a846ff568b852e0a546de56898dca1bfab43c39907262de2b42d66f1c3d304e34d8c12ad0755bc05856818aba143ca85567f8422) (q (ReplayFast.packedGroup 6 0x20ecbf2c39507815f8e9ac8b04a5bb4b74bef57e18e460fbc27257df940e5f7c1b785112f5a21d441d979cafbf4d6453557dd887612c423a57db823e5542beccfdb2faf3f543a58fa4afab14441a283910296382abe9cfa506ba29aabe8ca3b2ea55f3e32f877eab870d747d2528b87da4a2cae195e500a1202e40581a2af9b14143d654a3892e528abe5c39501ae597abe4c833077d5ebe28883990e52050432d86b910d25ebc87c57c78a225eb2be2c6070e9d56ce1f280892b655f0e24f86caaf830f9428e916b00fa10b2bdfc3e5085d4e269c4874eaf7348dc1f28089097e2312ba9d7b92ea631eabdec11f2a715eee8a283beaf735d4c9ac8c750a225eb443a883b072a0efcbdbc36f15bd4d9e0c3836f0346065c09f9366aea75b5cba98d29072a4c2458557b18e56052cbd857b586ce59f2bd8c325105248bc8e897b0af675d6c45288af223a48bcbd8d0eb2f5f14d42c346e78a9e151491b83e50dce175c23757ad8ab6161abd5c55b2f531444aab57a786ce2c2abd2d4d110615d4eb6b97532aee345abd1c395256d5b5e1ca83690df20d441de883510ce514cb6b85352495514e2759452aebb5d749255753aea631ecba98adf06de5e861db979eaaf313ccabc579f870a3ed2ba9d79f2ea62c2abcfd3592ea65af4694518589be46142705795868a5e52bcec395077d5e6e06b9522aed30e540d2444f8abe1e0c29d844e8ff714542b2851b26ee1feaba9c3952ea55c2ea66970b0d655d4e1b486f906a25d4c1de975d906a13acbae56bd872a4c223fdd6bd0ff64c92a5fc6010a2a219c9bb84ef25054b1608f817a8df7061c1ca81a28de715840c3836706a21ca41cc94bf2ed24b148fa86f30df6051c0a48831106620d43b692010ff2219c3d3819703321d4c2f1812901561f0296ec18706de0d7496e5799868a0d441ae8a44af2f0d141ae8a5eaf2b0e441e053fb89324feabc9c511068a54f2bb8c3552ee15e4621c859aaf1f0e7c65b578d991a0cfc66a578b991a0d54602578998fe0d545fb578799920d245fb557582a255d2bc2c14b2d954eae3a193aaaf074d4c6545781a51605fabbfc0d708fd5df61d587aeaef7105c0348178a97f0e6439496cd077a13aca5f8834aef3023430957778e3e1c3c2dc44b7896e4f9abbac5d90f355dce06b880caee3180c3a74bbb97761d42baec86728a5115ebae8456aedf18049aa517f8a3645fabb6c4ef27ad45ae1ea916aaed7229494157698e525b32bb3c7d90f9d5d9642b974aa6ef219c425875526ee104a32cc6590f815b56b6a88a6aec7537c3d65761a42e1eb2bafc7410f595d761ec86f120ed5d6e39583450ea118c62e78630aeb30e641c88ce6aeaf1bc4a745755877a492c924c8330a7e492206fc0df004d5d4e2af96d6aea31cac28c8831106a20944339251064a43b4172816aae9f12d4212574d8c021294365574b8936035cb6840dfa442081c03d80df0802019aba4c4db0f355d1e0458432ae8b33dc1cc8d2aae871aa416057418b4a16de2db8724ae7f0e5467b54cd8b3a5332834d09105e63ff2797cf2f1fee41a41708f36ae7b168c2da8724ae77168c2d58632ae231674b8857398b5616d43a296c4ae6f168c2d586309c4b16ac1ea85b107ae3892b9ad69703015cce19a832d0e7a0b32b98c6031fa95cbe02581f88d9b1984366572d80965beab95c1eb06293ac67588310ae53045c16657278b4a16cc34557258c723e72b91c20d041e018c2fa5721914a5c7e90093c6814b0294129557587fa459222cc5a12ae9114e229853108b15c76695839f197d4fde39093f6ae371aec3018bd2a7d7108c9f55719ae32294c1a58c6aae330d5c19f8a60ae2f0d7c51c57158bb607e2b89c4a51a095c462d38686ae1f1ca40a09194ae1b13ec27e8330ade313f427d8333263e5bc2b85c59f0b5e1c92b84c3a527dd5c1eb838f9ead5f177c13e96aeae0f3c6c0b28e4aae0b09fc3465703865a0cd40ab82ccae031d043d956ff8872126435096370f4d5bf637c96e6abdf1264af756fb8bb607eaa4ec0db29395b7639483a12db95be62ef81f88bcf0e8469542c18976123a03ac32506520b042f38074a3f7201c8fd56f786961cac433925721da0c9437882b906255bd62bd83f922c95bce3949194ade3081c01356ef87f617e2b76d0bf20be097c86d56eb871a3ccab74c4991aa55b9e288858710da219c9289454adcb03840db56e38342033424956e18eca54aab6fc3f91b55530639594c0ac9b177c3925571ac9a55c434353f789c214749fb430f83b60c3a1f5c51d07d55b7635c87a2adb7177c3cd56d98722331ab43d687172d5b5e1b483bd249620cc29f96d5a3ce5b4e1b486f90f014b661dd92d90efd1f2634e96d10f921b22b42c7290d360e5cb4256d18d3a5642b67d2d9077d445e1cc96cb09d6445a32dd11d2402196ab66c399249614fc8fa54af8a6652bab65c72907320f0495b88310a7e230ab64c6f910c719743bf465b873250bc29f92f08caf196c32b8862ad8f1cac3948cd4ad8b0f5428556058cc21b22628d6050c0e31429d8c52102624ec2b61d1910b9e3792a54d0992142113475c548789f652a29e8d5fb03ea177c3c9531f83c20774199530582a6521c0c051cb89f24c7a6fdc3fd00cd208604491cb1bf5166e34c859b0d96139c9e8888e8b371ca498240778272) (ReplayFast.packedGroup 6 0x1c8491b8a0ca67f480488e8a73073250bc29f81a2a59b537c3da52bd872a382a940c36b07851d5639092cc8df715b49fb469787320f0234acd05065e2bfc4548869223a1a045328cb92f5e4cb4686838d25790f763b7930087b7050437d40d5a94611fc26884d307b6104c34b869501a203541ee432f865e606a2dbc55d030e02240bd811f032e0dc4bf844ff83223a72197d81f267e3fbc57c87470aee15ac2db84ff0eaa158c94094030a2a5214a678c85199e356c37c8375067e052c39594c10c020cbc45386550cbe479c61d8781018e14e4a6983f72fba3542a67c51515f21d1cbd6886d10ce5cc47ed94cf1faa180464394c119a15cc6bd68869223a061c37c9804a90b2be403b97fea807332469e91330a2201dcbd68c7f10da1be4951c86729814a063a3933f09fe16dc2908af92d825ffc899c7470c7234fcb988bf68eab1d1c99f84ff0b6e14847f78af930322c5c288855b0eaa21b4433884b22662bcc3958b0f0c0212a494093e1067e04e457044ff897e13fa899c52114765b045708ac10df25dc23aac5850b06125427f8b0e8b6f4cfc7f78af90e8e15dc26285b709fe600c2b187550a2a44cca428c85199e1be41ba833f2546052c39594c11ac2229445391e70f0214e443083f507ee500c6a85485a26616dca429802a2672be499f8fef0b6e1d1c26284ff30061d5428a856b0a425d1c03b813909c2137c1ec982317fa333cc1391330e56601ac11c6f10a2a061c57c97ad10d221b488e977b0c0e4a3c5ee577b9096219c28a874d09de5dea3aac187199234f4373c5112a2e5eb227fd5c5026e04e427f45b7a67e3fbc57c8cf70e8e4cfc2628a3b02a658d427f86e70a2a600cbd6886b0ff22be495d811f305913fe91b95b309fe17442db46e7b0061484b608a3b267e3fbc57c8d3d2f1214443aa982289ff14842b595c507ca02243738131085a13fc8b58099087e5f9ac12c3a1034960861a486030e564d5cc03c8a5104a4b8abfdc3b106694cfe9ac933eaa6f0224a9b5787823e05e2b88d3b1004d4d962538ac115e61614301872b06924d92971c14b07364b8a899d49926ae34f42fd9132a67f2be4c01933f070a60ac7da56c986ea5b2299fd8210e8e4cfcba38af92f0e29e46a380770cba2ff47eb86032e22601abc3d74730064cfcc128af90a223e94bfd8077027205e404497ff2f0d5feebd68869223a061cbfd5821a67e2be467c581da51e334299fd80315f260847d2933f290a333c19f8c84a90b5d1c57c85112f5a21a4435886d223a1fe443398310566521299fcfa530425d1c57c933f14f2321429083552d822ff299fcfa53042600cba38af90a225eb4435886d0ff2212cc0e852102a64aecb6092af0302047cbc48069295a0dd4640896512c22f3425191e30c0e4cfc20c8c8307ea60a2c02d28f18b552162b18187306a02249579485300960d6c1986f929822f74be28cc8b06731fc5e6949918b560c652b8a49305f1be4a6058239a864a8c63f47558a425b040a98af90afa1d0428583f50a421444bd6886d1096219c43587f9305a047cc11817b19e201a43aa980b8c0e2f9a3aac7553016105ac16d4ad30570dd46365829897636aac13ca79199e01dc1a48bfcb04b2be451d8a62904f052c1cd8827251d608e43587f910d244742b18187011260140bd9485819a5212c10d80315f2607c51d8cf7030e1444bd68869223a4a3c65b581fae8e607657c8a62b0372be467e5765a97e5d92c09c8552e955d1e9ac9812a95f176434443dd87ba1f02a30c51906961caca6952bfa57e4704a3094aea57f158c95f462d8a0a13ec3169746b0272be4c098cf6a57f0ddc33191c1257e1e0ac0ccaf916294f2625893c8b0272be4c098fa5302f0d2c65b581395f2600c0c39267028221a488e81a124024cb47d29813302b5b7467f581386be2f9c1c687410f5e1ddc14a8f8730230a949db580f899610cac06c49901ae5642c02c4cb300a0432c05c3d930131bc42715807a3223f52c02c0a9055a06641bb8c3ab0072be457e5801854a30eabffc7470c723f54bfec6010c0e2ffabfdd28f14ad5fe65f387ef14c55fde19f835517bd5fd62d38688afe75fcc254849d1a395fce68184a11a0d5fb6bf688aeafe30ab461d57c586aa5f12bf6d22f2f8d5f3e1b997ceafcf12fc1f28470afa322fc9178582a4c7156c93157978fde2f9aa4cc51529314b761df9341033143ae1d98f9899bb00bc0f44c37aa9a50ba57cd0eb25ba3e941ad83452fa25e5c5f18af9072a33741528c3699bb061c1b583bf10661fe47f791c119b90216042813502f15f467d2835d06b643ac96e8a710a4e52dc0438bf2aea70e440a592b6a54321dc44d51c18ac202bc0cc50eba5ba34a4be890eb25ba5d4cbf388a910d2447434091c106b601dc5f151c1afce0e5497050eb872a4b74bcb91c12f2e144495085870a6a4bc48758a5eafa35f44bf657ef87623ef2bf6d7e725ba5fa6bef8a70afcf4b74585575d898a11ca9b3d75d07794b769ac92dd2fd24d9c1b7967d197d5f8e0ff8f74a6cf5f8c96ed2dd2fd21444bd6886b0ff221a488e855b26ce5f9abf5d12b0ccd4d9e290839526cd5f9eba9979502725f9abcac5112f5a21d441d9794afcf5f9c1ad97eaafcf1444bf357eba92a2af2bf4d7d125b95f7e1ca932ca5bb5f7c96e97e30a320d74bf3d7ad10ea))) (q (ReplayFast.packedGroup 6 0x13bc3f84ce18aba5e5a632cce11ab5196e632865a99c31dbc675932c8ff701bc3de8fb9065e1fec6704fb982820d5ca9a8cf68ff714640c38fb917fa34f4642835f0ff6119a7dcc14124ce21b44338cf11f72047c34b91b09f7314742b6846709c25d5c5e64ceb871a4fbc32d4ce182821ef4037832f19b62ffc6ad8d3f06be46c47fc811f08ce321a66dc32f0f7a01bc32d8c6506ae3e9232dc65b1f4931963b795f30e821ebc3d6838d265a27444e78c8527361bbc90b46279a7a271c4e2862698c31dbc67c899119ee2654af98627a65a0e3439d461d8ade12fc045923707ca1c34217861d2892189a62fc4e109ca147440e4c2dae962c4a39dc73b0f5d3096900981493070fc427249818952129c69c48db893a354a458c7e31f4921f66a78d3917f25c3c53a47fb823e5cfc3f547e38fc628b41aa8a488fc70d5c1af8bcc8f7b01bc57e46f3a4025b7234bc35f17cd1a5612d8f7a8cb721f4516834b17b9033e037832f255a2c5a037c6950d2e196c06786f300de0d9c1b587bd11b60a9461247bd8e560d14458406f8d2a1bcc30080cf00de196c0c386970a2a0cbcb3e87bd11b61f8c2b48fef0a4e163c24a84b90ff60e64abc835118be536463047fbacfa061c6358cdf19c20d442b083f70ff51bce067865b0d2e1bcc1b5836705660a9461646f3819e01bc32d86970d2a1454197967d0f7a236c3f18fef255a336c6758c651302260c37947e3acfa021c0c387e31f72492c1de813f09e620e491788a92f6a148496288d69f735d6498388a891b71a5cc03806e91af47d446ad74707791f8e1a894952f7a318a3dec06f065e3154067865b0d2e525408f95391f4a0d4463a40cfad4201be34b865b2fca0d74037836b054a28f2037c0cf065e196c03797e50f7a061c93240cf8d2e196c06797e506ba1f8c1b582a514851f8e06797e5068a0d745308695065e1a5c32d806f0f7a18041ca8187033e0efc4188833267e1fe409f82a50762290c46d91c109f6497c54647bd86ba4ab4536406f819e196c0c386970d2a4b7c7d2835106ba0e540378a95054a28fc1b5926480df18047ea8187042e14542ae88a9095221a4436963b223a219c42581a308261064279814900621d3403785c90f9e203c0f4823d1ec1164e3de87e70255033e34a8407065e1d1c3b797730d76180406785691faa477431890f30f25033e06786952ee6180432d81870d2e085c28a97e5068a0d441ae976b11aa235c2ae88a9095221a4435886d223a1fe442583952c76068c0d28419082605240a3803100de1f343e787b70fc6024c0959660819f1a54bb986010d760cbc3b784070e8e1d0406785690b263f543d684b923ba578a067d773065e1dbc32d86970d2a5f941ae80cf14d5236e7dc82370669033e1ae87410c02061c10b85150aba22a4254886910da21bc88e884b260651e4b1d81a3034a10642098149028e0f3c018806f0f9a236c06757e58d2a5dcc300865b030e14541ca9346aee74d6496f576b868a0d7452d52dfa5be5dcc69252df8cb65dcc1ca932d14d9196e34b865b1f4a0d14c038af0912b195496f465bafca2254bb98695140e2c1c58687290cb65daac0fc4a90a2a607ac11c11f303f15b49ee581b907248bcb1f54038952500a44ad7730d2a0cbc44a97e586ba281a44ac76f0a2a281c95e8b07160a18042b497e50b26125444a52bd82824af2c0cc4a90b15601e29096c0aee70acc34b4c378ea2229461b88aea80721a4b1f48b18d0222c494146978d2a500c34b84070e8e18e47ea860117dd5016349937b8c024dea9a1c4df280a138234bc32f255a500c5f6832f0d2a500cc03869706a24d0c9a98bca8d2f22a4434911d0d0221d441d818717b65dcc34b8bf4aee71dbc3a091b517d60fdc24e9772b00f500c55f580587ee58fc434885528f54d16434886d223a219c9a281a2aaf355e41de5803a98a20e2abcd24b2af220d29b7c72926dd5fbe2b780c70d0a5f72be9c04b03e55e463b791dd0c6e19d42e88792a8070d6c7d253439f4a0d6c1ae8a2aa5371bbc878879aa3730d441ad835d14512f3e2548b068d2b0cbc34a94030a4e31542b48b57179e5b040cf83af237232e26b6c0d725352f3ea01832f0ad22d5c34a9353179e1a5419794030ad2149c2c781090d2a0cbc9a994031fde3154956856916ae149c2c7849509725e440c38179023e35b41cc8181027e4ada6b6cd6d192a15849a1579196522b0c5918c51163e2c841ad9790af6b32a4bda8ce6af67393c7b0821b1ee95af628896bcaf6314ac09b928aaf5f4c9427056bd906220e461bd201245e30da5e7c35106b62f3aa67c1e103ba0cdaa01c695299e500cb5e577f8cf60e0ab5ec32f2a6e5af2ba3c8330ff24c4ab5ecb05197e59f41b3935318e9500ea6786952a6e5d1ca0196bd15e15d1e19786952a6e4d4c62c8adf0d02484c454573188725dfab6cc3992db1445e3019116a99f5cc46828c6f072a533ab98c6952d434d4c19754cfa6122bfaa42d6250d954ab62b492ac8d2b1a54197856916ae570c53253f7830e049c3f546958d2a5f4a9c4c60327111a56ae1869527ee291cb5e8a06a8070d4428883912a7a5ecc16f97b0a7ef067c9fb96a12fdd4fde19793f710d244745038187072a069406680d714d212d4882842514ce1aa453684a71f9d37ee1038dfaa7ef144445485870ab2) (q (ReplayFast.packedGroup 6 0x15b46168c55255a2d5c3488d431a7e34e4664849509720e7c6b68d3a84930cbc03780230e922594290856d2d82166c1248d4717f23154956869106aa353c6a4849509721ca4a5f8d4510ae2324a2342498b3601bc3a4824919d633dc348849509724094452885525c64d1430083a122694d166a986a129454b8e6b3974b1ab14096197806f00461d244b285212d82166c6758cf70d2212e424a8515204a1ca44588bff29b22fea812c0230a42166c197856d049201bc3a496c119d633dc348849509724d4cbc58d672eca3562067c02300de033c58e94d9162537761ff850a99d70cbc0378749255a33da209c37129350926197856d0046054c290859b080e1454b1a96c100de1d244b287470afa1dbc62a87411bba273c5fe8b150a164d941aa818707ea33ac6ad8639094a52fc42b88932e961b346a88c3b08020ffc81288ad109a1064209806907b24ec426e80270e1a1c7422086710b72537c1248652a04b12945fe83550a4252fc4498807139e1454be288b10de213cc2708131004e11042aa80a32e9a5cfc10881a9053e0a648124ceb8ede14842b692e28b37008c29096c1065e01bc2b69353185a31549568b570d22350c69f8d39092a12e469d843917ee5e24301859a92cb14842b69353190a320462a92ad16ae1a446468c8718fe125425c94d9190522c630383550ea51d262c08c2d0fe21444011806f065e15b44b287491902332c395833f162215742c392c1268a0acc6a4474992ca01bc2ac8749116201bc67548b18a222c74a858af28e9314442ac8581185a128c2c29371004601bc197896510da219c43587f910d244749ec81872892607430088b10e915126197806f004616043f88c2d12ca14442ac84a30b0a15b41599344a7b31dbc43385210ada101c2888af329821bc4a6e537180de1fc44b28869223a316c9778ae0a68b21b4433886b0ff2148420385113066338437884dd09c24504026811f07e616848738dd5295a0d8caa44dd59baa2bca670d7c529822f724b2c0230a420cbc2c08c2d0fe2144403796c119c225946a78c8117f22c44394860706aa497e2ae960692cb156403780230b0230b419781530a425b043f88ce112ca497c39484a3268a0d545f353458a221614436886730161d4a92fc5110ab2128c2c2886d10ce21ac3fc8b1d180a061c303874909de4dc24b2c02300de25844b28bcd0c0e4dc463283f507ee478cc148c8299c314840a985110afa1d046ee850b07ea4d949b889c919022fe45888355030e15742c3934510da0e3492f8ce1095235229b8c511094615642c2925f10d94d963b785210ada101c3008607126e2ffc971d3d929b9497e425852129761062616c06f19ee30b443e925f00de33ac3de525faa6e008a824c5592dfd37feb3d8b0e985b41240378023185a02246784c2d985a01bc6794c2d80de008c3f8925f25c6601c2ac8511065e1dbc6ff9365023e30b42c3886b0ff259840579800985b008c29085590a221fc40378b1715e62b84253872b067e1614434886d10aa219c3a985fb274e30b29b2d495004537fe290856d0ab2144463f8cc91a7e1cac19f89811bfe1614378886b09ba13843fc8b0f009a047ca5683f306c65dd2971c02325c605e408f8fb924be1564288832f0ede01bc2b68521030204fc9b89365030e161c434886b10de44743fc930303460684a569661071a03341b180a90f6a04343498495303a1b2c36485fb0caa5d24ada53658ab214449b28b16a6e32fdc66492971a7d4cfe2c291c72ee14b8e01181530a4215f43a0850b07ea497c2ac851100de33c49ca858710d2215496f973119e94b7e25396e8a58b604c434525f85660cbc288876f004601bc3a381791f721eb434986a924be14ac26592af0a0e10cc216961b09b649962b68792a4bf156469d80d709325644a3f8584a32b1484a5b504980de33da7dcc4fb29013756a4c8ac099d7144465b967b19fd336e301935698c31cac1a492e291631cac65b487d80de33c23f8d6a10047008c67547498ea61d3417582f1032d1bce3b791fe8cb71dbc1ee93710f59008e32d957700461ef428c806f0e921bcc6428357024e1fc2379c14124ce547443486f319191d2632d806f065e1c8491b8cf119ee01bc3de855d2ff2050493388690a32196c2bb82b319f237547ed8fa509521d247e7886109620fdc67a402380de33dc458806f065e1ef4011981710f922c6037832f0f7a008c67b87410ede499c996886f071a4c0c3da869326f63182313c11f2959008e32d806f065e1d1c3138cf1097e571491b90490e42004430e88b080230044011813c8c4f0cbc3b7865b0f7a01bc66d95f32baa189a32dd3590cb533ae0378a62984b1dbc8da465b80de298c3de865b00de33dc933886900de309234bc0990195196e32d86970f79114e0c884528d2f01bc34b8cf699c31dbcaf9873a8d2f0504933886b0ff25474197806f0d2e31b4996838d0e4215b43b7811f2b0a138243ed26710da05048d8811f303e318234bd661054a30ec0578cf28cb705043de806f0cb61a5c203887d0ac233845fe96f31ac133863de806f265a1fbc1d08c0498cb101cbff46978cb61ef4037832f0a321a5c7dc8cf118da1fc43fdc11f08cd1fc60a0818723625d143f5465b865e1ef40378fb90ff6196c28c814118ca18046708bfd1a8e46541af806d094a) (ReplayFast.packedGroup 6 0x35c3de53658a7e547c41953458be61aca98cc51d0861230e4618830a5c721a46f9d11d24021e943d3853f1be54b2e1cc88311072461c900922f2a9a13b2953c76506d20ce492152998c0a587a946c3731ab149e639b875e9c2b21a42c44d9d9b3a385292fd25302d147ee3238688a3a30f5c1e98476a3271d943c1513386da0efa84dc0cd13a940ee2779672a04b144c1a1953c88ff51fc23f501187fe1232798d10b0d613c9e1a391069ce3035c5fd4e098a521d726ffc3a10d361ae43d288cd1bb748bc8e895bd0a6a4bc26eac51302820e7c398950b0d7214d487c4d6d8e6243e26acc65f0f05350e28f92389a7701b498c4ceb8a265eb2674c0d718e5338624c976c99a34264207909e999312d4b6f46218c423322666c39525c9332630b85b898cb0504bd14c2d887e029a052c67d08ea11cc21e80a5051a0a9c8a04be386a20ef200cc50b003210125accfeb203a098475449e182a659e24eec679097a11ba187c1e1061d275625889c58876123a4bbc6850f3525961ae8a5492c3216c3c147e78fce211249bc3512519236e21d9508918b15ec96548b187e2137a457d5c5230248da456c5110c026064254886d2fb64f72449c841110121361af96088fe313c424147bd8f5a1ebc349838d0352069429a853d0b0a51fc24047498a6a161230ed573034d0cbe3a083a50f6506a6404911d10b221a4af84173887612bca7f40db897653fa067cbe30c0633a2037c747065e01bc01180cf1fde15bc0d484070fe2036c03480870f7a27444e78c8517fa181c1aa861d0e9205cc04391e3087e21f4b9247499fde2ff41aa8fef17fa181c2b785212472137c37883d90e920fdc6a8843b10fa319230ec0871fde2ff41aa8607139e274403480bf01fa039c9558521026248e426f86f107b211743a483f507ee18723e2c55d29911ef601180db010e1fc40d48515080e0cbc067856f00de1d1c2bb8893115a1ef408f8173115e18e4bfe884d15e6052c3e247bd80de008c067832f0ade06a428a87f101b6224c04388ad0a4202042bb817d2472137c09f814d0de25be416583d307b222c4bfe87bd0f8922c6262887d087610fc45848ad918a047c0b988ac918b020404380c703e6039c07e80bf0a4205f491c84df0a0e053416583d308ba1234458d2ab12c2273424e8f269127008c06d80870fe206a428a832f019e01bc0a98893023e22b463288af880e1d1c262867910fa376c239843b087e478c1f785ad12c224dc4e686370c0e0d5424e909a915b02a405f859b11fa23ec8f14893a576008a43ec56f25311ef6bbd855d2b4d1d2628a874f16b2105a06dc0cf00de008c7f780db19ed14bea8b858481b7224c3de87490fe206a428a832f019e15bc011806f0a424ec4a4a811f026e21f445688fd11f614bc258843b2b5e009c05f80da915b01bc06781a90a2a1d2401193b111261ef4a4a811f026e21f40c3855d0b361614434886b223a1fe4a56981d0c020a94b0f8269187514be28a857715e62c5c5708b1302961cac300833f07ee4ddca69886d0a5e160a43ec495095221f458b89d913aa10ec2cd95af0152009c06dc0db0219224e3de9807004521f625488da909b1454203855d0b0e3e74435886d0ff2219ca56983305d633823e2c7472ffa101c31c851515e6375458b8ae10e560cfc45784a9213638243e284b107ee2c4a3dec06f035231943a4c2b3065e033c33c84c50fe206a428a856f00de1ef40c3855d0b0e21a4436911d10aa219c3a4810d08ea033421b843b03423cc42798c8311622fea3a4c7bd0352145401180a92f0e166a348ce712022086c81d461d891a35422dbc6012c3d166e2ae94c72cc1092604481788353008c0678fef00de0cbc3a393530a4206a4124887d01123fc425f923707ca2314378842d0c3a0fe44e7896113aa25dc4e688fb0a221cac19f84a10aba555a124c1a90046148406787472d825ee40d480230a425b0403791328353008c29080cf098a166c3a3832f00de008c06781a904923fbc69e8d43199214446ff424985660f742628ddb0cf214842b782490b3702241f29193255d09264e2979128e106a60118521065e4d4c03781532d8206a49579788835301bc01180cf035217ecad98cf0835301bc01180cf065e15bc9a984c50cf2054cb1a859b0a423fbc0d48089246e0f949d886f1085a11bc3a7843f114e45ac3fc89cf0b6e23ea0d4c06f0046033c197856f098a19e40a99635035209243948fef1a7a144492f8b0e849314844ef82491a85166e2908c7f12c2092604483e5276210b4237843f22d506a62628ddb0ede1d043d683dd2736271436b95b281ab054493c40cf8e92008c037832f0ada14844b282490b36033c6a38ccb18aa4ab4348833f1a9e352424a84b9073e52fc6a2885711920fdcb3940cf8b360924197806f00461d244b2852119d606a462a8691092a12e40678561185a229445388ad10ce4804428884d01aa224ca6c93c71999224e8fd8cd081ab2154b63851513c227746b38d59112618041fb843901a930b6348849518aa5b1c2909353185a33e494194d9067e3332616d6c72f1a4a0c6b348938aee33549538d58835333ac3a4859b04920cbc037802312ca14842b68b151ab6333c0c384a5067e52fc40388930e5614543008753114a20940a5839b03520ca414f974c8b370924197806f0046))))) (q (q (q (ReplayFast.packedGroup 6 0x7840ee832c9fc316fcad34691a0a240cc1488f0083c7078c7f082230d21078e0f182290d2139e673c90df081e435a82cc7290f4d396e82c840f1cb561c6864905730df0a4c81b436185b20d829b5d36b0b0d482e9059266b0db053c0d957f5872a0e3c5bc52cda47e4b326dec57d1b7933762ce97f48b97172c66e40d5829a0352c35c399030e1d941b791f530d313cc92558678a2e5562c32d6bd077d618e327960f0f5961862f59545083e147c31c51898c6a18cc39c9188b0bf03fc07581b2b017147c2b6980ab0bb0384b1c585ba126403410c9036a81f053c0c0952701de503a834c18d036535b60a581871ad93f7e865874b21853cee112821f1fbd22d679d88b520d1616611e926ab0af0e943a091bd21fe1ebaa98c6752a616156b2b85d11b69614e1b38339238920ae1b3855d23650d861b0882b057d614601685bd081e0f84449860eb09f09ec838584d8b8e099cb2744ef90aa48049eb84ef0f41612e39496f2b0931ce419858478a264a22c22c1530661610e91795bcb0830d244134d598ac60ddc6ac583f894e1622c1ec2372d2160ee1bb91c0b0730e34a175641ac8206e28e6c127239a499a9cbd3970da64f6ac1bd723207160d61e29096a3e31d948f852eb8a5a4baa961c339258560ce93397ffae3e21a2273c67b09cd531639495f0a84b1444a1252a1b0060efa396c4e929891c061cb869f8eca156c28997ff0b0e4a24434886b10ea1cbc396920123ce20ec3d287830f020ef434f85c3069e4a843805831872a60b60c3836f1015445e1ad9116b0570d14949582986de1d94c035827868a4de2c0fc35d2d096076398839311ad605e0328210b02b47643ba9490b02721d441d9378a8870d341e152cb90624b2c8a2920109d2510a6f9c69b1be5602e3cb87590eb617ac9bf416b828a0d2c0b558078686490abffc72906ba47d2bfcd0c7201a543612d9056a4630e646f99230a3870ce48e193c081931c642e787588183030406480269f3f3e5ca868f5304ca095c1318f9f1ef20944745550daa1a3a2c12e82691ef2225c7cf550d808e543415781f6aa1b167c2ed8f9f04be09a47bc950d1d15194e39a87b28887110c3298553014d5f96bf28f151f660bc47cb57e5afca3c4c1758f1cafcb0ba417b8fa2913f172444f57c5888e10341ef45958a4e1652bdec2550d15227e1f0889f0e095ee61f0889f0e0112ae35f847b09555ed612a824aaf6319f423957ab8dba4642bbdc4272ef53a9e73f879d1d113a861b78c489d3f3a84753826904be3a7abcbc6bf1b3504ae088812a857f1b9415f41e98b8207a2bc8c31b2e1d5e367da83c51f795e2e0ad87b52f13154c0dd555986865562bc3c0d70296069abbdc5d30c6d4fb626493eca56b072c95a5775874e3ccabb9c18b036507360e692b4a9b312e4a6c576d82a206f406e81b2a8530224295856b07ca571425f97b1085a04c48b580bf28514d9629a9364a2e3096c8b8576b8dba18e23cec1110dca04ac3ce87028fcf04ac3f383e2a27f1b9489f5765aeca0bb41709072aecb3cf416a8f34aeaf0b847ca42dbaeae0b6c79582dd1fe90b6e17982db1e695d5e8068f4305c241e2ba6ce6d081e42daba4c30521cd5d161639229023205eaa09c187282616226b9c5610ac635caaaac5112aa95cfe2ae96612e631fe44358588ae5f1be4bd5571b8a2250525b2c18716c909260e48248a3a7474c8bf570f902e207cb2e8599057d5bfe394872b18d55bce28886010b06471c3a65241837e053c39a9240ac8314b402dc18102fa016c01f9640add30104647c5d503f12f4eb8d8bd30c0e323ab71c6e905914b262b695f325921e4ab6fc30d2e5d5b7602a96d9805601c2b1ec5bb0bca1044361860c81430284129441989d613c420c55e1abc258f40ac81ba82c7145c278816308314a162909284a517147494548c38eca0e640c3836f10160efc27988c2abab215490095d4ada314641ae8750ad8f0e8c1e654f7874a1d0428f94f6ad731aa4a494ce1a40221543508ce10f415a866e38724acfb024c05a566586a60d545204f239e460b947fe563b8bea213a327c64f276d45b6093916c89cf0e04a71447d911e226442a922f0b12162c29884e708f9586e2b6876f0f253d2e7a590a505da4082b03c115027957c61cb93f0abc70edc03747b58e821ed2aeac483090213bca2255cb8e82094c32787aca9b30384a6c81c50a86151c24695b58a0e06caad9c02b0b761134ad3c40f07bd564616382c9002e16a410a4f3b9e6e3cec17a8f22ab0b0e440a5818710154b9e973818b2a4d55e639a94a0aae7191c8bc555783925b02aa4c1412a39547e2ae8586aa2f047c0b28414aa13057419844ed873213b242cc13f0a0e5b8a404c1530e724c7a311c3ab236d18663118619247d13b6900911d09d91d260d381a509d61d220d4c809035221642738482a9ff156c2c4526f8e2e147c93754e589365b42a6ed6d92d0d53660e296b88c5b132c316485d8a2a217297ed2ff25f94f8628a93e0a86315b4a1853e386964f8aa69c49b29b1515628c9454a99315b4a6e54bb8ab659928d1c34b234552be0aa95caa9371d04a725481a95e11c2a3ad4750f6551c621e8652a8931c4c91b54478a3e4f7638991cea5c70e8434d92e2a7b3052c6b653b1a87e3852276c1a5034e14fc27653778c324dc61fd842a8f7b) (ReplayFast.packedGroup 6 0x170e10b800504c23a4414882bf07c208ec7b043e19c5a03ac71a42bf80ae567402b85c50c1a19847f68fe08427205c44187d52cba183c1a58072805300a40024205807217141f0889f2f72211c32f859911061822014c25f1f69001e3a585c5006208ac00383df0cc6198437f91530b2d001e42288470f7e220c37f865f0b2d00167bc82051efa171438284071d223d3c32a82550f7200a47c280050b8607cc0fa804b008217547878e3f1bf23e04178822b02ca28a2002c6551d223d3c3828407040a3df42e287b900523e1412a989f1ef6011cb5882eb0ef607dc0f98f810b3a1d2c3f08f0f06023ddc37286ff1136228440b881f108e001c7b1881907be001401882bf1c7e0c5c10948198caa08147be989f088e040c7bf47e1ad623e0401c96aa8053095401485df0b8607dc023989e8f7308147be8705080e3a447a7865504aa085c11d822f1c7e3d8c01880570f7200a4ab3830305a25a223dcce911e9e1ee47bd823d1f0208bc7b185e5040a3df411d8e3f0e0a085c32a8f8527a60bac43c877b0e961e5465847b9842e08147be85c50e0a101c7488f4f0caa09542e1802930b2613c1178f851f0238fc7b1874b0bca3a1a1f0c03907c1170e3dc830700723c3a102ce911e9e09542f082051c3a38fa102cf791d223d3c02782550bc207ec1689125042e1c1420382051f0a559c1818f0f1eee00b40b28111045e3d8c02b95b2840b3a447a78255224a08141178f62840b170c7488f4f04aa449410b8705080e015c1028f0f005a059403987d5105e08f47c0874b22e508162e18e911e9e09548928217009e17840fd8705080e0c047bb831b047a3e043a585e510320812382ce911e9e195412a88851c7e292c10b823d045e3e047b18f790b7617948a88f7d0bc2013c0fd82d10fc23e143a58a85229e0c047bd8f770ef60c6c382965d102e226a542c04f04aa17840fd87e11f0a1d2c40e856b250a3c3c6a18165150a10447bf8463313e0bec7bb811122711f8616884db06063c3c7bb812b805a0594088812b2f221f828a8ce911e9e292c11e8f81045e3d8c2f288851c7e015c2dd8f79042e195412a8031081e45447bd927b05a221e47c2956706065a267878f7702ca0444ad9c0732f221f3243cc2d1081e16ec3a5877b30a2183c7878881060221e4b448f76a4f719547488f4f110a292c10b823d1f0216ec1178f630bca45447bd8e3f081e3de40148f8505d61d2c3ac8c90a2a338fc20780311ef21ee40148f850e963a1e3078881108249ea3dcc3071e1e1ee41f04a4b910a38fc7488f4f0caa09548928f7d0b8a00c45258f810baa6164b5881f7313e3a1c0258309089a3c3c7c287b922a1292e4428e3f1d223d3c12a91251efa19542078a4b0096559c0f98f85060e3dec7bc877b04561e546054a4b910a38fc7488f4f04aa44947be840f0062171432a8f0f2d56627c74395b30f7258547c28f0f1c7e3de40bc816505e2292a3dcc3090f723e12b55d1251efa171402396af03e63e1416883e1108a1efc3dc8f7b0ef6628438247b985f63ddc3dc8f78a4f700c420783e0910b3a447a782552d4a3e042dd865520e238742ef85e11f0a3df407d989f1d0e0bec1838884a2730c6c1b04f91846e49ea78dc1112d553a4612d8f869c973d4c12d8f7880530954b0a95670bbe5594a7982170052013c0208e911c96616411798ab1f063c6c7e198a51fa25c1c7b881d7012a0f3c2f2805700e61f3440b87b72cba044418b91391f2162ae1308f0f1efa3e047bc8f63081e56cc0b2805710921f540394e91842e095473f8e971d2238b4c2c822f0b8a3a547428e8b081e179402b816500e61f3c3ea8841105e0f7c330860cb13f627c7468e8704be3a5ac54cf4f1eb6097c7aa4695b152099434a58a99f06095c7d742798dba09e2442cf0f1eee3de401b87b91109392e72582611c7d38760208e1cb14f629c7a782631ef5629e12e82591ea9206640c860eb14b3f442078fc2b1473e0412e8facb1431d2c7bc589fb13e3e0c12e8faeb13f09a41308f7ab13b0c24ab2589b82221b9417287c2a1f7021c87d5899839601baba8c1452ea1625e0cb8027030a5db2a9ac34f2a6962560c3836f0aba5eeac49d12509c54f8e0a293e2b1230d9c1df588f8a521ce4a73588d8b9a0f84a70d4e103a5622e8c18758abcf013caf3546383ce154ca3158898e7214b49ae91630eb5621e3a08334b10b1cc4a22581bb0360f02c41c7710ddd55b62b183772ad95116b2186a110d2215490094452ad143e62b693390e2659243c9804d08b6536a011c1d10045214e1cc932c828701540a18168839f073c88148018282061c1cc90f88ffb073c9ac44578ffa200442988c10f061dfc29d8456adfb158c09396fcb103047cc3e530f87864c3c0b3587f8a7e0662ac7c36f078551d6ac79474a51704ec945587d8e36350ac3dc73522f510560e3936c82c7105408f816702d21d2c0b15879a5aa1382c3bc42309c552ee0c394bab0eb13a42c358738a5a4b9a2cac1cb0b295f9e454835b260d5f062968089010e1d7c3ad85d12a8a18d297ac35b25e95d8e043817eadbf0e5c824568b875a3e9a385c5290e6a4cc43af87190e161864bb1411587d215442a384bf2b8a5f9ca1481152c0e02fcbe092d487d315442a384bf07d2031423855a78a5210ca86bd68b169541462ef96dea067)) (q (ReplayFast.packedGroup 6 0x48a47be8f850c6a3e3c3028c3c9f1f41f484f831b207d3e162d185a5281d3df639b97c09c8b14b41be936126b61cdc7224f79978e310c6238511188a5c8466d4f77829e43ea7b9c1452a35253e15a894e9edf3c3c621494f95a2312415984c69293253c82489489edb160c5694f6586864de278cc731073a412278bc60126dd3c3e9ac810b27cd31961ae8c649e1b0d8c3cc4ee7a40257c2772c3af29ba3ef2770c12706ce4c3a632c18718c9253629293dc927b0fdc24f86992bae50e2357c5b10d5e24f44a68db29dbf1c3cc414edb82165072755c7fd18753a9e1be96c69d37149474cc739293d121e24386b49d2315442374e8f801a07ea204c1450e564d5420494269d1704e42714e89af662f1a743c7312dbd3a1609c987c9cff4ac43d24e7d8d3650ea266c4cd283939361d497008b2b12e42ca4e4babca5592723d14b2c753916a8c86349c87061ca5691af03453906199823984725a4a71ec56f2a5d38e67ee82e1205138d60a99181066538b637497489bf33dbc1138f4c9ad7054cb9a46158e6e18543af430986125852658c1451e4d075e2b696490e264ce43ac91a707a6174c02680110a021cdc39996070b724dfc0eb429d9d560b3c18a800f053931763b8915d08b12a1638a950695073e2494e8f96949716a43a182cd066128be2b6851f0e2649c2297c55d030e14ba514c0311fc122860e4948e910b1c84b0d487b874a5c04352949a82bf006c012815f2d8921e61d28334908b147c3af48198e6a14a430c875e8fdb3cec72a47eb87365e1a3f4c7350ca653e43d747e78e6a6054b2b47e180da4d2a3eac39b0e091efe8ea87568f7315f4b9147b78a26543a3ced6490e2615b4b0c942a8e0b158c1ba916c8dff06e40db85090aa6561a367c20f2d3a08342d5800b2219183e0108025031e540a305d5fb2c2a1e52304d7a50771170eb0a95e703e5165e0e181e6898313049f343e1830e05043f643cf830e1faa1b0c4cd27cd0bee2b6876f2b7d0afe3849216848b494caac41d7a27a1e4a0eac5cf0d9e1a22095c6410da65082039c6410da61a2a02ec04922ed00a62e9946e800f1b0c3a584110456165a002ce911ec2001c7e28029000a3a4402782550bc207ec17d9125042e62748a782611c3a08f4117805d0256040c7168e8b1d2a3a6c73f8e8900e63a12095cfc71f363e347e68e731e2e3db4039c31b0e960594088836080bb0954892822f047a178470e804f03f60bec1688217229e017478c8f8f1c923e740958f6e80bb0954892822f0bc2387402781fb05f60b4410b989d229e0984361805d0dfe1c147868f731eca10442cb887f103e3c6a02ec6c30b76085c2f280731c8638e47268e410e96017430540738bca104402b963d10fe220c40b881f0fa60754039831b1e263c6c7d140739f1200247884029800e001412f865504aa627c7d48f970bc2449470e94f3042e08f41178e451f5a3da42f2805702063eac208963d10fe220c40b87d303aa0c6c7c583011e2a00260b2802d00e5001e7488f6103ae00c400380290b8a00141308255048a3a547ce8047313a3f4c004914f060e16841438217045e3dbcb948f8f05b20c6c15f923d027a111408783e32e1e20fa15fcf6f1f3a3e3c18d8fd305b201a41ec8df9260a317420681031f8d002612a8047313a3f4c7ce803100d20f6478c817902ca0bc415f8f8f05f65f6400442bf8b8a0afa122c1d7006200a42e2800504c209542ea914f079e3a2c73f985902ca0b4418482fb1d363a24753811104890f3e12a8dc8857f04443ce82458cc61f9a0ebc007000a098412a87b903ae38b46e48e4883af0954b5280fb1d29025e29084dc80bb207c37f831b10f500263f48a4e800f001c205840f000a09840048e2d02123a4a004c0fb0206391a003c097005200143dc83d904c2195412a805d057e011c14396af03ee0b4418382fb0b3a09142fd85c507b20f3c0eb80fb01d6040c21781790b860a441f0821100a6001c7218f9b1e263e2401897c502220022003c0071e3a3934102c165045628ba003c74b040a38e478886e5000d0f867b38f0d07c23dca2e1cee71db63b841f0c74b04090afe30484731d1e0f1426282b680bb098412a85c30c123a3c1e282b700ba3a142f282911cfa03bc716803104460afa02ec3e11cfa0a6474c85f30db2017410843e18bf60f6407780f71c5a10bc74983e11d1518261478297052a3a1474c96591cf9170e12a804703ee167414383070bf60f6407d80eb020605e421780cb002a08442e186c3088e35ac6038a83056a34e41ac8e4304463d9a2e1cf6d05223b921f0c22b2cb5025e00282611d22025c01883e11d0603ec71d43e18dfe098411d829107c116662908180812f170c2f28599005200141308e9104aa182437f8097045e3d9c7428047313a3dcc00382d105e20b64a798f0d1eca168408b90e7232a04f204bce91000a098401485c30c1e179437f8055012e166410b85c503ae3a0c72587b72f8a040c7ab47b7879e20fc42487b70faa043c039816102ca3c2c022813d05a20c2c0038f5e8c1f3d842f287be8b87183c2e1800504c21ee43dfc22f1d0a03ac76f47b99d223d82307c217005200141308e910522183c44187d32d1a1bfa307c2170b8a09543078f610e0b08bc7b38e850e96011cc4e8f728dff182471e822f1c75182611a823b1e99) (q (ReplayFast.packedGroup 6 0x1d3e1e98013004a04f4b9e84e288630b3c4d188df086250844df85b10b46147447c92672b6221a44ba92011ef258747b289c288630b3c37888df0a220f4c28e84dd11f2151c933886d10ce49447e68975038648420b1c91d059e14444d183d307aa265492a88df06ba058c3a7806919a2161c43691a10de2147421884e30bf65f6a8d0c2cf0a2233442c3886d10ce15fc1ea975b2da225d4393815b22c933462ae88f88e9f23e41ae851107a61574454936b10da047c433925123421474c04945282c7266c4ca88df0e9e23e446f81630bf60d741e98cd08e9f0d7447c849d2c7e21b443383d30e9e5544378811f258a13920b1c49d2c7e21b4928886710960d7428891a128a6058c962c56d20de26fa92ac9a3059e265492a89c311f222a443688670a224b14bad927b12e94b1616786f107a64b144af86f9137e15b404b52c587a63a2a92ac8f90e5222a4434920122bb1a841cb87a6a2a321a42c2506f90ea20ecac74fcda1da49540b54f658d4250ea45cc729117222aa277d61726dd0b3e27782cf12393bee837942b29350b3e16789b71eca265439fc73f20513be68a88ef18a8a073a167cf65136e0b3c2bc8dc520510b3e4ba801b0b56085401084ef01ca0e441db89a30b6a009406b82cf07563be4778831b1df513be277933513553d9627789aa8acf159c75bc1c5220513be4db8fcd22ba267c2778eb69e43144c7b292092bd53ade4d189c31d6e26541d38f210ca53ade86f88df0a2612642ac858510ea20ec75b899b0a523df47b289749d6f437c46f8513093215642c28875107621a442a98052a461a4c0669195292625d44df83431d6e0ef41c686529d6f0dbc47c44ef936e3f344cf89a309320f4c35084ef2c923ada70ad5d51c2945767e6899f22ba4b144d946138112184a962c9a30932156448e92c50b11457648e89a3136e3f346e6899f1336143caf7886910aa5e6a74fc50f2946215474f44ef8ab210e4b1b84ef0f4221a42748584a2a74c0ca7d4ff1a42653fa7e6c9b71ffa16044d18ff113360fdc287849d11f2410c8a989950b0a21a488e885524023f344ba8681123a437c4e196b5296226fc6f889b2a2a714b40e491532d8245728a9c58120863fc44ba89a3133662144e182b522a552c61c99672a93f035cc124ffd87a6004c012851f0ad613747fe856b1b8d526e1e983d70986159c238429d873a0a729ead3d510d5525e0a081872a01523e1b7946186860e3c905495386be254a046c52b07a60f54215842d011a5cea307c57d0c1d50ae06386888c1f5dd430754218a3a4d6e2b683d3002600949ad84dea7cf14c4a355321a6424f761d3931ca643484499048218a565b0441052af837a053c957535ba6b613729e9c14528c14dbe1e98013004a36a483b935b8e4204f29a5c30b21254cd60e29358a643053cb9c530fa03a3b5412c9064a573131406397b0a53b15ac7f4527b87aa14846de52738b6216ac3599462a4d30714abb52539b52559c83b51af8b0207428cac3a92f1545de3c091e724d145ce1d4919b02b65e22791c52929cd3c862d885ab056a1aca0afc013004a057c8d5813c82bf1cd42be83d30a3e137c2a287af2b0e0e940af42e185c23c8416c82e31e453a7e43495ee9bcf379c74f515d8b6a00942d5801b02a6371439c920f04220ccc16682fd053538d6a4b94d49ad714b439c920f1ad638d48e75043a07e241c2b19042a07f156c81f51538b56168c7fd82af0c69454629285790e6a5c240af51398e6a5df27bbc1bd1eed44361a083baa07f157481f50df829e545283ec52524e537362658dcca09355047ea49fb87a659244fd504387a659244f9503f87a65924485503d86b20f0a814c3d3002600946d490771ffb1c6c09e4fe18a3e1ce4b624fdd872656aa7e9c71b1d153f366f78dc49f53148426f4ea38aca3fa2307c76f0c1d3a2e2908e8a838f071c2c842e19e423a8c16b82e11ff93e3e11f96e88d2b1a54c544f85874e0f32064c1c31d4e03227bec7391ef315fc0ad96c49b270e846c94f458a96142a709c5471c253c9e28c835707c13c1eaf28c8e861309ec1844e458ada13724abc26d056d2556025830703e5172e17785ca92a71574b0484f32361254685b8f4503223b1a4a7c37524ce049ca5841838dd25b8c8909703004a060a4a5c26b1c392526c518e94928f48bca7f479d82724ae2357c6af07a65922367d7ad09d2502a064c37d01911abe28f879c853b144cad540c98e2a5adc15482b501921d6462e82af053a4cd499045b3978e16cc18b894103861b3cbf145b3978e16cc1c683a7147a312c0a28f2724ae23249e39489129e31122d9c2b5029e070c906824b0b664abc31c8bc9178e0c5c357969d1b76418c86f82991e0d1abe0ff903e8b67070c0a7920d0b6616ac2d691e28b67053c0e1852d255e48542d98f850c6916ce0a78317038614b40c09695010239145e385b303e61aba2d9c14f03864abc920852d129216cc97385b112a6251c358869b03fe181481e45b38b662544358869b03fe410a4a4c95512ae4b9a357c14f038648543bc83172452070c0a7852d0302490490a920d2cae1d64282872709b647dc26c8389079a0e3408480fb01de06cc2a8848d08e21abc8f189551292252a722c14f03862f1c18b857f18923c3cbba8c4b129e3de42969215255e0604b4a8e45188a) (ReplayFast.packedGroup 6 0xcc26d8c52123091c96730909109b61c94b2685d10bae421c7fb908b211a103c1148db129f1408e6d091409fcb009400983d3027a371a775c38f071a0e545bc876f076e0e140508eeb14aa0d3c1b490929dd7154c0a781bd036936ce2b187630a8a1fe48f38197270a1e02647c04b191d02866d987ab014136ce3b795911dd60edc1c297a721260d3c1a8833929721dd43bb8db30f523e9c7f28ced153a5c0c8de822f2e5240041768f3e9fcb1ea43ba87770ede3bdc31582370c4a186cb8186b3130e2624a6f4ef78ebe595c29281d09dd70e545ca4db3a15a5504817822f20020bb416a8f3f2e5241d2050c76f076e0e14bd39591212652e43bb8db3014203cc7d88f7b05263da411795071eaa0b547c54db387561dbc1c28eeb1e06567482a9035045e0cac6d94eeb87561dbc1c287750eee3f9477b8eef05263bccae593b704d64eec7754ef7845e0cac775ceeb05aa3bda7f2c3ab05320a7cace9023045e0cac7f282d5208956763bb9810ab0f1eac85854b9ab22561c3b797a7076e0e145ca81870ede153c5f98395069a18247cb9085019a035c3d594b91a4140d61488299206956462a995912b3a56fe0ad83a92b6703cc0dd55ab866e5964b805481a9021a328ddc15b237556963b78d28ab3b56443b7959d038a34a2acec76f2f4e561cac8959d071a569419c81bd241629c2ad2c76f198956763b797a7076e0e14662838f21611efe28f87350aa615142be85f10f7d56463b797a72f41561e3b78b0aaafb1dd43bb857d02a614b49ae88190fce3684aa29888aa830a7c1498efd01424132a97c02d3135548e72383348e5b0ef48fa872d10710c8e1918c4aaa375fac05d551984aa583aa64c5f30422005435b423184625a5a86ac31918b1434e2e0821d0bca183236dc5cf0db618d2805c6d30c821aca3a5c74b17a912ae22384aa9e830d645ea4f298b3a167c35844ed89da21a2763cf291d8e434c22590d49e533ca486d84491da93ca6223844d1d993c961d5975f076122d645a8f2920163c941778f40a1fb3cb472e816520953ca645a900b05ce0bac794485fa1fa0eaa255d4c9081a449c42f84aaa2df1cf48b7550786565642a81c40b24e554062c5855b12c14b2e65181e51829227e1cc92ca807300e444f54fb838657b2a09c55d2825196e6f8865aa4e700ec939416b8a3205aa8d7c19f235d1bfe1d386fea9f300ecc4654e782a6621aa6ac74130c553262e297c4a9631cd4c2a4ea186d63a828b8c5c722e10ed62e683b4a2af09dc8ab45cb844a172a78dc2e51e35075632081d49ae715746b9407f82ba01fa57cc77915f1389671281629b9309f46e4428b851657f2937c56b24dd37466e881629ba7374c0b1549fa286169c8bc407589e201d297ec16325f94a6e2b7929aa9370514b7b54318a2e50c29c4c35b271150ae19f97508f93126c3e453e78e525aea6d8c2651b6146e629094c893bb15bc4ee514b8a1e60626fdc08b2b991f8e8dc87e280ff01fc6fd43e387325e3a183c307009604f21dac03b07c508561da821500c6452a9bec7370bde595a9b7c7370c36211271ac55d1c69474e08f91d2a697053c990d63526e54b160a58e42a4e71734ad281d2a4ab47c4ab7984ca3e300d422580b4916315ac45851a19cc6086c7ff50d98ade0e2283bc1f503e6167caa74fcdad3e3f327dfcfc9089a3efa7f4c5c72ca93f360db8f71831a092a77dcecd21b6099c80a4ee982b65cca751cfbb1f060a3c7b84dfd9fb23ba423d8fce96cb3f647e786bf1fad268e2ae8b6493370e5c8f8493d86d60efa464c087290522e608f937c9143143c9444857804e05448f1482181ae5da23a7c1530a4222823a2c55d129d16d609087ba8a4716c42d18efa859f527c87b915c838f13ec9ed416391f2148c4d581c7132a058c16781873132237c0a0835d2f45148e0e3899502c6067c16789a300de46bc47c85b51366128429145b591f237f44cd849d0a47157406b839516c9071e15a82cf1366071c4cd86011346127c3a3973721b2042c2da41c791f20b3c3a3852302c60b3c4d189ab0a22547c434911d0e9e0b3c4d581631366071c08f89a309425cfc3a3808d097e0aa44cf80af1289071e3a282cf038e26ac288816311f2547c434911d134607243a7d49711bd1d1616781c7135614440b189b311f2547c4348855134612847e785b5097e5d2c4cf45b593661d1c4cd97372af9071e1e98da882c716d40b189ab26de26fc167891d0b6a058c4d58745138623e446f851907a6146c83b85650de21d3c45c81c713291d3e2da88df059e0d741af8995055e24d23a2c8f911be1d1c1e9958d132a0d749b789bf06de146c6d4907726961d3a2dac91d02c626ac167852703821d1c9b68ea28863215c464893c82c724742bf82cf0e8e16d42d581630862053c0df91a11f9a266c29596c51fd220843a24fe988620b3c3a381bf0afe46847e6899b0a564c842a397751fd146860df814f0afe0b3c39387292d8a562c4e14fcd88620b3c4d188f90e8e1574a2289c3074e5dd498e85471fd110c616789a30862237c4cd8fcd12ea1cac1a5849d07ee4684bba89c3288a1a8429993e6a34312744df855b2aaa180415a89b29f9b0b3c8d087291f9946864d18431133623e42ae94451f9b270c15a81c324e52186395814510c10c3626e830d09bd3346180830309c9)))) (q (q (ReplayFast.packedGroup 6 0x3feca588d9e879f154c1e787a927ba40ba3d4c76f0f5202841e78cfd0ede15140e68d288f531dbc3d48b948fcf174c2e884dc8f530f3c3d487750ede151481787e70ca6261c6e3c74102a60cc4b948db0930f1f9c3b78cc507361dbc3298dc68fcf1dd43bb876f0afa0e341d28dc71ff614b4a588fe5130e262485487e70b72335c66095450a1e12a409f8e349fcb1dbc4df89bb10321f9c6858d2f1dfb143c254852e9b8f061c6998cc50a224f0488e88692a3d0f3e050876f19fa408c8558dc70f523bf47f28513024e1dbc1c683a5172a0f3c19e8cc49fcb1dbc3298fe50ede049c8d881411729408e3b79022a15702843b78cfd1b8e56340508efd0f5256943b78cfd24ce21b492887b7065e33126e3c76f14e11ea63b787a91b8e29c2843c5530a8a147c8d3875f0bd247526e3d02f0ede154c2a2857d210e36d47fd85e92156371c4dd91d49b8f0f4ca8a81711b8d42ae7fd85e929621eac3b783cd0dae0e241518635215626fc30c50ab8ede26ea854c76f130e262430c50878f5640bc3b781c920ea33143b78efd0f5640bc2a9931d03922e54699833f07363e6283ad4e730ae46f408b9045acea05e2817c0a10ede33f23d4c76f0f52408e69480a10ffa33f23d4c0a11dfa408c3d486bb205d1ea682287a90f561dd43bb876f1a4234bc25093bf10da49443db8cc5268a5c0a822c7ab0ede154c822813f028206ec5ca50458d52144c093876f0a9e33f469796bf1a1612a49df886d24a205a4157806d17e540a615a8d2ea0470334349876f0aa6408c81493bf10d221b467e8d21223a2154928848309021edc278853d198a06842cb8b94a05340a4817c76f205e0ad467e502f8ede34ba814c76f09423482811c76f019a144c0708b95028250527f2c3571a653bf63b78c7a9b4f0f3415483888b1b0724a9b40a18ede02842c68c7a948b5b3c3c1458d8b1a369c05097b70ede0edc1c28fe5148a0eac7d380a12f6e1dbc1db83851b4e3f942c68a450756561c856854f021603cc853848f1dfa11ec6394a45837a3ed22c6c0a10b1a369c7f290230142369c7f2858d2f6e318c56e8a451d373a6c9335023af6e2b7c5238c7520030d0c905458d9b4e0284bdb876f076e0e142c6979921253f961c78c588b1b028463c85450a4a163408591029b4f154c6d395bf03cd3a6e90483be9b4f3a6c6d380a12f6e0edc3ba876f0ec6151463c8adf16d23f940c39001100a4bc4c4c8a469d37028474d50018ac61fe48f391d3032d3f96bdb83b718f22b7c5b48c7515f254e40e88f3f823e36c2775c1d11f69369e6d380a11d36369c2a981e702b60e34ad94e9b872a2da26d3c0a12f6e1dbc1db83852162369c1db85450f560ea481481d10a4a408a6d3c0a12f6e3a6a0c1c29f206d055e2fa821481431dbc1db83850142055c775904503061cd43ba87770afa369c0f082c921fe009408c8fe50752074477b8f3f0a4a55142dc4fe586d242c26d3c76f076e0e1405081571dd641140c187351fca369c79f83a925f5369e8008fe50ede0edc1c280a102ae3bac82281830e6a1dd43bb85450afa369c008851f0b721d7caa2815b03a2408e085858c9b4f0da46d350018ede0edc1c280a102ae3bac822818306d20094009813d1b4d3f963b783b7070a02840ab8eeb208a060c1b482db1b4d3cfe39a81d11dee1744a394da7a0f2424c3dfc2d71e850b6e39a87750eee15142be80110a3e3f948d387170b721d7caa287e9035e369a0c1c73506d21dd42be852d03061eac81482c905b605c49af96572a2a55142e8923f03b6487a16dc7750f5640a416487350eee1dbc2a28db52cae1744b5083d305b6076c81141838f7e3cfc0c190af05e242120c1c7750eee15f4296908505da0b5c800907503b6177c16481831b8a054c2fa85b88f7f14b439a87750eee5ca40b8902f20ea4214a8a8f4506720b6416a90af2002076c82895671b4255e48548cc10f7e42b435e827f2155411605083690ede0edc1c29093210e41141a78a6ea10f411405083690ede0edc1c287750a8a424c19c834d210e2bdc564874102a636c4b948333045e487a843d0930ec6158c8438781117e1ffc2b187750ede15142908db1023e5ca40cb818719862e4c6de83a9259d421e3ba876f0a8a0b646d8972920f1411605083690ede0edc1c28351212540a62be88091b8a55f2775c0a10ede0edc1c292189d371dbcbd04da98df25b4c45f88bd0fe6219ca2a4157876e055c05083690ede5e7a0abceeb02ae056c1c685532b651c9628d918482af0edc82281d10a360edc82281d10a8a0e3477597010e4a36a43a0876f0afa16349a684b91d3653342f8850b02ae573a74dc38d29d65c026d4c7770a8a3a6c29297010b1a4dbcabf4725a08a3bac1c687750e4a078487f9729004a04646d480f321e936a63a0838d076e1dd43bb81d122fe36a488a85dd0b7217c4b804725a08a3bac1c6876f076e0e1481481d10e4a36a48a082daa053154c0ad908703751c961db904503a23bac3a0838d01420da43b787750eee1514008851b0e4a40a43c24725876e0e141988157027a573c01f86f10e4a0d341a8834f146542461c28f42a10f1d04ad550459dd61d041c6876f0eea15148178db10eea0e347758741205e054ca67876f076e0e143bb857d0a5a3714b81817f0bea16e438b875d1f1e22d2817c1532e52) (q (ReplayFast.packedGroup 6 0x22b230cd835201e0b5483d459180165172292c80912f90f3e7ff82d71fe90b6e31c90c2839b082419a419d801a50da0afd729066502861e787e901421d8c2a2819d18da073467d92d319ee4ad40ce80a102be33e43b187e918da073467d83cf25a633dc2a28a631e4e4a1c5c441cd814206744ca87751322057c67c91d90e6a21120cec15f0fd20f3c2a9857d033a0ad44d989af039a34942928b91074e4f7453696fd1a5a1cd416d4525935e26cc1ba87750eee1d8c2a2857d25a634b42c88a6d1ff614b4a588ef10f5218646d0968f0c6a55141c683a517de04fc7838cc103fe0cec29245918ec64b4c6968735135e26cc2be8705071a0b6a0e6c15f056a26bc4d9819d0fd20f3c2a2958d039a2e445368f270e0a1c94696441b8a3e106a292ce391c8506761e787e9033a1494523855327ba2da42a281cd18ea061c63c88a910d614846d98377130d14960ce87e90ffa31d4933886d0a4a367c0e1958a8a4b1fa40af8c77033a1ff463a8c790a32153c5b48141282a0334ba18ce8833b057c63b873512ba1dd44af91d91089057e050857d0b221cd40af8c6d12ba257c0ce8b69074e0b6e8438652839f4ebc365419d8b2202840af8c6d0a8a073c3f4818702be257c4ae80a118da16441e7856318ea53dc62c819d265a4f04523911d1ff621a430c858318dd06764af895d29ee0e6c62c415f81420f3c3f48591033a057c16d8a630a5a067c1ba85250a8a440c05089950eea1ddc4c887350a5a106c2dc8ef10ede0e142be8ef7210e4ccc9b78f072afa05c45f38cb706763cba292c991030e158c67b8db310d6160ca7f8cf1094e50a467942db830e1c1445d838d0fee447428f899513221cd43ba85450ca6106ca6f949719e9057e3f4819d030e0f3c1ba85910a8a057c0e685250e7e0b6c3828a55278236cc40242db879e1fa42c8819d0a8a057c0e6873f05b6067c77c8725871a1e1216dc8dd0faa25ca0afc5910fd206740c383cf06ea1dbc0af89a70a3e36cc402886b24ce5eb446e84eb03460e340e48da682bf16443f4819d030e0f3c1ba82db02be147c93d8db312ea201494742db85b61fa40ce83cf06ea16440c387350d76158c3ba87770a9e15142be851f083636cc2dc880510d62064843933310b25fcc2c442db8b221c940e482da8e4b1fa42c883cf033a061c53588bb0fee4474a7b928f197d0b6e3ba87771ff614b48568da12d5a32fcb008bec833b06743928db105b6269cac6891a9b6326acac6891c85b71c940ce82db171e16441d386530e6a15f484342db8e4a06741e787e906ea16442a2958d039a440c39f8f3f16f2049c19e82db078e1e1216dc59105b63cda392c19d0b2202842a28b891d6e33da20dc7e70e2e1d5a0cec3cf0fd20dd42c880a10ede06741c28b891f6a06f41e787e90e6a158c050854514c6253c93386f110da494428f95d10f6e573c65b8155083506762c885530e4a0e9c32981c303ce1bfc7de95b9033a3e1c1478f748e4b16441e787e906ea1dd43bb8545123a246c6d88ffb0a5a52c43d487251b425a3c1e390ab169536c61e787e90b22158c50e894f0de242a2392c91b123a1dd43bb8ffb0a5a42b46d08fa516f20cec5a54597afa22e2a2c8c3cf0fd2158c05087750ede1d8c2a2859719f631b437c83750f0222fc45e87ff0fe6219c6d88b890b224b4c67b459198da33ec3ba876f0a8a146c392811f0b220704a2a8a628b2315142c84db198da0dd467d85631e4e061c6e38a628b2f1fa42cb87fd18ea3f942a993dd16d2061c63c85112a3e21a488e90ff0eea1dbc2a28db12e52423a87fc38d074a4f0462c508f8a22154c9ee8b692a3e061c434911d237a408e9478c589b3f31e43ba876f0a8a46149f197291b3e31627f2c5970ec61fa41e787fd18ea291c933886b23ce35644c3c2a9184d165e1e787e90ac61dd43b785530ec615141ba8597130e4f740e68d27171e1be40c38781117e1ffc6e3d3251b61261e2cb83750ac61d8c4c386f90f0222fc45e87ff0fe6219c6e38f3f024e515279fca6b2b1a28726e3c98706ea158c3ba876f0a8a3c9c0c38a6b264a1c924c3c7fd1a4d165e1ba8553130e371c537812724ce21ac43687f924a252b43db8b930b2e330a6e3c76325a5261e3ba876f0aa61d8c2a293dd130e0dd42b187630f021e0c37886f90cba2e4c2908d15030e36cc91b886b0b0634224c3c375117e1ffc9698b931e7e52b23f4c3cf0ec6261c7f2902315be281c582855b056a2c1c3f48b090df214446e38af10e560cfca6090ff2f52229c361908e9b8f2b7c7f28987140e1fa43ba876f0a8a0e946e350ff9612144437c855b0e5645dc1b982a915a11fa647c88f50eea1ddc7fd94b11b421fa455f968f074a2bc40ff833b205942be28886f92fda530283ad075065d42b63ba83a502a646f4b94817ca1573c1cc2d4ef18e6a1dd42be82c9210e55f24c3cfe5130e42ac778473f874a40cc39f87849de33bc458250ab879e156c4c390ab15e2147c47c88f50e6a1dd43bb88190ebe2bfc6d091d9157e2c1c69dc4a91a7542ae47c88f529ee261a854c735234d40bec308634930f261c58290238ffa3f960508afc930f028457e898715bd367e1d291ba930f0f3c58483570df2156c3ba876f0a8a5f1cb73886d023e219c8c2851d15fe4e7c9ef8abf05622c1a1e7c76f079e2c2a3d4c7750ca6) (ReplayFast.packedGroup 6 0x34e46248c4d06d25d343484d3986ca2c4676090c704c2415a0dbcc3b1bce4f94239842f1d8e29d46408bf9162234e46a3851306a601b42ae812726d5010e84180e1097641cc35381b700160acc15686d3223e08440219071008e0432021ce89021a379c021944f1d8e30fa744c03d0d2a3a227a0c7e32232352c2518d5c946728cc52741b781c23d0428391cf0aa2056c83986a9036e0ad41d64f41897603846f18f4120e61aa40d98551239e14140dc82b526dd4dd60708de3097606f40a79073036606e4b1a8f41056a15448e785050d524dbe98f83ac8ec336ec3b088b2a69b56bc21d931c94671f8c1a7834d1465420e15a9082a14b144c9b54959869a0d044ac5083855a0e0a839c0e10976123c45985512b693d060708027295e5a64ad74a4f8fc6293c7a08c889def3bdc8398ff505de420a79ac1c929291efe79a82d30f7d3cd683c82e91e693bde77b8fff05c6429233ac6750cf25924927804d2746536a9a2d26f26fd4c96b7d95650f294c76005801501954bee02b85e52b3d378e1eb8de289170f541eb848b02c54bc604d825122221e62963d54f03ed4aa691285b8a51b0df420a8acea4cb374c17d5261912e193c3cc5255a146412c149902ca44b15b43b8870d0f2d378e1ea91cf02c5007e00f8de29c6b128c71a52198e2a54a28eac54f2c8e4dfa8e9c01d001e032a8d2c01123493d7e1788f5ea39f12ec24651a5a6fe4b228bfc24b276e005400e85a70b5e0844166832ca2b314b48e78153241e4604c2445e78bce2e3a7e8d03330ba058c9b9495f8a4246ea4aad733066a045ca43493383e6255484742c181c20b02402c24b2d3e028c0d9441586fa0f2c4028b69082a31d4bba8c7d12be257456f8fd1148e456463c83c5126545660a7855d06c657d4434886b10da48043fc886722b231648bf81850a7e60e498e517f832e047c0be81790a56021c6379499179545660a7895f12ba0e8c90895a903720614b99819700c2047c84791a49fa30df456f837f079620145b4841518ea1574bba8c7d06c63f4463890d922b231e4afa886910d621b490087f922fe065c08f95c518de1fbc1578bcaa2ff061429f9211285e31641c6954327c545660b091589fa30df41e5880516d2105463a81612eea31f456f83631fa2456463c4fd18aba57d4434886b24021fe48e081850a7e48448bf942e882b146c20a480586fa2b7c0c383cb06fe0d8c7e891d3100a44743fc8869238231c486c957718ea1574a568199023e02a48ea95c518dd475628791d50b093f461be836307962b7c1bf8c59276631f47e880af18e24364abb8c750aba511c63c95f510d61fe4a56811f2b8a31bc90c82b518ed486608f95f510da4944425984b0ca64aec52351d5892a12a424e8c77258e31ca7e8cc59030e4d64a238c751fa231e28e9c18721d24f04b758c7ca37715b49f28e4b1c8946c62b684e49d1f4edc125859f1d1d461672584dc9fa315747e8517f873a3162795d7290ddb1bb493243cfaeca0f3c79551778e720cd28acc37d03ad453e93395f514dd44e637891cea213551431b4ff982823fe2881d1c1221257ba7e8d53f03313d2e0bb803f02793cf67a58f3d05de0bc47954f3d9e7a0be47ff4fc3808207ca7d9c6eb1f3b14b48e745418a82152c3c94f979fa23f0c2058fc89f270f2c7eb4f8b8e565bca308c5ef2d2e184278ac3a529cd37e678a8df91ecd3c5678a8f9d04323d6278ac21d04423d4a0e3c1c726d9367e0be814d125518460a993b50c2218e260ec32d0be6367a541d4632cb206e22d0c13902f10bd660e860118150bae17585a105ea460488145a18b420bae5418f151f1644e417382eb1ea241447c94f1585aa0b6416982d71f663d548288f1495073e5c7c48a8305ba0b7c78990511f4544e67c48f8b05d23c4288ac5a922b1440e8818f971eaa0bb478a5103a2063d4c1798f12a2070b9c1748f0a85eb498488182f505d63d4a881cfa305ce3d7a4bbc56f12ed367e10782110e8254222d0c1f92fca44840078d9e83f3012cb9485a103f143fead4815b03723ba45259142a15b0284b8450ab97b60e745fa50a98e6a02843d7508f839202040bc47ab8a9e1eac24949358ad6147c26e4933837e053cb2093b88dcf2d2c4998bdb17da2fc455f81870dcd24ce5ed8abf030e2fb49268bf52356061c9268bf50e6a24cc49a8bcb014252443d78693071a4f043828a2b1b6a52c4384921729be2fbc5f584a101ae06a2843d24d1835408605091389fcb15aca654fbf8a564e9a375c2c92dc61bac9af4f838aa2151c06284b101c211c4021810c9e7f10ec9ba4f378e521444bd4853325513cbe2ad928c9e4f0e4caa54daf8ac636bc1b792248d9f0efc4188839240248bc3674843a4a2526c08f816a8cd3171467488430cd13c1e75a8ff504b2411a77ccc7906ce2c2277bc2d505b24082778c3c51e653ade13392549d275fd465b839b17112af655e835b15ed38e62638ace9bcb45141de4dc78a521cd49d04db3869a0ee26d8cda10eb1369e2b194089b3f0c0cb7c4d9b8d7a366a674c5c5006e0f7a4c3c5c10452439242cc057043601c2422c59d1bc920662b784748fd3001474b8f8304b23d6a3eac51f0a151ea62ea823d0c691e162ea823d0c651dd6294842c8e7f3efc74942898bb60a248a74725874e070cb7243e186a60f82329c4a92a2e))) (q (ReplayFast.packedGroup 6 0x331a38fc36f0eca1c7aaccc35925e556461a79598ab1b0d0c1a08a36ab0f0eec8df915caaff1ce4c2254fd8e6253f2abed243066555e62b794b2aadb34ac0ad92a1032e40f41c681850a7a2fd40dd917d019a0384a318d0d2846348aaa7d3c7237e513aa26c36718f948ce1b38c748303054403c8180a41315bc9194d39a4124cda23ac3431a710f9e339847308ea0f9ca2652438a1617d4c0b516396b60d045c2471f8682490a2d2c52d037a053c7da9471242a0c2ca3e935f0eb21cdc38f85a30b4a61ca3afc75b22c61d7a87bc39909d613a40d190f72be155061cb95412e8e0efaaa5c5cf1f21550e1b3954294332d9cc148a1893e3329c6728d7f13e227cc39893c70d36233ca7e883b176e4de4c3983431525550e19c981c9fbb288c5138a251fba286a73fc69b072e1d9473f55418d360e5c73f553f8ade4be41c18796aa6f06f4a384a8382a61d0498f83a91b7206f40dc8a8301c2058c042552986824712341c36f1a6519ce3418672aa2f0e3c99b5509837a5252a83c38f198553e6050919aa70f061c5c94877893e4e1a3e6c8770f99079e3a083a902b61ebc2a995b303cd36e63a083a91b7153de0ad81b8a9db3c8468a4b49869a0ce45a4484f802e053442754eb86d64fdc2738a3ca9cf0d9c5b454e1949a0ce452d54cda99a296a64dc73502b60ea4a678e4d19361aa40b151e9a3d25eb2a66c3411461532e91f9490a973161c43a883b289d52c61b78b94a95f0d0419c8bd0a9430dbc694549b86de34baa39c6f11f3951c61db83851f6a4b9e1db8367080137e62a381b29273042423946358a5a3ddc0de90df25ce4abc2d285ad03ba076c49c86351bf151b63738c18a8d70d9c52352938686556492888352525518ebf98d252fe63414bf9849f1a354be634292f8a8bb0d041e149d581c22752a2dc38f06de513cba38a44a79303849e4545588224bea3e4c0cd01c21f2468d544f871e0efaa21ca5b30a629329fbc36f14e14f9e26193c4a7a71a74ab453cd86ce0dbc5ba532f86ce0dbc653480d8872035c40684f128b54ca625386c89e370d0c9949558948b197452247c18de2218a353c3670d4d1db625d80e12b8d080610082030f8101d6933886d24a2219c4349201104a1ca428c839d028a0d2cad887b726aa05aca17832527ce1b942de81210eda01d26d4c34f27ed22462b181271b5102160de96c109f252540438153241a021409793732de2009c195806781ba019a356c76f0702038435686ab037619c4bbb932e903f207c78d44818d92223c448885523ce4f3424045738ae61cac1a58601093e4a0c1fb88a527a62154aee5437a402266aa04c8b7232544d60a098308e7b1cf4198508faffe57aa83ac603226904d609a908e90f353b445b473b82a61d041d28879237a5c0483a873b07991fde3fb911d074255ea321c7352c8a190a9ffc731104d4976900925ca7e7479c3fc983b0a7e55b29efc4a70cba4ed29dfc5430a9e1e5a9ddc65d094e21bc9818869223a4cb4a0c93b585421b229d7c18727e54eb6b598ec0a74f0c2c7ce519f879242c2720c1530a5a4ed439c920f2cae1d6c8c08e40a0e341c40f3504586c61e6a7b8c3ad1f7935ae2a2854f08e1217e25495008e770bf4822471f8112467a30ad35d0c5614b430a8d6a8cb71ca442643dd8de60e041ee870f0e3e1dbc2be8df10cf215bc32d873b242e4a9442f843d28e23dc42aa53a1814252429cfc741075206f49dc85530f5d4e1e06b93fea70b14b439c8615294207246b55375872e0efc4188839240248bcc3a93f0a6df0d9c1a883c2a38f471cbad536ba37e4f1a92ac39724a94d3e96181ff106220e498bc825245e4c342c3525586de1b3a242c4f10a761212569c39515a5481e1b59864a39f364c62451198926058a860cebd1151251e4a388bea1070d3c1e150718aa6466a80bc6a109425752802c86b2a3d16d609285b49e830e54c4a4d938aba364a770c0bf269d3af6adb88689d4b5c7c45b48db87260d0c28988da9d130e3c19241b7872606da69cc3930a260ef469c98069c73056c1d18739066a6124908818b03723a9c890988a9be70e846f948db91b60f0469cc5333005326e9d690a8989f0d3cac745378a7214da618c1bd20e530ae34d923095af02247df4ad586ce510a569d1453121290e1a2978491b747f41a1938685eb0bd461046918d22236c80282691d49236e13282671d791a46767901704c6430229bc53728d51416a35853728d90ed6a7083b4880328e463641b7a4ce21d441d83430781010e15981b700864dd484181c301c212eca6c80ff055a1b4c36e95fb11b6123c25988b30ca213e4282840107fe08443488c3b1bee1d7c7a092548d231d7c5199254836f010c0e193752106038425d94d9036e0acc07f82ad0dae616446d95c7091e12cc1c6854f0ca24d446f38691187528fe1b497a694735edc63d46a794a20dbc5014691978e4c5c51c83c1107248bc34884c706ce31243538a3f189e01b477046a78d9e482c521469194022b5c56a8ad30a26481a0dbc04303864dd484180e10976536407f86e30d521a9c08282ad0566447c0db86911bce2f1c51c8c2906ce2b42614ce6d201a08a48614a39978e4c5c71c8c2b186228e45678c49072e0dbc90546918c164f940f98473085e3b1c00582110d22326c64e8c2906da0e5c3678c968d23) (q (ReplayFast.packedGroup 6 0x1fe442891e7040229c2101c57f02b6142c1fa926710d22154a3d81891a5e499c43587f902b631dc68e88bb01c252320c4d26710ea20ec43591e710a21fe428992e70312420c63d419394ce345c93388751076313c63840ad9a2229ac0ad8d251a52197463a834f2b1e1f2441981bb0ff2061445d40ab8032048c97383b7070a147c6b980ad0156064c10185a514d9080e28f84a7025206f47d5810928f9064e97383b7070a147c0c985a514b1064e2bf8a671eee06f4b91938f17d102ae97385a5015502b69738d73040602b49338513032621ac19087f910a2479c0c440ad815a34a465f8f7918e906263e081888407344465d926710da49443db8c708247147c39a857f0e36048c0ad83a91fc2533c2858db906621d742fb806524860b14c3d8625247e1014a6f87b48247159c28f8d730246080c24d93f7025229b22b3c14f037a04e490a449b933a299c4cf9872840718d453541238e36147c091820305760c84660949b28c10c867908cc48577499c43591e710a21fe4289836f13ca159a101cd1706de518465d41239a22349469494a10e36147c6b98cbf0686080c07081228407528438d851f1ae6080c190838d10660ef2091d45b289e047c41984e10ff221448f3854302465afcb8942039a52528438d851f1ae619741908833197e52841a1820305750c863fc885123ce048c172c49b1a350aeea2e8bec84071cd4b17917b2ae2133ca31909c8253129c2c4886b10ea1fe442891e7107604a4100c8630de2048a094d44f14bd048e32e887d0f0502ae3538d73149a2a4ca708a9114b623944718a8b0cba0e3ca2d9379148a4b640918129106220cc29f87670ed21bf417288250ff2066419080ab0401064e933886d24a233043db948f195906261b789e4815b4cbc6608ca31afe27bc4f58343028a0e3c09392c31e3620c4419883509d220943fc91e71b4e4944192930d1176064c98986fd0dea059c15d80570406062405686590f053de6093945a9d7f12340b14e47a7ca488a65ed51714692796253865d2a0221f6227931307b249122b3d4611981081e1a1835917bd029632e93288033159c10380191be219e484887132672512428f926f26024bfc3ca811f0a9e4dfc1b1887d13ea2794054855d0a1e531c0c94019876e006428f95d51c8e0e14052814f037a48340fd87391ef224d640491e283f70edc1d6959d1f4d02962628d2b0aba02949338a72814b21ac0528d430de232f463e812714e5029608f819d076e0e14aea856b24de1fe48f38cbd03264c4c37880a91a6e24d4052878307e207ec1258ebf1895391ec3e871b1d0a047c91b83e91c8e50c6a188a72a97334ac798ca731e6250c67b58cc6a6a318a4bdf4f6b86865652723ca951b0e339c6b8836f071e145c78d4019a86249bc28f8dd30e6a15fc8d580a1266251c4854949126a21c240d786a5242e391c00c4207840e14b40a78f77037a50c43bc909113f64ce4b1a813112762024a93493b8afe0edc1d6959d2e464dcc7b5898b03fe24eaa18c1bd1d0a51c2a0fcc5903fe2f2a103c207283e4244539541f8e264ce4a24811f212234ac2ae92670a2621a4435886d10ea21543fc884b24a220ecb0d8d311a1a12a4a18956d00da0dac5fa82a51895424628f8713266110de2ae92670b0e143c5444207840e29cc103961d1a56499c43583e9086e1bc47feccbd1e63049c63e4cbdabaa369c69b443787d2147c39c857f02b6142c2b592372b9e1d5c00b818b2a8a3cc420243e98e7246a2103c57f07d24fdc53582070142466c9fb8cbd0e12391c52a855d27ee10da723c56b24de3ff428f95c507ca4ddc00885b9022a507a65ec55d246e10dc52a42078aba3ff428f873530fa1c6c91b843714aa081c0c68e46886f299428794b887d33ff4b0080a125ce0fa42ae926710d61fe421b8185032e049ca30919b18b110de050856b0a3e15fc4628555086e466c933886d24a221ac43488550a264b9c65e86f12122049ca308c58a12355646d38cc4997b144c2b584e1246e047caac8cb9197a4f4c66043e99ffa5804050909123364b9c1db838507d258fc7a143e9823e581c65f83e92c6d42467fe96010142466c7fe96012c764244b1fc12718e9424697383b7212158ee2bf856b1ffa58040508555087a49bc28f811f002232fcb1d870909b616e4b1b9377897e4ddab1dd2372c6d580628f873530fa1c6c08f92372c7e06140c682072c761574289926710d621b43fc92512c01081e2bf815b0752533c6dc92d5040e490ab1fc11f0e6a391cb1d855d0a26499c435886d10ea1fe48f3925110765804aac8cc50a7e33041b78d59207a30cc1528bdaac77047cb1b8cbe9c8f15fc0ad83a91b7206ec0708e46ac6f528494985171a095876695851324ce21b4928961b023e049cc3e8c7cac3755646635601832e5564afec36f198932d61b3836f19693cc62bf80e109624f244e285f11e6157be89e8688abbb13f40d94c21a66e3082aebd5411981496e2a3925a8d9f34cc1cb86ceab4f1ce4296862b13c21d7437497292b7d132e04484cb2b4d209e0c38ce518321cc41a08826abab0dbc69b55cd98d654a45ec55bf810e47e2adccbb730522e02adbd2430669285e1a08a16ab6b52ec4298a5eab570d345f254afa95e2f7c1a68c62ab4b0e4c65f559f84ce3a32a39c83323ce51cc455559d871e) (ReplayFast.packedGroup 6 0x54c39a857d0aba147c6bb9243066a0e341df92a11072143c91785891716129ca148b8c9aef147c04391f9023e3e74378918112b246f4419923499df0edc8104ba3826e22c241bc83710724c0c91786cb229612845d19429175932b64618ce69873318c9c58ca8986b34a44f5801704022e3c61a8153265e147c61c811f241e313e082817e9873158c0c381970ff20e54be44c35840231d4c298cbe97cb329cc298ce493f71a74be149eb802e08044f242bb872a5eea100c71b0b4a27ac2ae801713f60fa415d820117b22a8452f8393113e24f499b8c49054a28d25ecc853265a0e44677420187d252ec53994bb06de157428f9267204a21ac10087f919be2f46c4094ac85770fa415d4a8b944a06de5c281b7178927ee00b89eb13f65fa400b89eb1e8227ee15d8b95143a2e44933886f260621d441d836f0a3e1c6c9c685fb0e6a27ecb17917d0c36247448d8b8b077e48fc254947893f7499c43a883b06de40f45a542bb972a287438d851f05761c6c28f8b791ed6047c91c8b8c93d71c6c4f585a513f529661a18c3493f734a489a8a6a93e32a4c49d8ce493df0d0cbd149ed952224ec66045a5a39216924f5c017171d27961db81d128e125f6a568e430ff225f24cec395228a36ca4bec4eb200925661b78da692770d0c8e24525a672047c2929541145e3492498c34f024e07ea460c51f0e3661e2431c6f123dd1bf68488d2a8b4b1c6c09c8fd31d0a520cb1587588acf144c95044bd8d52524224dd62b0eb9106e25e93508643126424d9592802f4cd400b40198e364f3c3f3938c802f00642bf851f0b4a159c38993392c920f4c0268863127624c42ae8017029e3ddc0de8131241a0c8462c897311820d9c9a58027071a5db41de93410df9005e99c811f1276218cb24804d07a61c4c2b6851f0afe51acae780112c0e005c0898a550e72550420d8a6c926324ecb2483d30f3e15fc1db8a6b029e06f4906832112fa24c220dd3a325fa106c87c84bb23a924ee43193392c920f4c08f879f076e0c5caa18a4712ba06f4498c3ad26952396a9f91b890c74d4c4318a5526a60e4c472836b29d628f453682a514564dac99b48e5a6a659241e99339023e1c4c2b6851f11ba49c4aa08a6c8acf15fc2b392e711ca053c7bb81bd241a24c4190893b198a15740a781bd241a58d43b2897512e64dcc460838d0e5924ee2bf814f037a483419092e7076e0e140de879f076e5694b454931837a4b9c1db83850f3e0c5c1c9968a91cb29c42b38a6b11ca4b9c49886f1126b0e5c8f748e5a5ce29c41c988e28acf1c6c2b388e512631f0452a48e594e20e4c9fb88e3a5625ad2460d1e312b224c22d2c0190a3e05842d2836306ce0dac46087132672592402688e324ce06dc4348875240220ec472801118b2309c357873918ee0e5c34d87a507821d8c1ac89770eba517c5e548e5a4ce21d441d886924024ce4b24804d0a3e1c4c431897318661abc66083970d3657c43d283c10e4e1d8c1ac875d12ee517c5ed48e3918248cc877886309ce32fc69288d586864f1c8df937891830dbc1b394a114721c6c0db87c1198916962d288ab872e3a6a37ec547030a5eba2d2c5a50dfa058499c8011023e147c9ad87130ada0e5c0fd834f24e2550465146fd90c61bf243ed3392c920134389856d235252943ac87370e6627b42e994b328bd218e28f93628dfb4ce408f95a503f60d0c65f45a58dfa34a41cb85a50de222ac460883b077a0d3c63a45a58f8216923e4c34f06b22f423e0c739234d16962d28cbe8dfb0fa437e441787b2105a37ecd29305232fa37ac7390a3e45f4a9146598a1246a231ac127069e0e5c0fdc8d503f516963988393068660a446b811f024e4ce4653433799ca0d0c1b782d113e23a841538c1919624c5497941fba3ea0ef427984e9262104a61a79226815734c434e8d2280334cd40558129003106c6289955882531de44fd8d2b0a3e4ce4b24804d0252053c7bb81bd241a24d449d41298e2615b428f81291e6257440ad8a730e72513463e834f2416055e1c6833082534ce408f83e92861006605580190afe0edc09495d502ae0e140d8814f037a48340fd8321901237148f141fb837a07ea0d8c51f29721ce46958d190b4a29ccaea81b10de20c841a7835917b10c860ad857f2486142c1fa920b071a0cdcae885470376033407083208b4b1ce4315875d0de229cc0d8d2671ffa21aa0abc0ab0252055c1f485672baa0acc539926710ea567441d920b2b1a06c224dd47f0b110c86933886910ea215441d93fb2b1e35f2101c04f085d062693388751076062467794612a2e3a841538c228313499c43a883b10d60dbc9f98189054e51840d8d03d17c90626a308c38825300646b980ab0a3e04a469595d50b4a34640d881891a6106c65508a9b0d4e06be25381b10b1104a605580191ae6147c2b383e902ae06bc094820194c233bc660926706de129c0d8c86b0ff221448f3820082530fa42b3851f03622a8454d836f025106c6a30836f1e4236320d7cd77151a523c66f41579a5602ae84887350afe0edc0558c9b1ba646ac050838525ce42a4a389491035e06c4782851f2662055c3848717206e485c0ef81938522415a091c291206d02b668d94a31a0902ae00c8d730e6a147c09180a125ce02ac9cf83a90f6a1a4c0568193040629b4253858910d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196663e9853198d18b61b3897c886f424499c811f172e2da4aa18b788767424499c811f076610dc91995d730a631d224dc18730d2235a1d9cb8116de550c5dc42bf87d20afc8d5935307660e549968a7314da4cb49a9952114a90ece5bc9339023e4d4c7b58a1c866f129c9d842bf87d246ac5c79759030e4d4c15f8207066e081cba98a5a866f061c0a092b6857f0cdc5c782bf06d64d4c1d98a5b2a422a421d9d759076e4d4c0e883b31f320a9452c4337971e061c9a98ce7152a052c4f742bfa6a60afc9a98c2b13d90afe673893b1529080639a93a11b8e106c15f41898a5a1c6c09c8e851fa605e4a43849a8253005c1db82010ebe062409483370c5a196434f95a725ce157444f94bb07320ef463d834d17e51a7e4618d288cb304a43af83b70d3e569c65a8395030e15748a2865907791a7e3af8cb502a61ce40c3851f076e32a41ca95a718360d3430480d71af615ec92197fa8cb331f41a68bf48c5b0cdc00b8201031204a43af87050cb21c7c284862d1192047c353836706de4cbc6349681192519660c38cb50cb2142434f870111911c16100833703121c14396871f8f921574a5d889f0e3e0d9c5eb951718d11f260c394af30d630649ff8ce48e5b147c315875d0de2314c5f292e70e3f157444f8399077d1c1619b81870312005c100875f196a1c7c32cc72d2b9a1964382834d2cc51cb6bac8ce7238632a238fc2b304011c162ae81872cd63792380cce71b0e047c2b191b28d4f0e644be87270732061c5f28563235a502a34fc5090aba18b4464811f236652b466c87f90a1e401232cc55d030e45141de95cd067256aa31ac1630976122a21bcce730a632a220dc51f0e2e187c3ab4337802e08040c483370252106c21b93cd0ebe0edc1c283b12b4e18d41cb90848c6b2d2c1a68b68892f058c2bd8fe0886f157439c93cd0ebe2ddc21b8b5d069a4c1c2c385890a1e12545d580890c52132c99393a2886f1d7c5e2855d02a61f0446486f109b6047cab58959175621ac2878586883704a49e6875f16de2edc5dc841b16aa0d341cb94730779106e3af83b72b4d0cde00b818904021d7c19b80170aba4f341598437092e18d45c2916316b607fc20d46358aba35dc3b28b490e59125e1cb8437856615745bb8b8716ba2d24b35934e88371cb41de8765106220e498b8b84866f2dbc5c08bb7254e2ee2094c75f02520acc19b855d083652ec1cc8853113e28d43538db314a1106e19b855d030e32d4bef8a53133a28da19bc337083629345188a93069a61aa20dc399265e55ec40392510f9261ac653812722da36a40b38d730a2e01a420d8d6e866f0e5421b41b7892e508a094d3cd0ebe06dc3e086f1066e18d432c8a2502522dd232cd3cd126918d62ae8a2716ee253c5e24337a79a2dbc5118635177106de0db83370cb252ec42995b530a6294232cc69f17b20dbc32c469f94a6614c530465982824094a9a8c6a886f32a454a87051b0d0cdebac8be528861c1461c41b790124f340db869f14324a9c38041b7944e2ddcac88b8683130fa438d801704021d7c0c481391d0a3f4c6b981b7066e132c40e831506c610dc32c8cc52a52308cb408c0a8cb352ec66383632a521b9a21bc363099610dc5e28b8522c62ea41c9850f2c6510de21b8b7889970224314948b099510de5cb96b50e621c7c1c988cd25122d44917850f0b122d3c24c80890c523efc5a943378ebe06dc5c78437066d169638d85a4886f0dbc4138d86866f34a465681872a52421a0dbc1390a3e1964bb14189802e08043af8337036e15740c4836f17b22a8452f889f2cf6143c54388011979062621b880103122f6452f95291469062638d8437246e52ec41b8a610312337a41bd58d2389200631691a8886f10dc5ec8aa114be5a045434437a97610dc434911d0d020f6c53041b78ebe20040db47019436245c489870090030dbc54541b78ebe06dc5e2869f970a11d451241b7836e1d7c400883713ca2e1c50d891712261a7a4f2c343142d20063af9686836f1d7c8d4862d13ca06dc3af91a90c5a27942898727100220dc1a19289170d2796510850f1fb920de9058a1b248e289a400c75f29b90cde00b82010ebe2024400836f1b0e0cdc549480190021c9c8d44207840e5332400c9f1030e20dc4f28ce714b61d9440049e58686493454a4837b0d647146734809944656e45dc475f9ba646ac3af89e510123e749ae870923b11d7e1db91ab2041080600b820113d630d441b875e96db52b43fc886b2a3e2b561ca84eb1c8520de97381870aba0aea3afd3cd19de2b547ce86f10ebe2efc49a8bbc8ebf0edc9e68ad516fa4d742fd880902a61ce428f8b6d0ebe20dc30981af023e2dc25bed35d02a61ce428f937d2a8a17a419a854b1e492db67ce86f1010e47e4c47811f16da2dc6aa08bc496db369c43588c72296266c5d54ad5a79a15745b88ad516da2d241e188311072480491785892296129c5d6899b16fa2dfc496942896db021c5b64b7196e22efc5de92a719812db69e68b6d175b2f14aa78b8496db2b542ae851f035e2dfc5b68589229612549d28b7c96db21a443a92011076266ca278b8695ab2ddcaa78b66906f50a4b7a8bb116da2d445d68ad50d3220da5becbab254e2df26bbcb7716ce1c7c5a341af8aba06ba5bfcbb116fe4a9c5b64cef97224f346778b951012) (ReplayFast.packedGroup 6 0x478a1d8c41b076206bc9a98567083706bc0a981ab083606f4b1a86811ba61d041d494cf26e51a0600b81af083606f451d8ef90a425b042ae8d3518f22fc41cb834d254213a428788d71172342220dc01708362e4c7a08d32883706bc290855d0356005c1db93531df226d44db8c791726106c1ca8d35113e25f46d9811f2b7e2fc22b3c0171986159c63c43b1802e1a0c2ae81af0356330c5c98d330d02159ca94911d18f21b9c43483b10b0e143c68446fd898a44ba377c1bd0d9f053ca5a46bf8af61d0c6ee441f8ac202bc96e41b7887206da1d8c08902721484a458dfa835f005c537841f002e06bc1d88853172506be20f81af002e2f0cbef8d84883f005c53781af002e107c77c83b11a6a0e5c905834f18f1107e00b81af0d7e0ec420f839724ce21a490081ab11561b3c3b1854f0f4a3ce434982c11a3d1b3e00b836306d61d5433d8c468d7f06bc1d8841f002e1a0c36746a786ce24c220dc74127b61a94351876f2be60bec9cd921725921bbcbbf41af8836079c0d7462da72e1b7c6e841af8762005c0d5862d035e26dc00b83630d0626d417d462d802e541a0d7c01714de400466141ab8356005c69641ab802e06bc0d5862d0d4e1afc37e855d26e91afe2ae80171786061c7a082bb1b1e0d9c9a98cb28d4f005c6c28bb50d4e30aa316c017035e06ac31683b10aba107c29083b7037a0e5cb608a3b1df20efc9508fb5056e20c441c84e9050648049178fd70f4e1afc2c446fd9df24d4c34146a786ce0dbc65293531b051a7e3fc8627257519d61ea83d7223114963b7975f0e82054c2908ff326a64e54a6f870d11c906be00b8d2d002e149477c81ab035e4e7c9c383b10aba0aec5c94525835606bc0a985210272313c51d41af835618b429281af076118b60d585210c5a4d4c1d88675029e06f40be4675802e3be42ae811f026e04c40a78017136a26dc661944f037a20cc90687f9312d18b60d595370356188e0a781bd0f39159e00b98531725149600b85670aba18b41b386230cea14945c1467586ce157400b985306724de41c78839254248bc2878589174e129ca148bae8c5b157400b8b7312da319c340911d10d216248a584a7192250a464c4623802e249cc2989848acf005c6528bb530a6338a0d7c55d002e4d4c0d7836f1d422f046768395030e45141528c20835f15749a981af0a4b061c15d41af8aba148400b892717822e0c0d7838f175e4a84a14850f174d06ae0d5841b8762106c9338869223a0f6c00b8b92886f129cb9891c08837005c53741ab83560ec400b8a6f24ce21d441d80171df2420c63c41ab8762005c0d5841b14de005c390856d24ce21a443a9201107634b469a8397127a311c34d838110ca1e9220dc1ab0762106c93388751076005c3418437083f005c69a441b802e2a7c92a8a9c8357005c20f876f08360ec42928e4d0d2606ac1b1836b0eaa34b45378c470caa1a149338d1510de129caef41ab8752056c3a094cf1dbe1dbc00b89b714de499c43588750ff220ec81e8bf11b720cc489d8209058606ac2b2c3810ce21d520d5c9b70e4215b42bf8c472c1e159406c80e125aa009c35991b103da442c320804903561fa22b2c9b70e4206ec8878185027647048d883f11a29149600b8cc2883f106c1d8855d002e1a0c20f849b82b639341d4919b0aa61ddc0dd80e10d6617cc6dc441f94ba541c2b3441b8762107c3b7801708360d8c1b587551a5a29bc623868529d9106e00b83172a0e106a20fc017062e541c341841ba00229ba1d8c0171a4d0afe5259696840f3ee43ae41578e6a106c38d87090e6a0284bb040179e1e005a094c5652569005e00b812902ae147c2b687132672592493692ff07a60134103873926c63e7420d93a329864692103d339023e1c4c2b682070aba0ec415f93532122126c20f882b13160eca24dc1870aba0e648f0897d0ec64e0a20fd0912672047c635896f23660d8c35743b1a672047c38982bf26a6519c84883b106ce2d241d9892d303a24521d9d64907a628ba1d8d0912672047c5bb890f16ce2d1c1c986af0e620d041b188d6857f0edc0e883b70c463b92103d339023e1c4c103935328ce4244a578b8f2eb20afc1b3849b2c920f4c99c811f0a3e1c4c97f856d24da339c4fa91b30cea158496493451ae90afeb2483d32672047c28f871325fe15b4936896718c61abc33a8363259246cc9bf856124de325a103cb8f03ae0edc0e8964907a61aec43e8623040e5c7487541578252005c15f83b32672047c848852502ae18b41d88c7706ce2db21d8c1870aba2b4c99c811f0e26061c28f87390eba054c2ae9649009a15b41db8c7d0732227c8f0893d0ec6309c4be83630f3625dc63894db27d6129c20f83b11c3118b63168b908cb3107c817462da672424408f8b6906ce55045cb41578c5a4ce42ae811f02ae0d9ca5687f910d62b542c341578e724ce4389856d0a3e5744008964907a601340ce9221148e055c996462da6720044b2483d3009a067491087130ada147cae89091023e1ce45b48367172e28741a7815703f5149615f8c7506ce1bf4316964907a60c5c292462da6720044b2483d3009a067491087130ada147cae890910e720edcb3c4437872e0efa1d9c01702520afc1d990912672047c21b94dd0cb218b462c4659a1224ce408f8659030e20acb3d90f718ed)) (q (ReplayFast.packedGroup 6 0xd741c788608653021400b835d0652126e983880886533c3c65f8085002e3c3cc15838f285631d20d7c1af2bfa0ca41dcc80910ea20ec042801707570d741e141af835e0ca41d58363059d0eae49a8328835f0ca404283ab18b206bc66243aba5ce24d2194cf0f197e3c3ca5080851e1e005c15281450e560d74c15838f106220944b78328859f20244368085002e0e3c42140df8e560d143a9408589360b3c06f8085030e2024434911d072a0eac0d142cf810a0b3c24d935301be005c4048875107633347a08bf2875704fc20b82ce86b70ab45e342bd90460af2042c2cf1bde037c404886f260621d441d88692402005c042849b06b62e44a629827172e2de40a9874107560e343d983350d264dec5c5852b0842490a1d5c08501be202443a883b002e24f49728b5f054a2d2a1adc35b0756126c0a982cf082e126a1d5c0850756005a1adc2cf01be202443a883b002e021448e891b16960d6c972889125e60e341b194b10a062e5a167c0df101221d441d801726de0b3c1dc82a52f3a107e1b58c268773005c06f880910ea20ec9b7808516d10b3e00b80df101221d441d936f010a0b3ca738891168d0b3e00b880910ea20ec9b78ccd179507c629095be81bf3c3c1dc90ef01be07c42638399030e005c3948f0f059e107c68d8d112462597c349909a898f3c3c62183b9854a0edc1dc836b0a4a131c06f81f1002e3c3c5f691170c130ab469245258772037c0f888c3002e3c3c60c8ea1222e0ab46bf43b9802e3c3c4b6849b01be07c400b83990e523c3c1de96cd11ae20d409f84eb023e219c3098940828f5a743b040df81be126c0a3935306df3c3c91941479e1e528206fc49b028e0dbc0f880df1e1e4d4c63a801706a2054c3a0931f24f60e540c383b70c12149478780d71a35037e24d814706de07c41dc8f0f030e005c1ca88331b025f2c40583bf1af613cc41a886713ee27d429097832b7e0d4409881372506037c6648d709067126c0f882b307733c3c60d801706b63c3c0c383950c120ee406b88311af644740d184eb268e17ec3038ad71ae1164e25294be86df07c47879585197d051e0a3836e882f021c4394149882e3a2a0a3c2d11e1e07c46948f0f072a061c2b1982d25ba597c1df81470292024c41987f9032e00cc4d289a90b25250668292f517d924c67878b8e90570224c07436f83e23c3c69480171e1e5b5c63a41f19e1e2e3c042c49b06de256400b898b068a0d6c415880910ea20ec43492010e520e5c498915d2be2416434981f1010a30cc4a08944810b005c415898b068a0e5c404886924021ca48ae95f106b6416434981f110ea20ec498899d054e26bc4d98084933b30cc5ed82a71981262e1cb8860928b251404241f197d630c45f7405183e20142415c80910d2480400b872910560e5c8ae95f120b21a4c63b8c3118e520ae1cb882a92b3256424d498782c603846f18e2492b306f44ac4985858604724c1d2971a5d25be0ff8bec92cf58d4b884959829e483478789a71356478a1b7c95912ce126c9cf836f26a6202443a883b002e609c00b936f18b10dbe4b781bd00ee202443a883b13060dbc662951717e5260e40488751076005cc15889117b525be40488751076005c973982b12ea31644b9882b071a244a4b3c959002e126c4b3896f029e270c4e08c7d105606f41c6932092df06f47d2835b1382270c0428bf492cf0edc1d6959d037a3ef24b2c56b25091f9e3f3863292b3126c4b28967150625624b6c35b17d9259e4b294f912b125967878cbf0936005c1a281bd1f4925667878d2a929f48e440e4931872e24f224dc49b126124b63b28d588937005c4968f0f072e126c9038a6a925b24b40f38a72926b202443a883b3056005a24dca3d002e126c394894f126a20247738868929f24d4536880910ea20ec00b849b072e4b941538a2a8937126c498cf0f076e074400b95e31439126e24d8a73273224b649a880910ea20ec00b982714a9126e4a78a1d125a1aec539849b126124b6496894f802e3c3c1db8023833e008a496c94f126a2874496939914e524b6536880910ea20ec4368867002e14444968dcf0de25d6c52a492d802e51ac496494f926229cc0f38a1c927715ac4c149359e1e29aa498d3f71e1e005c53588a910ea20ec496d82b14a9106e20d887487570edc1d58b792fea0d1484b4927868a259248bc72b068a2eea48accdb174a4432489c1bd2695239624595c88dfb02fc37e48c9876e28ca45cca3f147122ae2dd8d9a895700c425548a781263ada382c2670e092246bf3801690fb088cb1e4865856a3092430d2e1002d0dfe1bf928c83f30c040fc4853805e261a41bc44d19d120ae9848016904f14845d148099152005a400c6a50d461aa40b185b88f931aa4160854f20e6070c8da4711a9261a8c35296b902c61c42204c5190811115e2af84568eef387cc1b475f8e26602a281c76f2a65035628180d48e5b09547cf471f8a322182382c09323e11c061cb8d2a8d0731743ca41e380d2078a17ac60305e91a068b584328617571418592368acf0e5c69b40e3804e038c887441b907660aa1edc3db17290ec69f29252835f005c1ae86f91122049c29f89591b5e229ca2941ab8a364f9a00bcf0f002d063e2028015031d005e00b8d27002e106ca8381af03560edc1d881bd029e48347b88dd3136a) (q (ReplayFast.packedGroup 6 0x146c91e8045088a3b849929607022e403483c860908d6117c85b8787007644fc865460984aa431c978950c8b2b15840cd81c1010a3c3c6548f0f002e321415a8ca3267232943948fb503864ebc5b745618336070404281610936049c7a1819d0a3603fc7da451b84aa3b0428d8255218e1e5413388228a375cb480682590a3514de0028fae87b73ebcacf8f548337066c40f819b002e3c3c642419b838202140b0849b024e3d0c787819b0b2a14dc0ce8e1704aa0abc2b0813d2c0e07cc08b900d24b20794965871709b2306432f83da8a6f021478785368ac30954022804b0ac23b022cac2b503351586806826704b2431c28dc16f20ad066e24d80850382049c7a18f0f1c2e095400b8d5f1ac2158ca1e87651aba146c6ad865f1ab2431c45f972d0d1a1ffc806856b24de1a24af78647030a415c12c819a8a37005c28d851f1d32333c19e90928a372ff41a99092898f093c002438b8eca0e2a0e0c49b04aa07042638415070513362b595ce87173a946ac41c18382131c1e5838b26b2511c04288091f490e2e24d808503820e2c0b084c703ae18241e58fa4898f210c24d438b8a36210c1e5936c8383218424d4085810a070463a420784aa10541c441c183820e2c0e484c71c82131c0e0838b099a081c24d44cd83820abc042838b098e07040e4849b04aa39044d386eb0a5a24cc5f683cf03ca3ffc19d897f078a503c2f3900e898f070415781c1071607242b084cd0b1a021424d8255098e305c0f2900d0acf3f0c0f9804b02f1131e15a8639098d1586266838b0382021424d8d27055e0954bfb852117da07947fb96151c8e07ca266c1c1071613343a781c1071613342c6849b04aa0ad40428567126618e41e285e7201e43340f292cb1812305a266c0851a4e126c0e0838b055e095449997f71ffe07945f6420783920abc2968255099a58547e1926b040d133690f9093201a0bbc17690cb08af38b47a144558cbe1d9420987828873467c7da4413a4ba22da1d8c52127ca392c04b438b810a29aa0e0c1fb010b1ff4419849b038202141c591df129a13321c5c08503560d842b48017015a165499e98990e06352c6a08d550cc2158405784a5087211549e14085810a226c3538255030e0e2c1b0868d002e21cc1d89007149229fc53a80af08ae104c176908c9137021400b907d1fde29fc53d88918eca35646f988b6810b04a400b8a7d1492021453f487390e6197c3308d4c90e735943318d4887b757bc86341c1815a4d640e083da90c309541c14833906634aa42ec52d0e2646ec7d98ef682a302fc8f1814d02a23b82421c255071120ce3fe836e88af198c22b405b80b606e2411d5672019207e3fe8c7490130d5c69344c79a0a2fb430384c68f7f5ccc52582108f670e7c9ec4761802e33d2266d41d002e133452b8a7b29fa12e434c8a768e0762646b1470185961efa372d38b18b11ab630093e08d4f072c8fb408587420212304c3572c4d15d636093548acf0e8c0e190fe8acb047c6a145379a5234aca1e8d268a0b1a6c3508c9e893f127c28b87310a091496928950e8a0b1a641fb85048a07543c65b449b9e1e126c1548c42898f0d54845449b9e1e07ea218c7290d3210c41fb853688631ca42ba860108620fdc42e441f802e2642204c01719f90f6e00b8b888787005c63643b9802e33ea1b7c01719fd0dae35a90c883f7005c67b40858df202120f3c01719f102b600b8a62810b158c8f240178a06005c056808506d62d7a042c3b91262005e042801706ba079c404887510764a040fd43678812104470841fb83f6202443a883b015a0d9c6199399015a005c042835d101221d441d8ea107850d9ec13801683f7202443a883b010a005c1ae928103f507363a181cc83f702b4042801706ba262c62541e786ce07ec0f38f0f197e02b478790ef010a005c1ae83c3106a219c418882505a214641db872b028a0e3c78d975b01be0c9408f86f10b7a0ae4372836f0ef21c0c40f889a86df0e1c18941fb802e02141ae80ad1e1e43bc38083bd106a219c41892010a3234ac26387292d0a561c82c81fb29e234a40d78d1b0d26047c37884bb01c212442b684f909c10d9e1b3836f101221d441d8017015a02141ae841f07850dbe404887510764dbc00b4367876e02b41c1836f010a005c1ae909286531cac0a28e88859f4884b7a40ad9e1e02140b083b7015a0744ae18016835f3c3c69240ad86520b3c00b81af015a1c841c0925b02b602141ae8861071a56cc0da40ad835e3c3c15683671c9a1a4c0ad83a90e82533c167876f06523b7c1c0857f0e4225dc4d58d1107b61ab42b2888f0be221548b280ac87b71dbc1c087550caa1c844bb86931a4a26ac68886c90d5a0b92194c2cf035e4e641ed849b072e0ca224dc017010a0d74a26849a87b706bc16793991e1e1c0469580851e1e1a9c63a4329802e02141ae8860859f1494194880910d2447416783db01090b3e16783290a4a005c042835d0ace2182292c329010a005c1ae906f10110ca67878329002e02141ae94a11a52131e96d8d2a86533c3c69480171e1e02140b083b7059e074457c8b8e859f079c0d7c1af0652131c1674503810a319400b44c78ede0e0494a42cf835e0ca41c08085002e0d741b382cf1316331a1b3c085002e0d747878d2b2d0a1822194c32906ce0dbc62c8085002e) (ReplayFast.packedGroup 6 0x17041109057016240dc10e84231d82146e353956f2c9d108e222846508d6172485f40b1825a08e473680b1046a20bc5e342398052111442988130fba211c3538a29047108868068183016208840964239a16e11ac7604221a01a430c2e08029088a09440b78ec1012200d405c87db102220bc87241838306415cc3885d92191060e09690c92ca23c14110823903050886096900d0162594478290c91cda088410d889d206d08865e3829f0a3502c609690c90052111412a828504e23b0482b86a70fb6204414c98711e0a460c058412da192431c110812d0b9a415c13084228b9b09542e68e1d2262167c81b917908911736863900d04ce108e07d8ec0825b088412a90c9218e00a42228e6d0b9a108c82b82611d82372486185bb0c7a25fc096463da24a08bcc374423a262108a2e6d0c70442403412d905704ce09549d6412d9cda04b485b4221a192431c2e690c30c7a1b5473687e5206e61c411d826b04422f1a3f2d13120ae0a643c2c0ef1e091b5631e90c90052111445588890fba221c8938a29216e1b5481b829f30e23c14135969e8dab00a4222822f2262449482b827d1d82025401580b88c7b43240148445115622243ee900d0c7a415c14c8f050d4e03ac76046a7806a45a231ec029088a22ac4438811201a214c73686bd0c7a1a9c81b821d309a0a7c0738ec08d4f40344298e6d0052111411a9199111a3b0441791228b9b43242e685d5047a1a9c736894b20ae5a4cc3746a7a1921a9c11e913104d640dc4b48bc68b9b432486385cd1cda08e481b80ef0891173680690c90b9a3b043c286d5206d1e1614f89a88dab403401791831e0a459c3ed8811134a61322e6d0c90b9a1a9e82b98710bb3460c35345cd84de1734211d037053e108a2e6c26f046e26945e345c9aa0642da224c29f1e09039e0738f04885310a436a44478056024cb6e97670165108eb4f8f04825b5d3451488930bb900a64a280288163430c2e0882f2c9d01ce3f2812c8053108c73680290bb609fc03990c901623b0449a90bf091611242e490b7224a147411e822f086640dc1fd8293088e191c82b4279a52a4f9201cc779047a1ea4c2c878503ee449420382d10e8e1c5402590b7219600e47a140b18bb609fc03982750516415c075822f206a3c12014c423201a24d485f80291d82235c13c90c310b2101c05890b70b9a267213cce6d126a42fc0148ec10846235c806841112de256485b85d904f1216636e85cf1f2236dc81b90570526432491582a522c100a649a8423050a03ac782802913da10bc02485d9019601cc04d885893db3c1485f84230b2a1b7491590c9084a11ec59584a7166100a62118935217e39b42ca8029163e129c59186dd056630a45614959805e5a0c4294449903a42dc224840d163d111e2ed81db25521a3a211c945218e111c7608935217e112c7368959084627b4861842f0d862cbc15982ad224927b673689590846101c49a90bf088e3b04863802b089608f44f690b7224a095413580bb20ae59dc3eb49ed8b8a267404989a892b3431c2238ec1126a42fc225859512b22c7c2548b2e931740dc110c221212525fe11590928847111c76090c7080e108c4c590b68dab1b544bf4447a18e040c07580fb217e3c1473689ed04ea09f46e49057218610441489037045e449485b842f088e2c7a4f6ce6d201a001c12a825b20ae026c88f80cb2192012425590b692ef5894af546d18da251da42cc787219120be11390928bc71b0c85f45dd8d7a59a2003d00d1cda178c85b89a51cda00bc7f48813102a1f4c41788590ba6177486190cb000e424a42cce6d28de101c03880550c1b03ac78245e3a01a39b42068447134a49ca058cec11cda176420380b104f34034736825504b201cc82b90c90c8e59446db82791e0a1aec8618c290b82178cb6e959b0c1902c676088d7201a00ac05887db10221f4442990c312ee3c148c18859206d25de8068ec1134a5b72211d00d04ce39b40158977217e108c861885310261f748b380f71e0925de80682670b8e39b4015844b12ee02ec86487db1022126c87249eb8bb609fc70e49e5812625ba2e4c27f11ae0f6420390bf085e267436e823d30b21724b8296c30e2a432a4d4c89b1e0926961129092933b1124894498ba01a39b401b844d106e099c93988491852086c3ef903722ce460c78243df88160f7a4bfc5e9047e4d224b7c40b12dd25de05d912b2f2d25be224896d8b7e44a24acc44b12b20ab41598c4d180e099c130900d20ae44c481b8969843e424a4acc44b0d7600ac208840d218642dc36b881d2192403431e82670b8e546a46bc0950126235c82b494d926a42fa014c411081a430c01490b6928b04147da49418532432249ecb2b01ae2ac249ac10b1f6924ce1488f04926308ec11e882291af594478248c38e625b3244dc0f31f6921ce57e8b0d07262bc2430d037053e432240fc81f15f9210e57e8833872e2c32411d74d2185207e1c78af08cc31a6c33048098d361a746bd47ff8d4243223c3c29920ad1d3e76d91ec8e0703cc78246a785323c12330cb410d3a2cd2304d675206d16567878b048ac3157c8c9451b846e40da24dd093201a616c11296751cd9117e0028ea2833733ec0378b88810b1e9c3948cfa8023126c12a808502c207040cd87791c2e15842ca819d0b2200442b68f0f12d2)))) (q (q (ReplayFast.packedGroup 6 0x88612a824e80a740dc14784388013002415780528013431c014801700a608847608009047611e2004c2211d8240dc25690c3218e014c00485be8bc31b0c4a64009a12639b40148017042e178482b826b187602bc004894c8bc300a400b8261300116fe1108ec10052005c863805308f311e480644ad8052005c8638053047a403411084899d8211e613398008847143c71a436ba09e588c75d435b8ede568216dc0412df1015e2a38e9080a7088401490c7206e3b042df805306b60b6c806805705522f1c892842304c202bc82b84790912197c6078c2308e61a6c258836a89133b0401482a9178e02bc606893508e5015e86382db201a00a400b8bff17fa122412a826b20ae02541488f0501de03dc73690bf0056015c22596a70f9d122661d84230cbe300a16dc029002e099c01a984d178e204c15487d317fe2ff402b8e6d01de042478288a7217d015e02b807109522532029c5bf0052005c1108ec1206e431c1ad8489095a2ffc16d8e6d00a604242f190c2895b3b0486382a9095a2f1a16dc02b0052005c5ff8bfd18020b6c2e687cf0fb2210441b90b7224a09541359057012a0a4405a8f05094e03dc85f448986b616fc014801704423b0481b90c7201a099cc268bc710261f4c1548c0105b612242e6c0572db10b6e0148017080e5ff416d435b8b7e00a400b82211d82431c1ad900d055a0ad461d9125015e5d745fc435b84ce0d6a2dfd03712d212264a28e6c80a717540298488895b09846d290568913252cc3844798e6a0aa4c3144659c3a5a942ef875888c71c848a041d58ca21ad48ce943503a911862a2914c88931514a3244478a8e529a213d1ff0a9e2062211c7950e2a182a1efcbff002e2b1a11ccd5b002e2cda110c221030640dc86480eb0891088607585cd206d086e0319188842717a435a86b11e52192ca16914883ab17c424641d383a61fb481541d383a6086c79d8ff683a7394410c8e60825b04b485a84111cc904b6205840d1cd102de05b90ba81cf1f8c464835314f9002e107820d0b3a002c0fb40bb8c9e1ec205bd04f04b6400a059c015001a023a058c709234d024612a93b680a717548a3403ba9aa11e201cc6e71595000e05b8003017500c62fc94f4805302c404886d30c8200ec4f5827f0bb639b43448039218600a410b822303ee40dc0059670805302c404886d3007609fc2ed86410d1200e486189eb1cda00a422280311d82235c0158053206e015c0738461217e1044059976700e1039e01484450162024401d827f13d61b4c2ed86410d1200e4861803107bd00e62f48038806327ac736844508d6372414590b7218608bc49885bf006228a481b9093107e211c42480570bca084a01dc0b10936403404880b10052111401d8e6d025a415c0738ec1006a096435387db102243940e985c1216e430c120842722c104b6b3f8090807701a401d90370846024405880291c2e077c138965104a205bc3288f051d82008405182210b9e17a4a2c81d48077403401780690162024401485f3201610ec0969653042208dc8619093113a415c11c82591d8200ec423881303d2172c17682d521963d0c8c09078825b024405885f320161b4c0148465091212b47608f052a960882048c0b1025a430c048844708c517360c98f04888f0244096897f218502e682b82952161024604880290162431c09690c3085202e47369675206e042423985e11296415c10ec2910f0902e601480b1218e04b486184291d8216ec01580b9206e087485f86c328a9087605c90370162024407b8f050522415c135960e817300a405890c7025a430c2148ec10122111411796591e0a111c208894c812304b486180b1201a0244614821d0c11024601480b1218e04b486184291d8200d41338445309a204c3ee86a70172415c04886b6885310a44bf84639cda59d44c544298306415c2148e6d01cf59d481b829101cd10a6214900d04fa111402984628013015c2f2887d082221fc4408883102e21043e9965d1452002418d90b71e8641e418093e480a701a42f9822f0422449402990b72e9a28a40188fec8853060c82b863f04b610a4736967508c7173481b44298b7611144298813102a211c3e38a290cce42dc3618463217d04b605880290dae17a409690370b9a183431e87a912d210a231ec60d093602c2306c029016204b481b85cd1d8217a436b90c70c1a40342ea823d0f52193482b863d085339b4214842708e518f6014844500ae00ac31e87db0da91936135864d258d1b5604a8261017118f620387d12db1183601480b1025a40dc2e68ec1218e11141338035272261322e6c1830847415c44d893283071934446412d816217a436b80291c2e08dc6dd821100ca018c8c4859f0d6610ec25896528163432409680b1206e0a7c782965130e102c60c190c3025a02c44f5827f00521114117828b224a0f7e76090b72e9a235c4b640b1825a4324014900d0162060c8618423206e0f7c782965120ae0964760846508d600ec85f90b7108e1b04205888321a50f7e211886080771704222846508d642fc85b803b07bd108e864900d0162108c82b82590b933b0414c860c884722740964221a18600a42228e6d1852111c208974d08c242fa0c1c12d030661c40968183206e4324b288448830743248c18f05113a1e1a058d00d025a00a422281832186) (q (ReplayFast.packedGroup 6 0x156c47988f70aee0d8c32f86310efe14e43b187670ed21ae437b838d00b24fbc5784059a52e4d54bb7942702d61c7c2fe802d00b21f34038412b86f604ac51e82b506f604ac14a87d10fb2311a3eec11f0de224ea3ecc37b24ce21b45af81c328d241c4ac593e318651f460958480852b0dec0958c490796311c1bd84810a260504a0a81870ac60d8c933886b0ff2066404994ad024a21bc981932d128624fc62282a101a6035c14a85b518824dec3ed8c3d016a332425a84a704963dfa240c37b1edd04ae0958a71056a12023c5d28f14a91bfe07093c90a0e06e2240c12b1e1e0d8c1e5878b14d6158c5368a1d0cbe1bfc06680e114d21a7425084808f170f2c2b1812b1e1e0d8c5358a6d14de197c318978d0ec60e343c547b18cbe18c23c5c39b0f5e1d0452a463192c25f1a095c63101770ad469983cb078a0dec05d82af0f9e33748c897d90e4604ac3c587b08f9f00147eb44e58ad61392318c631056a1f3c2b1837b06c634b432f92671f2621ac34687f923ce1e0c3bf876326261bc408f92390f5213ec34486410f591f3ebe3886b23ce0dec1b183cb078a0abc05d80050efe3f5cbeb8cdd232118c615a837b0c621114331868d1f2518c67878d111e1e349c692830b1a0a180432f837b1f26337431883cb1fa913961f7872309ba139417e970c8f5315acbf047a78ca6059493a96f28f0f09541c347859e4a4fd2383cabd06820d1456440bbac1e02ea36ac6d514060ce45024703a87e502236ac343069e2b7235ec76516151ade73d8e5f05c6394a353cb33002e355a333c69b0155192e1a8936687c753741f1463d802e32da306c6930ae5182600b8afe8bcb005c58545e38f4a1e9c3b287311989178636585fb2719177e4e58017120517664e480171201172e28a92d08b933b8423945bf830e2e221f1ccff07c616fa167ccc9059d16feab08b7a8ac321e48c9455f8e564e7224dc017161111ee00b8aaa88f3197c899880b0a6a4922227c55f072a291429f880a884b005c586432b86c639fa138c85123ce113a0f4d5c51a11064e32e85608247005c41940e5802e2b7a05cc0171601014e3b287292daa24da01dc01715e100a600b8a06800f226c014800b056e39b449a90bf0076430c2088f0500aa00a4003825504fe403461488532d46064a01dc02900160adc00385cf1e0a385c13890570bc6048a014c89b001639b401480171e0a039481b8237218600ec8648935217e1b04208847b1a7e10946a9403b81ca40dc11b90c3045e4034736802f21263c1402a8217000e126c01d905700a642fc20880710f9e203c0f485cb052a0bb416a90cb21623d0c83c832b1c5900ee138803a80a700a40818ec10016005c12c980080170ad40298007055e59fc82b80b92306002c8068c2901d60aa47608259178d02e6003967f20ae3c144a082af00a6001c32094c908f202e214bc1410a2650520c9c0072db201c4760802f05164032029c193000e59440299056832740dc072cf05000e59fc0c94061a14e42f414b904e801708bc8a185a70bb609fc00582b50d11002e117827f2bf6002c8a185db03ee0034145912500c20ad442280f324123a9c07244ad9dbe4aca147c12d051d126e320918c84ef191c13b85db258d1226099846688f317cc8ad8dba84df09bc48244299ac6005c59f42b18e6a3822147d0b91cce103c859426f802e273a10dc1552ee5083e1ea83d71d7d00c69528030802b1c1c3414009b14e3a32003c009000e44c480680070012005410785f304360a8c158803b2339086e8638007041e060c76082670935083e1578009046e430c86380070052005c159848921921af4014801704de194407581031e0a42fc247847b1aa50056004800729920024003900d218e432400a84ad041e086c86186bd056a307c3508c1108523b04133828e885309bca4f86510206123a10dc009000e385cb5682b504360aa423c423384ce3b0200ad0c90012001c8068029002e431c10782330d7a1a6c8618c052d225ab400a95ca8467431c014801717fe08cc37197f104ce040c7604233a19200a400b91832d221b847828065217e124423d8bfa80c708cc2f24007800e018c35d90c71c2e002411785e50bc2430a003c429055e001a24dc029002e6002214d057218e403412d800709360a3a107d00d041e0022003d057218e403412d80630052005c0048c3b051a10a48649675018e040c00390be893716fc24d90c88b7f415c8638063001210a635e85d92185018e21482af00c510a62df806320ae431c70b8009056a17242f982110bca430c2ef825504c23b04214931c8b93002403185bf056a17242efc28f0552177a2f2c5d50bc7086cb5645dfa126368c861822b1cda387423285df1fbe315a2e4d0c9218e415c13085c88b7f415c8068063218e096c004820f051f0aa45e3420fa1260894113820e80c70024031822f00c6431c82b8029002e403412d9800841f430cb498e6c80c716fc00485e30be659d4108820f00ca018c8498e6d0052005c70b860917fe0a3c2f246099cda00a400b86d70db2430c85f822b08222fdc156932a8bc7178c82b45e58456430a2f1d0c91f6a0a6438145bf8052005c82b90c7201a096c61d828d212600a400b82ad17fe089407d8e6c895b5324197888a843717bcb488065043511e62ce859f2d520842147c5d52311) (ReplayFast.packedGroup 6 0x464c3e8941b17211f460ad83a3038606e4b4f80048f630d8c7ce86f105fe47bc1c6957e8f3b48344c392aa878f0f1c7ce82ff2afd15962b283e900ed194e42d91928aeb4e9c9074565853a0cac03b829d0aca1c0c03b829d0aca33ec14e87650ab60d8c31891db0cba1204679456586561d942ad83630aca1e741bd85750c6257d48ed865f0cba21ac4368ad1147a2d7c61f87f910964944a56830b0ad6194c61e479d8eca156c1b18cfb0c6257d48ed865d10d621b43fc884b24a22bf45318b8919e652b4185856b0ca633c22b2c7650ab60d8c2b2837b0aea18c4afa865f10d24804a28985d188115d64078a6e8acb1d942ad8cfb2bea21a4900869b287104d61d181351fa10a7614e80591a610a7602c842500ee016414e85750f3a0d8c22ac56508a91e7602c8cfe8aeb15d467f8703839228ea2bac29d0ab60d8c5868a731a6a312c933865f10d621b431887f923ce4fcc425925126261dfc68c830b0ad6194c686429d86f633fa03bc077053a005c578839306c6238a14ec059084a01de02c80770aea0dec1b1829d08aa1c0c5c88cc127162c1a381c37b0ab60d8c3ce8af115a22aac32f87028f3b0dec2d2879d1866202c52a479d8f3a24b445b88bf223a48bc874926714391e769c58b5e88ab156c5868d31172e312c0c3865f0fa234642cb8a73039204e4a4a824917ea4a64686429d86f60d8c2b28455135e33044d9829d30e629b222ac37b0ab60d8c3ce8af108aa2b423cec37b0f3a30cc4ba8973125a22fc917987324ce29523cec37b0b4a0e2e1c5829d147915962ad89c113862c346988c4b0cbe61cc539926710d61fe48f393f30f061dfc68c8565262515d602c857500ed165eade886b0ff22f422baccff0b4a32dc14e8a628acb1bc42b240778ab601641b180770f3a0dec3d88765102e15d44088cc08aeb01643d888170a2215d45c8967b160d15d602c87b1102e0dec2ba95470ab62aac5af8a1d125a04e41248596902f2c24661938b17251ec62ad8cc71a6a34c42ba8a73252e04e479a8bf48f3b01dc02c8cff0eca1e7465b8511171259ec57e479d99a62c645cf839f1ad901de02c80770f3a34b466087b10aee29b23d8cb07136201644d680751a611e761bd855b06c615d43ce8765102e1ec42bb8a3c902f2c24623838b19851e765398577829e06fc3ce457586f6156c1b185770eca203c2ba88118f6230ca2bac7650a260dec2ad83630e620d2c408865f232622dc45f88bd240248bc43387a10aea1612408c55b06c618c4960865d187a0c2c61f480f9612311c405d26710b624b22bbc37b198e34d45868c4b0e560d2c93392c110d634349f9830b1a3108b6752919280ef01dc3118a6280ef32dc02c80770852359c4eb89d300ea2c5a03bccff0e621d942ad836319f60d2c960863119e219741858cf280b3016400b80770b290526302806d045901de03b85a500b20edc1c38059002e0d8c5858a070ab6144c2c38875107640f41528abe80ef016400b8149161101662bb80770b4a01623f6c55b23d11f9628f92428fb348ec664854311811f4632f80af094e4afa3e6ccb717ce34ec67847c38e36147c9c64769a21e036401340598aee46ac02c473b98662b449778b5e8d8f17ecb0f463b8cbe1b1a2bbc38702920dec8d58cfa882f005c2ca4149882e3c3c0a480171609105e3a3807702920eae7878cf682930eac0a485e487571d1c03b8cfd02930eac0a4874700ee5f1c43a883b0aee0d8cc15801715562bc46668153082e2afa2bbc0170b6e2aaa1d5c3632f8e21d441d8149002e60ac1d58a8315e10eaebe38875107605241b180170756281a0a4c74700ee2bf4be3886b0ff20d8c2bb874700ee2e24a56811f0e7618ec65b815310da212c288861319e21d9c5f3860702a61d042be85211b7a47e4abe83f500d20bfc0a4476783e232da39dc7471e1e07440cd463baf8e21a488e92ef171115de3a380770aee30ec2be862314c618ec65b815b1b721d0415286f78ab62f9c92187ef0a3a33c231dc74700ee15dc61d82a50ab62f9c94b85fd855a33e2016c02d0f8516de8d78af88aef095403b8386817704e43d4407786f6016403b80bb15a11206378896481770dec62382b506f6072403884810a2204e44548249292a21b45e38bc910ce4d5c619407780ee02ea272c249292a0bd498d407780ee01641b189b5136e04d40e494fb172601c4661839b2f1901de15a807700b23c3c5828b070ab6197c09c82490b6e2bfa03bc2b500b2072403b812b829e1e7203bcf0f0256016409a81c909ca158c5c8865f027201dc124863b2c3e2e2a272cb8f1356269caf6412b856a067c2b180591e1e0d8c0e4812b115221ac43687f910ce52b408f8249292a1cec37384e51982526468344e58a22197c66d85b7197104ae02c81c91e1e34940958cbf027201dc1248bed181218e4197c349213d04ae02c807183921cea02cc12b00b20dec568405982562c2c0958a07056a01c40958aab160e197c5848f0f160a156c2b888f311ee0d8cbe3863110d221ac43685390ece1da48f3886724a21dfc37b8059038641c4578429586162bfa038c12b140e04ac585812b1e1e2c1458497c710d221540388b07052a2bc41a5839b30690a567878b0511f223d41d2887b065e1a4c3548b03301a139458040719e1e2c14be3886d24a2219c43591e710d2))) (q (ReplayFast.packedGroup 6 0x1643d8c1c31f0901de2c0807681cf085c073475580b23ac239bc05912551cb602c92ea8dab005c36a455f8696157a103c059040d070602c81c08bbb16ec2ee47078a5620aa37dc0592e5519a629493768ca70164542461180b21bea2f1d35312bd02c639980b08bc301643aa45b780b243622cbc0592a6114e602c929486270164189431580b20c52188c05906210e2602c8388870701641c1438580b20e1227ac059309d0c3e02c830e850f0164143429b80b20a6a24cc857027911968eb8d9e886f016494d43dd84464bea1e8c6112d590e2e39b93328643156419040198a3e00621bec44d0cd10bae16882ea8193005c383407780ee0df41c5805903860324b638cc11a620efe933886d0e6215c40a2851310d248041ce87a30a7213d41e889ad00ea34b21c5ca6d06fb0f7403b855d00b2070cb63837d115221a4436838b077d0df603b83dd0192499c434837d1a690f7603b8a73019201640e196c70aba0a521dfc86724a2331cbb7816b0ff634321c5d2010e524fc442682af215658e4c2e80cd202e2faa1bed201278e330cb1c985d019a405c68f4295aaba1a6c5378a550a220e7490184a1094e12a45348a6724fa299203bc07700b2070cb6382a9055e16cc61941fb8d36178a03bc2af03f60a5403b81c300b20df43968fb506960ddc699437d9f6a0ddc538429583f6070c03b805904aa0a541bb80072d2a119422a985b07162fba14aca7117e60d1c3964077838601646608255198a2954663837700ee197c34d88972c1e43120fdc1c303375b1c02ccf0f0336016458241cf887612c4ad788c5031a062c7c1802680b33c3c0cd805906fa07ea0cdc05926a6066c00b805911ea073c14a837d06c6281c28983bf103e0f74580855925410efe0cd801700b223d40e782950ede3b7cbaf95f310010a560cd8017077e0a5458443bf8336005c02c836307d22c34578847526a6281a0e7c05926a6073a14ac363086d073e02c837d0336005c0e7881f09320d8c1df8839245e46ac24d8511254215645838b0122960a520e7c1cf03360fa424d8511002e281c555835d2579073e0e7849980b2066c00b8363086e2c2499c811f07d2005c24c8a0708ea2bc224cc017142a2bec2899292886f005c41983bf2d7a2c320cdc05906fa066c57e43818932203217ec1b7053e3a7a0e7d39900b1066e02c9353039e01641be8b89030e264417e838118760d8c53185130336219467a910307ba33ca0cdc05906fa298c0e78b89030e0e0461d836319fe066c67987f723810c2e0028fba85fb073c2ae805906fa0e0461d8363171233e40c382fd086e33ca17ec05926a6066e0e7805906fa2e242ae8f0f06c6074453185970335073e02c9353039d0ac63d884a919e1073e02c837d039e26441588cff0c5a2212158c05906fa073c531805906fa0ac467d872924ce21ac3fc8869131e264c2ae838118760d8c03a8cb702b60bf467980af238216dc0c2853f071a338432981ba85fb01641be898f056233ec4c98075196e1ca44ca89910ade19e41858cf1289633d4318813313090ac602c837d294a2f9c1f48cb7267645520e7c05906fa298c933886f260621b443382b119fe073c23382fd19e1119e67d8cf92ede4dec65b86931c990bf602c837d19f615b4233851d05fa4f8ca198cb68563073c02c837d06c6298c933886910d621bc90087f9260633e467d869b28724dec98987fb19e1073e2ae82b10a1e161c437930300b21c541be85e119f233fc25494930d26073a2f0c55d0562143c2c3886f260621a4900805906fa33e425487850d361b2c2fd87c28563016438a837d19e2178467c8a6319fe1ec49339493056221bc34991528bc314a402c871506fa33e453192670d3621a4437920126061ec42f087848f6312842538cf524fa33ca3c2d3c7196d1dde3b787848ca7038467a4631887612c4bee95af1dc10a761cc829c826b06fc09a45b790d221ac90087f930fe1e8a2cad5d92a5e509a2bad41b14e1016e0a7805b27711596483801713a11396667801715e9120655d801717410f1e1db85b6870f364c50e4059878e016415683868853425c3bb8219201d102612587e8878f0ad402c42399d66099c7f540778ab6499c002865280b33c3c03b8d2900ee01647878d2b00ee08e4195437b973a005c55a423980ee3c3c692837b047201dc7878b05188622445c7432b9e1e0bfe0fd859484730bfc03b83c71e1e2c541958238878f3c3c03b81fb05ff01dc7878d2500ee3c3c5828f0f06f6310c49688b724024f1c65f963930ba346c17f94511a4d0bfe1d1815b0e72612419a82ff31150a76418889f223a480429a85331be901de14e8077081201dc585429d80ee34bc1e3829d00ee34cc09c81c909c90f1e2d2829d80ee34bc02c829d00ee34dc6998b0b115221bc981886b0ff221a4900837b18920d8c34d943926f614fc68591c10616345a14ec077053a0dec624836316162e54538855d2b7a061c43587f92382165c68b429d80ee016469b8077053a2c2c662983314e10a7639c815b07460cc419a82ff0386622c0dc40778aca0a7403b87d1078e1ec42149425072e33e21e3c7d10aca0a743b280770ab60d8c1bd83c7188a34b431891db0cc6120468943c7878e15d23e8c5650fa2079e0f38b068fa3159414e80770ab60d8c1bd8b0714da3114933886b23ce) (q (ReplayFast.packedGroup 6 0x2ac00b8cff003202ac07a81cd24ce21b4433886b0ff221a49008513002e31b4093869b03f633ec1ab872928721d443b193130de215b49c141fb8d36005c158812702b6499c437930310d61fe4434920110aa00642ae873903f633d4070829506c60dc461d97ef0a3e1c4c99c96490ada5bd4ae78117103a496214ac197262606149fc87a483f71a6c0ad855d1c2a03340fd838d276a06ec32a8547030a154c786819683f740ec9f841cd802e33e40ad801719fe0e149338869240215fc00b8c6d056233f434d96fd06ea515c8648cfb217e1c9c24387d481eb005c53180ab803202ac0fd851324ce21b492880f51982543c63b40f58032070c05581fb039a0384933886d24a2144c07a8295198e543c65997191f490a56933886d24a221a4900851306ce543c66187292a3a4fc409f94d681eb00640eb80f4839b073435a86671fb107ee0fd8a6c842712a4300955483f729cc055855d052a07ec07080ab130e070c2ae88dd14aa4f1c466922f0b06299425a8529282248ec664974f042647ac2a880832b8107ee05586b50d3615745348a5509423c6439890dd14ce511425f8a64815703d40e180192c72617471c80cd03f602ac698926710d2480442a8c771a5a3474394951d0d4212143d040ab8d6a499c4348855077e0c840558d351a46547425087f08643328434e84a106423f2c2418c9d097e0fdc64a43bfa4ce21a480b869b1a3e31cc1ab8fa083f703d45369639019a261c0e18e39242261742ae81fb0aba239c5478a9f0d3a1284288858510d22154a728483151a0fdc08a8a8883f729bc53484a1202e14448a841cd9982144c35a92671fb221b4928950f086d03d60e180f5039a125c660801903f6119c1df8cae892f00640fd836708cf499c43692510a26543c66196fd19890d9e933886924020d9c62c41cd94da29cc07a855d08a2295439881cd278e29c4463876506ea479cb1881930f022994af48a6688a3006452340f5803203d221bc505195d109e933886b0ff222ec69741fba4ce21b49288513003207eca878c7724ce21b492885132a1e21a4900836683f7499c43492010032330466384272b520e340fd4427a4ce21ac8f3851318b233143b283750fda064c3788cbb0a3e13321b3d3c718f907361ce8a7281eb070c1d180ed855e43fa03bc67b018e109a03ac01717cd006603a8077002e00640768a63196e33ec28992670e560d2cad8886910da5654378882510ce494408f935506260ae419382a517cd03b607a807701da005c531801902b601d4156801719f633fc394926710d248044c889951dbe01642ae8cf90e424fc432d8795071a2f9c0e6867081eb4e64076c81100ea0d9c1568077002e26444ca80590b0203b467c907122e6036407a80dd01d20ac496a8ecd03223d1a1b3c01900ee005c67d8cfd24ce21a4900807519fe50ec34d85fc81db001c83880ed22e5006603a807706ce00644088017196e139c67c926710d248049e3880e80330d9c03a84e70afe056c39c96490f8600642e9865886cf01d403b80171022499c436925106ce0fa467e871b196e051428982a727262f9c67f83471b8e05b40368cf086cf204403b801707d233e467e807700ea0d9c39a926710de4c0c152851f0e36005c4c889950aba1f3491b88a319e602943ec869d19e90d9e00b8cb724ce21a490093c719fd0656253894680eb01d44068077002e30ec0ca881124ce21ac21b805908a20d9c00b8cfd002e119a1b3c4c5002e30ec40b926710da494443388690ae20ee465b9355284e468c1b38cf088a301dc408819500ea114421b4467a7e633ca228c01719fa005c3a0815b0afe0ee415986f71b7106568d58075892e119c408843700ee15fc00b926710d221ac90084b3131e264c4ca899119fe33ec03a8cb702b63b7c0ca84ad19e10656390815b0e5201dc00b8991132a1fe421b8c3b00b21574a228cf50c5633cc30880af0946047c09d8133032a114429f83d9285e39141c684fb22761da2315c56d0cf238f41f784af23aa1e6a259c811092e119c21b801700ee15fc2ae898f132626544c88cff19f62f9c03a87ef196e33c40ad8edf095b4bdc28e93ab26fe4acc2f0449788ce204421b80770566499c43492010aba005c67f8cfd19f62f9c7b2943b0fde33d43498cf101c212ca233c811086e005c03b805924ce21a44128467294a1c543ca8be7132a264467f8cb1196e486425644679022144c21b801700ee119c31587c3196e33fc9c98cfc88cf01dc00b881124ce21a441283e917ce32dc6588cfe886f005c03b8cf9092e20ac3c28077102210dc933886f260621b49288867002e33ec2338cb719e21fec0b54437892e2044390926710de4c0c415876f0e7a005c03b8c3b02b61d047268db9263e1a4c104899500b210dc40584a719e520ae00b807719f201dc00b80ad24ce21a49008785092e33ec67f869b28721d8c29c478580ee016440883e9092e1c54415801724ce21a49008cf90f0a33fa415c76f29261e5c9168758892f01642c08077002e30ec40b8945000d006638a917d0e724c7c2b69649092e1f0c00c83ef0c364dfc21b4817802e0ddc67e481180ee02b2407ccff101b1dbc29c480bac0a1b2444a8cf28fcb1ce43f283348e7b01dc15b42c5858a1cf2400cfdf21251fde8928cd080ef0ad403b47d18746070c1e6407780ee) (ReplayFast.packedGroup 6 0x1a4c1b3956914d104ce0c388a910d244743c58a6d0e8e0e94099848514c904ce1d288dd11be22a4437930310da212c433886910aa15ac30084a9090e04ec099849110ee29a2248c43b096218c4a4e86c5091d121e30088dd11be1ea49f084f909fa0b1443b8a6909625412182c1e9008622a44368867077e2e4450e8b95060a2de48d1976f17150c1602196fd16d22e441d284870a3a57141f29237097e047c1828953259e56b45a54487808615745c587ef055e2d2a228c51d2b8a0f9491b84bf023e1142242c51d2b8a0f9491b84bf0e460c14967832d085610b42f7900888cf12a430088ad0a221e9a1dfc1e90aba0efc6978a711a6e196c1f3c2af17e50efe02181e9115221a490083e708aa119cb7e83bf18f9119e53992d7148d1156021858100b20874996838d079a0414154800706ee0c8a10ec21d14e50f9e5cb8b911cfa2e520f4c2b503d108d636b8ffa83d308d402183e703d2148469689b5172650a421b8d091dfa330a21bc57d02a63c543a09557248507a611a83e7008634cc6968a6f17264cb4b01926710da4944021938706de31e45c9932d071a0504289856b086e07a4684811f0a3a0f9491b84bf08a305a4182806927d110de933886f260621a488e851300862e4c0a09415265a12a41509497276a347c6cb86552fba031c62343e78086147c39a91ab014242a4a489709071a0f9c7fd86eb23ba085421b80f5839203d47d28f9518b20b5c169897c886f49bc48d9429055e45221f3d1ab21520e3405097090aba0cbc0c3932d084e291c52a8a7106ea4f044be911d023e21a4ae2858314c90cbe0218a1d16d23dcc5bc4235856a08d469a8235065e364c6994235855208d21c3c375077d0d9e21b8c6e863f0f9491b8669097e1c241f34235a4de15ac1c48235063e061c69b8d311382270c62583770cbe115463e836f14e60ec40e481511f5e47ec004423586ce0e1c11a91ce8883144c3f6442794da109c63b443794ca342c1b7d3d524cd08d6021941b06de0efc1b88235088210dcae29237023e46044be838d2afe557a220c55d25c6160a21bcd931a150efe6c98c7a870f010c2ae8b951722246c5af892d117e48bc9338583143a50a45c543679d0a1c6c91b836728360dbe021838714e10d9e0218b9517222d7c50e8b8b0eca0ddc32f851310bd0cbe0218b92864346047ce431f80862e5a188c0fb02f1033e0678cec8583180c19742b1895242fa151c34b2b290a561778f0a846b364c697421d80860e1a0fdc5ab0b621ac424540438086005c00c8995029e06f44c894b4839b04e418741b582721c6c7e98e85103a0c520c5c4a709422734a148d4482fb5014726416b83c2076c18840798b0612a4302948480870ad400c81bf029e01e41d381b92eea03840b1804302d61cac2bb817d067e244c4d789bb13421284b97417d92ba06fc0a781b901c2058c489416b803206fc0a78079074e06e40708163248226d44894043803206fc0a78079074e06e40708163008625cc4894135aba63e5203cc2b500f103d67d28f9506363dd203cc2a9003201e40df814f026a03bc08480fb037206cc1e285470aa2062c92d8e130f3a5c9c238852109b605f203cc0f5008600640df814f026a01e4043820d05520e24402816b20ae087481b416b82d60ddc1b88c7a82d731242d9837518b104f627f8f1e826b00640df814f0b3103d62bb801881db38cc75c822b1da102ae0df83a32b523ba429094b7046a43fa021c043003102161d181b92b52066c1e68a4b1dd20e241519142808706fc1d1813501d900fe28888a90de24a8c4364019815600fc00c8017010a0064056403f83f6006600c8043074e42a415a803f015603d4bba846681eb00640558043074e42a415a803f038603d439280e10a8e06e427e926710da31e49f18c5881eb03d4055801900860ad401f8c7718e612840e183a72b520b1c933886d24a242a4050858118b204f42678c792b6205ac1a586f1023e3e247cc851d09c20c7c2a395e11ecd04f67db8f8d06323e6a07ac01900860ad401f926710da494405583a72152070c37f816301ea32ac660896b2b6205ac3ee94fa81eb010c00c82b5007e02ac0e183a70dfe56a41638c73094203d425f8fb71f1a43547cd40f5a4ce21b44338c5901ea5dbc63740f5874e42a463c403f8032010c1d3977521521144055803f14ce29545368a6f2bee383a01fc1c300860e9c37f8163003242a4ad4977501ea48dcae283e50a3a12fcba0813d007e10b408a8507036903d60558a5514da006402183a72eea42a4228855d14de57dc7c58a6481570064a7c8043808603d400c8017078602b4042c51324ce21b42928cb680870734933886b0ff221a4900885502b603d405580190aba005c1b783210562049c1b38cfb0e525474b7384f10de2010c1df8cf4808715b407084bb010a1a4c16084912b8e5d3c2a7844109f20e340218e45285e003ca619045262502162ae8017010a0a541c6836324b606ea1dfc6a1289651ec678923719e50d9e093855d002e1ce4389946727462f9c678835300da4292190c0f5039a005c1588cfd2dfa1d1467d86f10f810ac607a81fb80320f0a0e6c01714c603d615a80ab81ea144c055801924ce21b492881cd03f6005c643950f198107ee0e680f501560064933886d24a2144c00b850306cd0736055801719f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7a42908197032a5f1c435886d10ce08049f982112f8e21ac8f396c9215e3302108c51118ee309c62c8cdb054a2f2a100cc71215e32ea0cacc791a2a34b41ba8194832f02ec07a80d303d20804be3886b0ff214840e4858d032d080663c8d151a5a0dd425394ff03921a7c43541e9817603d40c383e101a6109c0c9886b23ce07a4b64886f260621a488e8a472832197425393b5265907a663c836f14dd03d615a820101ea034c05d8211043a5f1c43593f30272148402c855d03920924232881d1d161bc415481e8843b34b46618215894e3af4a7f42118402034c05d855d1a2a32ec6899297055e2fa2100c70301e9066609c852123f2054c2be927b0e820e9478a9277058a17d4108823108420c54391819881eb034c05d80f504020854021819310d221ac88e93f305561cea10aca672a2232ea100c0f501a6064c434911d04024bbc52a420181a6064c05d80f5040221bc9818869223a4cb4a0c93df25de3302100c19310d244749778cba81eb0ad407a80d3032621ac9f98201055228f2100c0d3032603d443593f327760aa462240f581ea034c05d8201056a344a100cd152f8e21bc9818869223a299c2898141282a0334996899f074a40cc3a082a1292e343c9bd8d012d7e0b3c2a1928a81eb03d4069819310d64fcc0218455043a4cb41558322832715748a740f58176364c68c40d38086034c5ca818701a605a48d590a9071a0284b848735017626fc4dd8d1718f633140a593c10846201c685925704023c8c6978bf3094e0cec0ff930d0a5d034e0b491ab01425c2439a90a90a3e02ec02180f5171a246c48e8b79060a3fec37580d323ba190c5c882150cba428483f831b208103d60b491ab21520e3405094910e6a02ec0c3926301ea52ac11a8a67070229a207ac16923560284854838d2e121cd428f80bb03263fec37591dd042a03d20c9c18724c6109c52a83e1094e3fc49e041698176010c2ae8169172a34dc68b8193198a052c874839f100e108c9288d0b045a31ec3db8a71039202247dc9205066e34ba116cdd514e204e4124419382d2064c63d8043172a147c1168e9917e63fe49c28a70845b010c0b48b950176345c69b855d1a5e129c9718588832705a469b8043172a58b42ba416981760cbc0b4851f056a010c2ae8193171a2e5c5bc8b9116d219741ba822c83270c3c1ba81931a3234c40cac4a70cba53fc43587f923ce52b43bf86f104e1064e9c58cbb198206540c941698b4a1c6c197851f017605a4a3380b10eb21d5430f8629103a138c09d82ab03ed05a619780bb008615740b48b8d172e2de450e8b910eca1cc428984a72abe54aa0b4c32f0176061c0b485130282498c933941510de4c0c1b38d1927be34c2138c851023e138c1ec845304e10d9e021955e865f0cbc9c2832f07d202ec1b38d931a3234c463e84a706ea53fc43581c90ff2189c907432f87d202ec1b3851f070e3a641df8a7318fa0cbc5fa438787d202ec1b38187070e29cc1b78c7c870f02ec1b3818707d20f8421384a729fe21ac8f3838703250f86638836f14cd0efe05d8d9306cf147c021855d171a0fa418281c92aae163430a8b4b17162e44302865d2c3d0cbe28983e0861f1b9463e42d79ea20b5c7a943058a3e010c5b48a1d065e44e43a241e9986630f47c58c44833315f418783a50e8236f478a91f924ee17dc966840482d329cc9c58a5481a7055c6da40cf874a42a205dc56b03d2144406985212a3e21b405d89bb2852342c0678c7b028640a425494be82870cfc1aa8cc52aae2fca067c55d055e0ad4067898317e502ee15a81e902d2034c288951f10da212c433886b0ff214843a380bb028606641828375305e52b46608cb9023e12a435643058a22547c434911d030e408a0ccc74702860724288951f10d61fe42908197aaae4aec31c811f1faa52b41ba8bd281770724413852100b202ec09c82af08ca0aa40fb416983d2034c0218b9502d20ad45c841698086246ca148b8b0a4215742c18601095221ac436886710964f8408f813916d20dd437c8da6819f0724288951f10da212c43387470ad64a1409c82af1476168437895c5019e3304034874d19ae12a493a4143a46e5d04a1440d3856a07a4454886d10ce0c140698d2f14e2050c66291a32ede342a0a1c1412a3a31ec454932d071a21b492885110aba1144099cd0b0fde0f9a069c305030e07a4454886d10ce0efc09996fd01a6109c0a18c59032e5dbc1b34143830e109c05088a910d24474a0c80cd265a0e3443793030f6a1a4c0a1937b06cd050e3a39237220a5c2a069c13303d2034c021855d0b02065c0b487ef0285065e021858123465714660811f12a6050a0b4c0430aba160465c8d07252e050e15786e681a70c14099932d071a05040f488a910da4944288814308a2034a0a1d32d115221a488e941910de4c0c2ae87ef05424dec1578bee81a707a44548869223a50640a0886d24a221ac3fc85110ad611142ae8d0701a652b4b30895302d2050c1bb802b2db25d9cb3e40d3830e034c0cc8377055230f2069d419012602a40928999132e0334222949701a6340c2da843b09625f744e287db0c82520412a967c82670c140c381e9115221ac8f387f910d221541df87470ad6157409980a1148e0dd4afb92d3215e065c0cc877f0a76295408f80a90caa0e943da95c52fba) (q (ReplayFast.packedGroup 6 0xa563a185a902bd099e3a181930f1a054c2d685ab010a14840cd850b0806099c09884db004e3b847f2426782a614843a181930f1a066c28581e30dc60f7c5b28105291508765a680171545078e084810b2395066e2a48dd7021603fc40c419381da4d4c2b6830502a61d0c2ce80850a424a7c04b81312796064c2d685ab0ada142c20180271dc2066c1418382833710fc3c988190aa603dc053826d0705064e7068e2b1bd2388c177874a810b054c2b680848277078c7394133869a0d4456440ed8e263e72071c0e304ca098c74b40e39d0609a47ad4071852a3c4a031c2af00c6070c1d1819b21fd018e03193b300e20ad4099821c80e3018c9d982a9288e04cc15a826701c604cc03182b5288e4ecc2c0856d055604ec3908795055214e43b983eb0c7215749308193057e4cb41c690d700e20f3408280ff01da098c12e8fea857f2d2c5cb8b930cb62e42155c9450015064e50e819314da4b8c53942678aba099c5e3413b8aba0dc409d8c7684cf28f46228c470cb6312a09dca4718fa2f2c32d8c788267018ca2380e326a607242c682b50c7204ec0998fd48277072417540e380c64ecc071813b056a08765838b0d155637fc503413b80c6038c02c82a90796159c09d420782a64aec290813103021efa09dc2a915a20dfc1e58f6103ca2afa071c2b5055201640319447276604ec07183c5040d038e2c080e2840f0aa402c856d0b860f2c10381279f7a3d840f290d681c7309c5e38267024e038a09dc3c507961484a5b92bb0262054c02c82bf0739018e03182aa823700147cb40e3808629047fc8b62810b148409d4071862a1fdcb864063856a018a035c37315bd018e031815b0ef2070c04240638ef20aa408d82af0ef2018c028806b0a3a038c628877900a2156c198406b8ef201c410e8059066e0e94154830f0d1a0cd418183150a8a1ed40358c1c86070c0c6f34335ac1e193c3da430381fe5acc34a406b860601aa04ec30301390c3e3bc806300e20cdc3a083a500a2156c18780e318a20cc6583865f2c3e2bfa18ad12506190c3e45783e5097e4b3c19683312a2610aa161d3e52309099eb329717185d0026c53960b0011087685680710ef20cda08dc05115a1038e2ad8ac9164a2cfc32f929880e301c407180630ef2160410e40cf9ec23f5c1338e9c80c70ad403140658a26143c50540638f8201940ad857f0a3e0e8c39c83350bea61248198f7d00c61c5c38485b90386046c90840658ef2018c067805100c904ee09b978081c71de4028406580c6156c15480e300ca2a9455b8aa71576197c1b99193117e48bc2c1858d155d019607180630552019456c8aeb16820dcc1d088631f39019607180630ab60aa409d865f05861bc403283732f9e0c5445f922f0b060c3a032caef10f20192161c0e30276197c031851f0e72156c3ae85fb05860dcc18a961f061f163459442c395de49fc34d88cb260618ea09dc55b05522b6c93f88cd245e16347b640e380c60aa43e086f102760b0c1878a1115d6038c5a0430f8ab6197c18783732f9e0c5445f984314290c562ad8560861f0e0457742c394022b646ff8ada82772a945538abb13fa038e1b98765088101965758aef159e197ca0b40638a3e1ce438d87c302d60c3c2bf83a302b63df4c2483350a160b0c03287e500c61bd418a813b01c50c3e3bc80512c5a46ac187439d82a625541964387940e375457843819bfe280a1bcc90f1222009a1b3ccb3195e3254b7f96f286bf1574aa4955315365bcc544431f818e15ac18f433780a20c3a197c56b012d0c8e58384a716010c6e6f99402861f0c3c2ad8b0a861f281c55585130b0e21a45868df3160d0c1629091412bca5be404b4301940a010c52d42f58a661eca167d02d1cae08947f142ab80a22c2a138caf106962c22124d259245222d211ac61b24f108765848aab043a2c32118c2191ca508761d0821c845b406484f82251ce907060e08fb4843b2c345829425161500e6a368051007108461b181c08403061c395984083d3014469441b58a26146459c4127824e1ca42ae960914da2e447fc8c76824f31f46988d2b024e29ca0cccaf1073a2c320cbc0111a520dd463a41959dae06447a4415d891a123c1ff919c828758940524127824e254a099cbd317aa32ac3028c90824b04e4290871b036a0494bbc850922f5049618a806b0625048609e8fb481a3144c0a087f52b7902ee289814124be56f204ec301129e138a035c3013125014615a80f501a634cc2888043172a02ec68b8d2f094e01ac07a8043172a014463d80d31a66552453885211a5e34cc2c695570392050c17a972480a30ad407a80d31a6614440218b950176345c69784a700a201ae2978cc480a3010c07a8b9501a634cc45488691a5e01440cc8df31a6d014615a80f501a634cc0218b95115221a488e805125de3312028c0f514e203d40698d330aba04cc07a80d31a6622a443688670176345c69784a700b214741578bf306be53a44a9860300a24224378811f30ee422a028c043172a22a44379303094e0504b8d82d1137626fc4de89b90aba005c1af884d12a6180c366809d0e4e04940908c4906f201ac028882d1a4203443dd40c382723cd2028d6f519920b3c0ae92d501060fb4061805081eb010c06980f501762e345c997c710d64fcc1548b5e81eb0ad407a80d30176) (ReplayFast.packedGroup 6 0x50c258813f283a148a09fc163028612c424583110b6216ac10786b1019a0f549e48565042a276447e8921066a54546ec813f138e12a4a0942158aca058c0a184b10622083c1ea83d3002e242407980ef1f9e1dd425488fe82870f4cb24814283f70c440fd831101ee38920a1c215062a050c2b289e311fa276c0218d931241085618a83110286168c2d886870aca410c0b180171212240c486890b094e19749d48765096a23fc28785831e4e21ac47891e725da1f020a1c311062a15940b1857b02863714a8a90df027e0cc42b289d9139623f44ed8921042a25e2198c311002e2424481890b11d623c425394ff089e0e5443a836d1076034c99b82a511d9050e2d183110b621a1c18a856502c60f4c1eb83d50662050c10780cd01c20cd400b890912065884253873e866b0cd42b24143862a410c1888163096a03dc0a143359242238414b88fc828715940b183d707aa124c3498335002e242447f89030286242a19ac9d91396271c4ed81438286160a198c31502c60744070810b041d0c560b184b9041e03cc9fe431186c2374c4c38311062a0cd419b82b513a2248447e83a10282364c19843378622374c19b43358622374c19a8337856a278a19ac311066a0ad44e8433586220cd415a88e0866b0c5418881631ba6261c2bd8dc5056a248447e89790742364c0a5833193b6108c6f889ca862b0c446e682b5138d0c466e6801711fe005c6e9890d0622005c1db81631ba6261c2bd85650a1e23446e2903f11d6542c4784311876e0c542b280171ba6261c18888ea862b005c6e9890c8623144c1cc8ddb0d7223343d28693091619d424a80cd09da162a187c875069e0da4985430387961fa217dc2a9078a0a32179c5b10b460e24347828c857f0aa4069801b004a00840098deb000a16c42d18dd30d123f5a15dc2a90711028605084bc8557474423884af0d110a362d88021049e0a161468de701a5099e13383952d35099e5cb83971711063e28891c72f8d05ae14e839917c505a614e8399077903d61e996190ebd034e7b78ad1002e30ec13380d30a3e03d41e981690e2615b40c7805926c25adcb0c925b02d6140489e924e831f2b4400b8c3b04ce034c0b48c2710ba075a069d09101a503d6568818f04ce592407a8c4884cf063c6218ad100862d7c56880171876018c6198ad12182311a121c33d2b4508269a9805081eb1de400b8c3b01ea310a0f1c55b2dc1063e755801715a1062ebfc818b203a097c7f5418b84ae0994832405fa766017c20f88f480eb01d455f41859a8e005c596413b802e2caa076cc8506aa2ff202fd27b010a078c3b793b30ada14846de87410afa466c9ed824322161aac02f884f031d017e3b7856d0e824f6c93d85211b7a02149d981e31fe6090c32087930de215f488581850d56099c1c183630f5e0e348cd80ed1e1e08249a9805f0276062c55c9389054a2a8a0c5c18b1672192c574418bacbe50a449e8559057504ee58a8b19155a2c4c28884a10f79017e3b7856d0e824f6c93d85211b7a02149d981e31fe6090c32087930de215f4885818504ce1aac1b187af071a466c0768f0f0412054c14287e724864d4c155801700be32146ae8bfd1aa25dc406b94d11149017e9a9856d060a005c290897d023e137c02f841d0316268c09d8e708557005c5ce8b6b17362e7c5a6855d0942144499f42858e824f6c93d8521010a4ecc3b78ff304ce0a941c142438d660fe412142678ada1e6491294ee841349ec0428208848714847f985b9244a1c341c192f9237108260f18209002e4ecc67c4209a4f602143a08153263e2c1c0f1c76f27664e643bb82fb0d460e0c33d92c88337126c67d415f98fe321c6468c8308623222042c0850b1a057c04283fb0b5216ac2d385ad0c421c1a0afc52102a602149d5854b0b4e15b40af819b0f2e0a0c1f5419b82be14840a98085275615f42bf87430b524d4c2b6878d03365ca44f0419b8a42054c9d58e1703e257146e08305108a37a414282f31b5a064456f415f8a42054c04293ab0a9615b43bc87990a82389c203838304aa0a041368dad1c0218fc1be8e2109b602ae0a9852104ce05fa053c017008633da042c74302a614849a98085054a082404396c10bc60ccc0798243277a55142f48dbf1c5102160a985210d7e1d0c2d493530ada0c14053808505524ecc05596170392018c15a94b7257603bc07d815f0d6a17d40cd8d9d182620246c88d7901ae2eca0cdcbc716c23642042c52103360afc042856d2686137c053874302a6078ca6182aa83c71e647a281e308c10afe07f831085571a1415b420786e20d9457e419ba6a6054c29081310b525ca410340a78336029a103c7432afa599c525419ba6a60f2c1e28206814f03b4053863903270ab41c140a7a6a615b40a98743010a148405385f30be2142c0c98295253e1e340cd419382a6148414a9342814f4d4c2b683050e86054c2908193014e4a7c3c482ab0a1615fc792966f1bc2386c1138e068557029ca458267820a4aea105c0bf087e2062053d35302a604c415581930e864d4c2b6830502a616b42d580850a423d1428585f90416009c05380970f260a0ca6182b6814f15342a4878d1b2a042407d80ef0dc6255c05341938e86054c04285210ada064c3c6826726860afc2858dd71c52042c3718c12857f054c9a982ab8bee))) (q (ReplayFast.packedGroup 6 0x2afa01cc03900a30734028403981aa0abc04081c90ffa04ac51d803881ab004c15781c90ffa14843678081007210dc0318197158902060e480d50102168206ac081056a085c0e482a90ace072a040c0fb0102085c0e482a901a6089c06a989f05523692113c9eb039202041e680fb0552225c012408183920ad4154821700b2159c04081cb842e072c1e88127845a049c11382291cc5049e9918ffe8103004c15481c9042e01642b38101078a034c0409373057610547998126854711dc081846e851b03ec49c428988924f42125c0130b9101ae1bb806a84930cec1aa8cd281d30b44074423386e60d9458d42319732005c558421f8fd2034a038c071043e0bb47af421f9f460be47a94215842a5d5c16b42159e223c4c16a8f0a80e301c478e420f85760e120fdd0e71ded07d63f188c9180107ce7068de905aa380a0f0c3cb055205c406941dd89ee14043ad41cb859e468410f823083830e3415481c101a500961e282a9004a034a071c0e3201a3aa4134901c81c7038c11990c681c709940714009801203520e0d78d03033d8412b8f86801359fc00440e384c63b5206ac0e307b5011615483cb00b201140f9800d03ea167c06a84c701a5001602282a900b23a3c1e582a901a6001406ac3cb03023f5a022c04501470aa40698415071102668908f3c808b0264022818100b20aa41c491d3059a4484376409983020afa046c2a90606034a022c1810552034c04683030026016408082a9078a186477b83cf247a465c022813107124c7426c8789055e026406a87bf2ac502361e281c1055219440c0805901a60e243c78789011a0abc125917f01461554ab1911283830aa40c083890ada193c3c9418185521a3406984150f1a116402c8181059a5ca400796fb1e79060615480d303021a320dfc78d1ded069658683871555060620a878d0f223bdc1448c5e82e700147e440538ab6144402941719f0e3d8412c8e9c82c7156c23c84eb2541057e1cb91f31335050e7b08f9505c63f6a080c101027f005c47a41019322014602881010552034c20a81df03b6078409f80631dee1e341e2861902863fd4823825b20fd050e0ee961112e504fe78789a682030aec028c95d03be076c0f0810100a20b9c1698ff48203076c0f0921e81b71514add405b81b6016c03181c9055214848dd82af0202060410641018552034c20a8063283e0aa40698f4d1ec6095c7b440db8552092c15480d3082a030c32782af20ee194404d80a31b3241b2061c2a9112d023615496b280b731d42b4961723be149c0e58c551fde4ab42c7933d092a12e40af801715de2bb45718ae715ca534c57540518552034c7ff909304ae412a012c3c9001100860a2834b0b29006e0df802116124abc00d4021831200949578020804b4904586402180c60aa4583802110ba2bc415486bd01a64f1c46391e71e5e2c2a010c01300362c2456f88f530e5006e583801b00c6008457887290a22018c19f802504262bfa012c33f0f3e14cc57f81991e2d00862bb8ade8037018c2bb8b0d0e8e0aa4bba83a727ba0e242a38adf0a420ec4009805b2e820922009c8f900a215b4080860f042a0f4c06d851100c6058c2909353012e137c378811f0026547c0a1886d131a4a8c4b8401380a215b41e98163012e1bc49a980db0aba010c08080630c1e030c10a813f00260094010801b125e246449283790e520cfcc2597a912461254046416381b6010c080806300a208541e98163023e46c43788171123256c4469417182e201441e98163023e46c4390810101b6018c10a85112cf62364aa4895a82e301441e98163023e46c439086f12842036c2ae80430202018c2b6860f0186085409f892f06be0d9a0b1c0512842040406d8063042a14442b6860f0186058ca8f814310da27e44f3898d11d2219cbb7416381b6010c0808063042a246415188d28287040406d8063042a144415480d300a2058c1e9859b2cf602a4057920912f503a61b8801081b7014408084ef1355030e028856d042a058c2bd83d307ae0f5425b82b501b618d42b286930a22030c2ac80e9004601bc2c3852110d2137c90081710a161c9c0a1853f030e1e84486414382c612dc15a8565042a1444061855901d2161c434911d1bc603341ea83d701b660940d2839513c503a61ea816307ae036c4c382b50285030e02882b51be2177a028c20f132a030c02882a901a616c42d1868f2bfe3c3c4f9890713d2198c0578ed48187014415480d302c60f4c2d883d50b4615ac1558f3f01d21ff434489f3120e05cc1bb81c080a308542888013004a008400d806300a2242c4c48043252224a2028c063042a144415483d30b620f542d1805111e20bcc155868f120607ec48495eb10da219cc178cdb11de23b402c828d018623449aa85fb2c5208ec98c41fb82c612ec0fd42ab82c60f4c1eb85b10b460aaa179c13f02c60f4c1eb85b107aa168caff929d0ad64f2479f88d111d61a246ea80db12190aae2b582aa857f0aa406983cb019d02964bb80a4842b04fc4db420f802e23e20fdc3d31d8d050e490801711d5040647c8017132903a608080e9041d04fe0fd813f0552050caff83110b62168c3458013055e07dc17982fb236d050e09f82a90622058c1e985b10b56168c258820f09161ac40a1868908e603a415f41438ade183a09fc31102c6) (q (ReplayFast.packedGroup 6 0x29e469e837700da011209ec78706423c1485f90c3216e2794760403185660cf415a84c503b613f4283815902aa053c0ad93c90496083417d86550bb619b409e827713d61b743698347009610cc01893c500b206fc184832103910c7605f818d18590c263c380170086090c6b08d5114f2139469e856306ee464c0a287310a2e22dcac192011c0a37b418e948881bb15ac06e4243802e010c6af40dd855a0acc06e800f027a131419e80eb08e504f62ed81f70611037615980e101b2037426281db004e0bec08e804b009e0104121843d077e11cc33c834700b21b4c15a86dd01e64a1c09e834b0f5904f6217813d002e107c5938b2116520db43ff441f802e39e4411836d0d4e1a845a2413d885e04f45898b0f163a1a8473c413d808604f44a88fad1a7a102c85f439f85520e121c5c3a308dd0c861048afc849b15fcacb811d83b6009c17d811c8487153c2a28047023b013c238409d83b603a404e811c84130db458541dd864248a201fcb0703ce09340218b9103ce0aa401f837118ee0ddc1268063198207749a98d8d024a090a0eec1e7049a018c6608d311baa29b201fc1e7049a018c66081dd007e0824a888a9a84130e7c6ea938b2a8e4b1454c933b152d00fe01f8c7703ce08241264243aa8e362201fc1e7049a010c5c881e7049a018c6608243007e0e2c01c8a9a8717090c9c58039153100fe0f3824d00c63304121838b267200fcaa38039152d00fe0f3824d2672018c66082431536362c01f929e8717079c12680631982047c0ee897d073e34c20eec1e7049a010c5c840b18e26147c93781dd239202c41c582aa84ab1ca42888c3683c309540f0411384aa044a069c25522bd004e00980d2824b095409240c18182034a154c2a901a501de03b80d2883b095466e41d584aa075200ac2550029105612a8dde86b70d6c069427984aa09e2209c2550bc5102612a86d0880b1bec06943038606034a201d2f901a50fb6ad080d287d7095434b43e784aa3f0a1f0c25526490f7e12a91d2803f095400f43db84aa4d321ecc25524c10f5e12a884487ab095474743d3afde034a1e8c2552d6505be12a816e87930954ab943bfa572034a1d8c2550c150e9e12a9476874b0954341405d84aa01721d1c25527c90e7612a985887130954b0a438784aa53ca1c1c2550c9d0e0612a956486ff0954b7d437d84aa5cb21bcc255112d0dce12a972686d309546d1436784aa36921afc255223d0d2e12a95f8868f0954afd433d84aa449218fc2550ca10c3612a911084ff09fc06942838506034a13dc27b01a509f613e80d285030a04069427384e6034a135c26b01a509b613680d28617095487741eb83d6034a0fbc25503ed0ade12a82b6855b0ab406942a7854e034a184c67d01a50be612a868c8197095406542c384aa1a22152c25507050a2615280d2817b02f4069424f8d0a034a063c0c701a509363fe8d24843f052c30e4215a0d2009a102c2f90eb9078618682c2832f0aa40cb87212c29072686190931e865d34102419184ba412c79690fd20c608ac0c889fe837f39b472e825d1c65065e15481970bb607dc892804b2361065e04c879482274494afd911b05110266089830901320aa40698415032e3bda089c30907960aa4069841500b206fc3748113245201c2089c1bf0dd216bc2d4830901320f141e582a900b23c3c03181c9073a456412681132f565f6469341c9837e1ba42d7830901320f2c15480d3082a0164038819d049e07820dfc30901320f2c15480d3082a01641669729003a01c43c6840882270aa410f40999de20f140df83cb0552034c02c8f0f2d66044c04c878d2dc6018c2f3830a8133026408981170552016488d83cb01a601c420a411381320aa4b5982c70b6e016488d83c50796034c20a81c902263bdc02c81010f1a135426d870d0e3a0a8c2a4843d00b617d422f41c98552016488d83cb01a6085420a409985520b1c05f80c500b2446c08083cb01a6105415f82150796016416380bf0202031415f82a92236034c04c8414837f0f2c0df805902020b1c1e280c503910b1e15a8004837f0f2c15483c51f9a0f2c02c83c5058e0aa40698309082a06fc1e582a901a61fa4184c2a900b2449418497d323610b1ead490ff058d0c063fe8b050ffa34ac15a82110ffa00e415480d3055e0c7c5498a2315221f44496841306010c7e15480d304221ff418f8c1916aa30543e8892d08262f7a18fc7fd063e0d1c65f82110ffa1f445c7431f8ffa34a415480d306ee0844849401380260c7a060c0130181073e00981ce866f004c3184031802600c219ac01326d10cc600994ca862b004c4b341578026055a188c0130ddd0c0e009867285f7004c77042f98026493a179c0131b610b5e0098912859f004c8b742bf80261262155c0132af10456009811484b7004c385423980265dda116c0132819089e009872c839b004c6d041cb802651620e4c01326e505460098870825b004c9bf412b8026486a074c01325a90356009910e8103004c878405b802616e2013c013004d01469878b5904b608e2022c12d1ccd00e6157803903924d4c02d80810552034c1b88fb5002600e40e482b526a6016c028808101aa0aa42f180e900c601140a8812b032f1e3415f412ba6a64a7c9148ef681d30aa407480d281ab3ccc1c682a901a60dc4bc640818102) (ReplayFast.packedGroup 6 0x462cbda42bf81ca2b820c0c1811f690a5671f82571c750a1e07282b518d900860a280170782245c4188835107220944339251245e0c943a997ad0b7a0082139c393078220c441c9201245e55348fe42458a260914675426b9f6a3f5c1328f6084a70d643f041b580d2172a0d7c88f1132215491793d30a62160a02dc3e5246e277497b870d087a016a0b6c559307d059e1db8359078220c441a883924024944917816709d613cc3d185330b0e0bfc1ac83c1107248bc4189201106a49440b384eb09e61e8c299858706c24fc40d7416780d20d640b3811f02da13a4289940b04a606d41b081ae836b144c00b81b526722cea129c4e927e1093612c851a81eb03d4b24424b80b20a5203bc4c500ed07d61a881f4811b0234142401b8086006a119c3710465091e10b84288487040415f4211802e0ddc1b88c8a841b0aa41dc42099cda39ec3bd8e7681cf039c527420780862b020fac01706722bda0e4cb19008635720cac20700c90646667804315e505ae00b8351069e284a073c2d101ce07d204cc2af0131057e3bc839e82bb061c2ae806706c647320aad05105b605fa09ac1351f4904ee15481338e260e12047c407011d04c61e78066823b0d8c0888115002e2d344018bdc822b2a8c03d8ac08227434480782e320f503c635d84a7094204ec07841119e1e2d5403d8bfc81e34b7c2508d44817f005c09940a38dba4d7203dc07b002e2bc405f80a3076e017c1c240dd8ef20e1205fc417014601ec00b806706c602fc5788b09161a14b40b4834d157e3a646158b06817f105c00b806706c605ac58640a3872a005c20b8a0700ce0d8c2898141069e54ea03dc07b002e0d8c0338339014605a458640a380f6019c19c814b002e3c3c1b188c316790276098802680f7005c7878b0500f6005c1b19793161101ee1db9091070901ce335833480cf028c02c806587862b7a027c22d00ce009a019c38f19ed00661858cf68027205c19040038062000c00984b101c210ec9e495af07fe0574358831d0c9215ac1264013800600c435a4003803249a4018803f0006005c0218d610026084403990c906ea0ddc64280c703d6065482890e30ef609fc87040138d261a644ea8d50800700c401f80030d262754330400380e600c401f926900062cf42ad8013096203844e2843b279248ec2f88b290d6212a403c864121b62b3432f8288802700fc35a8b35094243740858fd8800701cc018803f24d2006401981db0ad6000c58a804f0d6a2c4c250801321ba143c25f8b0e809f49a458a803f096203844e2843b02ba48ec794804f161e031c254878701a65bb2009c55b0eca128403d8584800701cc018803f0032076c22280650026141c0ac8155029e056c9e482fb0d6a3b5c04e90c906da000c3eb843504d609fc833824721c102761b180590daa057a032d269160a1d9442187a5119a48bc01f855b0b0633ac0328115141501969578afe802700fc04e8013037a5db40d9920d01c21ad4a14806521ba03c418a4013807e50dc4348831072e156c2c18ceb141657d48998013142502769348b0480f721a490088430f4901ce2b59269006600c400c824316362d1401f81db0d3601cc06380bf0f0e037403d86b51e5212c421d93c92b5e48ec19b838709f2027206ec5db01a601ee10490c880e749a401980310032090c5a2803f0d362cec0ed804f1dae01cc3c390c904d20974870915720cd01ce5a28b1b072e1a6c867827f04f60a24bee90c915961a9c250907516860eb41f488b8809f1ad4794911527925f741ff80d3060500ce934803300e609ec06e403380320a942b7804f02260e8c03d8017006200fc01983e10096011c0209209037e001c1b286b50cc254245018f4902ca428a027c04f0cde176c2b78059006200fc03d801703b62c3439083a52bce104c0fb8a0705e6607c584404f80b2013a039c05900e5037612780c707da1124144914080f701ec00c8cf680f700640218afc80e7093c027c7210f2900ce00c8031088a013c12780c707a609cc3ca803f0d6a0fb43b884490ee6118426d82530986007439082cd014e198476b90c921023d24001811100660b74039404f8ade01ea00cc2a9009e047400c807b80f60f6200cc0dd0062067c00c830080f701641ea40198072006435a81c300f600fa09ec2af06cd047601880dd0d6a070c01c819f0ade00fc180801900f719847ec404f8062037435a87fd00720aa40cf804f00f615bc01f83010032198483380ef01d63b5c12e82bb001501ee027803105520abc07580f7067a065c23984710bb610f4161404f83b60c7402784fd045a012c458404f863a070c10d803101ba1ad43fe80390552067c0d981b90a8e154401f807b097e04740258047009e010423b83c5055e002c0cb8301083a006436d8661037e064476b411d838606cc2a88547055e0aa419e81f70bb60a8a03dc5510a8e0aa408e813d00f60cf420a85db08dd04f62a8854705520434157828b067a11ba06ec1c3006212c4070843b279256bc0ae821b063a04742838df880cb12a42508b20808b01942c54031855a011401840578ade0cf40fb828701b65b6a022c56f0cf21314159833d08e6036cb5782870f3500c626282b3067a00c4022985f0516015a022c2b501ba1e1c159833d098a5d744f586dd021a10bc0e281bd027a005c0218bfd1abe)))) (q (q (ReplayFast.packedGroup 6 0x3e740a98155201a0b54176907903ba3d0a008ce172126005c0088f0f0e6a321411a833b06a6139453c8f9d02a614b40aa924330b504c68068e172126005c0738131002205643a081530266432c1778bcd190a616c293924282b3092462d8bcd06923222099d09301ce385c0a98741230255f483c852705aa03b4652413181ce005c0218fb502ee39b41128c012a722d3208ec32119f9046618e827e822b13eca5e411186d60c0c134825f1d5903d63168794807304140bf8153029a00e408880f506e9044602c82cb00ce0f3c07ac2a504f503a603f805903ae083a05fc4db09ae57440a140b180860eaa03fc039026601fa04bc3e3014e21ca03fc07f1f3a14b402c806726be1d648e48733012e323c0fd409780ce01640bf8f8f05920b8203fc52d00ce01fc04b8759239205fc11f8f3c812f00e4099407f80fe1c4c107407f80b21d64317810100fe1ccc101820f0c4a0aac09691b880ff01fc10740858f0e04ea03fc52d0eb6136cb2440158cde005438a82f280ef0aa41bb800280d72d6c03d8c0280c7044408a821d00f6057451640259cb20984717401b80b2025c8ba40058f960014580800315fa2c34398831710e60afc012819b00362c2cb5a984725122334503850f245e2bfc0b68139099600fa012c511068a09ca00dc00315fa4ce49a9811f0362281a002c00315fa2c3400288db140d00165868003000a2c1c57e88f528522bfc00d853323fa2334917914a8037143c0028b070952000c5868731062e21cc901950b0d261a6455589d5160500160018b0d0e620c5c43988f500b62c2cc238a072852228457f4003800a2c2401c8a070a32000c3fe8b0500c62bc400d82b52eea2c1c5559821055e2afa00dc01b056a2c1a00dc00516121ff45828b0b0072281c031827115e20aa435d865f21420abc20e8abf23220b02002c2a911ea1ff4582806315e20ad45838005041e2c2c32f855b00362aac0128039140e56f4434886b223a479c1cd87eb0d7210e4581877d00d6096c37887590d8e2bfa012c01b15560ad458387fd160a018c5788b0d004a0c8c03b401b8ffa2c140028b0b056a2c1c0318af10036281c289807f000a083c3d8407f961a009439883230332078a002c00511ea03d2002c2b511ea02c40024003856a1ff45828b09161a018c57888f5160e00e450381a504e201fc0018b030d3212842b98f372bd22bfa03fcb070a22018c578908f160101de9d8853505e900960128aff0ffa2c1435d806311ea00e425f81a500061ff45828b0309422c3434c86bb0d6a4372012cb0d0ffa2c1435d806315e21cc447a8039140e06940018b03093e14cca2240038386000c154843b0962275407086ff2b5e086c17d81d50049016e2608b0511ea0ad4262805b15fe01fc93286af00ee2c340cd84f90a421ca40118aab2792512c581407f856a064a03bc07711ea130415a86af033619e42b586fd098a01fc39093530bc2138441e802308c203a4555815930bd01fe15a88f50d5e066c9328b0d0cf2131402d8aff00fe0fc41f78afd0ad61bf42608b0515be06541a88169155615fc116808505664422042c2b50cf20404042857b07a6072c1528e12810b0ad408084c500b62bfc2608b05160612740c98101098a016c15a86af055a2bf456f836521720acc19b407f898a1304582856b077e440423781e1054a2c0c18f849d016d016e28e805b07ca185c9b84037841e0d5c3c480670232460426a82891e1e0aa401b81310ba2047c156918f228e47740428f2504ce091c08e4037850209b41ab85d1023200dc2f78237231e18dcc1e96970dc214741fe84db085900de78780670552083c08c8357014e1de4141807f006e0e1405f8355039100de850904b1d72025431f803709b6426203fc283054e085c0338119041e0d5c8c081f30f1e0aa403f8fff2142412c75c85c7049a136ca54407f848246042e880590202019c0fa816b02b6092c199832d260a43cc16780f3035a01fc885844301390e160338f0f017e081a1abc119041e019c77b805905063caa0f8c5bf15f9027609b809c8263074409a411980ce3cf4154806700b217441ab81312dc6448408c81f1055a0a2402c918f01ce18e42f685eb1c1a45921abd137079d07c63c780851f5214840bf81f12ef50cfe1bd84a7046105ae0b58b1906ae28220fac1f516320cfc5794037806e1714226912c84670a1c63b4211842208cc15f43759e7a019a11acbfd002e2b12101c52d0469072e257843b0cee591c0e540418082080a1a5c287076208ca1a3c5290eae5bbc095433783362afc3038afe80af011c02b4335867a11ca124c249069a0d4419c8be084930924600833f17b9081e1038bfc8197103c44187d30b99026e04d80ca864b09747c3432186ea2bf2010c35d0a220e3c010431d847a0ada18ac34704fd0be60728a48858f0aa400589eb20a5070606182b50552001417c81c120a6065e157819683830704157828a8383094416380ff03820f32185c37f07150c061808fac85bb1b0c36082dc86133dfc7d582571ead09967ac8e9504c63eb205bc0b70612097c1328fe68613417412b901286073b2c12e905c8603628c7c08e9504ae0a2c7ac42e385c63abc134906085c7097c12e8ece85bb3b4c862826320350b6e07183d103150b4617c8645277e175cbde42cd84be3b52161c31f0706) (q (ReplayFast.packedGroup 6 0x6ca052c19b04b2029412541b3851201d2052cf0f0f9206cc34980a504c2097c08e42618006005c1b682ff160e0a242ad807900e90296001801709620bfc5838b010a1e02920d9c0e128ea52442a785530f56123c283810b0365097e0018017179e0bfa0cdc0030335096e001832a84b3000c0cd90910bc9095e00183ac849b0c3c675424b8c12000c678415182a2092203ac00300e9092608081578a3e1cd40ab875a848f371c35286a30255090e00182b684830e6414e83c083ab03fc0ea405181fe0142108c10b02e105360018210825f0534097817e80ff000c4c084a7095201fa11fc00305fd08d6001839907825b2c14e814b09c908b63b785390201006600c80038ffa000a000c001051d03d600080f4802b000400a422b80020d2a112c00129c504460008110843b0004132421980020b7210bc0010601083e0008948816f000405b420d80020b42104c00125d1081e0008822837f00040df4009800200220e9c00103a50486000812080c30004030420380020d6a0fdc00104f107d6000853683e7000492d41e980021a420f1c00105d50786000926483bb0004c3841d780021bca0eac0011b85072e0008df6839300043cb41c380023bfa0e0c001216d06c60009030835b00043cd41a580021e620ccc0011cd5065e00090c883270004781419180023ec20c5c0011c2d06060008dca82ef000485c417580023bba0b5c0011ed1058e0008e5482bf0004780415d800241520acc001209905560008ef2827b00047bd413b800238da09ac0011dc504ce000908482630004760411d800242fa076c0012185030e0008f0480ef0004858400b80023ed2001c07701da002c00181970185002e00082a9003603ec005401b8002006c58840ed818604f415440c3800201dc16d82a880ef03b4061800300ed041e82f825d1d9901de000800b01f60b1a001c00300ee07a2076c0ed038103e61bc80b081db0004154856f07b203b2040c0010ade04b4040870f0f2d0206000812d01024ba2076c197016300040768181016103b600080b101fe414a074c43b2021039e0a6802681c700047d540dd80020c22003c001000d031e07f80bf8002414a05ec00123fd02d615f80e500863212058c001049e031c1424099a0c609747684033903e005c0218033032102560008e6c811b000481b40858002403203dc4fd00f501fe00b8b1e80f7207408a916480e30004863406b8002405485f825720bd019e20088b90239018e15980fb1b920cf4217405980021e52028c00104d500f6000818a8073000434a40378002038a00dc01b20ca09a4759401b84ba0b32008c36d02c5003e21e82a2800303a4000805902020c4400780710552019c0b58071003601fc731904b050209ec75c80371ffe02544ac909e801f01c415480170162000603882a90072000455580710552000403d8afc800301c41548f0f05fe005c03882a91712003c000820f0a220d8c3e2811f00e20aa47878023115221b4433801700b2019c94f856d0de20c14a608766801f01c41064001802e01c41548cfb000201c401b4001801e01c414182a9003601fc0338f0f2142398c8258fff024e0a2431f85c71fd20874031823510262054454954902be1f4c3e3886d00d600048b886650a4215b42c9400f802e01c4154801b00ce01647878363006e049c144800f1802047c008403582161f3a00dc03500a203e400d84f5007a019c02c80bd0486045c09a405189ea00d403380f92c95006e00d82a4806b13d401a8eb900ce016475482ed05aa3a0475a81171e963a7200dc03500fe016403382a900363ae427a8ea905de0bb416a8ed91d023c1c08b91208037006c15480592ab601fc07c87ce8037006c03f82a907961f3a00dc1c108da11ac02880671e7a006c77b40518f1a0aea01ac05109ea00d412c81051ec100d60288035050603bc784829921c259d4148904080a300d427a80a900fe4194141810502e100d627a80a900fe195402880ef021200d47f58ef520be171c453844b0e0a1f7c3e3979720ce59d48138219209500d60848105006a112c7e74035812a13d403f80a90caa03bc04680350fbe1f1c04280dd22e1021677682990522407cb3a8fe2806b13d403f80a90caa014408280b5006a3d8203fc26d00e30a9404c820e807300e403880e72672083a038cf0f00fe074403380bf2672021403840bf9e1e01fc0e88f61042e147c0338059017e3f14b248787050604ec1da8fd7028611348ba8e9c81cf3c3c03f81d100b20c1c02581171f2a039c1c0813a81cf019c7ed82d91f4900e6787807f03a2083c28f807f00ce0164389856d2c9257448a08142801f003c074800f002e039c0ac852100724aea008c01706aa03b428882070f8a2d32007c0172126003c073815902a6004408391410262432c1788f43191e012c86188010a423914b8a8c011ad208ac10481771f6904c62908154820f005c007909301ce0564008900d05da04c47a1401182a6385c1438233179a322430190c30c7214ac9d5918f0c664644b0985d3218e322c32e832f1901003e00b80110b02010c775800f050e08cc0038fb502ea05dc3098107056231fa007c0110b02010c77590930266003c865935f05b20bc4399907921ce3d0a007c15d201a5be4828800f0e01057616a82ed08ae41e2099c0110b02010c775852d2126) (ReplayFast.packedGroup 6 0x23412584bf081205ac14f829102b9026e08c808481270de4042c085000e00f404980010316024c046c03d040d021601e809300021b640388049012a02140b181c101da04c4046819701961772049c01b0092175411e864d011a065c14f81d30185012689880490126042c0fa4093807a0da40004049845e00f412183690dbe000201ec115012600e4159833d0422012404d803c8423024c159833d03f3045401b41ab8356001a0c6c7210745062e264824a823b08440e5404f831a45ac0274115805e024e7878006805f1b7c36e802f01da062c08e80950822092c08a851d0566024c21940f181e20b940c241998ade0c340d6402f805e092c076809508220472042c0ed012a088c046402f880e000435d82ad05660cf40768085012a00bc0464163880e081c01c881c805f170401783dc8277058c0cc829f0275057e0af840f0385074e079800a82ff054c0bf92432afa07e40e9413d826a0a6409e4215829e085210dc6070335000621780010495085610d8214853b4ff4ac0863884fb09f419e8ed1020603ec07f842f04960a74151840d1f810a8e76882a1820603fc7e3429d9da203ec07f8e4884fb09f4768428f881e092a142c1410a260d64705428387f2092a140d81f033509ee9259365077907660ec80171565091e09c91f883af18a46e387350a521ee41238719068e169c1984033941a005c0eb402580020444171840b082200947374003800600ca04bc003012d09e6001876084e7000c19f4119800604620f8c00303e108ae001822a832b000c0ca4231800608c2138c00306f5079e00181e6814f000c05340f1800603c2032c00300c9004e001801284cf000c133426f800609ba0c2c003030909b600184e484d7000c31e40ad800602b2134c0030901008e001802284cb000c2ec42638006210a033c00300cd09860018e9284bf000c47d42598006247a0e8c00303a108ce0018cd48443000c6a74213800635120f2c003199507860018b1283bb000c64141d980062e6a0ebc00314e907560018a80839f000c4c941c78006263a0e2c00318d906de0018cb68367000c679419d8006298a0b2c003132105360018b148243000c579411780062c72087c003190903f600189de81cb000c5c440bd8006287a05ac003075d02460018d6080e7000c67f401d800633f2006c64704420f24006801d11c900e601c82b3067900e601c809100a100e604880390a9a151c039409188d619b433c86d3012202d419e822f0006004c0ee40bb864a3a7205ac091017d00e6159803880e70b0c00d4039898a01cc05e833d007201d405a829b08b600da05ac287029a07940424073867a00e405f803906f2118201cc46908d601cc37e82b3067a03fc18680388127141c921407388d61174234855505360e8c0ea40558c5214a438a82250b2e4bfc039404b8112092a015c0031f4a002c0158f6105ce039415f82f900964d6405a8c8516d6144c2cd82630511012e001800b00563d8417380e505f20afc119811f02ca04847279359190a03f40458fcf0952092a015c003001600ac17482f902ca08ec727402b8006002c0808f1f0b2206740259359004e043c08b8f9503b20b4c05a80e5057e0be4642896316d6144c2ae859b265a0a5c05d802b0632015404982bc825704ac9c641af80061d8458141a98a86153c0d241a79faa3f3c2058fc483031d040ad939482fb0e5406b84a10d3a06a40d388210e9213c429e847e82b3061c2ae81a9034213ac27895250b0902de28e8083288102962a2919a80f30d94072406f800601ba030c00315f901163b7853902020782016c35d06510086001802100c2005c58580790496029417f802d037a281c1ae80451606219458392c122961cac4378af1260605f2022c00300c201e400b802d037a281c1ae824b00422c2c05282ff0a2a1274022886910da209442a80b7160e1804c119550816f000c0eb9399103e2c0457882fd0abd00b6001806100f2092c01080171616029417f88f5005a4e645788345016e2c0c0ac81e1160d056630081af13f502de9cc8af10e561dbc47a886501c22c1cc3682130a8e15640e78b00805b000c03080790496008400b8b0b014a0bfc503835d005a2c0c43280e1160e12a4960872b30362bc41c694f6805b000c03082ff002e281c03c8021049612741fb804510d221b442a886724a200b4578815b07523934a0081b8805b15c428a801701be43b438f9867284e17fc26884d303020bdc01640a5802e0714a6c9381273231540e38b03160e2bc43068a0680c3000c57e8043266a0bfa010c0030656000c12580430a1e156c0108afd160e01e42c1860110da21bc433930301be05f457840218006010c57e806100f202941d480b715e21cac0ac8b0318620084503415980062bf42ad824b0836590a030c017014a02dc125876d1606127403c824b0a2a576c43a883b10d2215400b80a5016e01840ac8b01055a1314018837907a23bea0acc3f7002e23d40db93d7019a0a8416b9195124e0eea030c3f700c2131458081b727ae0a8414c8158816f156c12586930d522c0c24e83f72c8621a4435885523ce4f5cab48b010a760ab426280310f06546432a80b6814b0db41564079833601e48d5824880f3005c5838f0f014a518c12c824b04b6005c03c869d160501e628795db10de4c0c2ad80791b2e))) (q (ReplayFast.packedGroup 6 0x27ac0ca8000801b00f400681ed0485003601e85db0ada0dcc1eb812d008e27ac006804f03f600f42ed81f7047a27ac264842e809f07dc3a7819b047a007c005824b07e600940f3810b0c02083a006c03d0bb607dc11e856d06e60f5c096804713d6007c006800b009e092c26783f30049013e14d8489007a176c0fb822f2f7a15b489e837307ae04b402389eb0002007c0278057013e0144086841303a1015e1b9803d13d6176c0fb823d22d6015c217807b0d01015e01e856d06e60f5c2ed812d008e27ac000801f00a1011e023955b05360faa01ec01f001602fc081806a804f1c541c4400d801a007e1c1856d06f20692006c2430ada00340758103003e01bc21d80c5016203a418581ef0101007e006810307b603ac2bd856d07be007c01e8047004e23941f58dab0ee61dbc1ff86b0807b003408180ff00160372006c2430016003411e811c801b02fc01e8109096a092c08584b1103a003201ec2430016072c11d8039820e0002012c001003200e412e8e5a803305dc764825d20b5003e28f82048017003c004800b03ce3c3c02a400f8012002c24a80190416018c012835f001e00f40f4821903cd00f6004849501fe03ac4e2957728c5003e24a8019041600940cc856d031a11cc007888c804b018c24a80190016092c058803d0476009407f811b031a0162012c0b1049615b40128461031a06b201ec0b1067a015c146803c80c7125400c820b00c602c411e8dc90669018e2b6830d0349017608c80b080333c3c004800b0496079c25480f9003227ac0d5400b8ada4fb40048243011612540058063016208f4217807108d6000402e80772209017600482430116000402e81e680ef03cc05d40718016018c05880090486022c24a823d085e0e8c000806f03ce15b403888192fba118421e81ad04720fecac4805c80e3002c0048243011600040f3856d01fe03ac5ab910500b9018e2b6800903ce090c0458001058615e42bd829b00c501be0ed81df0161018e03c806306e20774250810e80c70784250814c80bb006425081ae801715b49f6800903ce15b4078800b01e65afc10681a880170024031824303ce03c4b5f85510a9e0fe42bd849501165044086819b00ba002caee842c80c700240f380f101c2090c005941103350156125807f094a0612028c10b0175012607f817280733b147188ec9085e0a3a01bc141033e07c40d9926327be0682018c4a90369007658580170039006e12481d7004100368248e4e8017079c0378272801300c4022800b055a00c41b0800d00120acc05a966d00ee0d94143801b002e01d401b826f04da2cf40a583411486441c0cd882900aa089c3f9824b04a6283a01bc0170ca6066c06497d5046a2bea00dc009001659b400680b5002e0ab4018801b06c20acc03a8271155208c41348e8703fe2acc0a390388017002407282b3055a0034005803100ea00dc1b88287007206dc100819b045a18b4112403980920e6c01c4049801a002405a82ad006e00c400d81e5046602bc1d08fbd01fe3b0a01cc14b05660ab4005803706e20a1c0c380750346201c92b803918c2066a01cc653006100de0188361001a053412f8121006e045caa383b3033500de00681210736097c01882b300ea1dbc07a80370e22066c10f8c60806f033406b81e10d525f344594031855a004c005400d86c20032005c001020a002a00dc6790072131406d8208801b0acc03a8009055a006c36e86df0062003419e827713d610bc000824b0092028c0e881a6801b006c36e82b300ea00340828126801b0ab4004801b0dba00c405f816f0dbe1b4c0ef800d07920acc03a810d006e02cca96819b00de37f40ec4037a6ba02240cd824b0c0e0872018c01b0dba1b4c15982ad01fe03ec075828b04a2023200dc2ad0036014415682b3020602a403a96af1b92018c13e875900e1006e1568037055a0acc00d4009855a0acc00480ff0062021400dc36700350216018800901fe00dc1564031855a0de436e82ad0012041400082b301fe042c018833d085e092c04c8107082206fa024c19b0c0e0262018c2ad018e002615682b30062012436986dd0012021407d80eb011b000403a8295011a08a410b408d9dba3d7414c8f4e810b00240188171055901c610d824a8013012436f8031055a0f24128800880930ab401880cf00a20ab2018c2b3055a0cf4018804902060a2c6e4827500c6046c1254049855a0acc02483e704560002024c049055a01c4077800101ee0acc19e86dd2ca210bc12580850ca6004a042c0750336181c10b407180921b7c4f5810c80930acc15683672c1900f621780250495002608680fb00120ab2017d09502660b7c8354001807a01240178dc9000100be024802f030601c436b808501fe07d2042c5cf010901c6024803d000100be024803d005e00060818000805f0124038802f00a101c602480ff01d6040c04682370276024c024810301fe0234128823701d600f404a807103860a7c0d8407180e203fc075810301c612ac09a4095812a0122049c0490126025607f81908127012407580ff0279023614e8006809301240fc4085874e02c40694049807a021402486df0dba0002024c095009202140468119007a000404980f702bd024e2ed824b01ee12fc0ba8db7081205541498192811b02142ed8049007a024c04d80010216) (q (ReplayFast.packedGroup 6 0x1c001803902b615fc002850b00421ce414080348033001c78780030072001411f851302820e548c383c1050a0d741a780750336019401987c2801f00240f380071e1e08fc007803702fa0062007c49500363c3c00380030072003c066801e80373c3c11f8005280e21bc9818875107621a4900800903ce001c00b8025006200d4091869b0f4a1af4c0f801b07821d8c0cd803b069e015c38a8064803f056c1d4810b0371006e34d83970f4a56643b5981f2be21b2c364872f0b76195c90e400f801e006602481ae801f3c3c11f8005092a501c43488550012079ca72804f007500367878007000600e40ad802b000a010c0068075071a0ea40b38034801b011c02080d4800b0014014400b800e3c3c00183e9007100160028129001a018400180390016003a008c00d00c200d413196bd25c9003e0328129001a01840018039047e00140078075069a1484a5b81bd006e090401a857d0e82017c033817e801f0014000828880171484123400180160002002c005010e04140f18064800b0014003c00d00c100167878105000628ec01c4003800a15b4003800b062e0044014852126a6009c032800321224ce438980972452003c05a802e801f06f40a790fb060a050a001c005002200a49a98065000e002c29080270ada0c5c11f819b2faa14443958037037a006402281e700064b0402589172e8a1bc40074019837a066c11f8097006a008c12a86f103e50046002823f0036011446d8034800b001c015823f003a019c00280110052006c675824510d2047c41280190026066c0c786f106260ae40164019805608fc01b83c702ae066a008c23f003a00140038067001600ac09c8623006e0e44bca819b02a23a1438d81e7007610140b68d3900e9001601a96b5119e005c9538004800f002400c823f03ce000c008819b0a22245403a8087000d004600c8011047e06f400181e7005614840a7857f21f601d4886883110724804917801f003a156cb5a8583006a012c39a817b0a1604dc01e821501b2027200fc1bd031201940a790fb062e15b484893390e260c149148257022500660148011047e144c00d8475005600d40098045033600743958ceb048a0064857818f10d221b408f80650de2209443392510626007c06f4011806e08fcbc9819b204a00a42968011006a05a419c8027024a0192008c23f2f26066c81280290a5a052c1c8802b02a242440f3801d0022156c013953d04f65d5428786f10cba00ec028832e804f0c5c1a0833900ea019404381eb027204bc39b402384ae4ee2001c3170005006e1a1801b003a604c675401b83ce23547908035004e00ea00cc01900d2008a007c4dd001e050a009cc9b0035000e00182608017002c00940578016100a02ac00b049d01461f2824a809f12fc1254049896a092a023c0830495010e045824a808301f4125403f8a3a092a01ec3fd049500ee05c81b2805300a40ce4039807606da01bc47b01c900d621280728063071c00b88f2805704fc0b24025839e005c47b402399d6144c0a283430fe900661b68000801b005c006803501c90036787823f00561e7c006819b115221a46f98024801b00ac3cf800d0046054c00c8739001200fc18d96f5049500ae01b855d0072092c287858710da212c015800d00461484b1681391b7a066c8fc83f5001200c40f34037806e019c01c824b0a1e1f1408f800d0156008a01cc02b0032003401181530a561d049ca40378056003402f80239e1e00dc011819a806f3c3c11f8037006a005c1338038806f006401b91ab014100de12d8017006e00748db838d00734cb40ce4037801a1ce400c857b030e005c0569267265a0a5c1b7886910de0e3406681c503ce44749818165006e10ec25880e9138a123435584f90a0e04acadb82c5039900860c080208033006413c4035803209e4a6c80a68033096c02180170012079c00c80e4806718bc125402b802e01ca012c009007d006e010801b0e6a3c8a006c00d0012079a00fc2b9064e0a9c03a400d9e1e029c1358017003e15f4012839b005608fc2ae8efd00324cb412592ef223a21a40b688a90b12547c019821304ca066c24a800d0a1a0fe405b87350a1655d4073402b84d60094015819b0736005c01a871b020208fc77e932d049650a40ce4035a46e092c77e823e80574bbc88e8869115208fa013c00b0405009600b80e4803f09ac00f827104d24f1c466922f004a05b41184025802e09c49e388cd245e499c05e855d0b06092c12c9428803f09ac00f95210736005c04880fd1dfa4cb4125942903a9007e00b952101220884977921302d90066250869d01ae0562007c00b04fe003c00ac00b0511003e2318058801b015466480f080170024006801f0016003c0248110801f003400f8034801b007c00680b10232003c006801f016227ac00584bf085e11ac01c400f849600ac00f800d016227ac000806f0016079c00c800f002a066c30082a10131003e00c81e7001e092c00f800d016201d41458605041d006600f805d0019003e00f800d016227ac337867f00de15b40f3810b01fe003c11e833d2ed635ac01381c8801f092c0058019004a18040c6800f033500ae00f800d016227ac005839d2ab60e8c01e824b004a042c00f800d016227ac18a837d02f200aa01ec01f001a02c41ce837f097e0102006c03d001a) (ReplayFast.packedGroup 4 0x502c23c3c11f8007000600e4000800903ce452c436886710964944006801d0ab6002c0cd835d250618041e395510e5200dc23380a50069002e006801d0016004a006c0151e1e08fc03a800d001e00440cd400f800a3c3c11f8007000201d400b81e7001e003401a85130ca60074bd688751076566200bc06d229612a4302886d1096494420c8252801f001403a800100da0584032800f0336147c009801d0ada4ce438996490b2257440269141011e1ada009c065000e3c3c11f824d0009003e7878001000a08fc0038359001a00d400b87ef00a61ca42ac801d2582004a006c005000e0d6400080171e1e08fc0068065001e066c3f785570ab61564456801d002700ec02d81e6801f4244126801c801b00140038359000201b47878003007208fc289802b001a161c06887ef10da00dc0cd881b02b60ea4009917703ce07f40a4400d9e1e08fc2ad8559003a00ec3b780550bc1000600481e71e1e001c0018039047e006401b815b003e06bc250801b0e82000401f8020800300240f38f0f047e007c0d784a10d3a001c23e86c90caa0014a03886910aa006401b80030072006c1d4815b001e00ac1fa803d27ae120c01d80cd001a06ec87a80010182111a010c57f0a15007e1418019006e00240f3803f1e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39357 : (runProg 6 (evenMask 217) (s39357,get4 s39357 0) p39357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s39357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,Z7453,(R u1 Z3 1)⟩,⟨(R u23 Z953 23),(R Z4906 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u107 Z1828 107),Z5379,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R (R Z6448 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u72 Z178 72),Z3794,(R (R Z7731 u64 64) u128 128),(R u72 Z178 72)⟩,⟨(R u88 Z1135 88),Z5020,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2020,Z5609,Z2020,Z2020⟩,⟨Z2778,(R (R Z6916 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z394 72),(R Z4158 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1341,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2236 107),(R (R Z5717 u29 29) u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2970 u42 42),Z7140,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z616 u92 92),Z4497,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1563,Z5253,Z1563,Z1563⟩,⟨Z2435,Z5865,Z2435,Z2435⟩,⟨(R Z3181 u64 64),(R Z7327 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R (R Z7488 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z998,Z4928,Z998,Z998⟩,⟨Z1867,Z5415,Z1867,Z1867⟩,⟨Z2666,(R (R Z6652 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z232 65)⟩,⟨(R u23 Z1168 23),Z5056,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2057,Z5637,Z2057,Z2057⟩,⟨(R u23 Z2807 23),Z6937,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z460,Z4216,Z460,Z460⟩,⟨Z1381,(R Z5158 u78 78),Z1381,Z1381⟩,⟨(R u107 (R u106 Z2272 106) 107),(R (R Z5736 u29 29) u93 93),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R u106 Z2991 106),Z7191,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4526 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1592 23),Z5276,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2508 113),Z6044,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),(R (R Z7359 u16 16) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7563 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u88 Z1034 88),Z4963,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u109 Z1931 109),(R (R Z5457 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z6768 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z3879,Z7787,Z283⟩,⟨(R Z1279 u29 29),(R Z5078 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2089,(R (R Z5659 u29 29) u93 93),Z2089,Z2089⟩,⟨Z2846,(R (R Z7008 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4326 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1418,(R Z5189 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z5758,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),Z7263,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z810,(R (R Z4550 u29 29) u93 93),Z810,Z810⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5310,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7378 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7623,(R u65 Z126 65)⟩,⟨Z1105,Z5001,Z1105,Z1105⟩,⟨Z1981,Z5591,Z1981,Z1981⟩,⟨Z2750,(R Z6839 u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z335 72),Z4084,(R (R Z7850 u64 64) u128 128),(R u72 Z335 72)⟩,⟨Z1315,(R Z5117 u78 78),Z1315,Z1315⟩,⟨(R u106 (R Z2204 u105 105) 106),Z5692,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨(R u88 Z2885 88),(R (R Z7058 u16 16) u92 92),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z565,Z4430,Z565,Z565⟩,⟨Z1437,Z5217,Z1437,Z1437⟩,⟨(R u45 Z2338 45),Z5782,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4587,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1755 u42 42),Z5360,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2558 113),Z6320,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3412,Z7405,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7458,(R u1 Z18 1)⟩,⟨Z971,(R Z4911 u78 78),Z971,Z971⟩,⟨Z1847,Z5385,Z1847,Z1847⟩,⟨Z2649,(R Z6549 u92 92),Z2649,Z2649⟩⟩,⟨⟨(R u72 Z185 72),Z3816,(R Z7735 u92 92),(R u72 Z185 72)⟩,⟨Z1139,Z5028,Z1139,Z1139⟩,⟨Z2032,Z5614,Z2032,Z2032⟩,⟨Z2782,(R Z6921 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4176 u78 78),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1351,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1351,Z1351⟩,⟨(R u107 Z2240 107),(R (R Z5722 u29 29) u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u106 Z2975 106),(R (R Z7169 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u45 Z627 45),Z4508,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5258 u29 29) u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5869,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3191,(R (R Z7343 u16 16) u92 92),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z7512 u92 92),Z35⟩,⟨Z1005,Z4939,Z1005,Z1005⟩,⟨Z1882,Z5435,Z1882,Z1882⟩,⟨Z2671,(R (R Z6708 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z247,Z3860,Z7771,Z247⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5061 u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2066,Z5646,Z2066,Z2066⟩,⟨Z2821,(R (R Z6945 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z476,Z4246,Z476,Z476⟩,⟨Z1385,(R Z5164 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2276 107),(R (R Z5745 u29 29) u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3005 43),Z7200,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z750,(R (R Z4535 u29 29) u93 93),Z750,Z750⟩,⟨Z1617,Z5283,Z1617,Z1617⟩,⟨(R u113 Z2512 113),Z6088,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3248,(R Z7363 u16 16),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7588 u92 92),(R u65 Z68 65)⟩,⟨Z1078,Z4981,Z1078,Z1078⟩,⟨Z1956,(R (R Z5462 u29 29) u93 93),Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R Z6774 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z292,Z3883,(R (R Z7795 u64 64) u128 128),Z292⟩,⟨(R Z1302 u93 93),(R Z5085 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u72 Z2093 72),Z5663,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7022,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4338,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1422,Z5196,Z1422,Z1422⟩,⟨(R u109 Z2319 109),Z5764,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,(R (R Z7291 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R u72 Z820 72),Z4558,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u88 Z1659 88),Z5324,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2530 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R Z7384 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7688 u92 92),Z141⟩,⟨Z1115,(R (R Z5005 u29 29) u93 93),Z1115,Z1115⟩,⟨Z1987,Z5596,Z1987,Z1987⟩,⟨Z2759,Z6851,Z2759,Z2759⟩⟩,⟨⟨(R u72 Z381 72),Z4120,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1319,(R Z5122 u78 78),Z1319,Z1319⟩,⟨(R u43 Z2213 43),Z5703,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4452,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1532,(R (R Z5236 u29 29) u93 93),Z1532,Z1532⟩,⟨(R u109 Z2358 109),Z5786,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3113 45),(R Z7311 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z907,Z4632,Z907,Z907⟩,⟨Z1770,(R (R Z5365 u29 29) u93 93),Z1770,Z1770⟩,⟨(R u113 Z2602 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3418,Z7419,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7474,(R u65 Z22 65)⟩,⟨(R Z985 u87 87),(R Z4917 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1856,Z5399,Z1856,Z1856⟩,⟨Z2653,Z6577,Z2653,Z2653⟩⟩,⟨⟨Z194,Z3827,(R Z7739 u92 92),Z194⟩,⟨(R u23 Z1160 23),Z5047,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2047,Z5622,Z2047,Z2047⟩,⟨Z2786,(R Z6925 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z414 1),Z4204,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1355 u92 92),(R Z5149 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2248 43),(R (R Z5727 u29 29) u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R Z7177 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z688,(R (R Z4514 u29 29) u93 93),Z688,Z688⟩,⟨Z1578,(R (R Z5264 u29 29) u93 93),Z1578,Z1578⟩,⟨(R Z2484 u128 128),Z5960,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3204,(R Z7349 u16 16),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7532,(R u1 Z39 1)⟩,⟨Z1018,Z4947,Z1018,Z1018⟩,⟨Z1887,Z5442,Z1887,Z1887⟩,⟨Z2675,Z6725,Z2675,Z2675⟩⟩,⟨⟨(R Z268 u8 8),Z3864,(R (R Z7775 u64 64) u128 128),(R Z268 u8 8)⟩,⟨(R u88 Z1245 88),(R Z5065 u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u72 Z2079 72),Z5650,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R Z2835 u87 87),Z6967,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u106 Z489 106),Z4266,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1409 u92 92),(R Z5174 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z5749 u29 29) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),Z7242,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z758,(R (R Z4539 u29 29) u93 93),Z758,Z758⟩,⟨(R (R Z1622 u87 87) u93 93),Z5291,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),Z6112,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3261 u128 128),(R Z7367 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3672,Z7600,Z87⟩,⟨(R Z1093 u93 93),Z4989,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1965,Z5477,Z1965,Z1965⟩,⟨(R u113 Z2726 113),Z6784,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z315,(R Z4052 u78 78),(R (R Z7817 u64 64) u128 128),Z315⟩,⟨Z1307,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5668,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2869,(R (R Z7030 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z547 107),Z4354,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1426,Z5200,Z1426,Z1426⟩,⟨(R u109 Z2326 109),Z5769,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3075 u64 64),(R Z7296 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z826 u78 78),Z4572,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5347,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6276 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,(R Z7388 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3762,(R Z7695 u92 92),(R Z164 u8 8)⟩,⟨(R u88 Z1125 88),(R (R Z5010 u29 29) u93 93),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1991,(R (R Z5600 u29 29) u93 93),Z1991,Z1991⟩,⟨Z2769,Z6869,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z386 72),(R Z4144 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1323,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1323,Z1323⟩,⟨(R u43 Z2223 43),(R (R Z5708 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨Z592,Z4468,Z592,Z592⟩,⟨Z1536,Z5243,Z1536,Z1536⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5810,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7316 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z926,Z4702,Z926,Z926⟩,⟨(R u106 Z1775 106),(R (R Z5370 u29 29) u93 93),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3436,Z7441,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R (R Z7482 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z991,Z4924,Z991,Z991⟩,⟨Z1862,Z5410,Z1862,Z1862⟩,⟨Z2662,Z6608,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z225 65)⟩,⟨(R u23 Z1164 23),Z5052,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2051,Z5629,Z2051,Z2051⟩,⟨Z2795,(R Z6929 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),Z4208,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R Z5154 u78 78),Z1361,Z1361⟩,⟨(R u43 Z2252 43),(R (R Z5731 u29 29) u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2987,(R Z7183 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4519 u29 29) u93 93),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1582,Z5269,Z1582,Z1582⟩,⟨(R u49 Z2496 49),(R Z5992 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3208 u128 128),(R (R Z7354 u16 16) u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R Z7545 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1025,Z4953,Z1025,Z1025⟩,⟨(R u45 Z1892 45),Z5453,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2679,(R Z6748 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z272,Z3874,Z7782,Z272⟩,⟨Z1254,(R Z5070 u78 78),Z1254,Z1254⟩,⟨(R u72 Z2084 72),(R (R Z5654 u29 29) u93 93),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2839 u87 87),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u106 Z501 106),Z4294,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1414,(R Z5184 u78 78),Z1414,Z1414⟩,⟨(R u45 Z2307 45),Z5753,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3035 107),(R Z7251 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z775,(R (R Z4545 u29 29) u93 93),Z775,Z775⟩,⟨(R (R Z1646 u16 16) u24 24),Z5306,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),Z6140,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R Z7372 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z7612,(R u1 Z92 1)⟩,⟨Z1101,Z4994,Z1101,Z1101⟩,⟨Z1969,(R (R Z5587 u29 29) u93 93),Z1969,Z1969⟩,⟨Z2742,Z6811,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z328 72),Z4076,(R (R Z7836 u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1311,(R Z5098 u78 78),Z1311,Z1311⟩,⟨(R u106 Z2200 106),Z5679,(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨(R u88 Z2876 88),(R (R Z7036 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4422,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1430,Z5205,Z1430,Z1430⟩,⟨(R u45 Z2331 45),Z5773,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7302 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4576,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z5351,Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z6296,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3767,(R (R Z7704 u64 64) u128 128),(R u72 Z172 72)⟩,⟨Z1131,Z5016,Z1131,Z1131⟩,⟨Z1995,(R (R Z5605 u29 29) u93 93),Z1995,Z1995⟩,⟨Z2774,(R (R Z6882 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z390 72),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1327,(R Z5136 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2228 107),(R (R Z5713 u29 29) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2959,Z7120,Z2959,Z2959⟩⟩,⟨⟨(R Z612 u92 92),Z4476,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1541 u29 29),(R (R Z5247 u29 29) u93 93),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5843,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3158,(R (R Z7322 u16 16) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z933,Z4720,Z933,Z933⟩,⟨(R u107 Z1815 107),Z5374,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z6420,Z2626,Z2626⟩,⟨Z3452,(R Z7447 u92 92),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z7455,(R u1 Z4 1)⟩,⟨(R u23 Z954 23),(R Z4908 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1830 107),Z5380,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,(R (R Z6532 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z180 72),Z3799,(R (R Z7732 u64 64) u128 128),(R u72 Z180 72)⟩,⟨(R u88 Z1136 88),Z5021,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2021,Z5610,Z2021,Z2021⟩,⟨Z2779,(R Z6917 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4160 u78 78),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1342,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1342,Z1342⟩,⟨(R u107 Z2237 107),(R (R Z5718 u29 29) u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2971 u42 42),Z7142,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z617 u92 92),Z4499,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5255,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R Z2456 u64 64),Z5866,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3182 u64 64),(R Z7328 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3560,Z7492,(R u65 Z31 65)⟩,⟨Z999,Z4932,Z999,Z999⟩,⟨Z1875,Z5417,Z1875,Z1875⟩,⟨Z2668,(R (R Z6688 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z237 65)⟩,⟨(R u88 Z1238 88),(R Z5057 u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2060,Z5643,Z2060,Z2060⟩,⟨Z2815,Z6940,Z2815,Z2815⟩⟩,⟨⟨Z465,Z4220,Z465,Z465⟩,⟨Z1382,(R Z5161 u78 78),Z1382,Z1382⟩,⟨(R u107 Z2273 107),(R (R Z5737 u29 29) u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u106 Z2992 106),(R Z7192 u92 92),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4528 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,Z5278,Z1604,Z1604⟩,⟨(R u113 Z2509 113),Z6048,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),(R (R Z7360 u16 16) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R (R Z7565 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z1039 u92 92),Z4965,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1936 109),(R (R Z5459 u29 29) u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2712 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3880,(R (R Z7790 u64 64) u128 128),(R u72 Z285 72)⟩,⟨Z1283,(R Z5079 u78 78),Z1283,Z1283⟩,⟨(R u72 Z2090 72),(R (R Z5660 u29 29) u93 93),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2852,(R (R Z7015 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4327 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1419,(R Z5190 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z5760,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3045 107),(R (R Z7264 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4552 u29 29) u93 93),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5311,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6236 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R Z7379 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7626 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1112,(R (R Z5002 u29 29) u93 93),Z1112,Z1112⟩,⟨Z1982,Z5593,Z1982,Z1982⟩,⟨Z2754,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z341,Z4101,(R (R Z7852 u64 64) u128 128),Z341⟩,⟨Z1316,(R Z5118 u78 78),Z1316,Z1316⟩,⟨(R u106 (R Z2205 u105 105) 106),Z5699,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R Z2887 u128 128),(R Z7059 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z573,Z4431,Z573,Z573⟩,⟨Z1519,Z5219,Z1519,Z1519⟩,⟨(R u45 Z2339 45),Z5783,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,(R Z7307 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z883,Z4588,Z883,Z883⟩,⟨(R Z1756 u42 42),Z5361,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u49 Z2576 49),Z6332,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3413,(R (R Z7410 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z7459,(R u65 Z19 65)⟩,⟨Z982,(R Z4912 u78 78),Z982,Z982⟩,⟨Z1849,Z5388,Z1849,Z1849⟩,⟨Z2650,(R Z6552 u92 92),Z2650,Z2650⟩⟩,⟨⟨(R u72 Z186 72),Z3817,(R Z7736 u92 92),(R u72 Z186 72)⟩,⟨Z1140,Z5031,Z1140,Z1140⟩,⟨Z2043,Z5615,Z2043,Z2043⟩,⟨Z2783,(R (R Z6922 u16 16) u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R Z4184 u78 78),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1352,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1352,Z1352⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z5723 u29 29) u93 93),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z2976,(R Z7173 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u109 Z657 109),Z4510,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1571 u78 78),(R (R Z5259 u29 29) u93 93),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5870,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3193,(R Z7344 u16 16),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,(R Z7522 u92 92),(R u1 Z36 1)⟩,⟨Z1009,(R (R Z4941 u29 29) u93 93),Z1009,Z1009⟩,⟨Z1884,Z5438,Z1884,Z1884⟩,⟨Z2672,(R (R Z6712 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z256,Z3861,Z7772,Z256⟩,⟨(R u88 Z1242 88),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2072 u8 8),Z5647,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2827,Z6962,Z2827,Z2827⟩⟩,⟨⟨(R Z483 u42 42),Z4248,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1397,(R Z5165 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2277 107),(R (R Z5746 u29 29) u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3009 43),(R (R Z7201 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z752,(R (R Z4536 u29 29) u93 93),Z752,Z752⟩,⟨(R (R Z1619 u87 87) u93 93),Z5284,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2513 113),Z6092,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3252,(R Z7364 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z69 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4982,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1959,(R (R Z5463 u29 29) u93 93),Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z6775 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3884,(R (R Z7796 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1304,(R Z5086 u78 78),Z1304,Z1304⟩,⟨(R u72 Z2094 72),Z5664,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7023,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4342,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1423,(R (R Z5197 u29 29) u93 93),Z1423,Z1423⟩,⟨(R u109 Z2320 109),Z5765,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,(R (R Z7292 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u72 Z821 72),Z4560,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u88 Z1665 88),(R (R Z5341 u29 29) u93 93),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2531 49),(R Z6257 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R Z7385 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z149,Z3759,(R Z7689 u92 92),Z149⟩,⟨(R u88 Z1122 88),(R (R Z5007 u29 29) u93 93),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1988,Z5597,Z1988,Z1988⟩,⟨Z2762,Z6853,Z2762,Z2762⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4124 u78 78),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1320,(R Z5123 u78 78),Z1320,Z1320⟩,⟨(R u43 Z2214 43),Z5704,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),Z7073,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4454,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1533,Z5237,Z1533,Z1533⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5792,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u45 Z3117 45),(R Z7312 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z920,Z4693,Z920,Z920⟩,⟨(R u106 Z1771 106),(R (R Z5366 u29 29) u93 93),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2603 113),(R Z6364 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3432,(R (R Z7422 u64 64) u128 128),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7475,(R u65 Z23 65)⟩,⟨Z986,(R Z4918 u78 78),Z986,Z986⟩,⟨Z1858,Z5402,Z1858,Z1858⟩,⟨Z2654,Z6588,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R (R (R Z7740 u64 64) u92 92) u128 128),(R u1 Z195 1)⟩,⟨(R u23 Z1161 23),Z5049,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2048,Z5623,Z2048,Z2048⟩,⟨Z2787,(R Z6926 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4205,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),(R Z5150 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z5728 u29 29) u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u106 Z2984 106),(R (R Z7178 u16 16) u92 92),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4515 u29 29) u93 93),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1579,(R (R Z5265 u29 29) u93 93),Z1579,Z1579⟩,⟨(R Z2485 u128 128),(R Z5968 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3205 u128 128),(R Z7351 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7534,(R u1 Z40 1)⟩,⟨Z1019,Z4949,Z1019,Z1019⟩,⟨Z1888,(R (R Z5443 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2676,(R (R Z6730 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R Z269 u8 8),Z3866,Z7776,(R Z269 u8 8)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5066 u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2081,Z5651,Z2081,Z2081⟩,⟨(R Z2836 u87 87),(R (R Z6970 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4270 u29 29) u93 93),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1410 u92 92),(R Z5176 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z5750 u29 29) u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),Z7246,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z772,(R (R Z4540 u29 29) u93 93),Z772,Z772⟩,⟨(R Z1623 u87 87),Z5303,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2517 113),Z6116,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3262 u128 128),(R Z7368 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7601,Z88⟩,⟨(R (R Z1094 u87 87) u93 93),Z4990,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1966,Z5478,Z1966,Z1966⟩,⟨Z2731,(R (R Z6792 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u23 Z317 23),Z4056,(R (R Z7822 u64 64) u128 128),(R u23 Z317 23)⟩,⟨Z1308,(R Z5093 u78 78),Z1308,Z1308⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5669,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u88 Z2870 88),Z7031,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u107 Z548 107),Z4356,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1427,Z5201,Z1427,Z1427⟩,⟨(R u109 Z2327 109),Z5770,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3077 u64 64),(R (R Z7297 u16 16) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4573,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5348,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6280 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,(R Z7390 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z165,Z3763,(R (R (R Z7696 u64 64) u92 92) u128 128),Z165⟩,⟨Z1126,(R (R Z5011 u29 29) u93 93),Z1126,Z1126⟩,⟨Z1992,(R (R Z5601 u29 29) u93 93),Z1992,Z1992⟩,⟨Z2770,(R (R Z6873 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1324,(R Z5128 u78 78),Z1324,Z1324⟩,⟨(R u43 Z2224 43),(R (R Z5709 u29 29) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2950,Z7098,Z2950,Z2950⟩⟩,⟨⟨Z593,(R (R Z4470 u29 29) u93 93),Z593,Z593⟩,⟨Z1537,Z5244,Z1537,Z1537⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5830,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7318 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨Z1780,(R (R Z5371 u29 29) u93 93),Z1780,Z1780⟩,⟨(R u113 Z2614 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3437,Z7442,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,Z7483,(R u65 Z27 65)⟩,⟨Z992,Z4925,Z992,Z992⟩,⟨Z1863,Z5411,Z1863,Z1863⟩,⟨Z2663,Z6612,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R Z7754 u92 92),(R u65 Z226 65)⟩,⟨(R u23 Z1165 23),Z5053,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2052,Z5630,Z2052,Z2052⟩,⟨(R u23 Z2796 23),(R Z6930 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4210 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,(R Z5155 u78 78),Z1362,Z1362⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R Z5733 u29 29) u93 93),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R u106 Z2988 106),(R Z7184 u16 16),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z696,(R (R Z4520 u29 29) u93 93),Z696,Z696⟩,⟨(R u23 Z1589 23),Z5270,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2505 49),Z6012,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,(R (R Z7356 u16 16) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7552,(R u1 Z45 1)⟩,⟨(R u88 Z1027 88),Z4954,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1918 109),(R (R Z5454 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2680,(R Z6764 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R Z273 u8 8),Z3875,Z7783,(R Z273 u8 8)⟩,⟨Z1257,(R Z5072 u78 78),Z1257,Z1257⟩,⟨(R u72 Z2085 72),(R (R Z5655 u29 29) u93 93),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2840,Z7003,Z2840,Z2840⟩⟩,⟨⟨(R u106 Z505 106),Z4310,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1415,(R Z5185 u78 78),Z1415,Z1415⟩,⟨(R u45 Z2309 45),Z5754,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),(R Z7255 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z776,(R (R Z4546 u29 29) u93 93),Z776,Z776⟩,⟨(R (R Z1647 u24 24) u64 64),Z5307,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6152,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,(R Z7373 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,Z7618,(R u65 Z115 65)⟩,⟨Z1102,Z4997,Z1102,Z1102⟩,⟨Z1975,Z5588,Z1975,Z1975⟩,⟨Z2746,Z6812,Z2746,Z2746⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4077 u29 29) u93 93),(R (R Z7839 u64 64) u128 128),(R u72 Z330 72)⟩,⟨Z1312,(R Z5101 u78 78),Z1312,Z1312⟩,⟨(R u106 Z2201 106),Z5683,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2878,(R Z7037 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z557 107),Z4424,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1431,Z5206,Z1431,Z1431⟩,⟨(R u45 Z2332 45),Z5779,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7303 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4584,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1743,(R (R Z5352 u29 29) u93 93),Z1743,Z1743⟩,⟨(R u113 Z2555 113),Z6300,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3771,(R (R Z7711 u64 64) u128 128),(R u72 Z173 72)⟩,⟨(R u88 Z1132 88),Z5017,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2006,(R (R Z5606 u29 29) u93 93),Z2006,Z2006⟩,⟨Z2775,(R (R Z6883 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4150 u78 78),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1338,(R Z5137 u78 78),Z1338,Z1338⟩,⟨(R u107 Z2229 107),(R (R Z5714 u29 29) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2961,(R Z7129 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z613,Z4484,Z613,Z613⟩,⟨Z1556,Z5248,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5846,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3176,(R Z7323 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z934,Z4732,Z934,Z934⟩,⟨(R u107 Z1818 107),Z5375,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z6432,Z2628,Z2628⟩,⟨Z3454,(R Z7450 u92 92),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z7456,(R u1 Z5 1)⟩,⟨Z960,(R Z4909 u78 78),Z960,Z960⟩,⟨Z1833,Z5381,Z1833,Z1833⟩,⟨Z2647,(R Z6533 u92 92),Z2647,Z2647⟩⟩,⟨⟨Z181,Z3800,(R Z7733 u92 92),Z181⟩,⟨(R u88 Z1137 88),Z5026,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2022,Z5612,Z2022,Z2022⟩,⟨Z2780,(R Z6918 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z4170 u78 78),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1343,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1343,Z1343⟩,⟨(R u107 Z2238 107),(R (R Z5720 u29 29) u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2972 u42 42),(R (R Z7144 u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨(R (R Z1568 u78 78) u93 93),Z5256,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2457 u16 16),Z5867,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3184 u64 64),(R Z7330 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7496,(R u65 Z32 65)⟩,⟨Z1003,Z4935,Z1003,Z1003⟩,⟨Z1877,Z5431,Z1877,Z1877⟩,⟨Z2669,Z6692,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z239 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5058 u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2061,Z5644,Z2061,Z2061⟩,⟨Z2818,Z6941,Z2818,Z2818⟩⟩,⟨⟨Z470,Z4240,Z470,Z470⟩,⟨Z1383,(R Z5162 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2274 107),(R (R Z5743 u29 29) u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2994,Z7193,Z2994,Z2994⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4533 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,Z5281,Z1605,Z1605⟩,⟨(R u113 Z2510 113),Z6068,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7579,(R u65 Z66 65)⟩,⟨(R u23 Z1045 23),Z4979,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1943,(R (R Z5460 u29 29) u93 93),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z6770 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3881,Z7791,(R u72 Z286 72)⟩,⟨Z1284,(R Z5083 u78 78),Z1284,Z1284⟩,⟨(R u72 Z2091 72),(R (R Z5661 u29 29) u93 93),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2861 u64 64),Z7016,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4328 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1420,(R Z5192 u78 78),Z1420,Z1420⟩,⟨(R u109 Z2316 109),Z5761,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3047,(R (R Z7277 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u72 Z812 72),Z4554,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u88 Z1653 88),Z5312,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2528 49),(R Z6240 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R (R Z7629 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1113,(R (R Z5003 u29 29) u93 93),Z1113,Z1113⟩,⟨Z1985,Z5594,Z1985,Z1985⟩,⟨Z2756,Z6849,Z2756,Z2756⟩⟩,⟨⟨(R Z352 u87 87),Z4103,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1317,(R Z5119 u78 78),Z1317,Z1317⟩,⟨(R u106 (R Z2206 u105 105) 106),Z5700,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨(R u49 Z2902 49),(R Z7062 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z579,Z4432,Z579,Z579⟩,⟨Z1530,Z5221,Z1530,Z1530⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5784,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u45 Z3108 45),(R Z7309 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z894,Z4618,Z894,Z894⟩,⟨(R u106 Z1768 106),Z5362,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u49 Z2579 49),Z6336,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3415,Z7414,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R Z7460 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z983 u87 87),(R Z4913 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,Z5393,Z1850,Z1850⟩,⟨Z2651,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z187,Z3823,(R Z7737 u92 92),Z187⟩,⟨Z1146,Z5035,Z1146,Z1146⟩,⟨Z2044,Z5616,Z2044,Z2044⟩,⟨Z2784,(R Z6923 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z401 72),(R Z4188 u78 78),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1353,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1353,Z1353⟩,⟨Z2242,(R (R Z5724 u29 29) u93 93),Z2242,Z2242⟩,⟨(R u106 Z2978 106),(R Z7174 u16 16),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u109 Z659 109),Z4512,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R (R Z5260 u29 29) u93 93),Z1572,Z1572⟩,⟨(R Z2482 u128 128),Z5871,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3202,(R Z7347 u16 16),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3601,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u1 Z37 1)⟩,⟨(R Z1014 u24 24),Z4942,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1885,Z5439,Z1885,Z1885⟩,⟨Z2673,(R Z6715 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z265,Z3862,Z7773,Z265⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5063 u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2076,Z5648,Z2076,Z2076⟩,⟨Z2830,Z6965,Z2830,Z2830⟩⟩,⟨⟨(R Z484 u42 42),Z4250,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1407 u92 92),(R Z5167 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2278 107),(R (R Z5747 u29 29) u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3011 43),(R (R Z7226 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z753,(R (R Z4537 u29 29) u93 93),Z753,Z753⟩,⟨(R (R Z1620 u87 87) u93 93),Z5285,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2514 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3258 u128 128),(R Z7365 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z7597,(R u65 Z70 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4986,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1962,Z5473,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z6777 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3885,(R (R Z7811 u64 64) u128 128),Z300⟩,⟨(R Z1305 u93 93),(R Z5087 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u72 Z2095 72),Z5665,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4344,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1424,Z5198,Z1424,Z1424⟩,⟨(R u109 Z2321 109),Z5766,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),(R Z7293 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z822,Z4562,Z822,Z822⟩,⟨(R (R Z1674 u92 92) u128 128),Z5342,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),(R Z6260 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R Z7386 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3760,(R Z7691 u92 92),Z161⟩,⟨(R u88 Z1123 88),(R (R Z5008 u29 29) u93 93),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1989,(R (R Z5598 u29 29) u93 93),Z1989,Z1989⟩,⟨Z2763,(R (R Z6855 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u72 Z384 72),(R Z4128 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1321,(R Z5124 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2221 43),Z5705,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4458,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1534,Z5239,Z1534,Z1534⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5795,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u45 Z3119 45),(R Z7314 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z923,Z4694,Z923,Z923⟩,⟨(R u106 Z1772 106),(R (R Z5368 u29 29) u93 93),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2604 113),Z6365,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3433,(R Z7434 u92 92),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R (R Z7478 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z988 u87 87),(R Z4920 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,Z5408,Z1859,Z1859⟩,⟨Z2659,Z6592,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R Z7746 u92 92),(R u1 Z200 1)⟩,⟨(R u23 Z1162 23),Z5050,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2049,Z5624,Z2049,Z2049⟩,⟨Z2790,(R Z6927 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1359 u92 92),(R Z5152 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z5729 u29 29) u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2985,(R Z7179 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4516 u29 29) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1580 23),(R (R Z5266 u29 29) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2486 u128 128),Z5972,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3206 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7536,(R u1 Z41 1)⟩,⟨(R u88 Z1021 88),Z4950,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1889,Z5449,Z1889,Z1889⟩,⟨Z2677,(R Z6732 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R Z270 u8 8),Z3868,Z7777,(R Z270 u8 8)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5068 u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u72 Z2082 72),Z5652,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2837 u87 87),(R (R Z6991 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z499,(R (R Z4272 u29 29) u93 93),Z499,Z499⟩,⟨(R Z1411 u92 92),(R Z5177 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z5751 u29 29) u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),(R (R Z7247 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z773,(R (R Z4542 u29 29) u93 93),Z773,Z773⟩,⟨(R (R Z1624 u87 87) u93 93),Z5304,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2518 113),Z6120,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,(R (R (R Z7369 u16 16) u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,Z7602,(R u1 Z89 1)⟩,⟨Z1095,(R (R Z4991 u29 29) u93 93),Z1095,Z1095⟩,⟨Z1967,Z5489,Z1967,Z1967⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨Z318,Z4073,(R (R Z7829 u64 64) u128 128),Z318⟩,⟨Z1309,(R Z5094 u78 78),Z1309,Z1309⟩,⟨(R u106 Z2197 106),Z5671,(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z2872,(R (R Z7033 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z551 107),Z4366,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1428,Z5203,Z1428,Z1428⟩,⟨(R u109 (R Z2328 u105 105) 109),Z5771,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R Z3078 u64 64),(R Z7298 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4574,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5349,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3764,Z7697,(R Z166 u8 8)⟩,⟨Z1127,Z5013,Z1127,Z1127⟩,⟨Z1993,(R (R Z5603 u29 29) u93 93),Z1993,Z1993⟩,⟨Z2771,(R (R Z6877 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z388 72),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1325,(R Z5133 u78 78),Z1325,Z1325⟩,⟨(R u43 Z2225 43),(R (R Z5710 u29 29) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2953,(R (R Z7106 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z596,(R (R Z4472 u29 29) u93 93),Z596,Z596⟩,⟨Z1538,Z5245,Z1538,Z1538⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5831,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z931,Z4706,Z931,Z931⟩,⟨Z1784,(R (R Z5372 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z6412 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3439,(R (R Z7443 u64 64) u128 128),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R (R Z7485 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z993,(R (R Z4926 u29 29) u93 93),Z993,Z993⟩,⟨Z1864,Z5413,Z1864,Z1864⟩,⟨Z2664,Z6616,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R Z7755 u92 92),(R u65 Z227 65)⟩,⟨(R u23 Z1166 23),Z5054,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2054,Z5631,Z2054,Z2054⟩,⟨(R u23 Z2797 23),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z455 u105 105),(R (R Z4212 u29 29) u93 93),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1365,(R Z5156 u78 78),Z1365,Z1365⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z5734 u29 29) u93 93),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u106 Z2989 106),(R Z7186 u16 16),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4522 u29 29) u93 93),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u23 Z1590 23),Z5272,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2506 113),Z6032,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3210 u128 128),(R (R Z7357 u16 16) u92 92),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7558,(R u65 Z62 65)⟩,⟨(R u88 Z1028 88),(R (R Z4955 u29 29) u93 93),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z1924 109),(R (R Z5455 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z6765 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3876,Z7784,(R u72 Z276 72)⟩,⟨(R Z1275 u29 29),(R Z5076 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2087,(R (R Z5656 u29 29) u93 93),Z2087,Z2087⟩,⟨Z2841,Z7004,Z2841,Z2841⟩⟩,⟨⟨(R Z506 u78 78),Z4320,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1416,(R Z5186 u78 78),Z1416,Z1416⟩,⟨(R u45 Z2310 45),Z5756,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3041 107),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z4547 u29 29) u93 93),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5308,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7619,(R u65 Z117 65)⟩,⟨Z1103,Z4999,Z1103,Z1103⟩,⟨Z1976,Z5589,Z1976,Z1976⟩,⟨Z2748,(R (R Z6817 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4078 u29 29) u93 93),(R (R Z7841 u64 64) u128 128),(R u72 Z331 72)⟩,⟨Z1313,(R Z5115 u78 78),Z1313,Z1313⟩,⟨(R u106 (R Z2202 u105 105) 106),Z5685,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨(R u88 Z2879 88),(R Z7053 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4426 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1432,Z5207,Z1432,Z1432⟩,⟨(R u45 Z2333 45),Z5780,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3102 u92 92),(R Z7304 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4585,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1744,Z5353,Z1744,Z1744⟩,⟨(R u113 Z2556 113),(R Z6312 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3378,(R Z7401 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3773,(R (R Z7726 u64 64) u128 128),(R u72 Z174 72)⟩,⟨(R u88 Z1133 88),Z5018,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2017,(R (R Z5607 u29 29) u93 93),Z2017,Z2017⟩,⟨Z2776,(R Z6885 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z392 72),(R Z4152 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1339,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1339,Z1339⟩,⟨(R u107 Z2230 107),(R (R Z5715 u29 29) u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2964,Z7137,Z2964,Z2964⟩⟩,⟨⟨(R Z614 u92 92),Z4494,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1558,Z5249,Z1558,Z1558⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5852,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7325 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z936,(R Z4904 u78 78),Z936,Z936⟩,⟨(R u107 Z1819 107),Z5377,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2633,Z6436,Z2633,Z2633⟩,⟨Z3455,(R Z7451 u92 92),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z7457,(R u1 Z9 1)⟩,⟨Z970,(R (R (R Z4910 u29 29) u78 78) u93 93),Z970,Z970⟩,⟨Z1837,Z5382,Z1837,Z1837⟩,⟨Z2648,(R Z6540 u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u72 Z184 72),Z3813,(R Z7734 u92 92),(R u72 Z184 72)⟩,⟨Z1138,Z5027,Z1138,Z1138⟩,⟨Z2028,Z5613,Z2028,Z2028⟩,⟨Z2781,(R Z6919 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z397 72),(R Z4172 u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1350,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1350,Z1350⟩,⟨(R u107 Z2239 107),(R (R Z5721 u29 29) u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2973,(R (R Z7166 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u45 Z622 45),Z4506,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5257,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5868,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3189,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R (R Z7500 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1004,Z4936,Z1004,Z1004⟩,⟨Z1879,(R (R Z5432 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2670,(R (R Z6700 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z244,Z3859,Z7770,Z244⟩,⟨(R u88 Z1240 88),(R Z5060 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2063,Z5645,Z2063,Z2063⟩,⟨Z2819,Z6942,Z2819,Z2819⟩⟩,⟨⟨Z471,Z4242,Z471,Z471⟩,⟨Z1384,(R Z5163 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2275 107),(R (R Z5744 u29 29) u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2999,Z7196,Z2999,Z2999⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4534 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,Z5282,Z1608,Z1608⟩,⟨(R u113 Z2511 113),Z6072,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3236 u64 64),(R Z7362 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7587 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1067 u29 29),(R (R Z4980 u29 29) u93 93),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1955,(R (R Z5461 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R Z6773 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3882,(R (R Z7793 u64 64) u128 128),(R u72 Z289 72)⟩,⟨(R Z1301 u93 93),(R Z5084 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2092,(R (R Z5662 u29 29) u93 93),Z2092,Z2092⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4336,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1421,Z5195,Z1421,Z1421⟩,⟨(R u109 Z2317 109),Z5763,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R (R Z7282 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z813,Z4556,Z813,Z813⟩,⟨Z1654,(R (R Z5316 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R Z6244 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R Z7383 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R (R Z7631 u64 64) u128 128),Z139⟩,⟨Z1114,(R (R Z5004 u29 29) u93 93),Z1114,Z1114⟩,⟨Z1986,Z5595,Z1986,Z1986⟩,⟨Z2757,Z6850,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z380 72),Z4118,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1318,(R Z5120 u78 78),Z1318,Z1318⟩,⟨(R u43 Z2212 43),Z5701,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R Z7066 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4450,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1531,Z5235,Z1531,Z1531⟩,⟨(R u109 Z2357 109),Z5785,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3111 45),(R (R Z7310 u16 16) u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z906,Z4620,Z906,Z906⟩,⟨Z1769,(R (R Z5363 u29 29) u93 93),Z1769,Z1769⟩,⟨(R u49 Z2591 49),Z6340,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3417,Z7417,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R (R Z7467 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z984 u87 87),(R Z4916 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,Z5395,Z1853,Z1853⟩,⟨Z2652,Z6572,Z2652,Z2652⟩⟩,⟨⟨Z191,Z3826,(R Z7738 u92 92),Z191⟩,⟨(R u23 Z1159 23),Z5041,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2046,Z5621,Z2046,Z2046⟩,⟨Z2785,(R Z6924 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z406,Z4202,Z406,Z406⟩,⟨(R Z1354 u92 92),(R Z5148 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2247 43),(R (R Z5725 u29 29) u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2979,(R Z7175 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4513 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u23 Z1577 23),(R (R Z5263 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2483,Z5872,Z2483,Z2483⟩,⟨Z3203,(R Z7348 u16 16),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7531,(R u1 Z38 1)⟩,⟨(R u88 Z1016 88),Z4943,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1886,Z5440,Z1886,Z1886⟩,⟨Z2674,Z6724,Z2674,Z2674⟩⟩,⟨⟨Z267,Z3863,Z7774,Z267⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5064 u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2078,Z5649,Z2078,Z2078⟩,⟨Z2834,Z6966,Z2834,Z2834⟩⟩,⟨⟨Z488,Z4252,Z488,Z488⟩,⟨(R Z1408 u92 92),(R Z5168 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2298 45),(R (R Z5748 u29 29) u93 93),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3016 43),(R Z7238 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z756,(R (R Z4538 u29 29) u93 93),Z756,Z756⟩,⟨(R Z1621 u93 93),Z5289,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2515 113),(R Z6108 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3260 u128 128),(R Z7366 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,Z7599,(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),Z4988,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1964,Z5476,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3886,(R (R Z7816 u64 64) u128 128),(R u23 Z314 23)⟩,⟨(R Z1306 u93 93),(R Z5089 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2096,Z5667,Z2096,Z2096⟩,⟨Z2867,Z7027,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z545 107),Z4350,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1425,Z5199,Z1425,Z1425⟩,⟨(R u109 Z2325 109),Z5767,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R Z7294 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u72 Z823 72),Z4570,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5343,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6264 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3761,(R Z7694 u92 92),(R Z162 u8 8)⟩,⟨(R u88 Z1124 88),(R (R Z5009 u29 29) u93 93),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1990,(R (R Z5599 u29 29) u93 93),Z1990,Z1990⟩,⟨Z2768,Z6865,Z2768,Z2768⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4140 u78 78),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1322,(R Z5126 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2222 43),Z5707,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2942 u105 105),Z7086,(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R Z591 u16 16),Z4466,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1535,Z5242,Z1535,Z1535⟩,⟨(R u109 Z2363 109),Z5809,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3134 109),(R Z7315 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z924,Z4695,Z924,Z924⟩,⟨(R u106 Z1774 106),(R (R Z5369 u29 29) u93 93),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3434,Z7438,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7479,(R u65 Z25 65)⟩,⟨Z989,Z4921,Z989,Z989⟩,⟨Z1861,Z5409,Z1861,Z1861⟩,⟨Z2660,(R (R Z6600 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u1 Z206 1)⟩,⟨(R u23 Z1163 23),Z5051,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2050,Z5627,Z2050,Z2050⟩,⟨Z2793,(R Z6928 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z440 65),Z4207,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R Z5153 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2251 43),(R (R Z5730 u29 29) u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u106 Z2986 106),(R Z7182 u16 16),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4517 u29 29) u93 93),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u23 Z1581 23),(R (R Z5267 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2490 49),Z5980,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u128 128),(R (R Z7353 u16 16) u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R (R Z7538 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u88 Z1022 88),Z4951,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1890,Z5452,Z1890,Z1890⟩,⟨Z2678,Z6739,Z2678,Z2678⟩⟩,⟨⟨(R Z271 u8 8),Z3873,(R (R Z7781 u64 64) u128 128),(R Z271 u8 8)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z5069 u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2083,(R (R Z5653 u29 29) u93 93),Z2083,Z2083⟩,⟨(R Z2838 u87 87),(R Z6992 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u106 Z500 106),Z4274,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1412,(R Z5183 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R Z5752 u29 29) u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),(R Z7248 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z774,(R (R Z4544 u29 29) u93 93),Z774,Z774⟩,⟨Z1625,Z5305,Z1625,Z1625⟩,⟨(R u113 Z2519 113),(R Z6132 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R Z7371 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R (R Z7604 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1100,Z4992,Z1100,Z1100⟩,⟨Z1968,Z5503,Z1968,Z1968⟩,⟨Z2737,(R (R Z6805 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u23 Z320 23),Z4075,(R (R Z7831 u64 64) u128 128),(R u23 Z320 23)⟩,⟨Z1310,(R Z5097 u78 78),Z1310,Z1310⟩,⟨(R u106 Z2199 106),Z5678,(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨(R u88 Z2873 88),(R (R Z7035 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u107 Z554 107),Z4368,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1429,Z5204,Z1429,Z1429⟩,⟨Z2329,Z5772,Z2329,Z2329⟩,⟨(R Z3099 u128 128),(R Z7301 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4575,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5350,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3765,Z7702,(R Z167 u8 8)⟩,⟨Z1128,Z5014,Z1128,Z1128⟩,⟨Z1994,(R (R Z5604 u29 29) u93 93),Z1994,Z1994⟩,⟨Z2772,(R (R Z6880 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1326,(R Z5135 u78 78),Z1326,Z1326⟩,⟨(R u107 Z2227 107),(R (R Z5712 u29 29) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2957,Z7119,Z2957,Z2957⟩⟩,⟨⟨Z602,Z4474,Z602,Z602⟩,⟨Z1539,Z5246,Z1539,Z1539⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5837,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7321 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z932,Z4708,Z932,Z932⟩,⟨(R u43 Z1789 43),Z5373,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,(R Z7444 u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,(R (R Z7487 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z997,Z4927,Z997,Z997⟩,⟨Z1866,Z5414,Z1866,Z1866⟩,⟨Z2665,(R (R Z6628 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z231 65),Z3847,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z231 65)⟩,⟨(R u23 Z1167 23),Z5055,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2055,Z5634,Z2055,Z2055⟩,⟨(R u23 Z2802 23),Z6933,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨Z1371,(R Z5157 u78 78),Z1371,Z1371⟩,⟨(R u107 (R u106 Z2271 106) 107),(R (R Z5735 u29 29) u93 93),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨Z2990,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z724,(R (R Z4524 u29 29) u93 93),Z724,Z724⟩,⟨Z1591,Z5274,Z1591,Z1591⟩,⟨(R u113 Z2507 113),(R Z6040 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,(R (R Z7358 u16 16) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R (R Z7560 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1031,Z4961,Z1031,Z1031⟩,⟨(R u109 Z1925 109),(R (R Z5456 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z6766 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3878,(R (R Z7786 u64 64) u128 128),(R u72 Z277 72)⟩,⟨Z1278,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1278,Z1278⟩,⟨(R u72 Z2088 72),(R (R Z5658 u29 29) u93 93),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2843,Z7005,Z2843,Z2843⟩⟩,⟨⟨Z512,(R (R Z4325 u29 29) u93 93),Z512,Z512⟩,⟨Z1417,(R Z5187 u78 78),Z1417,Z1417⟩,⟨(R u45 Z2311 45),Z5757,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),Z7257,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z809,(R (R Z4548 u29 29) u93 93),Z809,Z809⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5309,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,(R Z7377 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R (R Z7622 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1104,Z5000,Z1104,Z1104⟩,⟨Z1979,Z5590,Z1979,Z1979⟩,⟨Z2749,(R (R Z6838 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4080 u29 29) u93 93),(R (R Z7847 u64 64) u128 128),(R u72 Z333 72)⟩,⟨Z1314,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1314,Z1314⟩,⟨(R u106 (R Z2203 u105 105) 106),Z5686,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R u88 Z2882 88),(R Z7054 u16 16),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z559,(R (R Z4428 u29 29) u93 93),Z559,Z559⟩,⟨Z1433,(R (R Z5211 u29 29) u93 93),Z1433,Z1433⟩,⟨(R u45 Z2337 45),Z5781,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7305 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4586,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,Z5358,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z6316,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3380,Z7402,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z177,Z3793,(R (R Z7729 u64 64) u128 128),Z177⟩,⟨(R u88 Z1134 88),Z5019,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2018,Z5608,Z2018,Z2018⟩,⟨Z2777,(R Z6901 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z4156 u78 78),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1340,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1340,Z1340⟩,⟨(R u107 Z2235 107),(R (R Z5716 u29 29) u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2968,Z7138,Z2968,Z2968⟩⟩,⟨⟨(R Z615 u92 92),Z4496,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1560,Z5250,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5864,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3180 u64 64),(R Z7326 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u23 Z941 23),(R Z4905 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1827 107),Z5378,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2642,Z6440,Z2642,Z2642⟩,⟨Z3456,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39357 ok39357)
