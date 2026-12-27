import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s33215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952545) (lf 8560145008904202862600) (lf 57349)) (node (lf 11342749829) (lf 1008895937332641822) (lf 765703200144965670) (lf 11342749829)) (node (lf 94905178124558541550665770) (lf 774702701878804504) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 7379562420672666271798) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3326251) (lf 8560226075896518934540) (lf 110511187370119)) (node (lf 90067113590792198824411146) (lf 1116992774085738550) (lf 8560118009296671146032) (lf 90067113590792198824411146)) (node (lf 97926681079912863791333380) (lf 756691601904173086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 954873077803089992) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394321764486) (lf 3318163) (lf 93469628776486) (lf 927828394321764486)) (node (lf 34637770711055) (lf 1117024659922944112) (lf 8560172060188781084734) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 9150593953745941037086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856700463) (lf 14161477688) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330428896601853558792) (lf 102265521307706) (lf 17181474884) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 954863186225037366) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 7822239236948668891180) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 6051162634893771505672) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335435) (lf 3285391) (lf 101164465455116) (lf 1335435)) (node (lf 1035927981061849222) (lf 900827139132686376) (lf 1044926379994873894) (lf 1035927981061849222)) (node (lf 35738356244511) (lf 1008889885857529880) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 8265096208204882935862) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3522871) (lf 114358739402766) (lf 1138699)) (node (lf 33538124898341) (lf 900825489529700416) (lf 8560226095687728234544) (lf 33538124898341)) (node (lf 13893165191) (lf 8855211861385427648542) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 1008922871206674508) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 936845489248256136) (lf 3309929) (lf 11408998442) (lf 936845489248256136)) (node (lf 11216124826914795126824) (lf 756691608480841758) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 131405532717199) (lf 92364077383720) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 1098994318696153126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850651272) (lf 136352529252472) (lf 6567788577942053109796) (lf 972878684850651272)) (node (lf 135802505322675) (lf 1080969473349779520) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 7822320301741961707564) (lf 2023641) (lf 2023641)) (node (lf 2023607) (lf 104462731952136) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 8707601870102859120652) (lf 11074084997)) (node (lf 57728185999397) (lf 954857689941966892) (lf 828755793951522858) (lf 57728185999397)) (node (lf 12819292319) (lf 8264979098121896673304) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 8855337977568157040698) (lf 1925315) (lf 1925315))) (node (node (lf 1206988890263601156) (lf 3195205) (lf 828740400788733966) (lf 1206988890263601156)) (node (lf 90673421238059478307651620) (lf 1116998271643877440) (lf 936849882932019256) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 8264961087021922041886) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579047833768) (lf 14161084424) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10268876947) (lf 3482023) (lf 129754184122416) (lf 10268876947)) (node (lf 1080969475564830864) (lf 864783497096069160) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62128917192777) (lf 7379562412976084877352) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 1044951123972915250) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10335977612) (lf 878307490654584856) (lf 8560081973902582349860) (lf 10335977612)) (node (lf 66524816023577) (lf 1117005966950203470) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288921) (lf 1008906378532012078) (lf 6510288921) (lf 6510288921)) (node (lf 136905641238713) (lf 1153011673687425032) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 828739301277106188) (lf 11208302727)) (node (lf 101716705222821) (lf 113262784528430) (lf 7674728333653995716650) (lf 101716705222821)) (node (lf 141300197695665) (lf 927825091357147160) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443580645) (lf 8855337980866691924032) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750407) (lf 3440975) (lf 17181081620) (lf 25840603750407)) (node (lf 1062944631225090188) (lf 116561319460940) (lf 1098982770468175932) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 8855301933377975222302) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 1044951121422778380) (lf 1941613) (lf 1941613))) (node (node (lf 2080563219) (lf 3187075) (lf 129754720993336) (lf 2080563219)) (node (lf 12416606357) (lf 1116987275252531244) (lf 12416606357) (lf 12416606357)) (node (lf 8855446076609906933904) (lf 1116985074618302504) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662515) (lf 134154579509308) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 878294296917508126) (lf 7674701308757696561188) (lf 303139)) (node (lf 16711622809) (lf 7822131139562495524888) (lf 16711622809) (lf 16711622809)) (node (lf 761931) (lf 109956263641134) (lf 761931) (lf 761931)) (node (lf 1999084) (lf 7010555456314998652936) (lf 1999084) (lf 1999084))))) (node (node (node (node (lf 155655) (lf 17249018081) (lf 8707908112678497615880) (lf 155655)) (node (lf 1368103) (lf 1116982328389730334) (lf 1153014974235623462) (lf 1368103)) (node (lf 104466155454634) (lf 7379472332187444281368) (lf 104466155454634) (lf 104466155454634)) (node (lf 12986944728738600517712) (lf 8265006136212335362102) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499205) (lf 3211569) (lf 1153051256375050252) (lf 110510650499205)) (node (lf 102815948431499) (lf 900822190994817082) (lf 1153022671488221232) (lf 102815948431499)) (node (lf 1026937276696404162) (lf 7379454321087469649950) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 8265069196502723313736) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 3473761) (lf 11140562982) (lf 114908697059469)) (node (lf 1450033) (lf 774702708455473176) (lf 8707800059272789360708) (lf 1450033)) (node (lf 1695823) (lf 6862963506918730334248) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 14161674320) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573028832560988168) (lf 109962102702152) (lf 134154378182736) (lf 10330573028832560988168)) (node (lf 93696104730989123407855654) (lf 864793392700719162) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 7379535393577343860780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147507) (lf 7674476113383164837896) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 872488965) (lf 3514795) (lf 127552744914956) (lf 872488965)) (node (lf 22542605918217) (lf 1080956280485314600) (lf 8560172046994641551398) (lf 22542605918217)) (node (lf 34638576148527) (lf 7084369463003828371480) (lf 34638576148527) (lf 34638576148527)) (node (lf 942187) (lf 9150593966940080570422) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3244349) (lf 6125057700878335901710) (lf 9597722763)) (node (lf 59927477723179) (lf 107215269232704) (lf 1153035865627951152) (lf 59927477723179)) (node (lf 57729796874311) (lf 864777994169073694) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1117015860944044108) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422740499) (lf 3178861) (lf 127554758180906) (lf 3422740499)) (node (lf 97318390276241) (lf 837756401773658142) (lf 97318390276241) (lf 97318390276241)) (node (lf 1071971074416623758) (lf 7379517376979811090472) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510992464) (lf 950357389721616432) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959676955) (lf 878294296514854936) (lf 6567806592340562624548) (lf 3959676955)) (node (lf 9076626847213796245654) (lf 954873081829687368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 954857684640301100) (lf 1728663) (lf 1728663)) (node (lf 66528440393785) (lf 130851011411976) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 1153012773467504652) (lf 13221601413)) (node (lf 57727649128457) (lf 1008900880973979692) (lf 8707691958588081111082) (lf 57727649128457)) (node (lf 35738356260913) (lf 864774696439644184) (lf 35738356260913) (lf 35738356260913)) (node (lf 8929278100447367282850) (lf 1080966172667117626) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121270128132100) (lf 3342661) (lf 1071934784022216718) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 927851485340483656) (lf 140749836877880) (lf 97318390292621)) (node (lf 128107132035269) (lf 7379535385880762466334) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 950367282642059272) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876933) (lf 3195253) (lf 101167015591986) (lf 10268876933)) (node (lf 63225878470707) (lf 1008898685172187176) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858284177) (lf 8265006128515753967656) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856721) (lf 116010825252920) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1212556) (lf 927831143637172248) (lf 801730897652367396) (lf 1212556)) (node (lf 12416639145) (lf 1080987065535823968) (lf 12416639145) (lf 12416639145)) (node (lf 15101272277) (lf 927843783054671918) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812360920) (lf 747672308961034248) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 882782497342455820) (lf 13355835527)) (node (lf 128105521160357) (lf 136352529055790) (lf 8560226092389193351210) (lf 128105521160357)) (node (lf 140750441922736) (lf 1116976278525280280) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906676933) (lf 1008911876090331200) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593105864873598986) (lf 3244369) (lf 855765297222090772) (lf 9961593105864873598986)) (node (lf 26941189349391) (lf 954876383787122766) (lf 1071964470836232252) (lf 26941189349391)) (node (lf 5302214667) (lf 8265042151815214858270) (lf 5302214667) (lf 5302214667)) (node (lf 13429734148749317144620) (lf 116008006680590) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268893319) (lf 89620399390744) (lf 13153894460) (lf 10268893319)) (node (lf 16443138197) (lf 109960827043886) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 8855446054063609479208) (lf 1745107) (lf 1745107)) (node (lf 66528306159701) (lf 950373883738456132) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1351843) (lf 107212987285534) (lf 8560172045895129923620) (lf 1351843)) (node (lf 1531963) (lf 6346436649659320827928) (lf 1531963) (lf 1531963)) (node (lf 679963) (lf 123151745384494) (lf 679963) (lf 679963)) (node (lf 16577847487) (lf 8781442887394336833544) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 78074720927756) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 92369915854888) (lf 8560081975002093977638) (lf 88859811120685952352403462)) (node (lf 35738222026797) (lf 8855211858086892765208) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401457315920) (lf 8265042165009354391606) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110511187435657) (lf 3195187) (lf 90169483231246) (lf 110511187435657)) (node (lf 1053936882281627786) (lf 1008908577555300387) (lf 1044931877553012784) (lf 1053936882281627786)) (node (lf 1026937276495052932) (lf 774706000413687838) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 8855392028460266979400) (lf 1908841) (lf 1908841))) (node (node (lf 97316510998665) (lf 3162467) (lf 127554489745446) (lf 97316510998665)) (node (lf 35737416622121) (lf 864774701003046936) (lf 8707908152260916215888) (lf 35737416622121)) (node (lf 100948774286038799349235726) (lf 7600833269868454576168) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913796814) (lf 950356289404665892) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 101715094446217) (lf 113262785069134) (lf 134155988795496) (lf 101715094446217)) (node (lf 101717107957927) (lf 1008908580776837178) (lf 101717107957927) (lf 101717107957927)) (node (lf 680007) (lf 7379562415175108132908) (lf 680007) (lf 680007)) (node (lf 7986798647) (lf 639585917903945736) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 6125057699778824273932) (lf 1409392645)) (node (lf 57727649128487) (lf 878301994438541356) (lf 792726996932493354) (lf 57727649128487)) (node (lf 106115691405471) (lf 8264961083723387158552) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 7600923351756606799930) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 3375425) (lf 8781388847497343172622) (lf 10403045515)) (node (lf 59926672416805) (lf 954868685058244672) (lf 8781713125362212110384) (lf 59926672416805)) (node (lf 57729259970569) (lf 1008893184392413214) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 9150666037728258162766) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013707411) (lf 3309933) (lf 17181261866) (lf 12013707411)) (node (lf 106114751733905) (lf 954849992085504030) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750412365) (lf 9150404808059149271080) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312604388730732592) (lf 950363986791481392) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1532059) (lf 107212584632344) (lf 7231889378995314442276) (lf 1532059)) (node (lf 35737953558569) (lf 113259361976396) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108004269683425430) (lf 8265096202707324796972) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13872496543863466164280) (lf 6272631650169745866760) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3424537) (lf 7674611223571009454092) (lf 1105927)) (node (lf 92919941079177) (lf 107214597963822) (lf 1044928579018129450) (lf 92919941079177)) (node (lf 11806208975238779568176) (lf 8855301930079440338968) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 8855392020763685584954) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988683) (lf 3408201) (lf 8781713106670514438158) (lf 11610988683)) (node (lf 130303739125901) (lf 1008916278633300040) (lf 8560172056890246201400) (lf 130303739125901)) (node (lf 119311039013001) (lf 8264979101420431556638) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288176133265261412394) (lf 140751649439752) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117108257235077) (lf 3252619) (lf 127555295051826) (lf 117108257235077)) (node (lf 11289920815357025861650) (lf 819749699845537836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353737) (lf 7600959370658021179432) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 1062965522885083192) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399822) (lf 1008889885857439768) (lf 8560118002699601379364) (lf 10551960982613777399822)) (node (lf 101717107875993) (lf 6346391613663047041048) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272265) (lf 1116994970222805038) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302006923448) (lf 6789167505832317108232) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1122313) (lf 3211559) (lf 1071933684510588940) (lf 1122313)) (node (lf 128105521160329) (lf 900819991971561526) (lf 8707908131370195288106) (lf 128105521160329)) (node (lf 581699) (lf 9150512885654113337368) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 8855365002464456196160) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 3359063) (lf 101166076067876) (lf 87420906365063)) (node (lf 61026184060967) (lf 1008922875703066708) (lf 1071971067906097212) (lf 61026184060967)) (node (lf 42336231399437) (lf 1008893184392658974) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 950367283447365652) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546503) (lf 92369916657704) (lf 15972810812) (lf 10671546503)) (node (lf 16443023509) (lf 123154966773806) (lf 16443023509) (lf 16443023509)) (node (lf 1744981) (lf 864785690750468140) (lf 1744981) (lf 1744981)) (node (lf 1675405039932047444) (lf 140751649931332) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1351717) (lf 878304192522305566) (lf 8707800041680603316260) (lf 1351717)) (node (lf 67624193466427) (lf 7084306412609045069848) (lf 67624193466427) (lf 67624193466427)) (node (lf 104576584825608356753915930) (lf 1117024657037197358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753999085758) (lf 8707691939896383438856) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 90169349013516) (lf 1204359)) (node (lf 819747502366670982) (lf 878304193193394216) (lf 1153019372282200102) (lf 819747502366670982)) (node (lf 173727132655660) (lf 864774695634190360) (lf 173727132655660) (lf 173727132655660)) (node (lf 17181712600) (lf 1008906378532192310) (lf 17181712600) (lf 17181712600))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 97866064740366) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 1080971125435793466) (lf 140749300006960) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 7379472335485979164702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 9150666034429723279432) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 792713258540826760) (lf 3342691) (lf 17181229094) (lf 792713258540826760)) (node (lf 62125695672361) (lf 954846693550620696) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967755) (lf 9150359772062875484200) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946225) (lf 1062965521542905892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972861642219094152) (lf 123158389719136) (lf 17181818990) (lf 972861642219094152)) (node (lf 101717107859607) (lf 105562780565568) (lf 101717107859607) (lf 101717107859607)) (node (lf 974871) (lf 8265006130714777223212) (lf 974871) (lf 974871)) (node (lf 16712130743) (lf 96766150443016) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 738667308729532428) (lf 4630683653)) (node (lf 31339370061861) (lf 864785697394393132) (lf 8560081977201117233194) (lf 31339370061861)) (node (lf 12953575583) (lf 7379535382582227583000) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 9150449853951027707962) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3506497) (lf 792711603769704462) (lf 13624500363)) (node (lf 33538124849165) (lf 1008911876090257472) (lf 1044932977064640562) (lf 33538124849165)) (node (lf 99135754527527676485877768) (lf 7084369466302363254814) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 9150666047623862812768) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46730922074131) (lf 3375473) (lf 104465416306736) (lf 46730922074131)) (node (lf 864788446778294416) (lf 774711504548495400) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62128917192783) (lf 7822257249148155150376) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107185) (lf 140751649767472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12550627475) (lf 878304192119652376) (lf 1153014974101405732) (lf 12550627475)) (node (lf 66524279136297) (lf 136349106503756) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 9150593961442522431532) (lf 8120901717) (lf 8120901717)) (node (lf 13872496542763149099064) (lf 7231862342004387381256) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 7010555458514021908492) (lf 2617368583)) (node (lf 128104984289447) (lf 107215269134382) (lf 7231979454286396899370) (lf 128104984289447)) (node (lf 1441187618913452080) (lf 7822320290746845429784) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564549) (lf 9150666026733141884986) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988677) (lf 3391821) (lf 96766955749396) (lf 11610988677)) (node (lf 130303739076749) (lf 1117002669690388552) (lf 8707908139066776682552) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 864777994974527518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 950360685840629772) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408773) (lf 3449251) (lf 104465953177656) (lf 14295408773)) (node (lf 12550824083) (lf 94567664287788) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898670280) (lf 9150485872852442087464) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 116012436029500) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 104464276209814) (lf 1080953530968047640) (lf 1044925280483246116) (lf 104464276209814)) (node (lf 12953526425) (lf 7084261376612771282968) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 954868679756480558) (lf 14564270233) (lf 14564270233)) (node (lf 17181868268) (lf 7674611221371986198536) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 84122371432583) (lf 3162411) (lf 7674728317161321299980) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 1008906383028650038) (lf 828759092486406192) (lf 8560118005452542083208)) (node (lf 1613893) (lf 8855446045267516456984) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8855446067257749012544) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955783) (lf 3490135) (lf 127554355527716) (lf 113810124955783)) (node (lf 25841409253391) (lf 1080987066810892384) (lf 140753058463804) (lf 25841409253391)) (node (lf 51132458639373) (lf 8265096195010743402526) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218402152620) (lf 14161313828) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1253401) (lf 10939924526) (lf 114361960628286) (lf 1253401)) (node (lf 134152365310100) (lf 864791193677463606) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632900) (lf 1116987273641312300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114405) (lf 1099005866588143720) (lf 16712114405) (lf 16712114405))) (node (node (lf 10773348921001831055364) (lf 900827138461597726) (lf 1153049058962374692) (lf 10773348921001831055364)) (node (lf 33539064422427) (lf 7822176175558769311768) (lf 33539064422427) (lf 33539064422427)) (node (lf 14094516378) (lf 7822257256844736544822) (lf 14094516378) (lf 14094516378)) (node (lf 2105569) (lf 1062924286098374664) (lf 2105569) (lf 2105569)))))) (node (node (node (node (node (lf 90117) (lf 17248952513) (lf 8707745983091911983112) (lf 90117)) (node (lf 15369314469) (lf 1008913529518686238) (lf 7010528451209908797478) (lf 15369314469)) (node (lf 94905178124558541550600218) (lf 6715389545532692463640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 864791189114060854) (lf 778319) (lf 778319))) (node (node (lf 110512261111943) (lf 3391789) (lf 8707800028486463782924) (lf 110512261111943)) (node (lf 90068884532267570048622626) (lf 1116999922186387510) (lf 8707691961886615994416) (lf 90068884532267570048622626)) (node (lf 97926681115941660810297348) (lf 6715371534432717832222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1008916274136842312) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 3375457) (lf 96768163708966) (lf 927828394254614662)) (node (lf 61026049777679) (lf 1117024662070427760) (lf 8560226103384309628990) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 9150666011339979096094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995246) (lf 1728572) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330573011789929414664) (lf 107214867136570) (lf 127557308317776) (lf 10330573011789929414664)) (node (lf 34638441930791) (lf 1008906381753581622) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109380) (lf 8264961094718503436332) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007269) (lf 6789032397843495747592) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597579) (lf 3293443) (lf 9395732492) (lf 1597579)) (node (lf 1384489) (lf 927848736896958504) (lf 140748628918310) (lf 1384489)) (node (lf 35738356211759) (lf 1080947480969199640) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 8855392018564662329398) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3211577) (lf 127552879132686) (lf 1006739467)) (node (lf 24741897609229) (lf 900825483422752832) (lf 8707800048277673082928) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 9150359766565317345310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 1080980466318344268) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 936845489248239752) (lf 3342697) (lf 104465013653546) (lf 936845489248239752)) (node (lf 11216124835161333678124) (lf 774706006990356510) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1071971074416656582) (lf 1008898681950552104) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129722695729) (lf 140751649685542) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 734173610880778264) (lf 8560036937906308562980) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1116998270368809024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 8265042159511796252716) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 114358336749576) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 8781388846397831544844) (lf 13221568645)) (node (lf 57727112224777) (lf 954870334929666092) (lf 7010591503803715354666) (lf 57727112224777)) (node (lf 864796144299327646) (lf 8855274908481676066840) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925283) (lf 9150485882748046737466) (lf 1925283) (lf 1925283))) (node (node (lf 1207006482449645572) (lf 3227973) (lf 882783596854083598) (lf 1207006482449645572)) (node (lf 90673421238059478307651596) (lf 1116999922857476160) (lf 1044936275599523896) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 8855256897381701435422) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052578913616040) (lf 950350789967396872) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268876947) (lf 3506545) (lf 130853695766576) (lf 10268876947)) (node (lf 8855301943827363070096) (lf 900812294115098664) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12396716465226540220488) (lf 864783492532666408) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419363505) (lf 1062965522482430002) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1261716) (lf 900809545872900120) (lf 8707655926492527198244) (lf 1261716)) (node (lf 66524279021593) (lf 1008922874427998292) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901705) (lf 864793387331960878) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185305) (lf 6272640657369000624136) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 8560117989505461846028) (lf 13355786375)) (node (lf 97318121808009) (lf 116561319460910) (lf 8560172049193664806954) (lf 97318121808009)) (node (lf 106115624272048) (lf 954846689524023320) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241477) (lf 9150485886046581620800) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 3457359) (lf 6789194534027151147028) (lf 43433863667727)) (node (lf 1062946280693858444) (lf 123158389325900) (lf 140750239547452) (lf 1062946280693858444)) (node (lf 1663051) (lf 9150449838557864919070) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 1062965519932293132) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3691241495) (lf 3219847) (lf 130854232637496) (lf 3691241495)) (node (lf 16443187379) (lf 100065222246446) (lf 16443187379) (lf 16443187379)) (node (lf 1080987069898621072) (lf 8265096200508301541416) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577880243) (lf 17181597756) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 774708756708950046) (lf 8560145024297365651492) (lf 319523)) (node (lf 136902151184553) (lf 8264852997332330070040) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007709) (lf 1080973869248479278) (lf 1007709) (lf 1007709)) (node (lf 17181868268) (lf 7231916385199915925512) (lf 17181868268) (lf 17181868268))))) (node (node (node (node (lf 155659) (lf 17249018049) (lf 8781695088973470040072) (lf 155659)) (node (lf 30239724216359) (lf 1116999920575774750) (lf 6567833615037838524454) (lf 30239724216359)) (node (lf 104466155454618) (lf 774702703892070424) (lf 104466155454618) (lf 104466155454618)) (node (lf 12986944728738600517712) (lf 8855301946572114755638) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325701) (lf 3244337) (lf 1153052355886694412) (lf 92919001325701)) (node (lf 129205167038635) (lf 900827140340645946) (lf 855780690384879664) (lf 129205167038635)) (node (lf 954873085387358340) (lf 8264898036627138740254) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 8855365006862502707272) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015049) (lf 3490145) (lf 104464745218086) (lf 97316511015049)) (node (lf 26941189365801) (lf 83572547764248) (lf 8707908145663846449220) (lf 26941189365801)) (node (lf 61028331806735) (lf 7084324435803647606824) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194319) (lf 15570985064) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573028832560971784) (lf 109964250185800) (lf 17181573200) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 900822189719748666) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 7822257251347178405932) (lf 729159) (lf 729159)) (node (lf 8121147495) (lf 1152998479547695112) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 129751768203276) (lf 1409359877)) (node (lf 57727112241189) (lf 1080971124227833896) (lf 8781587019075087368230) (lf 57727112241189)) (node (lf 34638576148511) (lf 7379517368183718068248) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 9150666024534118629430) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3277117) (lf 7010501416418004992014) (lf 10403029131)) (node (lf 59926403964941) (lf 927847081589604387) (lf 8707908134668730171440) (lf 59926403964941)) (node (lf 57729259986953) (lf 900806791724908574) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 1117024657037197388) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422773267) (lf 3195245) (lf 129753781469226) (lf 3422773267)) (node (lf 106114751766673) (lf 864777999537930270) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071970524325265550) (lf 7822239234749645635624) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111225344864161882050265136) (lf 828759094029910064) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1302683) (lf 774708756306296856) (lf 6789167521225479897124) (lf 1302683)) (node (lf 9076653869361651826838) (lf 1008916277358231624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 1008900880974053420) (lf 2023623) (lf 2023623)) (node (lf 66528440295481) (lf 134149546344456) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 6494019602851450667020) (lf 11074183301)) (node (lf 57728185999369) (lf 1008913530458210348) (lf 1153022671085568042) (lf 57728185999369)) (node (lf 35738356228145) (lf 7600923333064909127704) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 1116994970222952506) (lf 7315726437) (lf 7315726437))) (node (node (lf 1207006484530044932) (lf 3211591) (lf 1098956382189092878) (lf 1207006484530044932)) (node (lf 130304007577771) (lf 927851487487967304) (lf 7674701319752812838968) (lf 130304007577771)) (node (lf 114912455598217) (lf 837756397210255390) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 1044951121154342920) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253525) (lf 3228021) (lf 11945869362) (lf 1253525)) (node (lf 11289668611578869858322) (lf 1080956279210246184) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353743) (lf 8855301938875533361192) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856689) (lf 950367285863284792) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302559) (lf 927848735823216664) (lf 7010564478907416199204) (lf 1302559)) (node (lf 12416639129) (lf 1117015862554853472) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 954865381221548078) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360888) (lf 7010510420318724866056) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 936825693676208140) (lf 11208417415)) (node (lf 128104447385737) (lf 837769597188259894) (lf 8707800044979138199594) (lf 128104447385737)) (node (lf 140750441873584) (lf 7822347312344609701912) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906676901) (lf 1080969471202000960) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105864873598982) (lf 3375445) (lf 91270471270436) (lf 9961593105864873598982)) (node (lf 61026184060971) (lf 1008919579315667022) (lf 140750642249788) (lf 61026184060971)) (node (lf 15772278987) (lf 8855337962174994251806) (lf 15772278987) (lf 15772278987)) (node (lf 110016382146554406048989228) (lf 140751649488910) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282175639) (lf 107212585435160) (lf 13959299132) (lf 12282175639)) (node (lf 12416491669) (lf 9664299054) (lf 12416491669) (lf 12416491669)) (node (lf 1728707) (lf 9150593959243499175976) (lf 1728707) (lf 1728707)) (node (lf 66528306045013) (lf 1044951125180874820) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1368227) (lf 819744752982736926) (lf 8707745998485074772004) (lf 1368227)) (node (lf 34638710399027) (lf 756688303369289752) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007691) (lf 1080980466318344238) (lf 1007691) (lf 1007691)) (node (lf 17181884654) (lf 1153018270757289992) (lf 17181884654) (lf 17181884654))))) (node (node (node (node (lf 1335429) (lf 141303956119745) (lf 6051171644292049518604) (lf 1335429)) (node (lf 100616656707719) (lf 819747502097350696) (lf 1153018272770555942) (lf 100616656707719)) (node (lf 1423172670715281452) (lf 9150359763266782461976) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 141302345441489) (lf 8855337975369133785142) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110512261177481) (lf 3227955) (lf 91268994875406) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 1008908582051905594) (lf 1062946276330930224) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 6715389548831227346974) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642341) (lf 9150539933640156676168) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 114908697043081) (lf 3228003) (lf 129753513033766) (lf 114908697043081)) (node (lf 62125695688745) (lf 900803498022076440) (lf 8781695128555888640080) (lf 62125695688745)) (node (lf 100949364644900102929465358) (lf 7822194198753371848744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 116009483075620) (lf 1974385) (lf 1974385))) (node (node (lf 119307280490633) (lf 116559172468820) (lf 17181769832) (lf 119307280490633)) (node (lf 105015777091751) (lf 1080966174814896186) (lf 105015777091751) (lf 105015777091751)) (node (lf 778311) (lf 864785691555921964) (lf 778311) (lf 778311)) (node (lf 16712130803) (lf 90169080578056) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 6272631652368769122316) (lf 2483134469)) (node (lf 31338833174537) (lf 837764099630121004) (lf 7010555475006696325162) (lf 31338833174537)) (node (lf 12953575611) (lf 8855256894083166552088) (lf 12953575611) (lf 12953575611)) (node (lf 1876163) (lf 7822284280641524072506) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3408193) (lf 1153011674090078222) (lf 11476787339)) (node (lf 33538393350157) (lf 954870336271843392) (lf 1153051258790969392) (lf 33538393350157)) (node (lf 57729796874249) (lf 1080950779504082974) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 8855446078252865290324) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013723795) (lf 3162479) (lf 97868346441776) (lf 12013723795)) (node (lf 132504104607913) (lf 1008893187614048286) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843434573) (lf 7084387486198430908456) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107241) (lf 950373882396278832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579283) (lf 819744752580083736) (lf 7674611236765148987428) (lf 10671579283)) (node (lf 35737953558553) (lf 116557896908876) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 8855392013067104190508) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 6493992579054663139336) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 8707628891700623392780) (lf 1006706695)) (node (lf 128104447402149) (lf 102265520603182) (lf 1062942977796046890) (lf 128104447402149)) (node (lf 1441187619047702584) (lf 9150449835259330035736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 9150539925943575281722) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940485) (lf 3424585) (lf 1153052356020912142) (lf 9731940485)) (node (lf 97318390243469) (lf 1008916280780783688) (lf 1153029269094957112) (lf 97318390243469)) (node (lf 128107132035209) (lf 8855274911780210950174) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 14161117196) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220741) (lf 3375481) (lf 130853829984306) (lf 1220741)) (node (lf 12550856883) (lf 837764098355052588) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 7822320299542938452008) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419314385) (lf 1098994319904112696) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960982613777367054) (lf 1008895936929988632) (lf 8707691955289546227748) (lf 10551960982613777367054)) (node (lf 136901614297257) (lf 711652307095502872) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711950553) (lf 900825483422728238) (lf 16711950553) (lf 16711950553)) (node (lf 9445854496202495295672) (lf 765686707470549000) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 140746884087820) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 107214598144054) (lf 8781713122063677227050) (lf 6789194545579406164104)) (node (lf 1614019) (lf 8265096191712208519192) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 8265096213702441074752) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431687) (lf 3408215) (lf 11006345252) (lf 113809185431687)) (node (lf 34637904994319) (lf 1008922877850550356) (lf 140751447654460) (lf 34637904994319)) (node (lf 59928820162629) (lf 1116979577060163614) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177957) (lf 1044951121959649300) (lf 16175177957) (lf 16175177957))) (node (node (lf 12282224791) (lf 107213659177000) (lf 16375513148) (lf 12282224791)) (node (lf 101167016476820) (lf 131951059927086) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327403610181) (lf 94563100639276) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114419) (lf 1062965524495695952) (lf 16712114419) (lf 16712114419))) (node (node (lf 10773096719422698307588) (lf 864780749256523806) (lf 8781587017975575740452) (lf 10773096719422698307588)) (node (lf 33539064487979) (lf 7379454317788934766616) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 7084387493895012302902) (lf 1728715) (lf 1728715)) (node (lf 16510730430) (lf 882780298319200264) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 91268860657676) (lf 1335431)) (node (lf 1035927981128999074) (lf 864783498371137576) (lf 7010591501604692099110) (lf 1035927981128999074)) (node (lf 1564735) (lf 900803493190025240) (lf 1564735) (lf 1564735)) (node (lf 17181712592) (lf 1080963973643862070) (lf 17181712592) (lf 17181712592))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 101164599672846) (lf 7379454317793297612932)) (node (lf 33538393350187) (lf 1116994973108994106) (lf 7674728336952530599984) (lf 33538393350187)) (node (lf 13893181639) (lf 774706002426953758) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 954876376337989708) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 936828446616682632) (lf 3178857) (lf 96768432144426) (lf 936828446616682632)) (node (lf 62126769446957) (lf 1008889889079164952) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858300559) (lf 819747494782418984) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 950356289538883622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972878684850667668) (lf 131952335257712) (lf 17181868148) (lf 972878684850667668)) (node (lf 135802102669479) (lf 927847086018904128) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038938879508502) (lf 8855301941074556616748) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 97865662087176) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 7010501415318493364236) (lf 4630814725)) (node (lf 26940786647049) (lf 864785690951942188) (lf 8707655929791062081578) (lf 26940786647049)) (node (lf 105015911309471) (lf 837753098675372056) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892547) (lf 900822185156345914) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7231916388498450808846) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 1008913531800387648) (lf 7674701316454277955634) (lf 59927477723173)) (node (lf 99135754527527676485861384) (lf 7379517371482252951582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063144) (lf 116010825539640) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1243006692703223812) (lf 3408241) (lf 107763951239216) (lf 1243006692703223812)) (node (lf 1080969475564863656) (lf 92368640786472) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750395977) (lf 8264979106917989695528) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 950360688390766642) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550627467) (lf 864774695634100248) (lf 6789194542823244169252) (lf 12550627467)) (node (lf 66524279136281) (lf 954876380364570702) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385241) (lf 9150666019036560490540) (lf 5973385241) (lf 5973385241)) (node (lf 141303956300009) (lf 8560027915313891016712) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 8707655913298387664908) (lf 4765048839)) (node (lf 101716168335497) (lf 109962102112302) (lf 7674701312056231444522) (lf 101716168335497)) (node (lf 106115691389105) (lf 8265042148516679974936) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 900825483691229248) (lf 7852564517) (lf 7852564517))) (node (node (lf 774698310208405636) (lf 3457357) (lf 9932603412) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 1117002671837872200) (lf 1153049060304551992) (lf 792728653582860428)) (node (lf 8560226109437932765320) (lf 7600923336363444011038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 116007872462860) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3473785) (lf 107764488110136) (lf 1237015)) (node (lf 16308986035) (lf 954857688666898476) (lf 16308986035) (lf 16308986035)) (node (lf 1008921229322158224) (lf 954855485617045544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445818464106941382832) (lf 127557509644348) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 104464276209806) (lf 1080971123154092056) (lf 1062939679261163556) (lf 104464276209806)) (node (lf 16711688377) (lf 7379409281792660979736) (lf 16711688377) (lf 16711688377)) (node (lf 16711884953) (lf 1008911876090232878) (lf 16711884953) (lf 16711884953)) (node (lf 17181868268) (lf 8560054936911655288840) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 92918464454791) (lf 3195179) (lf 8707745985290935238668) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 1008913531129298998) (lf 7010591507102250238000) (lf 8560118009301034123400)) (node (lf 46734412161093) (lf 9150593950447406153752) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 9150593972437638709312) (lf 7449927751) (lf 7449927751))) (node (node (lf 711647915559436422) (lf 3359067) (lf 129753378816036) (lf 711647915559436422)) (node (lf 61026049810471) (lf 1080987068958376032) (lf 1071986461069115452) (lf 61026049810471)) (node (lf 59928551661581) (lf 8855392005370522796062) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 14161330214) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 13087408174) (lf 17181425726) (lf 13745439023113)) (node (lf 134152767963284) (lf 900819990696493110) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762089264516544363790356) (lf 6863008545114027376684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114389) (lf 140753059340392) (lf 16712114389) (lf 16712114389))) (node (node (lf 10773348923200854310916) (lf 107212987531294) (lf 8781713118765142343716) (lf 10773348923200854310916)) (node (lf 67624059232299) (lf 8264898033328603856920) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321749) (lf 8264979114614571089974) (lf 6510321749) (lf 6510321749)) (node (lf 2105537) (lf 1071931485487333384) (lf 2105537) (lf 2105537)))))) (node (node (node (node (node (lf 155653) (lf 17248821441) (lf 1153029265873731592) (lf 155653)) (node (lf 11611185285) (lf 1080953531370700830) (lf 7231889380094826070054) (lf 11611185285)) (node (lf 105015911276715) (lf 6862963498122637312024) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 7600923349557583544374) (lf 778271) (lf 778271))) (node (node (lf 84122371432581) (lf 3359023) (lf 1153035863212032012) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 864793393975787578) (lf 8781478938181588418608) (lf 90068884478223274941366282)) (node (lf 97926681115943859833552900) (lf 6862945487022662680606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 1080973869248512072) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 3408225) (lf 97867675353126) (lf 79724190736521)) (node (lf 61027123585039) (lf 711652313672171544) (lf 8781587032269226901566) (lf 61027123585039)) (node (lf 100344827939107644646129676) (lf 774711497971826728) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110620845065368920025317422) (lf 14161526846) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573028832560988180) (lf 105564056191040) (lf 129756331606096) (lf 10330573028832560988180)) (node (lf 34638307680295) (lf 1080963975791640630) (lf 34638307680295) (lf 34638307680295)) (node (lf 972894631594852500) (lf 9150404810258172526636) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007253) (lf 630578718649188360) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597587) (lf 3318163) (lf 104463000387596) (lf 1597587)) (node (lf 26940786663461) (lf 1008898686447255592) (lf 7674701309857208188966) (lf 26940786663461)) (node (lf 35738356211743) (lf 1116976278525034520) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 9150539923744552026166) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3359035) (lf 130851414065166) (lf 2885787659)) (node (lf 59926403964965) (lf 900827140743299136) (lf 8781587024572645507120) (lf 59926403964965)) (node (lf 1646665) (lf 819741997224280094) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 1117009263874179148) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1204243) (lf 3441003) (lf 107763548586026) (lf 1204243)) (node (lf 11216124835161333661736) (lf 86871082647582) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 936862535504150670) (lf 6863008542915004121128) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129722499121) (lf 936842186552115242) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080595987) (lf 878288798956634136) (lf 1153012775078117412) (lf 2080595987)) (node (lf 9076653869361651925158) (lf 109960827076680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 8855337969871575646252) (lf 1728711) (lf 1728711)) (node (lf 2039929) (lf 127552476479496) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 1153011673955860492) (lf 10000375941)) (node (lf 31339370061833) (lf 1008900880973791267) (lf 7674674290458467172394) (lf 31339370061833)) (node (lf 1581121) (lf 9150422813661565763608) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 954865381221695546) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 3260741) (lf 936826793187835918) (lf 9887797121270128132100)) (node (lf 90673421238059478307602444) (lf 109962102145096) (lf 1062950674377441336) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 9150404802561591132190) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 950360685572194312) (lf 1925227) (lf 1925227))) (node (node (lf 1220755) (lf 3539313) (lf 134152230699056) (lf 1220755)) (node (lf 1466419) (lf 92368641032232) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 7600923341861002149928) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 1098994319501459506) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261708) (lf 900827138058944536) (lf 8781442902787499622436) (lf 1261708)) (node (lf 11511308769138242404392) (lf 1080980468466057300) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973286937) (lf 900822184887795758) (lf 5973286937) (lf 5973286937)) (node (lf 141303956185273) (lf 6494001586253917896712) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 1153022669072302092) (lf 10134610055)) (node (lf 128104984289445) (lf 123158389325870) (lf 8707746001783609655338) (lf 128104984289445)) (node (lf 1153027620231119024) (lf 1008889885857775640) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 927847081589702720) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879698046982) (lf 3490127) (lf 792714902304587796) (lf 9961448981879698046982)) (node (lf 26941189349415) (lf 131954482479180) (lf 936856480001851452) (lf 26941189349415)) (node (lf 5302231115) (lf 900806791993557022) (lf 5302231115) (lf 5302231115)) (node (lf 62129722662989) (lf 140751649472524) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268893331) (lf 3416479) (lf 17181376568) (lf 10268893331)) (node (lf 12013838485) (lf 102264245534766) (lf 12013838485) (lf 12013838485)) (node (lf 1728595) (lf 8855392010868080934952) (lf 1728595) (lf 1728595)) (node (lf 1108019665060905138) (lf 950373883335802942) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 352291) (lf 878296495940796446) (lf 1153025969217847332) (lf 352291)) (node (lf 136902151184537) (lf 8855148807692109463576) (lf 136902151184537) (lf 136902151184537)) (node (lf 761883) (lf 1117002666804314158) (lf 761883) (lf 761883)) (node (lf 17249001663) (lf 7674638242969750470664) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952545) (lf 1153049057083326472) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 774711505823563816) (lf 6789194543922755797030) (lf 88859811084653856798556166)) (node (lf 104466155389082) (lf 7822194189957278826520) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457348696) (lf 9150449851752004452406) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370117) (lf 3260721) (lf 1153055654421626892) (lf 110511187370117)) (node (lf 837764100167843978) (lf 107214866579514) (lf 882802288551755824) (lf 837764100167843978)) (node (lf 1026930679425286276) (lf 8855193846986918133790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 9150512912042392404040) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059465) (lf 3514795) (lf 107763280150566) (lf 114908697059465)) (node (lf 35737416622125) (lf 819738704729260056) (lf 1153049061109858372) (lf 35737416622125)) (node (lf 61028197556295) (lf 7379472340983537303592) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 15839420524) (lf 16040943823) (lf 16040943823))) (node (node (lf 84122774184073) (lf 10939924556) (lf 129757942218856) (lf 84122774184073)) (node (lf 93696104703966975552176150) (lf 102264245682234) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974937) (lf 8264979109117012951084) (lf 974937) (lf 974937)) (node (lf 8121147447) (lf 6051171642093026263048) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 130851279847436) (lf 2483101701)) (node (lf 31339370061863) (lf 107213926809644) (lf 1153049059096592422) (lf 31339370061863)) (node (lf 34638576082975) (lf 819738700165857304) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 7379562422871689527354) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3309885) (lf 7231862345302922264590) (lf 11476770955)) (node (lf 33538393350181) (lf 927847087293972544) (lf 8781695110963702595632) (lf 33538393350181)) (node (lf 57729796874309) (lf 86866519244830) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 8855446074954330406990) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 3244397) (lf 130853293113386) (lf 10134659219)) (node (lf 132504104607917) (lf 900806796556959774) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 8264961092519480180776) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 950360688256548912) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269907) (lf 878296495538143256) (lf 765702100633337892) (lf 1269907)) (node (lf 9076653868811560468630) (lf 1080973871396290632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 1080958476085723180) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 17180983304) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 6789167508031340363788) (lf 13221666949)) (node (lf 97318121824421) (lf 1116987276527599660) (lf 882798990016872490) (lf 97318121824421)) (node (lf 35738222010417) (lf 7822284261949826400280) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 9150512904345811009594) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940491) (lf 3293511) (lf 140747018305550) (lf 9731940491)) (node (lf 95119232770189) (lf 954873083104755784) (lf 8560145035292481929272) (lf 95119232770189)) (node (lf 128106595131529) (lf 7600896314765679738910) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255266859) (lf 1062965519663857672) (lf 8255266859) (lf 8255266859))) (node (node (lf 14295441557) (lf 3277173) (lf 104465550524466) (lf 14295441557)) (node (lf 11289920815357227327522) (lf 1116985076229275688) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573265) (lf 9150449844055423057960) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347153) (lf 950373882933149752) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960965571011592206) (lf 954852741401444376) (lf 828752495416639524) (lf 10551960965571011592206)) (node (lf 106115288719513) (lf 1117024658647875696) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711885013) (lf 1008908577555300398) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 8560036922513145774088) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 1044912086343712780) (lf 13356032135)) (node (lf 101716705222793) (lf 878304194132918326) (lf 8781587021274110623786) (lf 101716705222793)) (node (lf 1597507) (lf 8265069170114444247064) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 7822347334334842257472) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3391829) (lf 93469494558756) (lf 87420906365067)) (node (lf 34637904994343) (lf 1080977173353726030) (lf 1044949469739221052) (lf 34637904994343)) (node (lf 13893197963) (lf 9150485867354883948574) (lf 13893197963) (lf 13893197963)) (node (lf 13429720636300764741676) (lf 950350790772703252) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546515) (lf 89620802043934) (lf 15570108476) (lf 10671546515)) (node (lf 16443187365) (lf 113259361976366) (lf 16443187365) (lf 16443187365)) (node (lf 1990867) (lf 819749693805674540) (lf 1990867) (lf 1990867)) (node (lf 1675405039932162148) (lf 1062965523690389572) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1400995) (lf 878301993499017246) (lf 8781532974780047196196) (lf 1400995)) (node (lf 34638710399019) (lf 6715371531134182948888) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 1080987063388209198) (lf 614427) (lf 614427)) (node (lf 17181884606) (lf 8560090965708674318344) (lf 17181884606) (lf 17181884606))))) (node (node (node (node (lf 1597573) (lf 141303419248833) (lf 6493893502061884063756) (lf 1597573)) (node (lf 127005875314855) (lf 878301994170105896) (lf 6789203551122010554406) (lf 127005875314855)) (node (lf 1423172670715281452) (lf 819738698689396760) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 140752589619408) (lf 9150485880549023481910) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 110512261243017) (lf 3277107) (lf 93468018163726) (lf 110512261243017)) (node (lf 1053944578863022218) (lf 1008908577555374138) (lf 1071953475719888944) (lf 1053944578863022218)) (node (lf 6912860231) (lf 6862963501421172195358) (lf 6912860231) (lf 6912860231)) (node (lf 66527500738633) (lf 8855446071655795523656) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 114910844559501) (lf 3260771) (lf 130853024677926) (lf 114910844559501)) (node (lf 62126769446959) (lf 83572548010008) (lf 8781713142954398154832) (lf 62126769446959)) (node (lf 100949364644900102929432590) (lf 8264916056523206393896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 950363985986175012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007049) (lf 116561319952468) (lf 130857722298476) (lf 119309428007049)) (node (lf 105015777091735) (lf 1116994971833925690) (lf 105015777091735) (lf 105015777091735)) (node (lf 974919) (lf 7600923344060025405484) (lf 974919) (lf 974919)) (node (lf 2040055) (lf 91268592222216) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 6493992581253686394892) (lf 4630618117)) (node (lf 57728185999399) (lf 878304193461829676) (lf 7231916403891613597738) (lf 57728185999399)) (node (lf 106115691372703) (lf 9150404799263056248856) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 8265006138411358617658) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3440961) (lf 747675607495917582) (lf 13624270987)) (node (lf 59927477755949) (lf 1008911876090232867) (lf 7674674294856513683506) (lf 59927477755949)) (node (lf 99135754527527676485877828) (lf 1116979577059917854) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 9150593983432754987092) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 101166881374256) (lf 7748434236364146507923)) (node (lf 132503030800529) (lf 1080950781652107294) (lf 132503030800529) (lf 132503030800529)) (node (lf 53331750412361) (lf 7379535391378320605224) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363565) (lf 1062965522348212272) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671579275) (lf 878301993096364056) (lf 8560054952304818077732) (lf 10671579275)) (node (lf 66524816023607) (lf 123154966773836) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 9150539918246993887276) (lf 6510288981) (lf 6510288981)) (node (lf 113643491687329514818043960) (lf 6789140484234552836104) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 6789194529629104635916) (lf 2617319431)) (node (lf 101716705222823) (lf 107214866432046) (lf 1071950177185005610) (lf 101716705222823)) (node (lf 1441187619047702576) (lf 900803493458673688) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 8855446063959214129210) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3457353) (lf 91269397528596) (lf 95117487743109)) (node (lf 130304007577765) (lf 1080973872671359048) (lf 8560226100085774745656) (lf 130304007577765)) (node (lf 128107668906121) (lf 9150422816960100646942) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 950349690724188172) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408773) (lf 3408249) (lf 17181327410) (lf 14295408773)) (node (lf 12282388627) (lf 864785696119324716) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 8265042157312772997160) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419314353) (lf 140751649833016) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 86441664369572064459407374) (lf 1008889885857701912) (lf 1153022670682914852) (lf 86441664369572064459407374)) (node (lf 136901614297241) (lf 6715326495137909162008) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272217) (lf 105558217064494) (lf 15101272217) (lf 15101272217)) (node (lf 8255332411) (lf 7010528434717234380808) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 9740205152082650513412) (lf 3309863) (lf 7231979437793722482700) (lf 9740205152082650513412)) (node (lf 8560118009301034123428) (lf 927848737836482614) (lf 1153051258388316202) (lf 8560118009301034123428)) (node (lf 1630403) (lf 8855392002071987912728) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 8855392024062220468288) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124972175) (lf 3424599) (lf 107763145932836) (lf 113810124972175)) (node (lf 61026184060943) (lf 1080980471888609364) (lf 1062977062656868412) (lf 61026184060943)) (node (lf 44535388872717) (lf 8265069173412979130398) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 1062965520469164052) (lf 16175177901) (lf 16175177901))) (node (node (lf 12282159239) (lf 94568939913260) (lf 2097212) (lf 12282159239)) (node (lf 134152768077988) (lf 136349106503726) (lf 134152768077988) (lf 134152768077988)) (node (lf 64327672045637) (lf 954857684640055340) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662549) (lf 140751650029648) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773348923201055662114) (lf 878307491057238046) (lf 8707908128071660404772) (lf 10773348923201055662114)) (node (lf 33539064487963) (lf 756688305382555672) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728667) (lf 7379535399074901999670) (lf 1728667) (lf 1728667)) (node (lf 2105593) (lf 936823494652952584) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 93467883945996) (lf 1597575)) (node (lf 1035920284480454790) (lf 878307491728326696) (lf 882796790993616934) (lf 1035920284480454790)) (node (lf 35738356244535) (lf 83567984361496) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589619408) (lf 1116992771199696950) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 9529950222) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 1116999922454822970) (lf 8560172052492199690288) (lf 26941055131661)) (node (lf 15503794375) (lf 7822194193255813709854) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 1008919572671742028) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638247921714299016) (lf 3211625) (lf 97867943788586) (lf 7674638247921714299016)) (node (lf 62126769446953) (lf 1080947483117223960) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967695) (lf 837761893560336424) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913457) (lf 116009617293350) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7969822186296669536392) (lf 131954482741360) (lf 6272640672762163413028) (lf 7969822186296669536392)) (node (lf 105015642841255) (lf 954868683783176256) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 9150449846254446313516) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 101164197019656) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 7231862344203410636812) (lf 9463472261)) (node (lf 57727649128485) (lf 878307491996762156) (lf 1153018273038991402) (lf 57727649128485)) (node (lf 12819325111) (lf 7600896311467144855576) (lf 12819325111) (lf 12819325111)) (node (lf 1892515) (lf 7822320309438543102010) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3547567) (lf 8707655914397899292686) (lf 1155085)) (node (lf 59926403915789) (lf 1080969474624847936) (lf 8560145031993947045938) (lf 59926403915789)) (node (lf 114912455614661) (lf 819741998700740638) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855486620552901755048) (lf 950336496316022792) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1243039678052057092) (lf 3441009) (lf 114361021104176) (lf 1243039678052057092)) (node (lf 1080961228892078224) (lf 819747500822282280) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843418185) (lf 8855274917277769089064) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 116010422599730) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094669) (lf 864780748853870616) (lf 792723698397610020) (lf 10403094669)) (node (lf 35737953443865) (lf 1008919575893114958) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 837769590141796398) (lf 6510288969) (lf 6510288969)) (node (lf 136905775456441) (lf 8707601867903835865096) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 8781442889593360089100) (lf 9597689991)) (node (lf 128105521160359) (lf 109964249595950) (lf 8560145027595900534826) (lf 128105521160359)) (node (lf 141300197744825) (lf 8855337958876459368472) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 7822320312737077985344) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3359055) (lf 114359142055956) (lf 1171471)) (node (lf 1062946280693907620) (lf 113262784528460) (lf 882809985133166652) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 7822284265248361283614) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 950363984375562252) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080579607) (lf 3506553) (lf 114361557975096) (lf 2080579607)) (node (lf 8929061901273685835922) (lf 1008900884195442732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080978823360086160) (lf 1008898681950797864) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1990771) (lf 129756532932668) (lf 1990771) (lf 1990771))) (node (node (lf 104464276177038) (lf 1116982327987077144) (lf 1071946878650122276) (lf 104464276177038)) (node (lf 12416524441) (lf 711652309108768792) (lf 12416524441) (lf 12416524441)) (node (lf 9150593986187708924056) (lf 1080969471201902638) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2097396) (lf 8707628889501600137224) (lf 2097396) (lf 2097396)))) (node (node (node (lf 110510650499207) (lf 3244331) (lf 9002893890470824935436) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 1080963977066709046) (lf 7231952435987167510576) (lf 8560118009301034107016)) (node (lf 55530505183301) (lf 9150666008041444212760) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 9150666030031676768320) (lf 7449927719) (lf 7449927719))) (node (node (lf 927820697673220230) (lf 3391835) (lf 130852890460196) (lf 927820697673220230)) (node (lf 34637770743823) (lf 1117015863829921888) (lf 140753326932028) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 9150539910550412492830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929871) (lf 14161362986) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 31337759301641) (lf 100066498052150) (lf 114362363281476) (lf 31337759301641)) (node (lf 1499191) (lf 100065222426678) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 7084369473998944649260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040053) (lf 140753864646772) (lf 2040053) (lf 2040053))) (node (node (lf 11611218085) (lf 927848736225869854) (lf 1153051257985663012) (lf 11611218085)) (node (lf 34638576115755) (lf 8855193843688383250456) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 8855274924974350483510) (lf 6510321741) (lf 6510321741)) (node (lf 17249018097) (lf 140746615652360) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 90119) (lf 17249018097) (lf 8707800026287440527368) (lf 90119)) (node (lf 8412490009117514285188) (lf 1080971123556745246) (lf 8560054953404329705510) (lf 8412490009117514285188)) (node (lf 105015911211163) (lf 7084324427007554584600) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 7822284278442500816950) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454789) (lf 3178801) (lf 8781713105571002810380) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 878307492936286266) (lf 9002839867066505691184) (lf 90068884532266470469812234)) (node (lf 117111478853765) (lf 7084306415907579953182) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1117002666804346952) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 3440993) (lf 101166210285606) (lf 97316511015053)) (node (lf 91277957943850287122137102) (lf 756688309945958424) (lf 8560226106682844512324) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 6715389554328785485864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194347) (lf 14161576004) (lf 16175194347) (lf 16175194347))) (node (node (lf 84628054252196339615170568) (lf 107215269789760) (lf 130855843250256) (lf 84628054252196339615170568)) (node (lf 93694038668630720082395158) (lf 1116992772810670134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070630109332) (lf 7084387488397454164012) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 114358605185036) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 1008913530189774888) (lf 1153025969352065062) (lf 31338833174565)) (node (lf 35738356146207) (lf 6863008534118911098904) (lf 35738356146207) (lf 35738356146207)) (node (lf 843843) (lf 8855446061760190873654) (lf 843843) (lf 843843))) (node (node (lf 2885804043) (lf 3178813) (lf 17181032462) (lf 2885804043)) (node (lf 33538124898317) (lf 105564055633984) (lf 9002947953457562779696) (lf 33538124898317)) (node (lf 40136939708425) (lf 837756396002197534) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1080987063388209228) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422724115) (lf 3457387) (lf 114360618450986) (lf 3422724115)) (node (lf 106114751766697) (lf 819742003264143390) (lf 106114751766697) (lf 106114751766697)) (node (lf 1071971074416656526) (lf 7084369471799921393704) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129454063665) (lf 950373881993625642) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080595979) (lf 756694357796782104) (lf 6494019616045590200356) (lf 2080595979)) (node (lf 9076653869361651925142) (lf 927851484065415240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 9150485875051465343020) (lf 2023635) (lf 2023635)) (node (lf 66528440393833) (lf 129751499767816) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 747674507984289804) (lf 11074117765)) (node (lf 57728186064937) (lf 1008900885470511148) (lf 8560118005998136262698) (lf 57728186064937)) (node (lf 35738356260921) (lf 7379562404179991855128) (lf 35738356260921) (lf 35738356260921)) (node (lf 1597603) (lf 1008908577555447866) (lf 1597603) (lf 1597603))) (node (node (lf 1207006484530044938) (lf 3293509) (lf 1044913185855340558) (lf 1207006484530044938)) (node (lf 97318390292645) (lf 109964249628744) (lf 1071957873766400056) (lf 97318390292645)) (node (lf 128106595147913) (lf 7084387480700872769566) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 116007604027400) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408787) (lf 3178869) (lf 17181311024) (lf 14295408787)) (node (lf 32439284424723) (lf 954855489643642920) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178595529) (lf 7822284270745919422504) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347177) (lf 140751649783858) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10335977612) (lf 107212584878104) (lf 1153018272636338212) (lf 10335977612)) (node (lf 12953526455) (lf 1117009265485086804) (lf 12953526455) (lf 12953526455)) (node (lf 8120901657) (lf 102259682132014) (lf 8120901657) (lf 8120901657)) (node (lf 136904835801273) (lf 6567788562548890320904) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 855760899175579660) (lf 11208351879)) (node (lf 101716168319113) (lf 131954482479150) (lf 1153029268155433002) (lf 101716168319113)) (node (lf 140750441922744) (lf 1080947480969445400) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 954868679756578880) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105863866925062) (lf 3539279) (lf 7674638249566820237332) (lf 9961593105863866925062)) (node (lf 34637904994347) (lf 136352529055820) (lf 1044942872669356092) (lf 34637904994347)) (node (lf 5167996939) (lf 7600959365160463040542) (lf 5167996939) (lf 5167996939)) (node (lf 62129722466349) (lf 950356287928270862) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671562903) (lf 3383707) (lf 12751192124) (lf 10671562903)) (node (lf 16443138213) (lf 105562780467246) (lf 16443138213) (lf 16443138213)) (node (lf 696403) (lf 9150539916047970631720) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 140751649882174) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 89620801241118) (lf 7674728330355460833316) (lf 417827)) (node (lf 9150449853405433495704) (lf 9150296712871999160344) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 680011) (lf 116553870311470) (lf 680011) (lf 680011)) (node (lf 17248936127) (lf 8560081958509419560968) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1106053) (lf 17248952513) (lf 8781713103371979554824) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 878296496611885096) (lf 792724797909237798) (lf 88859811120682653817520134)) (node (lf 102816283967642) (lf 8264916047727113371672) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457348688) (lf 7822320307239519846454) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92919001391241) (lf 3162419) (lf 666610814203101198) (lf 92919001391241)) (node (lf 1053944578930204834) (lf 927848738104918074) (lf 936845484885508144) (lf 1053944578930204834)) (node (lf 8412670170696942895236) (lf 9150341752166807830558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 8265096218100487585864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844559503) (lf 3539297) (lf 114360350015526) (lf 114910844559503)) (node (lf 62125695688749) (lf 837753103238774808) (lf 8781713136357328388164) (lf 62125695688749)) (node (lf 100949364644900102929465414) (lf 774711499985092648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 2097363) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462601) (lf 13087408204) (lf 130857453863016) (lf 101715094462601)) (node (lf 93696104730989123407757334) (lf 954865385248292922) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 9150422824656682041388) (lf 729111) (lf 729111)) (node (lf 7986896951) (lf 6493893499862860808200) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 17181016076) (lf 4630585349)) (node (lf 26940786663433) (lf 819749701120606252) (lf 6789194546121779052586) (lf 26940786663433)) (node (lf 34638307647519) (lf 7822239225953552613400) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 864793388137316410) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3350935) (lf 8560027918612425900046) (lf 13624254603)) (node (lf 26941055082509) (lf 927848738507571264) (lf 1153049059767681072) (lf 26941055082509)) (node (lf 44535120437257) (lf 927828389891784734) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 9150593980134220103758) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 3260781) (lf 134151828045866) (lf 10403094675)) (node (lf 132503030833297) (lf 86871082893342) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523156041) (lf 8855256902879259574312) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488242360368) (lf 116010288382000) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269899) (lf 89620398587928) (lf 7010528450110397169700) (lf 1269899)) (node (lf 1515577) (lf 1117002668415320136) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 1116987273641558060) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 6125057697579801018376) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 765688906493804556) (lf 13221798021)) (node (lf 101716168335525) (lf 1116999921515298860) (lf 936842186350624810) (lf 101716168335525)) (node (lf 11806208975238779568176) (lf 8265006119719660945432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 8265096210403906191418) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3375433) (lf 1153025967741452302) (lf 95117487743115)) (node (lf 130303739125925) (lf 954873085252239432) (lf 7674728341350577111096) (lf 130303739125925)) (node (lf 128107668971721) (lf 7822257243650597011486) (lf 128107668971721) (lf 128107668971721)) (node (lf 7181262891) (lf 1098994316682887176) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268876933) (lf 3309941) (lf 114361155321906) (lf 10268876933)) (node (lf 11289920813158002606098) (lf 94567664042028) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595473) (lf 900812289551695912) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347121) (lf 1044951124375568440) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10551960982613777399830) (lf 954870333587488792) (lf 7010591500505180471332) (lf 10551960982613777399830)) (node (lf 136902151184567) (lf 6198817661073102192664) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368537) (lf 1080966172666970158) (lf 14564368537) (lf 14564368537)) (node (lf 9187586568371679461560) (lf 6494019600652427411464) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 1062926485121630220) (lf 7305658333200028598407)) (node (lf 128105521225897) (lf 864791194952532022) (lf 1153035865225297962) (lf 128105521225897)) (node (lf 565315) (lf 8855364980474223640600) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 8265069192104676802624) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431691) (lf 3473749) (lf 96768029491236) (lf 113809185431691)) (node (lf 26941189316623) (lf 1117005970372755534) (lf 1062963868517138492) (lf 26941189316623)) (node (lf 1053955576127045770) (lf 954849988058906654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177963) (lf 116008409333780) (lf 16175177963) (lf 16175177963))) (node (node (lf 12282159251) (lf 107212988088350) (lf 15838576700) (lf 12282159251)) (node (lf 16443187349) (lf 116557896908846) (lf 16443187349) (lf 16443187349)) (node (lf 1728659) (lf 837764092583591980) (lf 1728659) (lf 1728659)) (node (lf 1675403390463279188) (lf 1098994320709419076) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1466531) (lf 837759151492251678) (lf 8560226089090658467876) (lf 1466531)) (node (lf 34638710399003) (lf 6862945483724127797272) (lf 34638710399003) (lf 34638710399003)) (node (lf 1007643) (lf 1117015860944044078) (lf 1007643) (lf 1007643)) (node (lf 17181819070) (lf 828737102253850632) (lf 17181819070) (lf 17181819070))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 639588116927201292) (lf 1138823)) (node (lf 127005875298439) (lf 837761900606865448) (lf 8560090982201348735014) (lf 127005875298439)) (node (lf 173726931304492) (lf 837753097467314200) (lf 173726931304492) (lf 173726931304492)) (node (lf 15101264080) (lf 954863182198439990) (lf 15101264080) (lf 15101264080))) (node (node (lf 6198790635083801870468) (lf 3309875) (lf 96766553096206) (lf 6198790635083801870468)) (node (lf 1417261) (lf 1008913531397734458) (lf 1098975073886765104) (lf 1417261)) (node (lf 5302181895) (lf 7084324430306089467934) (lf 5302181895) (lf 5302181895)) (node (lf 66528037642313) (lf 9150593976835685220424) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114910844559497) (lf 3309923) (lf 134151559610406) (lf 114910844559497)) (node (lf 35737416605737) (lf 927825095786348568) (lf 8781713156148537688168) (lf 35737416605737)) (node (lf 100949364644899552838074382) (lf 8855211866882985787432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946257) (lf 950373881590972452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 828746454143238280) (lf 123156242235488) (lf 17181802604) (lf 828746454143238280)) (node (lf 135802505339063) (lf 900825488254632000) (lf 135802505339063) (lf 135802505339063)) (node (lf 581655) (lf 7822284272944942678060) (lf 581655) (lf 581655)) (node (lf 16712130791) (lf 93467615510536) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 6789140486433576091660) (lf 2483200005)) (node (lf 57727112241161) (lf 864785690750451747) (lf 7674638261661448142890) (lf 57727112241161)) (node (lf 12953575607) (lf 7084387477402337886232) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 8855301948771138011194) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3473729) (lf 765690006005432334) (lf 11476885643)) (node (lf 59926672416781) (lf 1008911880586788928) (lf 1153022671622438962) (lf 59926672416781)) (node (lf 99135164195684672269221896) (lf 6863008537417445982238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835670185) (lf 9150666041026793046100) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1220629) (lf 3342703) (lf 11811651632) (lf 1220629)) (node (lf 132504104607889) (lf 1116979578671136798) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843434569) (lf 837761894768394280) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 1071972721602969648) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12550660251) (lf 837759151089598488) (lf 8707628904894762926116) (lf 12550660251)) (node (lf 31339772715033) (lf 131951059927116) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385289) (lf 8855446056262632734764) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543862660726840) (lf 738665109706276872) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 792710504258076684) (lf 4764803079)) (node (lf 97318121824393) (lf 105564055535662) (lf 140748897353770) (lf 97318121824393)) (node (lf 1441187619047669808) (lf 7600959361861928157208) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 9150593969139103825978) (lf 7315693605) (lf 7315693605))) (node (node (lf 11611021453) (lf 3375437) (lf 93468420816916) (lf 11611021453)) (node (lf 130304007577741) (lf 1080973874818842696) (lf 1153035866164822072) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 7379562407478526738462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 950356287794053132) (lf 15906726059) (lf 15906726059))) (node (node (lf 1745045) (lf 3424633) (lf 12348522552) (lf 1745045)) (node (lf 16308953267) (lf 900814493138354220) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353681) (lf 8855337967672552390696) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419117745) (lf 116011630624828) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 87421510402190) (lf 1008913529116033048) (lf 936838887815741476) (lf 87421510402190)) (node (lf 12953526441) (lf 6862900447727854010392) (lf 12953526441) (lf 12953526441)) (node (lf 16711885001) (lf 927847081589604398) (lf 16711885001) (lf 16711885001)) (node (lf 17248985325) (lf 7231889363602151653384) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 1153025967607234572) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 954863187500105782) (lf 7674647272159237783600) (lf 8560081976655523119240)) (node (lf 1663171) (lf 9150539907251877609496) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 9150539929242110165056) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124955787) (lf 3473751) (lf 114360215797796) (lf 113810124955787)) (node (lf 34637770743847) (lf 1117009268907638868) (lf 1071984262045827132) (lf 34637770743847)) (node (lf 59928820162573) (lf 9150512888952648220702) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 140751649538068) (lf 15906676909) (lf 15906676909))) (node (node (lf 6715326495144419672198) (lf 107213927612460) (lf 107764890763326) (lf 6715326495144419672198)) (node (lf 134152768077972) (lf 837769595913191478) (lf 134152768077972) (lf 134152768077972)) (node (lf 64327135043605) (lf 1008900880973807660) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007283) (lf 1062977069569114216) (lf 2007283) (lf 2007283))) (node (node (lf 88255274378863047984037892) (lf 900809546275553310) (lf 8781695104366632828964) (lf 88255274378863047984037892)) (node (lf 67624059232307) (lf 7600815246673852039192) (lf 67624059232307) (lf 67624059232307)) (node (lf 1663131) (lf 837769591349788726) (lf 1663131) (lf 1663131)) (node (lf 2105585) (lf 1044909887320457224) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 96766418878476) (lf 1204363)) (node (lf 8486322021408760414342) (lf 900812295390167080) (lf 936839987327369254) (lf 8486322021408760414342)) (node (lf 35738356244527) (lf 954846689523777560) (lf 35738356244527) (lf 35738356244527)) (node (lf 843877) (lf 8855364996966898057270) (lf 843877) (lf 843877))) (node (node (lf 7379454317793767399556) (lf 3506487) (lf 104463134605326) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 900825483422728227) (lf 8707746005082144538672) (lf 59926672416811)) (node (lf 13490512007) (lf 8264916051025648255006) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 1080977167783411788) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 936845489248256140) (lf 3260777) (lf 101166478721066) (lf 936845489248256140)) (node (lf 11215908654132681343016) (lf 1116976280136253464) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 113813078204559) (lf 864783491727212584) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856716849) (lf 1044951123167608870) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878684850667656) (lf 136350381768824) (lf 6494001601647080685604) (lf 972878684850667656)) (node (lf 105015642841239) (lf 1008911879311720512) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 900814488574951468) (lf 1777863) (lf 1777863)) (node (lf 2023655) (lf 9127297032) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 8560027917512914272268) (lf 10000343173)) (node (lf 31338833158153) (lf 94568939356204) (lf 8560090984400371990570) (lf 31338833158153)) (node (lf 12819325087) (lf 7822257240352062128152) (lf 12819325087) (lf 12819325087)) (node (lf 1990891) (lf 8265042167208377647162) (lf 1990891) (lf 1990891))) (node (node (lf 42334217674763) (lf 3178821) (lf 801718803024461838) (lf 42334217674763)) (node (lf 59927477723149) (lf 1080971125838446656) (lf 1153025970157371442) (lf 59927477723149)) (node (lf 128106595147973) (lf 7822239229252087496734) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 950340894362599432) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243039678253408260) (lf 3457393) (lf 127555160834096) (lf 1243039678253408260)) (node (lf 1080969475564863632) (lf 837761899331797032) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62128917192781) (lf 9150422822457658785832) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 950373882530496562) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10335977612) (lf 864774695835664408) (lf 7674638258362913259556) (lf 10335977612)) (node (lf 66524816023593) (lf 1080977169931173966) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 864791188308672558) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283625) (lf 8781388844198808289288) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 1153018271025725452) (lf 10134560903)) (node (lf 128104447402121) (lf 13086851118) (lf 1153025969620500522) (lf 128104447402121)) (node (lf 141300197744817) (lf 9150485864056349065240) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 8265042170506912530496) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3408207) (lf 127553281785876) (lf 25840603750411)) (node (lf 1062946280693907596) (lf 116559171977292) (lf 1044939574134423612) (lf 1062946280693907596)) (node (lf 8560262142083443769480) (lf 8265006123018195828766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1071986469458493610) (lf 950373879980359692) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3691192343) (lf 3539321) (lf 127555697705016) (lf 3691192343)) (node (lf 12416606373) (lf 1080958478233501740) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898670224) (lf 1080956277062467624) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852679219) (lf 130856044576828) (lf 7852679219) (lf 7852679219))) (node (node (lf 855771350710796430) (lf 1116999920173121560) (lf 140748494700580) (lf 855771350710796430)) (node (lf 16711622825) (lf 7600770210677578252312) (lf 16711622825) (lf 16711622825)) (node (lf 761939) (lf 1116998268757737518) (lf 761939) (lf 761939)) (node (lf 2097388) (lf 792708305234821128) (lf 2097388) (lf 2097388)))) (node (node (node (lf 92919001325703) (lf 3309867) (lf 1153029266142167052) (lf 92919001325703)) (node (lf 32438747504683) (lf 1080971125167358006) (lf 7674674293757002055728) (lf 32438747504683)) (node (lf 46734412128261) (lf 6346436652957855711262) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 927851479636213832) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394321764490) (lf 3440987) (lf 17181212708) (lf 927828394321764490)) (node (lf 61026049810447) (lf 1117015865977405536) (lf 140753461166140) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 8855446048566051340318) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856929839) (lf 14161412144) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 31337759285257) (lf 107214598701110) (lf 127556503011396) (lf 31337759285257)) (node (lf 34638441930803) (lf 927841588460765238) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771093) (lf 819749695282135084) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114389) (lf 76974940848136) (lf 16712114389) (lf 16712114389))) (node (node (lf 95119098552453) (lf 954870333990141982) (lf 6494019617145101828134) (lf 95119098552453)) (node (lf 94902964506261946789871642) (lf 9150341748868272947224) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820749) (lf 9150422830154240180278) (lf 6241820749) (lf 6241820749)) (node (lf 17249018049) (lf 7231979435594699227144) (lf 17249018049) (lf 17249018049)))))))
set_option maxRecDepth 524288 in
private def p33215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fc99554778ff21862a3ac5c328e71a5c3db4435835610d2304c5bd0a821822a38d31b004d51be06681c4a8db153c294546b8296066aa34c5970305519e23d917ca8cb16bc218932aa85f22c445c8967121a215c485942f039d518e6828d0b1a2e0cec18a913490c322f4430489d92b22272a30c18528bf241ca2ec95910a11e4e3cb87930c91516e0a38026a7df4fbc0e75459916222e44b3890d10ae242c0e785e50c19515e3b688a9129725444a554558e16148aa29c15f0856513aa0ec6010352182c481896702ba10b4a0e545188724c82a0fd41f10ad513e2e08601035250cc0e7544d8a3a1c423b2c56d0ec9512e42f941708a94a5617f9294a89310fc3f954478ad2161aa22c7f52869510e8a1911b05f6440aa20c163280d50fe8ac844d2271160e2b48582a87b2434485543b8f921fac39987d8a87305342c354378da61ccc9ee54358efa1f72a19d3370309027e0ae9406813b0274007809ea8630ecc22b542f8b1e1832a16c31508ad50ae3fe87950ee61de4a1254298ffe10e41ed8466a84f0d4c20554258fd6508e38387090c9150862ed819aa83f259c481541d90ae073a21ac43502e607629fbc5db27ed4d4e0b89352836b06d407681d6a7ff16ec2b393fe914322f4450541ba646114ca0cc90b282f243445c54158bae1acc3e848138ba6204aa09c1370385504607680d3004d503e0a581c2a81b05340e1443b887605cc995540b8b8218320a4c1490282009aa04c1732641501e30284210352073a409c8130c315016476896511a1500e2b385b50afa50063529322a7ff15f40c288ed12ca213a9fec7950ffe4fee21987ec9013174c40453f98d021faa9fbc16b03354fd63b987790c914fce486885e9013202430c53f1921624344ae53ef88a64fb642b896711610e9e0b587a1074d07de01d81f6a7d7172c2c253e98782171c0c4486f815a4d9a346c07510de2584416468b8d1a1a2c2d853e78f421fb23e9c1eb0d1a1f4a9f2c6430c6e018410e485392ba243442953e3911e218a9f0c65f0d754f7e33086baa7bb197c37c53db808a009a9ecc6d7015a0b441495389a71221929d0c0b70bf1219e9d08866a7af175c2d853d58dae0a3a9e9c6cb05fe029c14253d18d0e09649c653cf80ca16c2455c93511554f3605382f905094f2e3a1845f068108461c18210a793212449a8868a78f175c35b87cea78b02cc14848c79202231a9e1c91910c507ee0f081faa783219c4a888a9082d4efe33c86a0a77b0b24056828c84230bdc1f682830502188c0038210a7770b2414953b9893e009a9dbc46f0aee120a9dac1e10cb607d29d9c0a301814ec62248412a75f219c4a888a908254eb62e585b08fa701b410f4581809a16023e5c7cb0b421f4a9d5c1bb0372009a41cc96310714ea64b38952902f205c00653a785e60c7a9d2c1b908154e8e0f183810699206e40d800ca7432544454492d92a224b29cfc94912c624729cec46f0cb215dc242488f92c2223a42ac189105720ac42a539b8ede04f4412894ea733224c4a8887ca72f00c4060449188e612429cac6810d754e4e237848527231dbc9c7c8c5129b24d44a6492ba71224aa9c6c06704394e2e41c938992c622229c3c44d082524664b0886e90e71a043df86ba903b207443948278c56209c48c53858d920a0a9c1c6d50bf1221e4378961110d085e3248027042e192401387a3270305d41d5537f910e0c8243dc87112c621ea9bcc24d03d24dfc103862d0c5e4de29bfc00f0022087431b8290a6fb223c4b08946912b1b5c1484821904222529bdc879106d2246239804f0ce21232425c473009e19c42474825904a212a43cc96110f113864388963112100260f3823507021384004834ea6f3087400b8290a6ef4cfc0e34931926220f6480883ca6eb172c2c340c9819221e29b9c83b1033254446140c9903203229b8c1e9009e19c4103536f925a4db64a88866a6d71b7405c8292819320dc0644913903a244c315536981664d9e36d8290a6cb172430b536383ca016417c820c8203259c42b40ff81fe005c0804fd5a6c63f5429e852f177d4d8e7ea8bad0a662e9a5f6c3bf076a0f045f64fe187720f0c6144fd597622edc29b8ba49f97015433c820c9f873f2c7e18fcf05da3f527e5cfe11f960b9c7e24fe185ee0b947f05361817217e29afc3d708d54d7636984770c921c3c277535b81661b5c14a535988ae4d5e4ab8959116923564a088d4a6ab17442a98616a6a703c49a746c38ea61b06361862d0d814d4611882251f754d3e0d581d6a69b1b6c388534ba6961c9c39292d8a6974a043909282a69306cc0ef9347836a009a270c679041d136e270859f09b5160623985810cda12429a2c4730ce2055c24853438db217e29a0c5d903394cfe0d681af004d4cf62ec819e8d4b2414351c96511d9187e352861f0d4513fe27284fe91cb13b429548299052239299dc49b0a514ce636d8294a66f215c4b3884ca66b0f542ed819e83430a3414881b10dba17e20cbc1a10b46065a999c6750d961c120d9c16d0366077a998c6610d714cbe31b862d01ae1be2996c6f10dee1922995c1b703b14ca62e383bb0f654c9e212931ea64b0f740ce53238c0216d42fd860ca64306ac0ec531f82c6073a98ec5c10c114c6e05580af0bf14c660f081f6a07b40f4019802d1f0d40f681e80291f71) (ReplayFast.packedGroup 6 0x1b048af52899b3a4b442d088bd180e0f0ca968d9b0676530c94452d18b96365c6cc85a1117a301c6ce83c30b8228e451e93231206242c4838967121a256442b895d10a21fdc6cd86990f721edca7b87670b3235f40c294c1026e15dc3f0835306f62d543358d8726e2344c9688c970d7606a4340951308361fca689c1ab0b464d4c0e181b51a251836a9d8c071b3254c43fb8d9d117a366c34c85fb07861704300860d1216241c486895912ba21443dc87b70ece16640c281370aee1f841bd866b26e24b4435d953d8c6e1be2a98cd9d2a6254ee5068d96aa73057c1c753f98f3e4fe2a9bc7810eea508aa98c8bd07861704a988d9b0d324c8c485890d12ba54d63dc95338ece1f72a98d52d147228f4a97c7e32a4a1f7aa96ca39147a54ae3f587e30fba1ddca11552981a605540e05527838607140aa81472a4128362b481571419549637794948fc71bcc3c187e2a5b7367445e8d910d3a1b0496d5523838607140a281532a430334013551b8336065c2d780710f9e1a4425d492d8fe6534ca8d48c3925a230aa8fc47b1b2554762bb84b4aa371bec39455198cca1af2a02d4050969502e300940b1216241c486895912ba2144a8240f181da03c401355058b8e0f0c039869d2a09545e300860caa2b0ee43c687b2aa2718140ae81ceaa231504397550f8d3253b2a86c137288d542e2c794eca7531a743db48dda7522372469c95911a55426a2f8180aa071bcca8155078b8a0622a0bc97512ee192242fc85f282e113aa82d4eb0311540e3778648901b203430c489392a2224aa80d3f10f6d53fe3cc83d50fa153f62ec85b0a9f71c2c3f587ef29f31e8422154f7877253d63c687b6a9e71b843ef54cb8b9e532aa78c44127cd53be05e8502a8db1c2c07a87eb0b5651b22bdc5670af517562ea8618a9571814a5554ed8c0a115c45888b512ce256442b8957039e53ae2cc87b6a9d31b4ca4a54e788f64c32a60c7e106ea0ddc02594c0a9cb1cc4a71c95712b224f2a70c85712ce254c3db54b78b9a52daa1bd4370fb5537e1d8831d08ad53760f48374a9b71fd4a6cc7950f99535e23d84b4a9ab1fd4a5954d38a7e364aa68c85b299f22741c754cd912e208e006890110450e9e21e83a6a9971e14a1c54c9881206ec9b3c1ed26cd531e0ae8184a98b089489a54c3862635c2a60c66b040d52fe6b8931f8c0a10bc98f54bd8b5a066244ac96711b9062e0f688948303062c2c78180a90f2034a434fc380e63f0aa5dc899116152e6a2e88b4a96f15a42c354b1921e22ec22c493f928224faa54c6990f6d0e9e1a983a6a9171fd4a2dc7950fd94dd62b4878526e9343e3d08d0f2891161e3bd8586a87315a4a1c53ef84160e3a9b4c60527dd0e9e1e583a69a3310840ae845327da501a687c43d036e4da468743a58b8e0e9268ad4a50f65344e0a28153004d05660ac945a9a1f05cc0db81de9a1b1a5c25c4d0b89c617e263fc56929150e960c288530f650e8e1d185af074923b64018466917b23b445e8c7f1a131e845074b39829a2ce263fc8ed086e22f25f4c1b1284d2ce60b585cf0335283e3fd87ec941b1e142c348ed941a2fa4a228d190b8e52a463f815d1a160f044768d09280e215c4b3884d030a04dc68a8a0f296217442e48d0d1a262ce40e480d31a1e122ca5ac47b0ff24602476cd152962172468985d11a1a06c4a548c7f141a2fa40ae8d0b288a34641e081c3026e23b42ff8d0e91db511468c85c7030a213c4b288ed0ace15ec23d8d0ea96710f49f354b1a8ee3452a57c5d52959345668a94451a32342c2df8601295231fc5068be902ba52c4684940710ae259c48194aea96352a463f8a0d17d2057468594451a320f042df86010362070c09b818510a2256448394af8c1a17f46874a0d917a283450783cb0296503c0cb81af035a528c59c54ad82d60f2ca3554a9917a05cca549320a957073c9f68456a953110445e533d81224cf2a53c81528f952963518954a947021403c8026a943203c19b846aa93b15a49ba547f8baa51eaa28d451100a168c30c54538ace11ec2bc4d07807a036a682d49d071522664b38898917b22f46838d1510223412683c8bd1a0e511468c87fb22ea3c3c3ee87df2922199c63f94a10386503c2fc813717d21b541dd94530df251fc68454a1941a06c40d781ad1a120a3489883f322aa1d841ae549f86de070aa4ed3a91131526e0a583d92902065c08881c89a0b341ca228d19117a51ec2ea8be907761744686861b0f1a341459c54998362070aa4bc49311e3259c478859aa92b1e6c3cf8648a8ff10cca3f87390fdd524e36986670df15246a28948f887216bc3f6548da832115aa45c14d0b9e161aa43c5511a2f174430a48bd9a0e511468c8d0b076a22f468b8d1528c71754a3b4d179a0e342ca318c7f084a511468c83b50c0a058c2df945908ae1e34a4387f71a2e503c0d1932710ae259c4a989030f6e1c9c30854898362503aa43c3b50c0a16fc3c6814b0386068c99387dd10ae1d9c4b389530f65518e68394451a32342c1da8d11117b0f9c8b287f728c522ee45e88ba9a2306aca0748e39282238a682d4451a32170c29685570a9a345c6888d0f0d2e180c24984e50f6e254c4b388dd0a1e1c0468254858f0a1f72a41c3d9032d52061ec846aa8ff10cc234547d8aae186a9b4d369081951ee4088618a8f3)) (q (ReplayFast.packedGroup 6 0x182c306807128ce2414351857b27aa364aa33c5710d2a1834603817f1f46021c04994671b215296a528578a8cf364c24594668d2b1a54aa9c7f90c351a566cc869521ba554c42bc1571b2d1a5642b95591b3a1834111915d1f4609c4133826d0126460c87b913d1b221a5401b8697064b4c649c48324a83b1394288485790ae50746cb815721b9215e09b8857192e55760d581c290af04dc6cc94991b0e215caae555f8ca24c62aaecd71180d50766cc941d192e06aca0995538bf6301c2e0860d22ba182c483945d030a057c1e48d7caa97182c352857ca83b36642fd85710ace55646ce8c070b821804306815d22ba182caa58903120e061408083c91afa1e34aa988f301a6015c6c9941d08f61294245917caab71a2411043df87be1832aacc60d07be45729aed35d0b110fde1fb88f68933126447c53e78ff24f9aaabc7f92965555625588f0aa9f198c246538184264e02aa2d54f0f5d211634b84ba8dfb2444aa2954d08f21d9c2c446e3902e211224ac49511f61b8c37e87289ae325246b85553826e05740e381a30362073c2158d86aa97301c6ce85c728ba552aaa8d3f10c21553e2ca84b4aa9b1a5c3dc554b920e1842aa4c1012a8f240c308554591a6244434b84b50b2a1edaa8dc5c70c2153ee38587eaa97f54dc3f5546d89ca143aa2cc36504a60ea2a17c6910f715076603860d044628ec51b9351034e52faa01c5ab0f9d4f5623c847b1b224f3635b84daa777198c2445393840608042485385817a13fa9aec89106f54d46015813900ea206c4175345807e010c2c24fe182ea3f2e03185b092cf05bc013496589fa143c44a88d692c7176ca8d4961a8da53ea4acc60128b1255e300942e92a319649c9421183ca0842057c0af26b906860f681a092931704a0e49418bf6500a49bc047268907de32e81f6926b07b49ea493383da4eea493c1e3279924961df8fe0924708bc9a84917846e3f2a486c1e52709074630281d08c231804308434f83ce0d3a1a6c1e706990d460f383508697079c1a5420d83c60832142c1e505090a060f28280850f0794143428383ca0a0a240c46f0901120e2378482890b11bc24241f583c207d2288c6030a2115f62b3857c8af3159c2bc460f8c02183a0eac60503a9073630281cc83a718140e945178c06145a28ac6030a29143e301850e8a27180c28941f983c207e20f9c1e103e5233648688cc90632544418481b92c6206a48ac963129123064b188c0908f258c423486592c62192368c9410da1236e4a088da91e72564479491192b2255a47ac96511e923664b288d89107259444148f792ce23da452c967114922164b38884915f22bc49b4901915e248a464c8af119112664808498908724044214833920220ca424c935109123ee4b088fa902f258440b48ff92c224ca41fc961107d1b4649386d091fb2494368462b922a18aa47dc9110c5523e648b862a8be323fc2f848f791f617c247ac8fd0be1166e47b859a91e723d42cd48cd91f2166a465c8f30b3512664668498903f232c24c400d903e0032aa1c679041f078c10746098c021822aa0c163039f18140e7553f8b82182e300860aaa7706ac0b381d8a6531e3499453278c0a4c9aa7fc5db29fd4fde1ea93f6a7d715a49f5539d80724e729e9c1e527a54f160f693c4a71b07ac9c6486f83da21ba9adc1ed26b554d6344934ca67307b499c448988e61222247c473091d04d62b78134840f07a4103421f83d6087a110c1eb04410a360f6828c843b07ac10e421b83d6086a10cc1eb043116262b485888b0b15a42c244ef88ee13ba245c47309151236239848c894711d4251429583da0a52147c1ed051d0a4e0f68292852307b4148435d83de0d7299ac16b2669342621b8d08aa631e6c3b253d983da4f629e8c1eb27a14dae0f6936aa6f30b1c9bc552d81a60334309c027029205940cc460d8c1a184c5aa94c38aae200430d46139012301c3098b551b3a22f46cd8699147a18649aa85c91b221b046cb8073201a364c23d94c32619184e3098b54a987010c2454613917a4d546c888090d8236746cd869928ee184c8c1853d1b2553066cb85878b9a161aa27c41b2a25161e2b481570b0d4c760ae815f192e4b446be52db893a16c2306d4450c194a2624d854909bd344e2e086010312517c98e48558b824c8c42a890e925b0574a27490b8bae1f2640386b30f9121463fa87dc8c1b18346ce8d99180e22f44288d912816215e2fe8d9290a3344c5068d97180e36641f388bd1b3a0f0c2e09323121624344ae885125121e84a964851980e36646898a0d1b2e4c8c483895910a2242c486894312ba240c4b3885707ce22f46ce83c30b821fdc6cd86990f421edc3dc85990ece06143f081370dc24b4464b892d03854b4622094089a27301c6cc8d9d117a16842e58d971a260f0c2e09323121624344ae952d2513366c34c95349a2736642e58d970bf616842ce8c07117a36741e185c1147228f49918903120a242c483896712ca24344ac885711b225744a188510fee366c34c87b70f7216643b381850fc204dc2bb86e116aa344c64b9289125b068ca89841b12594a262fc81c709c602f42828d928c1b366430685a12512177460388bd1b22367434e83c325a24b6c51c8a3d0fd61c2ca9b8d950fb214d4399873725a94b4660388bd1b22367434e83c30fee) (ReplayFast.packedGroup 6 0x1c41bb827b068a08241c65599840e003c10e559783f6232443655958e1e1c3432449638cd21232430c7eb0fda1bec20d88610a2905f60be946312c5564e380872c894f15e4253850690c3239c43081d0919b23344ae559182022254abdd57b03995606430895eaaef2574aacd43d2a2d28e61ee819692c728e44b1817d147b173c0a68a3d16ab05342e79558947b55dc2c24a3992c605f40a68a392a4a2d5251cc96302fa173c0a68585090e56044b1817d0b9e0534a238a39147a06640b4933f293d563e48887b2ab1b559c0e355858b56137aab8c49b0a4555b648888d32a8954960488196a8771bcca9248f789ca23da6cec5a10b5e06626ccc0490915365e2d7819a9b27124ca364963aada258a6c8c5fb0b6a14ec23d83de9afb03cc0134963aae236446cc8d970bf616d40be8d930a7611ec3058905120e1a8c48888d30af2258c6ce8d7d032e01c425d869d0f5a22f4045848b22b5258e6cb95711b22364c23d8d990bf616d429d860b120a1a8c2bc876712c605f42ed88070f2a50eaa8fc067044135f60be83dd079622f46be8d9b8d3a53da4b1d56d1b32365cab88d911b36258c6ce95850bf6182448388d30d2e15042da817d2a3e065aac2c5fb0c12241c48885b5075e5634ac2551f80e2547c25d558d879605f2ac5c08f032d06d60b381b526a60522ac4c7f52b0f1e543f549639b3255c46c88d9b0a82365c2fd8609120a1a8c2da890711a6547c0be857b0af204dc3b383e112c55616a39878d1af9560e3388490ab0302445aa557fa306443c11590f6aafb238c484557b8b2e1442abcc53128d955de02481c8aae355c45aa5575885655ce0d495408c2705a4309557182fa176451c8a3d012255b40cc81692a5a0722ab7c6d30df155b60a5817caad71fe4a78556988364e0268acd150af9559e024848caacb03e49a755638152036aa34c4bb097215dca345561809a0702a8dc3c922c954363b38578a9eb08543d1868ea9a71e8422087f2a80b06c4a0254c1887e1fb2a37c7ed0fd6106c37d81d30a26519e471885ca80b1f7c3ee85f90cce1b5437c54038dc202f4283479d8b321eca3b2c79d06ae1d921aad31b01b505be0b78354a70b02cc9b353439b0e214c994417d82fa2d5298ec7672a1914869a1852109dd4a261dd94f49b2b126c2924a0d8b9628326c3c15f077606224b3c4930a211836021848a82fb05f4a61860c82fb18340be8d931b3614f49aa8d9091b705d44b3460d82fa14b43068d9911b60cd46c9853b0a6236446ca80930d6a4a2426d85cb0246048402480f3092218b4338827704fa0f241104d718092325e2488669180f19b43f04a3b8202240ca8b4a378ece1f82352c6a50af1236e6cc817d29a6366a468c47b0af613f4253c8db11dd1256104827687bf15ec35189050c1505f60be83df0aae366c2a98d91092a367434b854d1b2a124c60385c51b26129c42b8d97111b1724a3b48578bfe11eca02857a9053143c39487a99052250a253c5571b36154c6c88d9d0d2e15346ca81371b22364c2538d970b921614a238781091a1ade06981c8894f04dc24985c50bfe11ec25a88d1039223649c2449590120f7e6038d9907be546c4818895092a056c2cb815f02ba35f464b84410f42077406e80f51b2a1adc3f94495980e0f7c6cc85c102fa546c483945d094e06141dd8d7d092a325c0d58173038a04240eb4495980e0f7c6cc85c102fa546c483945d094e06144818183121224fc48286a30c0218341118a3b146e364c2fe885702ae365c2b3857d0af61da43b587a90f5a00bc23d88f11b22015c2aa854900ea366c6ca84951059215e2538d9902fa18341118c072932436c0e48d87083204544a488ab21b2223418f44a7980e4c74253469582da009a253c137180e36641ef951b120604042538d7d0d2a4b4464b4695980e18346cc83df2a36240c0808137094e35f41e48a39147a070c0d181c9039e034c20d933f0f424e02253c4a703850f7e6cc8d9d0d2a0f7a35bc6fb0a290f7e603817d21ba241ca2e85c107be01c40868d7103050f7e35b83df10ad43762e086108d6f05f43068a39147a1adc03d808702264dda35bd4c107bf0f7c60385c10c1a17ec30589050d4615f42bd876708f21adca8f8d908d6f175c35b940309b91a566cc86951b39228e41c88a28d2b1a54a604d7182b605749a78c968d2b301c2fd8137038606c40d58d871ae2325a253c1a3036206ac6c38c970856073a0bec17d26ca365ca3386950c1a301c86e88091b3a0eec6be88091b3a4d946cb83af044628e451e86170b42168ca3791890ed61eb48c184a711524db4a2c81f521ed51be0a9814506d20ea4109933f28de009a0bed56121ba05f442b556182fa365c60386950c1a28e451e813702fe3e8c03d8087012655841dd8d7d267e55640e085a3019a009c1aac355026955863068c070d2a05fc09b8fa30126021c0be8d971b3a1734aacc585288e4f56336848c82fb366460385c128ce4f5434a8a370c1a159c2fd860b12062414351857b0afa1ea43d6918302fa22a4253c41922d505f62e0860104464db441881f721ee09ac1298fa3221e05f4017805511e2129c03a53d59b324f54a3385fb180e17043068a39147a3e8c30590dd00f6021c483945d0306056c0af815d1afa325c0da8027025e11040ec53d59b3a36642fd8c070b82))) (q (q (ReplayFast.packedGroup 6 0x7bc20481e903d648547e391a92392472c8d082f725c6294a90ac1ed03de10246848a13142e48540f784150ff64afa90ac42914213f1e90b801303d607bc00d822b1f8e090404b83d92429485e0f681ef081207ac90b92b9257a48fc1f682f714a53f16334866d0fb53ece7d9823d046209247d74fb39f66090c1158fc4a33f48e4b4292989f67467c7d95685a38e0ae482f5239a472477c1579072a4730ab415990449fdb3fb492891d905324a427f6cfed05360ab48da4feda3820a8491c4fc79fda090c1158fc69fdb485c1148fecad030dec098835cacf740bc15c90feaceb59ecb3a904f054a40e2b3ac2ab2ce959ee83791db0546494ab37d66f054e0ae48db566fa0a60a8482052e3a3960fb48d452df85564bba20ac4152b45497e08381150a4910563fd87ef23ca105436987830df2497639c8468a45316fc29f95dea40f29ac5369494a40b1ccc9f052038e721be28f2c7fb0fbd478e101878306e946761eb84668f3719ac10344158ff61f7c20a82cb08d110566848a0f0f361e7c3fd87df2d0e5a2ca4586f527c21f74b4086f70f0a1fbc369966f09220a5c222841523c6481c9019201233a5a1490251e3868a10243ef91e324be0e14b4683eb235a08ac5098a152659478e1a2840924ba59ecb474415868a10246848a0f0f361e7c3fd87df2d0e5a2ca4586f527c21f74b4086f70f0a1fbc369966f09220a5c22292292d22105496f91e2882b0a5c97183f3082a4794b4652e3ad224b8a914d2292446469420ac651082948a691492212d12468a96fd2df26025a2632e841587e61054b4488a9114e4db443c81fb00060a1ab48c3fd2d1f0e14b46ca6b14da4cb2b45c1eb043e007499656898c5218841f9841511524db444981fb000a0d42b43c3d7064e1192b42c3eb082a194401d968391524db40fd568185aa0db4232567f87e6497ab3ed67d2cfe2b5c29f8ac6acff150429d8ae4acfb2bec569853715d5552e2da954aacf759ec1fe83eb24a159ee96f83f324b954061dc9500acf30cac23455c1ab821aeab3bd01d05424062b3ac2bd235959ce13f9130a4670c3c91955ddabba1edab38c6db051d47968f283852349467e11b919eaa0316fc34c95012a2d59be00980152929547e344951eacdb172430c566b963a14fc58a56698b7e545ab33c7332cbd599628985e10c15598e2fe860aacc310e407845e78bfa14fc30540f98bce23ca07bc0f901ee009ab2fc1eb03d209dab2ec6912c59596e31d86410e211b8e015951303a617a40d381a500a623cc09e84710dc552fe3ef94bf0fb94c76488945d263955462df85412aa251ca0f3c1e303ce0e32b2cc93f0e5957c6af88904acaf179c2875655909204f2b29c5c7030959460d881c4a63b171c98e9328ac9f2444a3a531da63a0612ae8c78d2ba159362d681710a4a592e2768026ac931b5427756478b96137ab22c6910f6d590e17482f5225959061779114ac7f18dc35c563d900610e4234563b808a01242c246b782aa1ada0b6c1ab038903c60b680f0a97f50eca5f5527a67e549a078c0f1268f05b40ee81db02e24d1ab1cd32102da06ac2d1817103b607042c280a90092009ab1bc119035e06b4a08c08700f6009a0dfc1ab26a605b40ed9411037d58d62e0951690db1a7c480886cac6703b499c5631a26644dc1f9911aac5f06dc0ed562d8b4616b426e55b1ab625502b15c4a101e61492b14c82106a112563488494ac0f024cb03562781ae0722a90c0d32a4105b60b69320ac4b1a7cb11c0752c4320cc4905465a8ca1fb2b0fc51d0abd58762728512ac371bd43ef558fab1e216aaeac15f2ba91a560b88694ac33153430d48cd919a1edab0bc6fb0fd5525e3019496ac2b1a5c8c9561388f64602b08c63f0df1583e0d684ef0bf156f6ade81d4894f17fc23d84a6ac1b035c171543382c650ccaa0560b851a5802b04c2db26b60b8ab03c6b50aaa136ab00d6012c12581c91882b92095582614c82af055a413ab03c2a10546415ab00d601237a40d415391a6ac03580481982b32359581614c82b1055a494ab01c2a1054a4a4ab00c29d053640e2ae3d5c7030957ee2df95faabff0574a199512abfb013424855fb8b72171c63955f98bfe15f2261c4cf098616c2afbc6850d0616c2afac5fb0af957ce63b85c11d6957c646c8502ab831984ae055ef85420ab491e486790ce07d2af6c1f52bd7219c20c55e98dea036aaf3c5ff27fd57962cc93feabc7057c0c255e188f615eaaefc7b32bbb4fc430555db8b8e2444a2e87b70b320612aecc0110521575e3ef95d3081d57560ae8cc48a97152c30d55d385a2062aae8c15f0749573e2e88618ab9b10940b1895908a54fae0d8840a890f121c0aa93eaab9714c44a455c989ca038ca3755c7a8ba241c99155c58bae1acc26b55c38166009aae0c65f0fb556fe1db88bcab7b519c28a55bb8ece244499455b9815a0a42a12d43b284956dead187fb0fbe199c0d884330fde103450786d303da169ca4a95b588ee17e2ad9c5fb0c1556c6a0f9322ab5f0404aba55ad8f321ffc21b87ecab574c8c21595a98352240c0809540ab4f1b7405c8290ab4b06a421681d08d631ab43588648a9d3568c3fd87df0cce283ca7487eeab471fec3ee55a18da61922a6cc7ff29b1567e9b98480ab3b0f0c34c87b8ab37241ca2e89031132057c0c28189026e) (ReplayFast.packedGroup 6 0x184e2d18612aeb312842ac413586b204d293fd05509ea49fa09ac16502695d5e2ce85a90335365e2d08d96acbb16e442c885b0d462444b2e530dae3e176404880d32a5a18d431e84910d7658b2970c47b0d3a4c3294bc1ef03d60ea2872d28d252e15dc87250e9a1d24b742bb92e0a97b167ca5e5727893e01bab8fc0912e4e5c7abaac4df09b25d3e3318490904306bc0d6814b07ba065c01e974e8f7314fc2998bbc8dcb159c2ff88f48c572084315447d8a7a1b9423e84fc8f631ec42c687b8aea717fc2dc869708f650e6a5287b8a4bb283ca1c925d27a959762bc87b908f25972ba8c3dd2b155d3e06d81fd2e9b0dec1b9876106b95d2e4f589ed004d5d260b4808103315d1e0a581c90226065aba2c0951471500e3f0940303914f6e0e1814527b60712ba1c1b12e83055c0e14d958a923652228c41108a105c62ff95e0825b05c40968026830f057c3c685c71222517444e8d87030e0e3c3488071041207f413b57058d321a5c5f952078f42481a443c231110d54063c69500a687171c9a1559d8b8e5672a39c5bd28e5215e2db8856aa9b16f4aa647b58b8e1ed2b01c6d72e09160e3bd85829cff14e473f48738cc221caaa5c5fb2a95519621f9464abe70a64b015427abf657ca944c43d284d361e2e39288903f171c6c3447188e2207a902c68124095cfe059828c97d310f45f441f783c207da9dec1ed27795cf616589348ec71d8c31f86390e221fca1efc5b50bf60f7a2c2c5c90b090d6e1ad9530ae77512c0e8564b8a52149c250964aae7318242a09737921224fc39844658666200c23253ad8ad24eb2b9ac5f90a4302d4290573380c61304251496589ca25923dac78d07761ed2b98c47302ae1612971c4e525c55cbe2b584750bb61e542d8543fa87e111c2249134ae3b1feca5086410c665c748d0572d8dce57c2b95c80b0efa1f6ab94c7fb29355836195960cae4f18ec31986bf1f9a1aeab92c0bd03910f9623984750c7618cc2e8855309ae136404986ba87130f943ca87ff07115c8e1f285db29b15c863c287e0ae1b052c0e45229a6224a8438c9312a383098c10351a38bfa48a27e6c5552e19248e7d991c11246468c11d8fccae3f11cc23a85d909b95c76195846aae3752840e4836f0fb95c660f89675057659ba203c4070bf15c5e2b584752e0f1e84b83571588ee15acb89c1b10bf15c4629695c515975c44298853b15955c4656e8535158d283e2e78a0eae1f11dc2b581ab0bf157c62fe853109ca57c4ad9570d88e611d404885d909b151562a7921188ee11d4a2a51c19f663f9c8e082292421571623984752b895c2e13296e0ae13176c2b584750f325c1e0b585b0ae0b0b2c37c57038efa176c1f094daae032aa423d8ab2926702b449956ff8782594ab7ec1fd06e910063fe958687ff10042f783feadf7038c0e856f9801e005c06d56f780925bd63348490a8d70f64a3555998d0e09343329598ade70d9420556f183de07b420755d3815a574a48bc1e3122d5bbe093802b0ebe4e6a9f1d3e306a15bb60308096add7256422b56e983da0a4c3208026adcf011c3cd56e58c5e081ab71c0ad05195b8633296df808e081aa58d4b126455b76343821aadb71d7c1a856c380665b0ab6cc6870726086ab6bca27144a528ab6ac1a92a255b4e29a92bcada3199413596cf8082081ab5fc25f2d7d5b3603a96cb906621aab64c36d0fb95b1e3a393e0ad8b00cc05196c3ad4e07eab60c03527655afe34396bd80c2087ab5dc68904355ae606b81c4ad6f019c10c56b58d8e1baa999c50b26655a9601896a4ad67018410e56b180c20862b57c68704395ab6029807487ef12942ac43f587ea0fdab55c75f0ed95aa601996792d4f21acb52c83d01815a8e02a9690ad43095c030969f8d1208721bfc3fd06fe0d3217ec2fd014e0a12b4ec055041d5a6e3658284ad331c74b4bc6750d3d5a5602c83032d215a4e40e820cad2319f4106568f81664ce2b46c371038d56ce2da95b2ad171a7cb44c90110ed5a1e0a59626ad0b1a249c65679806607cab2cc0b300ce040a9b9c69906260ee494043898bb61f421c3c3890b320e1a061c03509024dcc0615529805a4c62a74c6d705964f12a26c6d30d121cdca26549180664c62265c4cb1121221e02c8886a7170c849c580c4910f19e41778321110e08329d1c075119220d2971c4930a6a144274fc7010a72144a745cae115be009a2c1c5831d0a14d474f477b8a7e1dea73fc5330a6e3a0a3bdc5390a8239fa2c1c5310a763a2a253c5cd0ef6160a097c5b7094d02c609780b1004d4af62de8610a573162c2cb860b283e073a92ec5cf010a05440cc41c1829a173c2c294470cda54a40e080cd091a02443098198a47f415c8de82bd252548e63af93a2a42f010c33184cd0919485636b866b059e1be28e5d19522861c8c8c742f78ff61f7c3fd82f707b2119a507c14d0b090bde3fd82f729d2283c3cf85ab0b42522ca3d92150fde52448e552158ff649743f751cb88e6005423b8641004618cc00e86f92d0e4814234832b012e1c4407d84dd0ac614928e4c7fb290946762df919d0c2146a649f8908a33b596448442f78ff60bdcb3c919d0c8618d43fd91a18df21f7a8cec7fb082b0cdc23442f7941e1e7c3fd87ef29160bdc20a95c10e7e11a27e3c4a50d710bde17b84158ff6467217bc41503da)) (q (ReplayFast.packedGroup 6 0x23b255fc415086a211c6848b82908f200c19b846b06de568a232c3c72941105621a8465082a280c5008abe882b211c2328435284a200c2199577082a1c2c07f8b71085e433c0718bbc8cff5274bd5462b87160e3c1a8867f0c555096a1289d713a62afaa12d793152e2a4c55fc80f157d4ea61dd878d12222274994838b0ece0d141bb4e79a4ae48f415691b8991312842954463866e118a55ec49b2759211e2328435108e34247088b8329422af41d783d71cf21d9c6968e2113db1a742ff847b2871211e23284351a1229ec53c880f0fc62e0c2aa8abd2e36070c3ef877701a64cfc377807d0c921a9cbdb44718426009a232c9ed0f1a16fc2fe843508e211944238bdb0a76182c4838911191252844238b0499130ebc1eb93a8908f16fc2fe8803108e0cdcb13846908d6072421983d7019a0a34644853b2b76182a423c5bf108e598c29d8b2c908f241c48893290ece361c34883bb0f1a16fca278b2d0d3a2c82232d52f02c61e342df880308ca0cdc234846b08360ebc1eb95a30ece1ecc4a9895d113250f41c796630a76306c1058bf288cb54bc2df85fd08ca211cacd860a908f14ec589447193da10d42388847160a0cdcb1381c9019a2f44401846b08d20f5c2198bcf17ae2f4c1469424aaef10cc3f748478b7e211cb269328908f17f4abb447f8bfa545a238d5d12f2a0cdca978163094a1e342df85fd0c02200c2358469075e0f5c20d87b312a625544ae88990d4650f41c5838f2cc614c42388a0d17f2082c60f44718ace57e42bc88f1024e11fc02d867f0276211c23855d1aa5e5744232c4652c9b1d9c55e55d1aa5e56be2df85fd2a2e566e48181012aea2c3a232c5bf100610cc3f7870b08ca598c2988b1688cb1e3448389110f6654541d78465160d54beadd978ea89f0ccc1eb959aa7534ea45e74c89999232ac64c8c89284b09fc185923ca68b10b4b6a4e79901e52124f6c9ed086905be0d6816e9c6f106cb6a8b7693db38dc99089ec9c6f52649a283c71c6e16fc2fe951712062d540808e78a68b5284a4c88ed1c6f17f42df95171206040471b8b54a6430f1c476c43711d93d96b2a800c9e4f14c45dd4e79866e203c0e184690346513a73ac29b226138de5bb8e1f2da9389e385952f0fd5387e20d82f693db200c4f589ed157d2d5640189b3136a2afead187e30eee50943ef4abd901e1f7221acb551a222d5421a81ab17424d4c55f8abd2a4537767938f6507da3d6221acddd18f210d475981572ab910d621a8e270f1a0eec2e385ff2aba04dcbca8d149bbb5e546ee412d835604b49904ddd9bba387a096c1db015204b270fc4350356070c09b815718ea388c1dd95d09bbb16fc2fe955d026e15f43518955120a598c29685312aba05b402281ab028a377499489d913b62c749a995229bbb10d453e8a7f170a387c07a964d269d2d56ad78e7919c2377471b97b916aa1d9c9a295af1cf237746708e372f722d543b385bf0bfa398429d860b120a236423d8d91026e500a5aac5bf0bfa398429d860b120e05ac3528e7516aa283abdcd5af1cf233846ee8e3702960f2ca928ba0a68b31fc73a4e379c1616fc0a585fd2a2e240c0809575293238da5aac5cf029a2d5423c93452ada067434e83d11a953776ad78e7919c23144bdc8e0b2f1e240c0808ddcaf7356bc6288ce11cf25e3c483945d120604042df83bb2aea531cbc88e36af6f2834b7b84da9bbb2fa471b96d5085a3772a41c14b29050f363d0843702d60f340e481970336095e2ec8256af6b19a4afe4257807a118c1d5811104ae5ece03080988d4b14ec23d86a50c155ec6293852b0936158abd7c06104415eb621981b1081a052c1ec81c91b2e118c05687f305924d9abd5c8910b1156bea4d95aeaf530724a96d7492a595e9e0d781c4a61b17640489749261a0662bd2c7df05ae5202bd1c1e906e55e8629d8bacaf3f2e14aba8b92a937052ca0783d9039206bc0cb803d0ff6526c3ef948105ae036abcec37b2c4e07243f0866b01a6081abc6d33f2a4556bead78cff0bfa2f94bc68d0919855e6e90a87e0af1b171ca8b95bbab76241aad7cd092f1a31e42fe8c790b7e30cca8b95b7120656bc621578d9a125e32bccc27f08055e5e03e84deaf2b1d9cad1578dab6e5e32a52d3290bfe11eca52578daf1a39547139793aaea216caddd5bb2b455e36bc795a305ee1d9c20d978caf2304dca4c535d82ae1e149ae578f8bfa58d2bc6c903120e040448896d5265237f2bc5d45f2c6928de3708a36af134d140cc578783625ae23d4c0e30f515e1618a831b18015e0e61c8bf308220ca460457819b325d94245577f8d2e1a645a147a98e025df43d4872caefb1c04b0e542f8782171c9f4818500e204dc1b9837b073a1d9ca178278aef722d445b8911127e1ecc39687872c2d542e0d484212a165dc2bbcd4670a215ddea7287b6aeeb0c7418d88bca97752ec1c5418783fa057c3c68911113a061c994838b026e1d9c1a28378aee7104468c577183521084a55533788420574b6a933727d15dbe2e383c10f6d5db63fc87ecaed714f45cb5769a38657cc91d574582965d12bb3c0d92ecb054c0e45763835e03440e2576188ea15ac2d8575f835e02b40e2560f803e15bcb07575d8dce1cb206ac5fd0c11033e06780d5004d5d6e6cc8115260d58b6b16827da72609f2a1cc5b92871) (q (ReplayFast.packedGroup 6 0x40444c88f10d464c7c1c780570af2069c105847b26a10d1e2e394e7025e38d40d4815d03961e946ed857d1c12110c3c695752f8e50cc42d8767026e2444a2e889d0fba4ea46c3881f07161fdc1f3864d00560d141a3834906f24e6c33f81fd27265e6c2bb817d04fe4962921cd951cbd15f60978ddb0b8e539c71a81a915762adc0ae96d510b61e84a2e9233030a10d409b94671cde15f40be9627173d15f609b8ab715761e8491984351bb638d414b827f061e1b9c2be833f0392446c9ec91409b8303cc25085b11b2a17722becab715761e8491984352b5e376c71a85c7052e09fc1468dc1061e1b9c91e813702ae054c0a28e7311b6009c2ff80f3094215f43b387dd0fce14a4295852d0a92138c4688e5e8afb17fc2e3857d2ea61a8c72f895500fa5c9cace82131a9148f6ad7816f038607242fb80d3004e03cc250852b24be1f9c91e52338fee54aa6e0c2970f421fb492187f7079210d419d923291f31094426945d0202226445a81d3071e0bbc22b478b884e10946e047818f021bdc3f047898fee52ca23ec47d28ea5f743c587890dfe23e2beec6970a7a1cbabddc7f72c355e9e29980e32ef95cf646d821300f603cc250806ea8cf14cc07181d528ce5df2b8dc7df0fba1dd49965673a6725f2c0d785f8a9c71ec4a718728ab0710946fd54e7825e499aa4dcc4f08423102933d267084e10846e652679c6a10b46ed468b8d16087a7f0c6330c761ae26f5c1af0bea05ac94b97611fc20522097d49b025d20860a59751104134ae3eb82e29a0b18d431e81eb03d21ae413a493d8b72345220ac2632c990cce0b583aa825f1e948e4841506661c4c097947b102216842d985d10c3611742968d092b461d9c3ef87eb0dc2199c36986fb0df237acb8286c10e5224f448887b10f5e34ac3c68d0518550e861eb8331074137ae1eb832708d504be19987130f4a37aca3d88110b42174430d852d0aba499c1eb809d0d823424ad187670eee1e0c1b687df0fd60dbc37086d303921be405e812f2d760b5c491412f968e04bc5108a1f2b29499e389947b0ba2204430d855d0b421e941d092670d82464c34b869922ca0eec6848d28a4cf1c4c19395a30fbe1fac333870d0df1401602795829bd70ccc3898deb065651ec4088de38b42378a6f5c3330e2651ec40883a10b42568c3c1836f0fbe1facb13956e9a0b1a5ca734a2988f645fa199c7a514520ccca3d88110b3a174422e8deb18ea317423d8d05064e3044a028c232f4e499c6214deb902259ca199ca2928f620442ce85d108ba0ccc6f5809d2ce62f145d69005169559ce30d87510fbd37ae408947b0b420cdc1958de38fba1f7c33386f90da61faa199c45d06660c9ca0297a71bd639046d296731bc537ae8c0913108f639446f5827f1b65499e13f9266ab835e04b0952e188f630fa682cbfd0d824b82514c7a507420f5c682947b102216842e8861b013a3424ad1877706da1e0c3ef87eb0e6e1b4cb5d92050aba1be4491870f145628a4996500588f601cc8024fc580e64032682c3a107ae1e94a5393550d8251ec408859f0b42168c30d961907ae3424ad1836d293e1fac1b781ad035e596cb5d971b039111767e28488882b11140e584151a0a117417b845b07ae30845fd86990e261e9418987fb255e4fe4ae04e1f88b60bda22ecd0508ba34141eb84450396105470f973d2b461d9c1b7959d0386254c08081a32a255cf669d8d092f2634b222ec1b1293259441b0845cab5f005c0d79522aa5f18bc31b86baa8731b9c398524b8dce5dda682d1c928725f74afd95b70ff6342417b8c412a661f7c618841b2e7a058c682952f06622c6a682c78d2592492c3d983f31a0950e6bee97bb2b6e0eec3fd8d090fbe56bca1c8dc12e7a0c9c898827f1b055eeebee97bb05ed5e9e9de97a70341490ebaf9242afc704dcbf0c76728055f7e26986c0afbb1fec23557db86e21f82becc1c306ee5f5e0d6835caebf5d7c146568183fa0deaac6d68106e9527605480faa89f1624a4e944f2b195f562c4949d0392513cab357d38c6a190c37c54478432086c035868aa7ab1724a2393d50b095f460ab81c8af9f06f42fc445d881e102cae9845d0fbd5f361f9924aaf9702e414a5611893e4eb2318c6312c215f2615691fc84e701ec10982728bc307a40f682da8a0314042f08506af8f4ca4ac0d5812ae95f160fe82daaf8716842d183a8af77117c8b24d2baf760f0c1dd8d2aaf831a646a9554f8992553ab41c65d2d055efe0d8840caf7b1b5c14a57bb97f20ee461744718b4616841d4929708e15ee60ae83a4af57017404b571b81a6044c084892300de28a4013564d8cde0b4cb6f52d9886e59327f8d2d923a6090c7f8564d900a119a1d0c80508d50e7e1d0839f0b6119fe1b6867eaba31e843f855af98820eec6fd559ba6d617e2a97d43918620ee45fd544f8cce19a42c4543987760f0c69654258b72170c7474abfa52e528a476c7672bf11056adb8435082a23b455f8847026e2d54ad753218a62598a5aac1632f1e0eeca2f9652957f105421a8abf108e2c6a55fc8ed082a04dc1dd81630f1a5e541d248ed882a10d455f88ed16aa4c8421a50cf815a036a6bec0ef1af923b6adb88ec9c6f0a2420648ed8b7e04dcbc7890728ba531c1d78903020223b417b94a11c6d23b6bc785bf026e241ca2e94c7075e) (ReplayFast.packedGroup 6 0x2a46bdd8709282d18aea6196271b4a1fe44469781230211ec6d944718c562a442388b88952318ac20c8b888c57057454883bb0ff21f743c1877708e2274c54a83bb02ba5dac4e887f9130a261c3158b78955b39c45568aaf0bd118ae3d087d488e31fe43ee87830fbe22341dd83c3075e4d54a6196190c3211742d087eb0da6583c37c96272ece5d8c1b4862b2c262a9470084711a812a460ae87f9111a1f743b3841913a65f1c5488a958ba21854296854513a31fe45bc8b9b0f4213944e84a91973a5d4c5cb49d5954a2a8402b8e6093a726144c385e9174110663fc87dd0f061f7c44693552986186422e85a10fd61b4c37c82972c4e035c1b8836f20ca475496492d3006a5a0c20c49d1a8de038c5b348fd91b2500a47cc839105d22ce18e869929ca5672456c8b508ad213e1e484429047109c5b2481ba2fa4eec8c1454b9002152a3ead5950fd51e8ea1188010fd51e2e2168b668da31e843f546b991ea2162315cab31562351c7038161004d100e2a6962a851715349b241878532477a06fc12f030e313c4eb89d301be06c42019743293231cc0a985ff0c560ebc1da83bf18622fec1a991e32dfa103c3bb828b0512192446d87a3042a0ea2315cc4f2e8631cc2b39499026e57ec1f489d513a218145f48c310f1a10940b18d150ece1dac3b487e10dc21bd463c8c21062a115ca5588b1116e17b42f781a502022264478862b03a60e3c37f82f90da1141637a87e08807061c58d8187025e313c06f8be91862058c21283b50f1a303c0d889d313ae308418685e908ae31e445888b50202226444a891103a60e2cbd3947501ba0d146368c5b081e36542f983ffa6c20682139c78d076a1eca06fc18701be5eec63c82731862058c0978c4f076a31040d4949b29560c5461042c38cbe1ae2160c31d0d32542a139c0df030e04bca4d8c4f18425eec63c831504e60efc5fd8b1b03fa30844e989d701ae1414194816102a6051416d82e3004e4cfc9ad80b90bf2169479c8f311dce1f9c07188e518d909ce06f81872f7631e40978c4f062a3104a4d84572ee2542c45888b3116a163c2cc86990d2e225435189110f662fec62d97a70ece0f240fe8a0d18da0dec6398b1b0a9204dc2ff857b01ae0ca493f4161879207f4194827281bf061c62081a9025e526c6278c0f0822037c61883b502c64da206fc187181e04bc4eb89d30bd231e4373837d189e303c4eb89d30bd231e418d8c41082206a4a4d89d513a2308413f973b08aa037c07088b1116604044528883280e100c1ff82c1058605843ea8033299a0d3a372c4e50dc915f61e0891128ba22746c393292dfe4fa41c5838f0ebe049c2be447d922e015434643478842560a0c3c47d068e0f040ae812f0f16208c14b818707d206c4b8a96f1293204dc0a981452ca62134427945d1056040444c88d9116a257c0e9951308ae114c2f285ed034a105c45488ad112620f4bdd881b03fa23e45c1878d07165b6c99448f98612037414b80d705b60b8c14486e1004e01ec08e852d0a065b0427e4187878205740e584432f7623e40c397711721061e1e08b830f4a072c221878b22b20f9c184818710b655d4bcf83151b9923e63c583c102ba035c5489771295637346fd81a30f1a23e447e81c69523035c14b83091036088c0fe82db05c61bc414a97cb014206bc2fc8edd2d523c52411c34708fa00340d896f12e2a1e2c1e0815d0bd2208c371c6e3062a0c6c6bb46e39bda0c346db45e98fee1f7c02bd43b246500363c583c102ba171c3028d191b9a37ec54a8a911b1a0c343c694ab08ae23e42f481a5034e22c445a96ff27d223cc0808899122200ac02b86e307164ca400687692c5134661e0815d2ee65dc46bb8d83062a5f1c6db87670fee1f7223ecbe908f9208e22b88b528ba5e44b7f447d868e0f040ae812f24ce11f4bdd88231b9a395418a8b912956115c06b81a3116a071ca2e88fd826e5bfa411d7bb0782057468c9771280e0c2442d891128ba206c1e481fd285e50fa40dc81b1bda0c74691481b86220c546b445058f420f2447e447d825e499c1a383c102ba1e8455c8dcd152a2a5c5488a931b1a0c3491994ab08ae39540d185e50bda06940d388b1116622d445b86e702022364488945d127e074cb7f93e901c204dc015800d1036208c0e38849105e11f405e813d0a0a15dcace807495730574bb997711aee291c5258315246636da2bec35109c2245a1a3c12f068e0eec7048be90af92ad60d88353081e5944ad796b92a460d240d082130b4e0ea22bec12f1bb60d1c1dd8e0915762adc0ae8e3524ce06a43d09233086a519c73796d510b21a8c5cf83bb1c120f0c6a48abb156e171c2be813702ae054c0a28e73074a17fcaf080ef09da490a2becab715760eec70487a1246610d471a8ddb078635241d7857c91fb07f419480d711fa071c17182db0fd617d4378967291fb07f419480d71a560dea2bec16f0f4256bc0e4962701a605f4146802704fe0c3c91e9380874b5cf40134349819a034c46d4347868e04bc6ed8be91c1210bc3c683e915722ad40ae85c70c0a0d243f087dd0dc21fdc21a9499026e055cb299433074a39cc426945d0bd217b42f781a50ed61da4080889911e218ac0e9838f0dfe0be447e4349885e1e3455c8ab502ba171c30287670f0a4ca49a197b91ce6254c4aa85670bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x368e69a86991c8135a62dc85ff0af12ade20888bc8f530b34867479b852e0d52271c4e30a5504be057812f0f362e7c4cb8999156e35a45e185b91b462e0c1da84250bd22f243d48b49063a1a649ac94f68f53052c21283b50f1a2f0c2dc8999132e02541ee93410b5205940b48db11722314498d802701b2011c5ae837b06361ea26d8c163076a1e34aba977110b60c2448896452c59368e0578ab70f3626644cb812f173e052c2f483a71b662f245c88b491aeb0c7434c83bf2a1535a6a6580ae956f1e6c4cc8997025e2e7c05787a517562adc5a483bf0d3a532c5e1847b13da1d9c2f487e11792158c360853d260e358e3348488956f1e6c5d58999132e04bc5cf80af29962f0c23d8ab717060ed41ee85e91792158c34b853d25aa4eec9674ab787a2052c5b88bab178611ec2ff8999132e2e7c2f48bc90ac61a5c29e831511661d9c1bd889103fa0cfc94d48b38b8622ca3cdc0af025e072c3d2879b156e052c578d4cb01225264a928d9d079639c46ba4ab7815e5d143cd4a258bb2053424397490383283c23981c08f3702bc0a58ab7015e382405794cb284a5264b138ab7281e5d440e481ad01a637b457886310ece1e6c6d18e3f1c22355418b845126ae54523cdc9ed144918c6a4c87e10fba1fdc318835d0f360de2512c8bd144e289469685e90f1a35a434b853d0dce5dd4bbb4af1a84a2bc45798e8f1b6238846b185e90d3a0c5c3c68eb30a7a492a6f6d40f035e06b4ba8816b0f420f2c6f68197252e5e74b6b94a30ece27b45694e738fee2582738c7f71cdd2ade057812f1ce2052c04885d915762adcbd44e71825e02bc0a58e5f15762adc3d2962702fa532cba885e903925e047398d49086a1b0423d869d0a7a0c64bad929c9cdf110c3f6445188421142730c49b0a925d5272ad30d0aaa5d52704c3af077e065cac58a27144a021403c978c9bdb2bc457995af079605bca5181969b6705ac04a83d12681070699f81c09aeb4c340e44c518362071a4b2c16b079606723d4c76708e1143e3c187770c910a2e2e185ff08f615e43d684b481bf28dc3d740af825e037c02b80af0516143c58b87f912ca2c7429987df16161b843d4496592d625a42f4482981c62c2a2d9c81d1075143e02b935529861fe4a3b966d0c3616842d9852d0fd61bec2878c5d1052315a46fd4c32f0e35d2414c7df0dc2306c3d4c3150f51143e287869711be139424994f31051237eae08c6a8a1f31bc63a84e5092617fc23d850f12ca237c37086a32a1a1f623eac31b2eb90a2e02b828b0a962c743fc888d16321f54628895516251f564b58969076a2c343ee87a10fbe199c3bb87d498a354ccba94ab5877e0ed41d781b12de230ac55a8bf285171fe4b0c40af825e037c02b8b1126aa530c6238c510d2e14f46d98c4b051615340578c4c9b674d5462394c318a214f434b84e509261fe4a3b94f30b42585c4144d77826e0dea4aac5d10a8a185246ac2dd05b61b84a7748b38af223bc35188d512aa551240dc6990f6111c69ac87b288331b7427740af88f6206a02bc0570362106405793550ba2521caab97150ff235d4b7887dd0fbe18543b386e10cce1bc42968545292a5db43f5841b0e224fe434483c102ba171c23888b31aee0c2418a8b6316764d0c0fe807104ed35debbd845688e32dccae48bbe815f015c3fc87dd0fbe199c0d896f12e2a10641e084710e2635d4b5c86f1292a1fac3bb95950aba3f5496b8f7506de17e405781c688e3015c3fc87dd0ece06c4b7897152aae171c23885e91aea5ae45e28bad294a2e126bac7f91a571f743ef86670df250143698d238b4e1faa68cc47b1ae9345634b8d869a1718b438849d383fa0f9a4e8c47527712376213830d08ad106620c93550ba2521c3fc87dd0c2a1d9c2968545174205744e88b6717364ca446e97a68833015c5f489d30832342c4e98057083206c42388b97173a5d4c636c76711a31fe43ee441997d206c423897872f02070c0be81370dce10641dd8e0711a238024e9c05717d231b44e94d0b87762de2636d4c31c160eec20c4c218dc2140242bc5ff0d2e578442b86a30b2a2554a3a48d18bfe171c29e847b11a23c1c6854a91ae2a351c55a8e0688e3055c238482387924e02315c3ff081d11c60e385c92c764f5202bc5c708e20f04315805715224d542e887f90c2a1f743ef852d0ece1b84610977b1046115a610c31516c92a4602b83c102ba1fe43ee87df0ece199c5488b8b2ea622345c74a918dc21c4c30c966d0c36168429687eb0df61b4ca7186f90d2e589c71e81372bcd015e02b9355290e2e4a02bca910ff21f7c4c0898300ae2e4a548d4c31c822234bc094b51ca118ae23883c102ba171ca03977110b6217448888e30c560c5454893550ba21fe43ee86150ece14b42a287b30f62165438e946d16d92a563b397c6952305741e09771062a501c42d945d2ca604dc488842103962a443fc87dd0ece1ec434b8b6895230f04b1397750ff245ec427c84f22c918ae0ae8471280e4cdc03883c12ee618ac44694870ba24d540e5899b133a2f145af87f90bfe18543ee87df16e615143b387830eee1bc45df80ff2cba4cb4a4a80e31dd64b6a315c47107820574a03885b28ba594c09b891110b21a8cbb985c70c5622343fc87dd0fbe1d9c3c187770f661e1c3f586d315222f145d685ff28a5) (ReplayFast.packedGroup 6 0x176404894cb0296481cb869745297a3952578c5bf1a7239446e583130d32271421394ed11721794aac4a1f82965d145784451889611441d783bf143d1146228844a944346a43974a1f8296503cba88197035e06b450f8a2129451146a65814b281e5d44b1381a3035e3154a8685bf146a34d4228977508ae53b44ab85fb1b6511467488d571b4a17ec18b895708a134d669a8da31b120c5ca764c55829610842128a8b282e37d2225c44b29e64d5430380af18a953cea7988df089553ce22594f308365456a3b85a12ed953ce1e085c726aa181c05784e31c765dcc6cf444b88964b6ca79844b11bb0f042e380af29325e1c09b94c71b5637a4a2e88b511b953ce22592db0896499c0064ab98e3e4572006c0af0782171c271800d0f422ae472354ef845e5a8a55ad7711c8d138eb1396b9026e068caff444b89c62ad4a774447888e112c89b54efae86490ea4c97871d3f04dc6e7c1b12de25c542df8be90bd22adc74f8dcf076a30bc6168c0318664c8c29f86e706362424aa5893f0f5a1cc274fc8b912b250f40b19323185d373e22b9785184623746084ab7884a490a271c4e3156a2ada6d0cbeb01c62fda635d18b0fce45e255bc5bf29ce36841d783b5077e481c6e793230c2230fc4e689cf185e2fe455b93572b5e31d400c8539074a31aa6e7d4e70396240c48781011176373c0d48421280e07440ad80dd156e3a7ca7794f30886459ca1f84110652300aa79c093240e1e846d492972f1953be06e84771362365407189caa6af5e34903c0d32ec93a7e06e842117d62ff4071831517ee11546ca84110bee5ae445e4ab78fee5eec8ba827d156d373e08089b9136e305c6138bef0bd2109c0498c431b92056c6e78da92a46068c2fb81d11b2a038c61e4dcf936e26e444a810101ba07440d185ed2a463a7c0798c3c9b93024c0e781d3034603740e29523069236a610997269b43539c2df8a351b424c8ca8b85fd18c536864818907121e040448888bb1b4206a4210940703a2114c22b815b0f3a037420883090ece1f743f08da92f0a30426d4d62701ae5ae4bb186f10232047c2fa8295098a134416d85b106d61f948ac4da1982e27146214c5d8d320c743974c5ba87e459a62bc1ef03da102255ac4e3156a0f042df8acdae86526409b94c7109a517408089072c6a5e3c99185e5264e2fa470b4ab5a9ce2b341e0815d15692b36a738acd0782057462b9635264617947288edd1b95315ea738acd078205742df8903120e0404a2e94c7026e589c0e181c9034617dc05e9513039a109c06e8d951b9e372c6e38dc92e5a35ba604c44906365dd48ab83c91af52b361e08a34956b1084bb99407125a040409b89032c4e5e3c9918da8946b16fc3fb97bb0fba45948ba87e30fbe1d9c1b68363293e1bbc7ba90ff22aa06bc149913107e60a849038a33146a48ca271d50d156a316c5668c5d09c636824e2c4272859138e4e189c52e8659440d8978718b202f4a918c0918aa17ec991831b0a7e1b9c482919d2be2236437d8c570a0603cc25084e29b43270c4e28c3903521084a738c590bf64c8c4ab89030202074406e8da1077e53bc60d831508aa1044bc18c0901ae58dcb5c4da188ae0c5460d4acd87822b346d09323120e5174bc894c69b432b34ba19499026e3a045f48b551c1d2b361e0815d159a4c8c4818907121e0404a2e88bb280e531c09b962729e52b361e094e71c7a1084bb9892d26ae368255acc5b159a2ad4a86c0af1d052ad69918903020254344e29515156a5434991890f11765e1c60488dd1835545661c81a9084207443fb89611836038c62b550da646241ca2e8903020205741e094c7280e04dca4c950b95162a242f454f39b1223746e24c5b8b7e171c62d4acda9ce2b3c56685e8a9df0efc1e08bf2a9cf055ca72c7852faa5c82a71c14b2ea153460388137032d5336249852f096d4fbe0b1842f27dd53260b1842f263e082ca6853f38a6e124c07193f2a96b038c6ea5289887a4a241a994c90fe552960fe832905c5526e0578e6a919b171c1dd878d1199512e699842d1a3d50ce2a4942f98965e9c60c54238a62038cb0e541d8f1a55426a5c7a50d82464c34b869d1a9504be0978e68a82f05bc55fc3cb02d6065c6cb8abea80717dc0e253f3885a1c04ade427d81261ad4b03833504f94f3e03493cea7d32744bcb53d59c0255d471653bb885a375242bc53d10ad4b4e02e80269b37108421292d2947b170c6cd41b9944a28f209ac1b902694ee62269174a727022c0a78196a6d310940b194aaa6c3011c05682cd2dca0a429acc76f273e1a7a9abc1372c4d4d0e0578bb489c30d44270820ca61b109c6de52db815e31921a3c34725af110c8bd52d5826e576a969c0af1bed49fe32e81fa88b352e422c5259a63613ba925d44b039d364e2978d92a487109c60a523d96160c5458e51e3a3c63a1434e8d5ea3c71a6434b8d4ea3ab0f04aff4f1592ae0c5422a489f8f1a058c1c5889f287a4fcc78a4f7584e6254c4ae8101287a3c5699385e52a2d3bae2df95de9dbb109c18a94aa8f3b163c3ce4eb38f1a0ed42128163071e1edc22b888703a53a3e0ae81cc9c7f451c7d6823b21fd22ce29e88b29c2314c4a0e4e098b7e0ed4ae64ded862a2dba6d9c6972f8102be0579463025d350670083b91a8122ce2ff847b0d2e22ca6d8c3dd2d01)) (q (ReplayFast.packedGroup 6 0x166406f4887835231d460885fb0822255c22a472fa40e539c4dc8c43182e30fc4db95af26ae1a5c2a09323003224241d2893f187a1c04397484f8842221a006c01b05820ca418481f90896170c00688df109e237496d484fa93204dca738acd1b9d003600d844b039624bc00687f9109e5452006c0af0896499c55a8457001a166445a964f18f124be2e1892f134e16640ae81632aa230ca4d3d77118aa5baa497c5c30f420f248ab892f0b320574aa88c4308223042497d7712dd6221e1e4841b084e4e045298a5526ad214e2a08610858307e416083c1110e1fe496d83c129ce490c22383af18b6112c00d81cb08861e9425288870ff2111c1d78d05078224bc09b814510a6481c2528c1d18ce271c18a85412b5e0e942ac913c90a70f04a738d91187e273c0d4935702c2214a497c4470782539c0e196270346214c60e8c0b18ce30ec18a8411226d214e1e0853b0bfa4af495c8905120e242435188d3127e04ec63a8c0d0d2e0c6ca1c42c183f2006c22585c3058202bc497949917d2237c09b92db1c323a9ca63878d10a651d2497c0af0b8612944978a15026e269c212878d015e170c5148c6718765604a3a4a29815e57fcbdc81a90ece234472349a7815e366c4d384e3185928560e196270346269c3c6932710b62444a3a8c671c925dcc6d649a7985a37dcbb98d7e925f1e941e48d0522ca44d48ab87f908921b8c006816113ae4d5a160d4e70896170c16094992f0e2b3474f42c18896170c1608425113e0d147ba87672a621e34aa8837d29ce006c4d3848f026e0de4bec8267125d269e62195ab18e924be22585c305823dd43b387e1084a0df4a7381cb038607240d196f7134d0b06a73844b0b860b04a4c8be9159a04dc51442c18036112c160892f00e201ec50a9357136a4cdc5364a1593664cdc535492f8896006c160892f026e539c2e18a15091e28a66198c2f10ae30b250ac421261924be00d844b094a0b04a7392070396070cb1381a3091624bc4d3c4430b863e848bb84af096234e2497c4211bf237f46bd8df70bf61a5c60486e72e710b062e184a50f4a0f246829165226a455c224943f0fce458c4978137091e0b0403d935713b60c544d842c18b8604dc24794e7240e3e742e184a50916456c25784b105822bc2497d1571e02481ca7384a50386589c0d781a1223e122c14d82eb22b634646b941f980360cd40fc87f7110f4ee48a3448fabfe531c2f2978a868f105c455892e851722bc43b41f980360cd4389844b094a1fdc8b2914705160fa4a42845d22ea46040fc9193095a12c48c58fad04b6099c086911921fe429c156888683f3088c13882691f5a43fc01782ad0cba4f040fc428b8516530c0e587f7146a0d1a145c01b0fee546a0cac6972a2104ee29d828a8037006ca44813b0036269c50a848f003604ec4d3844b032a28540b583af094a1e943608bfb0f424a5c69b8a2b145134de34b97472305269e0ca813b0036112c4d3813b003602bca318d5c934f34dc69e842117f64af448181012aea269c6974d3d9a7a50746924d379a6e123ea57848e9a732afc95e4d3797f634da4d3c90f1176115c2e186972eea269c55f4d3787965d1c8ae4bfb8a8214ec6af41958036522400d813b032a285451a8bfa942b0ebc1da8a1514264d5c0a58079032d2feea618bee832b006ca448194945356bc0a59416891f02bc51442c1a57a06a455f4195803605ac22587a50fee1e844b087eb0e120b048c98195075e1eb494b919b091e5d1c8c54bf989264af448188952af1123e3fb84a5096612b47d69181010a11cc3369537091d06560b59165032a462c39b87de97df02bc6ae41959e1e12cc2568fad23020654b9985b0858312941604abf9206241c080891129d6073a514c14b281e05bc0d78ae3157d26a6aac88b889471d9c31842c18fee0b0209dc44b0d3a12943d284a30276006a4d3c1a32d7104ee1df869d094a1e94360915f23260f2ca6581790296503cb86962721be06b40698d9922da18c48bf836306da1f5c01c915121f246340938657057604ec9e481fa89471fdc8c982c1a7f21afc37986610fb1006e225801b29861fe425287a50d82464c25286970d3a478c02b8bfc8037006c16084a317d22fb2251c44b094a1e9436094e7240e2fa424583e722b6457c34b869d23c611ec6b242c1889612943d2801b0d82394416083bf07822fb45fe89a713522fbc5fd87a12e0a15049ab81a908423c2c95e8175120616c408084a11b420742160c44b0036170c16080af09462fec69b8d3a894731942288e468583481ca7384a50f4a1b042e1848b0582128c69b8bfd17f22fd4b828a28894712943d286c11a7a128c34b917e9a6f1084bb984e31179128e69c847b1a6d0b0625287a50d82128c34e84a5091645fc57882c118ea11ec6334af1a5c230ea251d40b00e617ec99b8af08037394422584a50f4a128c3fb916507ce1e244b0801a89470efc1e08bed134e26a43d0923280371fdc787916507ce1e843f687eb072a1c242d897610946006c2f44e558fee4592728c7a508961294a7385dc9beb5e3c210941f2da91146039933688971144a31844a9b673eb487f8229223104d60a181349b4b058c21281d29b4717eca80445188a252242254d898232048c06e852d0a213156212930c88a31e942258c5508a134d6188845698ab) (q (ReplayFast.packedGroup 6 0xd24a65814b032e01e40388d970b8612940b583a7252e128c3ec827d0d2e12e455493568973598c48388d309765c049ab44a38b861c4c3fb8e730fd61bec55685350926128c25b97010bd1128e29a88cf11a622544838d9309711266ba894cb075e0f2c7038e031a4e503c903962713da06b4251444b8d3253da1d2c00d074a1f643d280510396287c72d8e5f154a2a84a71814b281e481cad79627035a505c70086311a821e343b391a2874b003402881cb2912532c1d285a10b56112c048855509be13646ce86af2bf9112e5528aa10bd10e96738816b07964cf494b8aa50bd10dd605e8d88863338cc2158e0684fb150429f8e5a82771bec3684051863204ec00680510c0e4d543fc94772a2a237c057861b2c32168420d8e2f1892396c2968e650fd606a40ae84930df652d4ade4051a9ce0034097827d075e139c0288c4915522a9c733815d07764d5c9918e03120604043d9405189ce129413e800d025e539cafd9207192e181429f9663120624144838909020222543518911127e0dd44e089bd137e26ec62693572b5e159c02885070d220e9461481630f1a1ebc47887670ed21dac3f086e10e5219ec60c97a70dfe12621d2c019137a27041d2942e86eb14fc2fe8093075e539c9038c9702ba0eec22583750f561ecc6df97a71c0a152473080f30242168cb93825909b51ece00e87a12ad237223d5d3572e2a2a1c4a48a5886eb07bc0f4837306ea04dc47644e784fa003409794e72bf6139c6248e671cb60eec2fd85411c062fa471789491ba9139ea73800d0bfa14fcb31890511b21a8c3d983bb0f561a5c27347b3988e3134459817108f65f8a3d5c53f2cc6241ca2e88d31222241435185fd075e00346c3844b09ce22cc0b8817f28d1139e7008be91c5a25246e9444ba9ce088c5588a911c6625246ec427d801a04bca7395fb240e325c111827d0896024c34884db0a5a139c6248e670bf626dc09b8dd52932252471744e78126136c296800d025e539cafd82232cc6139c48188950a0f024ca1984da89cf14fcb31890511b2240c08085fd094a539c006815d136e344c09b9627038607240be81a30bee02f437381cd0a0e140c06e805308de13942738d951cda2aac9a8444b801a04bca7395fb0f5631245548aa71cce4d5c9918903120e0404488844b0f6e361c20d87871046380a3d5c00d025e539cafd853f2cc6240c48389090202244449f87b10f6e1d9c3c3878d0fc21b8439487310df61fcc20d844b138226f4614935702c23064187817c8897544c4db81a3282509f6225869704f9138e4ae943d01aa12e6ad98e668897003409794e72bf6396c5528a9f15462a8472e8c470bfa14fc9ab815d0896014468989b7120604dc9a881012932589c0e481a71c5a4f540be80bd0f42210213ec00d025e539cafd827d1892399c72d85fb0a821824aa889b7120e165448888d32a3a1ec213ed4e7001a14fcb318903120e2424080891111a624fc3d887b70ece1e1c2cc85950f1a1f8437087310e521bec3f9841b04fa2fa425c8c4729ae313225cc4e32daa074cbaf96431b8509f670094d71c0d04eea7388dd2bf60c640068605025e1f6419a87f7125e1ecc3ef8aad075e09f44ea84930a6a5b4c4818905120e1a8c46984b90f5625842b3813b11e20574624496195662ac42f444b991a624443fb87dd0ece1f7c25c956d0f5e01c4b8087872466599c3f547b3801a237409794e72bf6481c18c87f70fc61f743ef84910ece581c4ea892f155a14d4b69890712221ecc3c387eb0e6e462a497c7f728aa2584713884f83625bc218cc84f0e26003418c860726aa02bc72d87f91a950c66a73800d0f4a57ec18c83e7125e0d2409b812f136e2fc46148da318990d2690394992c4e070cbce81ad0f061ddc103835d06e50c6600683490632313c1e18d4886330d243d08be929ce481c00687a5139e27044de8bf1189a56bc9ab88db0d324c8c4818909112a24fc624853f063205f4b5c85f50bee3704a174319863250e24e7d4e7001a0f0c6a38d332646240c080944b2da90d26006812f17d2539cafd800d06922fc46268c370d324c8c0d48abf085a30621a4c7a129ce57ec00687a5136e04dcb1381c3039205f40d185f50bee02f41a488411a86399c34c932327762afa420c15d0bfa14fcbc786e71a2625244818905121200ac08088d9127e5b540e685030836014c27284e70fe6039c37d8841233a1ca441883190d2e01d21a4c0bd0f422fa4a738a87150a38cc717935706921b9c6e095f11c6126dea63945d120e112c9918e66934f0a94890484f801a213c49787a507ce237472a800d0fb124be4928bf10776349a427c00d11ba213c3ec87a10fee1e243f589a7125e451a4d3c32f2ce21ce40be91310552465a497c7070fee3c3cb0d96731cea05f246ec00d0c0e530ca4d484f801a213a443c5312315213e8ba87f70fb310d473542c3a1fe089488c401ba7f20b0c99887d8801b006ca71800c8e5f084c037444baf1e02ba160c411063611520fcd78518460c3460840df8f424a22006c01b05820ca418481f929ce00341da83c101be52645f488df026e373c61840df8036112c39780df015e30ec63287f922ea1044605472f8396110c6138ab7180610448b340dfa9ce170c3d0884f0e5e221c34b8541257a240c48389090202244449f94070e62) (ReplayFast.packedGroup 6 0x37e45e195170b7e2f1c3cc85c116320f542de8ba90a2a1982702cdf9178617f45d949a993521152701d41911e938065f48b8e9bfb107c5b74df99a822cc43038809178e02bc5d94d41835651dc3fc859d0b42168c6a0934e8cc319845e24779921e22ec47a8b6e8cc3183c29f8bb287130e24ad68b80871350a459883892e4619849fe8b8f0ffe26544c987950fd650ac3b9947f0df656545e28b6f17862eec29c80e30972075212fd33527ee0f540b585db0f2a1fd4a6d958729fe1dcc3bc83690d0219241d4825f27c937ce0a583e1284137b60af83bb0309376697e91df054a495a5fdcbfb168d374e48788bb1bda115a5adcb6f16b60c345c7967104fe10449184c5b8b52167499248f78a62598c47b8902888f316ca1f844722ad373e3ca87f085070a0414180030016188431493e303f5150e32c854285fb1b2417e4dc989e612bc2404dc1852e1be22a1c577276e4e3c3b843fd8e2e142c2a143998b460e6410f43eb9b5a459c1f583fd224136b61f583f32245087e3e9821f00d616c26d1c74b27c136869b781fa9abb13346ae4d9d9b3a450cb2090a49b3b367417a83032205367684b82f12125366e295855c9b33005c00880989b13005c0088096890b59d4b3782bf055240ca0f0c7172d6902fe2bb81e10cb211bc6c481fb1eca02fc242813c9b1315dcb2a8868869f1d7c1a74d33805e34cc03a4d7f814e4f4c073884310fd18961c086249ae7083400382849ad30eccaf14d6581c6357e0b181d29abb198c35f4d4b8b5a167ca354d4988720bda6a2c15301b2071a6a1c0e3084e074495c9778944b173c512925c890b1ecc2424d41ae6a1faa69ecffd09624baa336c66d2acd34e6275852a9a6f2dcc18e8b669a6b006400f80fc9a675b2c0fb4c338b7e5772613cc271865189648c888f2d3a18941a74d198b7e1a5c30493f10f5d05462e781512f1107560d4816308560752689c7f729e134160298c97805201d2460c64b0cf212cc390869e90e3193c48b8481118221c263cd0f305324482616c0b305292a166168a8498eb3c242fc4c558b7e184219ec3d917f65ca42f4833d2901313e0d683a68c3b1c2c20045d38ba61872623c23d29210bbe02c82ef041930ce87790f1048e43e2618c1ab03b530b66168c31055a0abc8374c31985a416c15c923e985b0aec15e82b120ad2a166168a85206a0afc91f4a85856a2a12616d1c320820acc8ed4c27984e08f411c915e984f44fc1209134984306acb5c48f78c0617f447b4c11888a04ba47ac423285916463c683b927dd14362c8850d11e9302e3d087f298130e4c604490d85522432604c24f0431300636b93c497eb2fd46058c0097eb2fd46044c0b9812302cadb8d6e98173424bc98d6c981305f40068b4e97f7503c0a583a5032e01fc99f4bf5a81e5c34a4181af2e52341a1e6c14b07992b360d4842103a12ade0b58799156d2afe221948a956f0f5494b4515900e505225dc1d303a2163c25d44b990ba12e4471858b0a292ad6aa496d4956714ccbbe45218bee1482558c5b52be91eae2da87aa955b16fca1241718b6e05c2555c5d92e9121ce39d88728dbb1b74be54aa987764c7235bc6b72a4d2a9613494589547052c6284a9f81c62dd2271c0e309c52a46a308610950b0adc81c4a53a8be060a4dfc0e3137d287e2e083b32b992136426945d0202241c50f4a3daafa144251ac53901c61c0425c81d29453347c0718d44943f58d42f29512943b1acc26d4a1b803a008c23a80fb0a4928560ae81d287570ebc10483aa93db04dc62849d5817a30824e7c3c1077e2fd24e0c66b03fa1be227ecd69146e13f2357c7f70bd21f7c01080132bd11a9e35786a6908b11ec42247a9808e1ea24dfc42703a526ee1e481fd06e526de213892e92c3035c628442d885a37ca4aec1b1081a0ffc43785a70fe524be1df8d348d4f1a9c32448ed81c62eea424c411109123762b595b4913f05741e0977090930c3422a481b877e206a33bc6970e51177e0f797a289c302049a044a989520ed42df8163084a256422b8e090f1a271418e831b09c2545c30885e50e4e538499344e18f1a058c481890702022264488957503a60e3c3db841700b219e4b4988a8895316fc7ba83b5084a227c3af816312b2115c3c6860509c2545c99186110bca177c993885b1222227447987b7071e12a4326867704624d62270c3b5084a115c3c681631206241c0808899122255d499381d31d660e3c3db81a500b20bbc18b867909c1210699196ee90530574b7f47d9858217ec4ab47b3909223123d5c5fb0af11dae2108c548ed315bc2b6835c8dff20a458b46fd8b96135a2f7c6b509ad17ae44a81010bde17acabd467b813a1b0449146318b7e1a5c4298541120e4b5437e45138b5601ba283c8c1123905be0a2816e89cf17f44a444e38fd61fb437d841b097207442f285ed0c1655f428944bb8bca182a25cc85d0202238c481966489471a9c26d44998d2e5ce21d2c3dd272504be028800d025e0e94a318e68874f16a40b49470874b02bc097c607025d09f61e5814b032d04be006827d025d0d261f9912884fb0e942e18051001a052cba8834906fa1e3413e8079074e14ecb318907122228f450d8a1d26ad0e9e5548aa726ad09f6a65814b094a065c6ce83af074e1f6413e84e328e50e9e0e594891ce10d260a597510932)))) (q (q (ReplayFast.packedGroup 6 0x24542528901225e0dc41b390d722424474015817f056a049c88d824d22020154312491d934e43b414b937104c239d2480c9a721da0a5c9b889012202093473a49018ca6269c876829726e2088c48a84a500aa247486b802b02fe01dc41a890122420ad488d826522521eb49df491d8ca6269c876829726e2088c48a84a506ca448488e82b50702446c13291290f5a19e47099542922b269c87689151122449248ace75134e43b473082652252093488086791b323e5c02a8261223e088c01784b10a0e44bc350c37106ce435c88e817f024e189603b86251059141e258864b0f5a141c35090d7123a0d9448a96ab223939864d390ed0dc20a5c73091292dc21eca730cd991f2e269c876829726e2449401786551cea1b842588eb306e244bc1b587b3223e092c3d68e611ab21f6cb95880706853ace6cc8f97134e43b414b9371224a12c40178e750dc2435c3b887b29d3f015433c8237041d1dc69b891250caa59348978577276e23144a687710ede1eb43af911f06be44726cccd991ceb446c15a91209b33269c876829700821b8413187b30222366406d413fa73a00e42bb813e9cdb017c0c780969cc3041c08a9095224e014c9d18dc89cab045419f4e51824e5b6a3d9c7b320464074154902a9c9343b487d82a921e538de71b89a78576269a71bd12b054245ba716c74b27b938ae02091c09c4f010c4b14e238cf25a7270dce1b21da0ae48904e1b854e0a8c8794e13ad121a82705d129054e45b23d9c7b322560a9c8b747b3857e0aac89045178a2e1ecc63c82b31c070a748904c79a0460a6c80e47b38a2e446c80f82a7226d145e7018e0b0a2e0a6c63c413f8f6604fa705ce03223643b4702c2ad2241380e7018297008e381406d4e098e9a44c2702cefd2635380e14b804701b6380c14d8eff2635380e781931a9c033804701912b053645ba701c2b5053e4482700d11b22820aa489b457d8f1a15f2697d3530d6d330e9a995209553057c5544b8588225e623bfc77f02e113fe407961a86eb124c272837509fd29fe0a6955c94fb4d3c00e802301f923ae7968f2907023c6a3bfc8eb112a364a2e6c5cd0efe0f6ca6c479d87821e74b7f4181a9720602456c8110c35113e22793ed013d1de60d893830fbd10d621a8cc314fa29fc4564435886a2e14a1a8e2a886b10d43fa87791c552e1621a8778915b10c45c247799c1600345c246d98db213ba22ed45d115910d621a8e2b0efa568a21ac45d088a10d470d445d970a204c9aa8e2b1c262044b368e1b08ba388c1d0847b1a5e1b0434e917e8c271de4b1c419f8bb60334069819f00f2528c0a481652841067e309819e874707bc0f583a29ae706dc21f840c924f19f436582fb1ae5188e48c887926c6188c4934dfda4da0be49154df9a4c212c47ec4dd38962479a6b2c02f2079145e88d9137054243ba07cc85d11c6216c302849301c603e428b4849883e2122627d5092a2d2fee9b586d727420a4a5e3c425084237fa49ec5ff12792f1609b81c89787059c9a74bbb862a2dd25d9cb2b015e2e6205ac0b501f928e60a58a388ed71dac5d48cb7083e32925d4c41d0846329a5ced2590bf12e3e6e18ca9085636fa1d3c165074d2e063ab833e96df1af435d879927ad075e08381d696b72d6cb0295f324612d6e8de91db053e46b212bc16b07b252b4a41970d0b42095a5aac73f08012d1e2e7814d141e50340cb819b0392010c6274b318076565c2404b19804e4eac71b45078056193425885770906141c35049938322264a4cac02d2d3a4f0c98c4993807e09b408597aa8f47195c15e94908f130bc4382451591a21f7c3f1877728761e8a218d35326ad0ee61c48515173a10cc1c48515173a10c423383d7078e2d1c5c08b6f04161e24598842f27f616841dc478988620e2428a9465173910c628a8b9d07125eb4218412d836e054c09681c488632e3c4858bc716b62e0458c83890a2a2e744ca899310222f0c5d98b55166210c43c44b8f826e52641c44b5b97d20e22485c3890a2a4ff45ce460f8a7e183a1c4c389178614545ce890b10262f1a485c90b16622ecc1c480ae921714545ce838928a22f0a1c4c515173a0bdc5c78515173a10e459881a908360e2458c9513283e5e3c5d948ed88721e260d581c30ef305b4330c15302590e261c4851507b22e721c4c515173a1fec28a8b9d28fe2f0c5d985fd2e062f1c4ca899308d63424ad191e517021d9c3c68661178a468c68c838917525d145a34661a8761ce43f543b99ece511c91343898a2a2e741dc83b7178e0e2458c451596de1de45e38661178a14545c08e051bf22f0cb818bb3163214fc1d98e032a7d1de63308bc50a2a2e047028df9178616fc1da87792a2d198628a8b811c0a37e45e1899513261fdc330879528762f1c2df9517120e244413987670fb519863fb8515170238146fc8bc30fd653ec3f68b6f1776106c3308bc70b7e0ed4a8b8903120e243c080891111763594139845716621d9c18494c10fb61bd45ad46618fee53ec5dd87eb0df637e45e18995132650ac4858bb317523c9c5fc45158a2a240c0808661178a1e2468987a10fee2e3c59894fb16de23b456646619c0219846fe8dd28cc319845e3899513260ebc1e083bf17f62c626e9cdd30a29198628a890302021fd4a4594d52e0653c420d8b8f16325b5459845159c0a) (ReplayFast.packedGroup 6 0x14e4ad9890302025c3c5058acd01c629a222ac15f11990dd600487f91a161862006ca69025e27a2004caef288a014400483752986518c006896b1342263c4b7852f09ca171423b856b0bf2068c1f484730842027c8ea8859026e23643518585071217fc23d84fc801b2004011801d00190dd600494c31315003630c85a315d90026577944500122b6c006970f13f10036006898a80130dd447380510b7a4c84481889525c6037408085fd09ca14d457794450ab6002422a8a83083a5c3cab98a0a88ab115448d8a0a88ab06a46a18a6880135c3c2de9321120622546c986fb121e22ec48288d909ca14d42fe83e908e61904011800d0fee5eec3f791810526279420d80092262104422a829d0a05156e1ba80510ab614d44ebc7f72315239e028837515de14d42de8a5f2a8e107c080970f13f606a4b7d48e182ae16221bac37515c5144620f8b8486eb51140288aef133218ec31988e70d7e289c57f869d0a5e170c249856b08ea0dd4470891111a65174a7b84b52a0a29ec23d89d71b322bca1bacaff0d3a14bc27284930a2203740578a03269e464c8c1875706e936662e7970691cf0cd429784e515fe124c1f48641004602bc5018375269e0374288829514ca239c45d88491496035cbe2437595fe170c30185a302b605cc53d878d06ea5cc45794097812e13626b3c5cb2e61342e2d0965b0fd530c60d493f295df261ca228ac32e1e04bc4fa45ef88e611d42e885510bdd2bae2da86a495d3459c6d6914c88c7190431d84630e212b7657a89cb159d2abe21c80fd18612a3eb2d958894fb45d489883f322a91216b8c848494eb059c53e4a61ab620ee24fec1672e5d272e2aa95c49323107c4f448dd835256c2028d70f288a2bbc4fe88dd139601444c84a238f2a5304a2487fd2cb5237646e946315d523764e58aaf11ba2bbcb8789fd001a264246ec5db08e6283c5748add2b66240c08089cb155e15ac23a970f2e0e23744fe8a7503464c9a4e5d5b71a162bbc6848a750f1a2a3c6b38aeb28fe272c1dd945113fa29840d494c914460e844c84d679a1229d45478d4905ee1fec4fe841b290a06a4ad88ae895db03f49a74addae222bb429f8adc9a170f6cb8e899096b338dc72449a78ffe10e4233494f8f3205ccbb04947915e2202467ce0b2051232e7cb8f9b07e63e7a2cdc15f0776594ca2f966886eb14bc24985670bfe11ec46588f10b36236446788e306e9209e0f1867d104d24de1ed846a923f082c90c920907e6488a48ec3b311e923166a088c48afb15f445a445d88ba0622462c8c529861fe46f19476918b202430388c48ecb1ddc3b2491b82e64d3a48ac15f0f1a361caaa881e91f7481cb3048c596462d640578b6086eb5334038837491831b4c685956e90eb32846518697193121c6198846a90c304dcb924843a8ce14cc2cb88608ee3052c2ef46e780e6541a350c09f2aea300a34fd0eb047a4442345c23b21d5189610591ff241e0fcc905461f87265aea2a1c21b2d761e7c3f54507a91e0772107d45f1ad1039617c805926c60394421887481571b4c9014005934e00143708e4880ef198cab340058a0e0024002829f05521b8414b87b322d244dc8ab867126e238ac1118265049a3e7c8b691090cf20154055916b0966230448d8921123220cc107838122960d9486d817f005601da055c047022a036c49b80ab0385141e0048005053e0aa44d386e1052e39248b4913704c24dc21cdc5b107361a2a1bfc6790d3e5a249b1409d80920d5201cc23700710026002829f0552269c37082971c921ecc89b80470012088c1318265049a3e7c8b6910900720be484e80a9020e036a01cc679096200bc32a8871122e1b9cb4540098dc2269c72487b3008e0014154829f226e0a5cb70964d22da45cc00490db013a455c1af914b024e455c01c85770caa0a5c8ba846106fe2404b2a88c486ff12c42568f9f22d604443ab8342813b45cc2bb87ad069e12942588f9f022202721a7c0390a8502768b987ad0132027402f80611be631fc88482351acd0026154829f226e59348b98297008e081c31696e122da0dac1b291572296002425284b11f3e04440a5809c80131d7c3d682a9053e44dc32a829700123e7c088834f0a0e1c4c1a1876d22ea117c4a39167111e0dfa283c61f046a5acc884434f8ebe195423786c903ca246c44788fb06fe19d48b39171279645d2004c7ad0caa00bc125800909021b9c3b6939f0c3d0026462894d0ed900164d386e1052e43b448a84a50c4a4494002911f0f66448415a911b04c21dc41b590d6800b1b844d390ed122a129431291250caa141c350912f052e1ecc89080472dc20ad41039129223618b43d6877121ae0d9488e875f0eda251c4a78919111e231c0049101123a1204002802f069e3e5c1be96bc923b1b844d390ed122a129431291250caa141c350912f052e1eccb7091290f5a448402382b522361dc486b8365223a1d7c3b6894d123e13cc37391270c3e045412580db1f2e052c6c44771adc244a401c87708d430a5c3378207008e1eca283c625224a245425289a721da088c89082b52236098c1268f97220200bc02a86a1134e43b489082b522360994894824d220219e4312912504c63e5c1118507225d240601c93b68c4b269c87682970ce218947cb8e2b1ce9189648e911f134e43b414b93710446)) (q (ReplayFast.packedGroup 6 0xc2eb8780092e2a27c204bc30b1012025a185c3cf0616025c0048051152e0f9421e8a65140629ec0b180e327fa2aec3ca8ae309ca26fc42e88e32f4e2bec3fe946f0a5a14bcae28ad287cb025c3ca86410c76516c3f987fd0e210f3e185809700120f3c4048a96879f288c04b430b812e0c2c1f2845314460f3a1f1c5c1123a50642f343cf8012014400a801d13fa26e42398a8708721ffc6e784630a0e58cc1e783e32a3e286452a965b13960cdc545809b1f8511ce4fe89b90b8214c42fe860b121e22ec2398a8b0bae272c4a78a9914da247452a44738a622fe437d958888db14c42fe858d0b2a182cabe946c88a700245118a8c8803240c44a97a714a90f9604b8a8f012e0c2c1f2840087eb4b8c0718a5487cb272c56580510df60f944fd8bf913f10f964e583e5158e16f456580510f2a297c3fe84e287cb272c56580510b0e1c4c1f2889512064c84ad985bd15b90f9637d89cb1b26508c52e430b8616025a1e6c5d709b90e8621194308617263c185899d00a200244c1853108e6129c403890b002a008c3ee87df0ece57a44f6954a86171c4c54741e78012260a04bc0092e2a2a72004d445012e00240f38d491415079e0e59445012e0c2c581800900a21904011863b003a1fec38881e714d10c2e04b944500a200241d083cd13be0c2c57f8ae714d217f4ae543cdae5226821d0c097288a282c6a480088617002404b9445102a51f44d041e782061c0407190d2812f025c0f3800910060fa4012864506ba1904011829514f9079e04b800910060fa43208023086e0a548bd913107da45d204bc0970616079c0e5800900a21904011863b003a0e844ed8d0905ee10d4388810314ce08841dd80e31b3a116c84d43a18ab606a429c8c5512060404aba82f70836544c68489b4812f0024320863b102251ec2d08096861700241f480250c660f340a5970d29061fecbd294811c560f64ba641e78742079c004896f066e0fa432080230c76007468497bb2e3a114c110829513d2279413f830b07ae2782185c20b061647fa1d0c1e70012008c00e963d066e2aba1c4d24f246e0ab48d941e78012079ca288a07288a00240f388112b9e3f841c483a112dd0e2640895cf13f21a5ca3f89a5002a00744f0809b1f89079e00480512e1e280c503853903ce278462a85bf002a0094011801d120e24442258d092e95079eb87838903ce26921c4c0512e1e280c503853900125114b94974513f23f842b086972305079e0048d092e1e00241f480150c8a0094011801d06ba5d2c1dd83d707d2190401187fb25924adc14a97cc812f1c443f5400983ce025c3528009288a0e240578ae307ca263a1c4c1e7012e0024a22970f14060f944b741e7812e1a940048aef00a216fc1c483f50dfa079c53a8611120625bc080957512fd079e37e85bf0c22240c08081e7013e55d44da41e78b7e079c3084453802a0094011801d11b90fd61c486a50b7e2bbc04b8009288a014409785ef03ce3154990853915c9079e25281e71ace239a0f3c46d002a0094011801d08a623741e085fb0ace243c45d890728ba244448188990b7e180c3c6841d1b0e057c40f8d6911e2506c22b81e70716092424b83f509d24d42473d70f13fd17be0488a392e3d0e2600483890bb25c5a1c4c38912d61a942df8aef00a2025c37e8611120604041e0809f0bdd1bf629c899c8bdf025c2f7970f140d17be35285bf15de17bc02843898d4a04bc229805115de1a941e0812f0b7e025c1c485ef8a72184448788bb25a227a420f942c87134b445034097801215ac23a8389119a014457780090d4a0e2404b85ef12d60e246898aef0d4a025c0288009071217bc37e83c12ee65eec4bb46fd812e2bbc352805100120e244b785ef88e63f34b0392d1025e26944fd85bf2642264448788bb120604041e0809f08ae278418889e8812f0e2435280090bde025c57192d1015e280a2f7c6fd00110e263528009071217bc37ed4871f9a26622f7c09715c602bcb878a02812f4d5404b43898d4a00245778051002a0094011801d0b7e17bc1c489b50dfa18444818101013e2376b87974a8dfb14c45394453ae1e26921c4c4531ace0e22229c3b50f1a16fc2398015004a11d4011801d0aaa114c45a88b9122250f43db932326421a4437e8e8a88a715542df8015004a008c00e845326464c845068e8a88a710741da845308221e342398907122251743db869109b601c440f97bb135917be0048aef08e6283c7e6897f07130fa41c488592e1e25ba04bc473002a11d400e85d10bde154404b48cd8bb25c1a352d44515de1a9457f800911ba277c6b38af72646240c080809f119923766b38af70bb22bfcb8b8a8310b22336b878a0a90b3107446e46a5a88a00249aa89a0801313f400445859406156e0578ae289fb055c23983758f0a1622004c375001259f42ac8aef09fa2ab4a228fe100a2180c239855b15ae2bec57a8ae50926159cad985fb1b2211ec3528903120e4c1c3d387ad11a61a7447892cf096e28ac0bd83dd13b5156e1ba80092cfa156457784fd288a3f84028855b0e0229742398697260e297c23d8a628ab75114b3e85591fc2156c34b965b2625156eb3e855915a62b3c56395b312062254028961d07d21904011863b003a0a5452e8711083e5e9c6fe930513f2110411044fda88a014457f8b0315ee) (q (ReplayFast.packedGroup 6 0xfac2734429864e0cac6a48b210b822cec2fd8429167e28ec9a24429886610360d881c5059210321f5cb4b0a7e2d121c2cae907d6297c1f6911c83e7118422d917b22ea0c9c19583c7052e11142148d1b142232042158d1d2aee5aec88c838522aa0d841af90e121fe00dc9d781f29423284400688ec88532cf4214842f1642519459f44e182d213824dcc78d2edd1a9ea1586a691871fd43ef45b9a9a216e243dd45d07461f2609b89008ed7195420288c30dd9164e5e38cc5083a3352147c7170e3e45020ddc2912b4e0a3c0dd85f8885b1dac2c9842d085210bc663442d885a32e23cac2ab17da0ec61de83b118691b2eb9a81de8d4f175c3ca87c8891306ac34a956527b5102e28787dc836f10fc0db44058caa00d424042ab85562fc45f68bfe85570aac69383bb1a990aae1d98bed1a610a1632882432631004e2d880130bea041c087810b2ac215a4baa89b883b31b2c17d82848027043c2d880131e11040e316953c81df029411482a30815004e2d880130206043c08584d90c2e03bc2f98ec11e0e12bc27a8e851cb63a0c3bd852301ea3c3c6f08ce5084e1f9c78240ef8b62004c081810f0be6042c26c861706620cac7608f07095e13d47428ac51a9e367c741877b01de148c9b39685000a3bec786823713b63c2a081c1071da5004e2d881071da616c4009810b021e1364081887b1e1e1d547848f071d820cd419784af1b3e353c78681d91e1600149bc82371df5004e2d897610025040e3a78f0e80270cbc19a9371020e042c0878405002622040818efd14d20aac1518f18802717cc2b685690e7e1d2c33181030912124436f80130d4d1016197833526e2042c45e81d99d823be478782430eaa3c2a081c569021e17cc8028335065e0cdc08585f5270a02ccb9f93c50a4618bc24484912bfa137c00781990d66040c0ec843b080a0f9c1b94a699d7a3b8c76a82a5117a3b9412187551dc111f6014847c8e5724fc3954395872a16c2533c66504ca1af2532c5d709b1118e231902694c7509cafd85b50b7631ea52fc3eb22951c2e23a80090d4a03ec385852a91d3335420f8cb490f721ec4748f7294bb195c6d086ea944f1f5c1bd481787d24d6a361c4d30d85189e38c86c709f61baa177c1ed0ada15ac36b866b0c91078e1188a2680b301640f18919102e189c17745b3846216cc51348af802e4ce2440c5690b4a1674b7a8d630086137a43dc4f510f51c0e32d81fa8ceb1b2c516871d0cea2204457870294b339449cc828094ab21f44498e5094a34dec9cb4a2d85d65a6a064c2eb0d9603241424a2b8bea0712513c67905dd288e02196f4943717d40e14a0385e253ba4edc68113b527f62ce81150c2d27b61c996b093d317d40e349db8ada15ac32f95a093971ce4388c6d30e2126e62b4848a936b00f42b5856f01524b4a4d8ceef02fe3b1a4cccec302fe3bb2382c59d0bf10ff627983fc851719f4b4a828b0e09263e14d906e92f725ec4c7904b0552415a4c7c2bf055648c24bdd05b24760a9c94948e989f63da243dc4f71ed91f562b485f881f7007401180fa8b6f16dca29451f8b4a147c2fc46fd8da2110a323c02d03e5102e36582fb2d4621ec14243fd91e212bc40c88e907f907065b88315179106de0db840a81ab5654ac4400d8012003406a854f12f5035637e800d801a00243fc861b0a9a25ea006ca6512f6035452c80090382037407a89e9001a26c4b8a8a5f14aa5e3ca0f8acc801b00244bd81c101ea0354b8a800d29165c2422141c194ca25ec06a8a590c8e299c004801508ee11d400e852b0a4a365437d852d14ba297c2c68909127e1f54516898f13620704b138a63026e36424c7ca6712f6035452c8a652e1e27a400484771b2a29742c689030202027c4c749918962401a06ac97b14ce299400480d50a92297c29f87fb2315263eb8a8a5481ab29745338a6514be035448181012b6e35246848a5513d255d45284987930e267418a897a92c712c4241494fabd607ea1ccc5af0731242e17f8d7e8b271dac5c740bf806e02fa286c5930a1916e629e85b89203171c6f648f18caa3722473c425175123761578c468043008c0104887941a4d72436c5fd15d5215e0388d6490a71964480484584ba5b622f7c4770bdd020e0ba80828a4317cc290480385a65c2a20cc2d92dcd02e605c84188dfb484400446a5a8aa002233fd38d0c6e4f121d1c15f2751085e1d182168b7316e442246458b8e475231dc5b910ad123e2e0848e80430084ad745ef943600222c6c5bd10a515862e094c68107020c6d4455b82ae19fa283d165228e091427496bf1f5913a68a39165045a4462271c651006e21b40f944a780925bdcb238962892f14c45df447383da004401180b3268d118e8c284fb22f9114e32b95288803472c20087190e3a4632200d1410e2a44fa1fac5d9011a06621f2c3e5222a0bac88043e585e20b94896430ba332462c38b919683cf51e42d7944883a31fdc3f7409781c6109c0e84009ae2a0022028c5a10fd5002602887fb001201461858097025e079a004c1e707ca00242008a9700a20fd45458555110e2a321fac0970012100454b85bf0616014429a8611120622541fa8a8c88030f94a5381e687cb025c00483e500122a64185809700a2573c54b85bf151a100499043e595321e945458fe12c290f3e3c6815f11e1) (ReplayFast.packedGroup 6 0x2e3e69e92f8970b39fc744853d1d392d6e29e8bb4968f2fbc6b54b459c3202bc7144aad83522ab257dc6d70dba4e8414a4af5883e32ca579c41f16492bbe18a8b6a95db2ee423d8bae8d7306a435c4aeb98ca2f8c0578c7a95d338e40978cc695cb00148b74ae3855e43ca151d061239a0a8c9204a83a2de2a0c8794ae1852e0cfa2dcc5b902e12b7e648831519412b6e3c6815f15b52b76592831516692b6e211838a95771e341da87b6877f0c741df47e395761f8a55bc5692c225d642d843058dc20c121dfc3bf2a1d21de3c683b508e1209e413887694eb0c4469b496792ce21723c4ca751745097e55b825e8cfb19f43c449958452265256bd7150bd1064e0c8819295a72984b2543b1877e0ec23cac4450f290ff601783fc92c7193c4b142ff8e360bfa1ccc5a907312b3e19b8e7280a31fe40284285805a0a12202c4fb080923c601788f09597019c60448dd8ca22372383c0492a9d1876ac487070e12187400493f4922b171c48a412d98ae04b228ac7f70a2920860d888208327064c6f543cf8b8e0f3a072c0a701c90bfe17f9332958f274426f428b8a160c0c145496791c6259a55dc41d08462d924b3c4e512cd2abe3fb94be955b10849254a99a65a5c8254bd2c724820bfc86044c189820262547c5bd2a2d259e2978966951b109c78a41b39a6a06ca545c525001108160a7820506e52a0e15e902294fb34e42ae4275842a09d2379c7ed08361bca53dc03b14b90d6e3bb835a94eb2eec5e64a7396ea0c345b04a3b972a107c5ba4459876611646b44a358cd2136a508c4272271254e86d91690aee45ca46bd16921b6214c8b948478fd61bc4a4a4843a1724a549184813a20644fc11b8f988e1711dc385480f862a0c7464047e396ee107c5b147d188463cc2379c0e31085180e1da88f48a6f0f2c0cb449384ee5b2413d44558c061e341dd86970a6e51d4249895308aa2254b2b46df98d6461a353c4eb0dbd155e29f853b1d2114d634c83888a3f1c8c8c144e7af62157a182c2f3060a1cb21d1c6810fa1061e8cf95d3030d0cf629a8cef09ce399c19e95b71c890cf61d18c630a6a33bc2738e670ff62b8456f970d2f4a0cf21d1c53519de06a42738e671a12385c17b841b2a82216c44e945d1bce147c75289010b2204dc6ad83d70745147e2ab8ea10b8214d467781a909ce399c6848e1705ee106caa081631bce2b8456f851f2b123a8c51a8e9b0e1e1c349fa95a28aaf1fe42ab85d518c5155e2ab945110123424adb8cef1d4a385c7228c6d2f8d155e73384e71a8233ba29ac3b915c22b7c21844e789ce5114752451f95c22b7cac4861d0d4e1bec74d8e811bce038c29a84b88a0704bc1dc44e798220ee205ac0b9080d01a603485a50bf2147c05a44698a764af2232c5c1189d0e263c68c3286ff0e241bf82a114e50dfe53a91d6866f0dfc19b880f29010dfe27f8337101e211c1bf80470fc64d7c103437f88ca0dfc19b90ee88cb1194409837f21d911964078a11108e119451d8a7b06fe0a6c879437f9422204c4078465108e28ec53d837f053238121bfca11066e204c4078465108e28ec53d8fed0ca2297c37986e1017a1c4c541837f14fa00b4273852d0aae15542a787372ace11ac23483af0836235c2588a870a05235e94682a12469140e6aa8d5117e6353c69484e50bfa057c28188d711320e3c3c387ea89cf0cdc409880f08ca28444238a3b14f60dfc53e802d1fda2a0c3288a5f0de61c4c3ad8a8b150e5aec2734a8b894a12cc258956725352a1e02a86792c490dfe407846510260cdc7f68a8314be1bcc3898113020a11ac234875b0c3e139c88d8651054242e4539837f094a12b4ab3928c95070cdc115824309ce5ac453ecfdf05423f3a53dc337117a29f454192af0456090c9098a7b1fd52a0e19b823d047608948068a7b245929f619b91f9238e09241188fc1234a29ee08980612ab61d6a423c847039129a692a82f5216d28464078337142229a4b68846b04d2048a534ca69294129d61c4829b237d29ce9278299251d29a619b8813101e061c5344a6d94da29cc15082ad223529ce877829b21d929b68799121053244da0c3ce7914da061c94c4a6dabde0a6c8e34a69901e119419b83d7117a0b0cb5f8e3e94c311d423b85230011297e5ad8a5f14c20a6c15a91b694c3470c15491a694bf2d6cb0282bb2ed128ee19b880f26bd09a613496e094231d2440787de86b30d649d24813901e204c3ef498f815a0a4a4bdd5d9040d204e27f86ef2ba6201614880b7038916de2ff85b68dcb24d43ef46bb8d764734920829924f11aee35d922f055a46aa35dc2a1053646ea305c7750fb9139e27392010532483a273c2ad054247fa230c6030dc9117e4bd845f08c20a744c7446188be494c159905288bf0ad415b829f209d0b0e1619146886f14f423d850088671c14a3d44298b7e182a196c3812299095e00c88bc83e7199435d405180a2186200cc1f300320cac193832d08ce10e45908433167e06a421b8b3d12e625c4233841b0baa2d1c5308b4880330cb422f81f306560c9cbb382572e1a520c0a58d4b2f5a0b4cbab8d9706e65d3400c813329fa0262196c32b064e2c1c193832b08522d241968b4b03e6204c5a6880525b2573c59e86c12efe0eec8af442986560c9c59d832d1a922c84230842907711186ba18b3f168a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x327a405c80b0fb91cf63be873c94832564a6f41e7887e079a281c3b90a0632745218a410861140e28194451b69140e28195b71b160ee4b948c0d1a12568c54a8d8096b71e34a394a178612285c50c4b2597ea35e2530cdd914c247f415491b894c30a8415d927494a7274c95092ab0e2e4ab24e9c9d30e421c6c95849d393a64a8a50cd2290e3e1c9498b4a178e3a1c9c98a497392e60aec15c902a92e7406415f90fa923f447c86b817f1f2d22b645682ad05764502456d0ef056a43ea430d01f20460ab480c4811a26a09247ce46279c3659dc3134797826e294a35cc0090a9229822a1cbed17562d6c5e443a38f2e0e8a195c8ad2b9e1572193d3df03e60dea17bc5c71b5900663fd8d0905ee11ac19385430032479416a832a88cf1ffc2334437886e21840b846058a7e2daa243c48728190a762db829d1b21006617b801908d513fe30286b92da90cae88c90ff044e459217bc2f72d7217d4b1380d7065656dc27f87dd0fbe0dc45f844ff85ee589c27f87d706e2583227fc2f72d7217d4b13832b01ae56dc3f0836b17e10bde6a484ff05ed18962fe85fb06790f1e0578bb685ef51148f286f72b461fec1eb877705ee22b41e395cf00a215744b989712b290bde684891f1706247c1ec95a30f0a298c40887fb1a120f5c2a183632ec656dc8f286f1052a1d9c17b845b075e2f2c50b8c8b1962311c3124a178f1a563caba491fab461fec68483d70a860db417b845b123e0b0c59e491fab461e14408949f03461fec1eb8d090a860d8cbb195b723ca1bc414a82f708360ee4ad88b21123e2c92408d5a30eee0f5c8f286f70ece1fec68495b7075e204445683c72b9e01442ae8a19142e5652408cb7717222e543c6881096674d0c599481197262e548d18b8c890f05342438810871314fc1c4481195564cfa33dccd11cae02bc72343c790220f6c1e383d904460bdc2a188d108b6573c1b6867a98cf59fc95f4b859b2e2e147c9824921f1311e6238b7098c3435411890de988f0c4c5e44b47968e322a619d78b0ac1007e011801e963308c47ca401f802e004400f8b18970b365c11e823b1f492c6662b8b1894a717040ae8a532c6928860f794dc8c1318242a0869b14410f961f2944293a71c5495247cb8f9614fc6e747cb98ce14e4630477b8a821a5c619437986f2274c1bb473d8fea5624a1b87ca853b1d9c6bb41e783ce36546b9425d8fee1cf204cc25b0131087e12e821e81930a74064439787760e5a1dbc3bd076d14be3bd852e908f0424423472f8ade2e121cdc2490735192e3258c4682eb05d439740cb84a2032a4a3c113020a251c06980cd1a6915f60af857c950f08dc543447d846e11f23b5c4fb0ed519d617586749b9f14c4637414f8bb2053a22cc5c108b107463fb81d09083594c420881e9b9330445ae469d8d3a2d2a6d6c3c3295136a62138d6e91e74b4465148a58aee44ea2f1c4412a7514462f285e3114a14423d3c29714e505ee0bd87a711e53686002919683a31bf40e8444f8842113a0a7c3cb02d6053c046819c8153036c1aa80a90b524d3a2e1c5c31a1924963038bb2876f05e449283b71c19367e5ec812f18a536760bf8f989b3318bcb1f4d979f3244fc12190ee97672ecc5d14d95a70a58ba1cbc78d2a710e561cb8394955b05745564d7f9f3244ec258913e9a9f24941554d07805a090c25996cd05092a2e29f8b988d7f129435f497b9a9e2a2a24bc4971791258e36b82cf0cd625ea2c1c02f12c514be2c18e951d4e14bc7564b85835a17e2545d2ed1fea12c4972477b8ef62e12534c29d20d5251e23a8477151506ee36b81ba925702b468342af9e263cbc1578eda908f0b64ab148438b52067239ed43b0fd5189e70d902286471bdc42342f58caa0bd438c82b70c4e24ac19142bd857a41ca035c06b2db901b6534884280d71a1cb57806d00d50bfe4a382fe85230a5c148451d8e7a1472289c5af0a25114e22980552d9935ae92792df20d51476340851c9acf017c7e5420d800208325b7c055192d01ae0358b6e9ac759446b14d658d125aec10e801729664ce26b1d763267126c64d88f489ab7490496282a52399355619d80d7068135468ee82a524a9353e6a792e709663fca6a7c4ad095e3fda6a5cd4b25e935367db8ff9054a3f4a6a1cd4325dd003e10d82190c5a003c1034d4ba3b20a9492847f19a4657443f885a1288d350e92782a523ad29d65a58a75174134f633293949a6b1a549a741df8d2a077a07fc0ff29825a3a065c0412dd9031e46d83a88007031c00180ca8ab7156c8024d298b3e14aa68ec6c70515344e40e8cc49a173d847ab85771ddd249e43c8926843f1a1c3e3821e94d329a417582e921910266030803d02260262677c2b122dd3316178969098f71294246439b89620e6a12bc26f04ae0d02631c6db189f0b24adc40c9814a032239bc4d30e6d2fce01696a705091cde39e8bf2898b1cdcab7439b805e193cb5696212d3102667368099098a13441cd4497892e2eda623c7152d2d23e69d988f92d59302633582d51c55030e05180c297ff00d45fcc4f52b3e032a5f9c68104d654625f8cafb05b52fb65f6853f2f412fbe0c881c8818712b427a864f01852fb65db854117492f1e3349566843f1ef410f4a75888a29d228ec51d26992eee48c937e97530a5c06d48af915e556a1a1c2970685) (ReplayFast.packedGroup 6 0x27ec20f8315264614fc48788bb00460e1c37094a480475114505919d09321bec35c89f8803b51140978b03153a2b9c29f89492d0e277a004c0150fee15ac23b85f903465c3cb8a82e1061e002423b847512de003409c85ef01f614b4295801d0df6240c4848101127e4c7c4bf8983288a15ac23a9345134226744b58195119a262a00ed44518aa56cc57b4015867e003435282e12e1e0c3c312856b08ee17e40d1971505be00543208025004618cc00e87df0dc21be4b438375025e27d450389fb134a0c541f1853f233a04ecba54375a88a282c1ba89de870f04bc4fa892f13c10cfeb87870b2e1e25bc170970f061e18942b584770bf2068cb8a82df06ea15ac23a85ef0ac60cfc4b588cd25ad0dd6b1a89030202544c19fc41b0fda1e84216430fa88a161457f42e185be181c004854b2e1e1fe42ea9619061e5c5409c82e0861f51144e389df015e2692170d445176626844b7889f13050b7e16f87fb0032190431991a085bf3524385425f978a36420dac4ad2001069620889a8830b0aec8e3417d88be0b7c02c4139801a261c00c8059061e2672070c2e1090a016602c80e1109e05f458495b715ae079c5e8812f0272304a0bed48901c104e63fa95891186524c3ee40e1834a2d4c02c8b091a222c8c0d480e102fa2d4421595b1027105f60d28059161234445918b531a1205f40da94070202240c0c241b580b20694584814b0b2e03840d2897700b22c2412f8b610b7e25d40c285e9295a0f2c4838b5f0bb2065c4698b5700e2150468641a5836a069407094cb0a064c8c4818101288a052ca0797290042068c0d6817d025e4c9c5268a4f1b0a528c29b41b5836a539c28141b580b230140d280e12646240c08095751806342409794451825069602c81b5034a26ac2188bd0834b06d40d28d1113c506d6b8789e4834b06940da955c834b052c0708059034a140c99189050d4623642fd81c9037e326c64c85b708f614ecbf0420f88f215ec2bc81370ece0724b7b87e0834b06944f181b8837f1764048952c830b03849918139a996140a073c1b10c55027633681c880b302745f48058813b016404e8d0902f9027604e813907820ebc02c80e1030a0574a03810112064c8c281873d149a293c0df85e90b1a039a0dfd44502ae4dd46d34185a88a23ca09cc185013a04e402c81bf25a2278c19f8457117250f4107433f80b24b444f285e915bd083e07085c12a2e17f402c92d1193506fe02c80e102ba501c08089032646140c1e48886830b511409c809d030a22f409c805901c217049688ca3192224bc45c943d2a2e17f464d4185917a0ef4070815d2ee224b4a038311026e040448193230a0652dc592409d813a2d4c222812f288a363a09cc139084236a209cc41b00b2027420f94091921027602c92d1192901660df8059030a027409c80e102fa239c221917b0fea1fdc19f913914e612a456f413983620fa409c80e1037e02740be81850766170456b96512932257409b841b1ad2123ca2e8adf192222d41d041a7841e4c8a04ec1bf030a0164b87809d034e2d3a04ec1bf02fa061402c80e10b8222d445c945d287a35a499181370a0607242b4809d06e9069e0be891d12ea17a45af418596a201660df8059146228bc0c284311925061609794451b0904e60f781ed081e28ca02cc0e1037e05f40c285c12646241ca2e8d69026e243c45d955d00b2278c4f285e919422474648405981c217040be9323120e51746b481390766057c42a802b121e22ec48188990202159c50f8425025e21649938da5082e069c45488a710620164a228dbb149a2b5c6c74185837e05f41d9815f01c2170428183870356070c09b818528ba241ca8b85fd2e1e28fc6974387870e140c0df817d01c217044f189e5193617f4a8b8907122251746b48137296e2abc6518d871552172c43a438787b2140a073c5871b750166447883f00a60ecc22b815f0b822474a6f80e700b201d4a4b83870f1e0d421ecc0e1037e05f41d98425091e04dc09794b7149a293c6d78aaf1b760f8c6bc41bf837e56dc07083db07b235ec8e485032646240c080934517e90f660df869307b203821edc1bf01c20f6c8e4850307b356ec99141bf87b206fc1edcc93146228bc47641bf87b206fc2e68ca3149a293c21c8612837f140c1ec84450afa04dc0df87ff07b6269c233846b08b62c8a0dfcca3149a293c21c81bf16c115f6070979512810f66adb83d90afa1a4e8e485028afb03849918903020255d46c787ff1ade10bc5a9917b126e116e22d83312b7e45921ecd5b701c236146bd85cd0a064c8c4818101268a35b20d2c1ab14fe07140e189ad1356051c661419f98a227543f040e1918a06940cf8b5d148e292c218877d193e0384405817c834b067c6dc83d9193e03840d2817c87b32d745238a4b0861067e5ae8a471496052c0e483d91b56065c0cf89471b7202bc64f41a5834a327c0578daa834b291c52588fb16b903866078a47149603845f48d8d288a17a46dc86e3113d03866c18425181e0ecc5238a451492292ca2285e91b7236dc521822301c21b8c22b40e18f1a10941d9815d116222d408088991222517435093271b4a0e2c68a8d87265220a440f857d034e0694070875f0d2600ac9a8939a9487111445e83e729be21ec45a446788ce05f21ecc3d907c205f46dc8d111b92)) (q (ReplayFast.packedGroup 6 0x60422b42758d5609d2371c02f0dc51bd637a816c8e7b065439e49d9807649fa423c047108d27564278ad682830a4400c4085ac020b6a03cc08500f211dc0e181c50282184a4e5c1ef0ec2117a4e3cbc7141a5bda4b3c4770bf1201e40394348f2b038c4b38a1485c72a1417143b797822a7c59b42ab9a9e1e541db82aa853f3bf414f829b05523cd214fcf2f053e3d721dbc3b718a526ee0fe82e2935b01bc01349ab895a12cc7eb82a11f71269e6ad89a723560aec92449a785420aa48e942b185623c4478c82b51e250ac615882ad05763cd2158cf5d05623cba4d2c4f314f5268689e914109e644ea430c153028a009a314c62910c20acc571462990c244dc15c90ee804b05140a98024869b3e547cc82251f250d2e43c888f06960d340058629050d15ee2bd840e90871674421499d8b7e1eb4b9b85e681bf037c1a989768db3146436c458ba2d6409c15c90f687a70404481885d11c64c842c58e1084eb0f4c13a409b894a026a4c7d1ed09623efa4c5d6a726312126942922f05f648323c8c791173e14fc5d047919cd22a2c73545118352108442488b10a22255a21cc43906790e3e3c88679071d261e2e08ab49307035c59d46118e6246a430847ab94a6285c3918a188dc7193c2588a868b5750043d541d583aa2f944ec84311639164609b801c83ab0754a22898318f9075658e87fb0fbe568c333944518fa308c68484352b6e310c00c88e71b821fac36a85ab130e075442d889d0b221b8c5fe498781ba038c2958c6e930704bc58e4297852e501235bc2971a55016635b80588d630a5c3584355852e0d524bfc297131d036e14b80da92ef26ec02c4975852e3952054c2970151039e14b80e6881b103402c47818f0201624b9c2972c151a5634a805883cf0a5c0f3496fac12016200fc01f00b1006600c805886f30de402c496b852e558a4b0c2972df106ee14b81ba92570a5c495495d852e5b3a4a3c2972dbd003e14b800e900b0a5c40249379ac60162262c297098914162828058840b081402c49359b620162349c69300b10c8e191805883170a5c0c54269852e09a2372c2970dc9040e14b8102925f351402c492dad020162493c29717f523ee14b96e28cff0a5c33f48f3852e3002460c297118123b614b8e2c91cf0a5cab740ab852e02aa46dc2971c55235646a8058919b0a5c5c048c5ad0e0162461c2972b4d22f64b0805883f30a5c0fc40df852e037a0b0c16100b10ffe14b83fe915b0a5c49a4875852e5f4a438c297219d21be14b959a90bf5e1c02c4859aece0162067c0cf00b1210614b959890530a5cb68480b852e5b823ffc2972dd11ee614b96708f270a5c9c2478f852e5cfa39ec2971a1d1c2e14b886e8df30a5c9b8446788ce0162378c6f100b10b6616c805885ab0b5402c41ff83fe0162166c2cd00b10b4e169805885af0b5c02c42d185a2016206cc0d900b10b3e1678058858f0b1c02c42cb85960162164c2c900b10346068805883fb07f402c4207852e081a19cc29706710cee14b833a851b0a5c146432f865e0162149c29705250b8e17180588def1bdc02c42db85b601620d0c29703410ca6194805885130a2402c46338c662b4a37ac5d52ab91b8e1eb88708d7b2be435e8cff08622f2235ec6bd288a3ae235ec0af1d4d1ae6210885f280d179662881372bfe17949ff46b782961df46d842999dfa1adc14d82991e251ade79782a11e211ac6b0c94a7118201421aac04506a907ce34381f28d5f407c15a902a8d4b006435783710d491abe00c87e10cd6081c02586a481b7044c6c480da8d4b072420c96df0cde1f82350c919124d06fe456916f21e60ac489b4009801206fa243c009090d1a56004971a81ef002407b425d80120972063c009018d077e00481de8d27002454c432380120c8a244c0090911102e004840a8cc300243c940d580120352324c0092a05190600494108c6700246be450f8012143a315c0090d290e9e00483a68a2b002428a4431801210c2096c0090259184e00495208bdf002435745e980124d5a2f0c0090bd117560048660819f0024067458580124f6a2bec00911b502c600480b08af700249d5457980121ada078c00901e115ae00486b08a070024aca41498012052227ec00927e905660048158892f0024a4a42178012085a242c00926ed11de004933e88eb00249a4446780124cb222fc0090c91009e0048026886f2364351843688b7106470044539f6a3fbc15082b905763f447c195d31fe1111622291f5054249c2222c2bb055246d221cccf9015e3ad21edc4a50d790f6634489ca875b0b4c12696de870f00b41148452857b0af48ef9045057e47f215ec387057a4bf21c3c2bb057242221bac97315050cfe258847c8657125c3dc832b0a722ed2195c7b917610c3e30c8d2906550b8637a805885bf5eec02c42dd984201620d2c27f0822495a0cac7a103d607bc2208173075904ee0f681e90bc2580402c413985ba297c02c40fbaec6016206bc0d700b1009600481ed2b85008e0b184250b6a290200ed62700b100562e0815d084a0ecc4268188801b057c1dd8840801313f417082df08ee15acb8a970f0bf2068c00a87f7001200341878625288a007402c8023025e2c0c54e8ac308222a32011d445141627d44f885bf061a107c0d2401d8c4a511406b801d141627d450389ff13e2) (ReplayFast.packedGroup 6 0x32c42585a70b5227d41b88265049a0d941d482ef069610547b58f1f1d963de47a0802f07021d7c4a88e21086a11be2ab899c882b169c2d480db0752033c2b480cb109604ac3d68f451ede3c8425883811c1d0d2e7a58ec51e763d4c7a7875f0cb24e442c142ef819e15a42d3859d01b60b541b889f504ca1f3c2d4824d06ca0ea460486e10612032c4258eb71cee3a4c75a8e25029616f42a08c77076618447a584b11d890b9e16a80cf01b615a42d385a905de0b9c7aa89f506e2099412683651efa3dec79183a91e8e1eb41c08e2485df036c2d3859d0efa1f32173c0db1812210c18486e1019e15a4065884b14c63bdc7688f7105ce31dc6398c5903aa1a5c257861085cf3d540bf8ed0853f0b5433580cb0be6169408a88470ea202ac6cd40cf9436033c16a804b13ea28ac140cc090b4e1674132824d05aa19ac06581e90ada16942d480ab0d1e192414085e9002601ba140c5a5175225ac472855d1faa3c2205dc5f50be602ea0f2c24d04ca0b542d285a705de1ee434741298b4e0b541b289f5049a09941b885f50b4a5bcc20782ef0d1e1f9c3ee40cf819e0d9450d40bb817626b2067d7db13d204a4169804703d217d42b785a50b52103c0679379015a18bc01388db00de041c4b5412b9d8a1eb47674129afb604ac77e880301b615a4065884b03ca210c1408f6d1ea23bd47a18f771d9a12c40bf812907e630e2140c2d3055204a20f2c41506ed04ae169804703d24de405689330f1e18bc46d89ac8253200c06d85690196212c2d385a91e92342c7ab8f3d1eb619bcb268415075a316c76389b107523c7425883811855036e2fa836b0385033e2fa8c4f081d032e2b4900501b6033c50d836506e20dac25281e90ada15943f08467059e0b643398efd03ca032c7a48f2d1e963d4c75d8f3b1db211bc32c875f07e6029401a84171152229c44988191296244c43c834b06a2120c3b686cf0d9a0a04094812b0aea1e342f882e705ca533a065ca1b06ca033c1b887e103d215b423381fd06d6032c2d385a9075200642b586a9053d15ae00c85a70b3a1f3c14f40cb9436033c1b887e1059e0b640f4856d08ce012c2d2859d0d0e137426b86a50296032a14fc14b0555036e06782d31455033e5158a1b009607a42d2859d0ad6036c14f87a9015a033c0848113135a1374129880a81b7286c02585a50b3a200c26e84d704c6052c06d456b943616942ce89f50ad6099460484dc8ad7286c4fa836506e207a42b686b51eae3d847978f3d08de19643af88051052276c2b582531d8e3d7c3628f1d104e280a402ca1b06d61ad47a483711ec2169c4fa93c70cd6012c0f485f30b4a167426e84d71eb626d408984c50f5a02a4774852b076d1ad62d2859d0d6a137426b81130f52145a35aca1b13ea0d941b581e90bea16942d385a90b3a20a455289db0d6a094c26c9215108e3bf4207829b1e523cdc78d88eb1dce0fcc1818dbc819f07a42b785a50b3a136426b8829019d1f2e2b483b88d63034401340cf80fa033a352c5f50be615bc03e810d0176009a2efcefd054e3b922e6c9e5054e205212ec0190b9a1b5c12e8804855b0ab415745cd8ff609740e485cd06e21f721ebc26f07ad173612e8a42855b3b5c1568ed4866f493c534928e84bb097470f833688d7136cb7b84a7093e15e2219cfbb05423f6a1ebc7c11b450cdeae9825d00320f5c20c8a6c84bb0974ad143318f962baa12ec7d704ba11aa187d3831dfa0a6c799425d8cce006405583370bbe0c3c12e8dc0861f0cdc0e185f70bea55743eb95d30cce006405586ef066225843cd949d07060c3c2738a19143d0cc63778337038606b40d785f70bbe1f5cae98667003202ac1988111022a041c06986b10d4a149c52386ef0c6e10cc2e585d72dee54bc26d443393a22b1cbaa85cd1b450cde3eb95d30cce00640558045037a0dc42c083370daa1bbc9c184330e0a16947b18efd054227e4088811524be13642978f1693f325ac50c84e71e2d0cde00c8371008a1f5cae986671b820cdc3cd89f91ec5291e2978a1e948b00840c54a438c4e006210bc765042d27964f2906094831d3c1ba4a3fa0123fdc1548fda94675f6c0e4428d851a0712239d32b08e618aa146d651035e0a3250cc52d06564cec2a14a17a2c2444c50b8a19044e20a487d43eb87d62d22518c66b145f0e0c1034a1fa24e45ac15090f6942f285c8b04a19a2c2444c1198fa6942f444c11a918c8707012c02381c8865b0e0c1964a15a3de0aec9884a0ba1ee461415d916a935b16a42d2856f1359281e6a18a0705520aec8d94a07a4d60a848f849ff9f620aa47de49fba1060a9c93549f99dfa0a8477c49f58cd6012c10349f1a48e4b0c15382a120c610648e84815a356413415c9240901b199c4734445a4e64bec15091fa880f421c97d82b923f505064618407124d02e62228d4a816f205400c94a70c3602dc3ef87510a2d02de406854b102a02e43ef8141016e1c124f2d04d054240da493c8c327420a3243bc627124e0dd20a0c6d70281065e01e8045032d1ff62b780f6801b057c22b8877116222d445c889912225174a1e838b0f6e193400646e7877a1b9a30ec7fd0c39278e1d9948c8c3b18743ee49e18df61b848ce49df8386071402288708d571b5c6e043d389ca14c421380e307a6074c25d85971479183e2fe860e8303))) (q (q (ReplayFast.packedGroup 6 0x5fe32186d304ba1b543978613061e024c50696f7019a034c4e884d90b3a5c4cbe785a12e8a1b5c8ba87d70fe6110c1e4821302ea041c86d83e51f3e254c8ab817f183d0c3e36a86d30dde190c397852f22d6190c37786d30daa1b5c397852f224e190c37786d30c661064378862f0daa1cbc297830f0362011c2fa879b035e19047d1864904462f1c31f8637053615e43eb913d14ce0eb4130837706ba0df48c1917d0aae443a2bcc57925510c3e36b830f2705192636a86d7037a5f3c187c013061d18ce32186ef0da61b5437886d70e5e287c297c52701a6150a293c52f0c66150a14bc0d70222045408386d50a4e21d412e80cd01a60cec2bc852f08d609941378259135a041c06b85e9052e1cbcbe780832e9915e608a918a828f298438582bc802f15e40a3801727d118662ce81a08be717d40d88926869705f45aa80e1069605f22f8c70d0d4d177e8e7921b04564b322e9c65d0b45173e298846d1dd51736088833885ff0bfc9e945bd8146168a2d3c725228d168e019898a8b3f0d2c16a45938b425612157c0fb02b20aba2c1cd6b13f60afc15490508aeb374c7d1456b9c62336c62589491bad03c690380f0836b06d47ff84b3260106d625781b484cf099c4ae40eba2260ad488140e981d2001c07545658c5e251a2aec55d0aca0acc153911a8acb380c89b455d98f2407a260ced31dfe0acc78142b7856e45bc8a082b320550ade15b82bf0d5d0ade89b82b720450f46ae981be82a31704548414d89da009a031c16b0ad205345078b390b9e2894b83815107a2066403184c08aaf00bc25880550d1a3a7a280c5010e421c6c8fd4501a3e21c548f94475aab611040b98474890f195427d86eb1262000a201c4970fe50ea63d083a883e7094c0f940e781ce21ba1cdd16922e23e7c8b691370736427208bc11701ae071442f85f505b600741b888d087b3106c605842c85b70b6c57d82e2822f035c0b6885f003a481c08b81e903da038420181eb03de28843eb83d888070dbc4684117803a045c16a97da87b318642d097c31cdd045e06b9403038a11dc201832902da217c3fc86190c36167c2d18117021e01bc1ec86fd0fe10f666b283d901c111ce0578b6a88df07a40f68138888b0944b5e44158da6125a04ecc7f029a283c243809c87ff1f7c36984fc87032e841c08b790f1a00641dd815f173e539c1dc85fb0ef62e5c1ff81c9017a4c8c42a8905120e01c446c891128ba361c99489010d221d9c2bb87e10dc25edc296850117310ffe5cf94e7077200641dd815f0b8e04dcae34381973e2e845458be917120e040d5844129a605cc36581dd2d1e587c6ee438197120064595878b173e2e84545898685df07f413c42e78eca119a157c1c9038658ec23b42ad8ff21f7a149c62f05250a8e6a689ff05760a847ee427387ce0aac139429fa5fa4be4975922300723ff2140cd51088909ce2e682a283cb1fec466413f896224844198b6e825b04b42c98ce308563832096c5931c7104ae153913082530ab415782b305723c4206dc4e501c614cca3740cf9ae610fc09681e708e603640e440198032035458880db0ff21fdc3fa8b1b03aa2c7c18d8b0b15c2037c58284270a2212a4067913881bf036c3fb80d500322b845858b1103aa0c6c0d580df08222c3c39e8d73087e2c343e883fe81bf035458881ab01b61fdc00c8ae11616075418d8f2f07fe48c46b9827f161d036e06a8b1100322c2c18689690bc21f743ef80db15c2104479c8187161e0d9c07340db95c24a6206ac7fb04ba1f7a00cc01916220b7c0ea923d01aa0b7c0ea89690fbe036c37886f7092d03563fa81290fc20354b9083b881ab006458880d5162a2c6c58f85bf0ece179c48286a32bf204dc0e480d901a2241c4888273161a21b4589881b160e240c0808b0b0f4225a406f816f161e009c041882301ba1104ad28b048253035458d87f5163e16fc00c8b11162a179c484893f121e22ec48286a30bfa1c4cb35923d12d21b843eb86f10dee12643968731092e2c4c37d86990fe62c1c20d8a0d0772115c1d7899d2bf204dc49640db81aa2c6c38987df0fd61b8458a966b0df61cb44a1943d0bce56cc2df83b90b0e2c7a06ac9690c0e350446887f9160a1f7c37886f7162a125c057976d163e174c3b9852d1616035458b86ff09ca1bcca3781a902c6033e587843d161902ee1e085bf08460032025c07f004d004e00980190bea0e0c0e181c52fb60a04518401380265f6c50d4013819e0b54009874f1ec6012c3e5833512c6177a025c013019e15a420c83350771004e2ce80db00260a7c30b40138b4e16a416a812b13ea09340258c0903d216942ce812903ca02ec0098ae08257036c16a89e913fa2b8206dc12b01b63c02095c2ef1812033c2b480cb109604fc095824b05ce05fc77884b10b06354c72e88bf049a0ecc48c8e2313310b9e06d8c091086033c2b480cb109617d46398c5903aa071c2a084b1053e3da2095c2ef05ce302475f85690196212c7648691019e036c2fa85a70b3a1f5c3e78ecf02560d3c75b8eb5038e150414f8fa2827f302416a813f1d960d2e132833a827f036c60482ef10860b9c37080cf061215a4065884b06963dac3eb813e869717d440181c6827f15a42d3859d0f9e3bcc7bc817f027e31dc639846f03a90bbe60482d50dc2033c06d83090ad2) (ReplayFast.packedGroup 6 0x35412743d58bb6002203cc07907aa51145d744fb8842261a1eac07925a22cb41ea8be900f218ca1eac0790c7e4b4430983d480f32fa406a863f25a2002403c812f09f614da03cc60b291618fc96880090aca33b46f28e43084e01e2305c63f25a2159420d85370c161becac486408a6f03540048565025e32ac29b831517b60f0422b88b9287a183c672460b8836182c3fa863f25a21594320cced1c8601e603c8c5f130e14fc743460b8c7e4b4400485650c1619043248315195637946e283a3130e306a324c7df0dc218fc2b2872d128650f486e944500f2317a320c53f288a3a1a305c0d50c7e4b440048565025e32ac18a860b0a7e339231fc0d52ad6555c30ec24f165a20245d7861d0c672da40048315113e2e2a30ed4630031184e1d18baf25a22cb45b485650012262403183b92646243c45d89b7168601fe1d28a39281e01fc23b460b8fbe278436843d581aa0f5203cc3a315b201e229bc9f700f10f565ed8b13025e0f5203cc14b00f214da1ead44518bd0e8e1ea87f50745176e18a8b688013035400480d5172e035466b812f288a398a004cb9701aa55740b68aa100111686a448cc88b270dc40df45858766317a2bcc2df08222a2430e8e428acb1594a228e968acb03542bc8ce90aca397a2bccbab15a210c22b2cc111755156606c86b08a2b035457044fb9992107c65544539592114c6738431174d114e06a94451d1a04bc5d343b181aa04ba0b1c1630b820eccb75433b88ce0382199c41b06650c5e3fc861485bb0c54ac9429ba28a229486c412d8e8e1d2409642739fe613ec7c2403d807a0104171414583625f5a0a0c9cb081d04b69758ffd095e4bca039c0d5022d003e06a833a80134d4c0668860800b0014688812d197a0014a31812d198227ac0dc8cbf0bf6052cb868009197611a4436853b08f624143b388fc800b035400783b1025a14bc010800507ce2024a73920704e604dc0a2807308620b744278a7914ee0c5c0a08a6a80e72f546608cbf2e9617042fd932308ca241403880730d4632ec10785d7093e13743e2851484e75574a4c801d198232fc65b831702831044a584005800a003e1d8812d0a5e0ef44d9843117a9001606a800505ba217c221842d22b1001606a852f07620c5c0a0833b000a43c4403800f03da1782007c0d5067609cc4d385cd0e96114c12189f0800b008429780131462003c0d08004828349e42238f2d02821aec518829a876303540968a6f086232e2096c0d5076204b412781cb0aae2d121d8c0d5025a237ca22812f1c51093e1278116825b511406a812d025e3832096c12d0a5e156406a812f076237fc61a8e1d0bfa5e446194559825a3044a448dfe825b0fa40e5812d0aaf035455f412d8a5e03540978e0d1502072c1f4812d0352178421a831d0aae06e446287d91c49155e06a8e0d039630d41d895d5295514be06a8b3d0ab2320c0978d31157e594406a8b3d0a5e34b42ab8559190604bc6988d271a36035c2888d250fea1ada2accb3d142610c22abc0d5167a284c2ab8d31025e10c4641455794261872297c52f1a82320a297c0d51a4e2cf44048c111a61145eb11864a87ff160c3ab817c802f172c00b43a38ee21f74ac485db07460ffa28ac7c10fb9143e06a8442888b1cac4774185830e11140c28cef23bd06160c297c8888b4a640c292b2800b001450b43e58aca25fa1d6d68d0fc10a6e1d682a905364a0a0c2c2b503090f3693782a721090eb691782b524910e869769269054247ba05dc78d01750dde1bb9265054247aa1bbc2bb055246c21aac0a90109093e3fc824f00a1085e3b0835d0f060d8c10b434388361024216421583d60854287420d8cf24db440e820d2abd02de00981ba810702dc1568d4113aa07444ea8d410e72020c09d8514866310fc0ef404b826a012a187c0d512490b863a0961e85332d2c18a8b3a80034f4c43f883d0146142c06080011215066e0b2819a852f202c1664269912240142c993ac84bb0bc49c58321000e344c445425180821114128862d040d093e3ee94c3101a0ab2109d5d3055907e60af83150742108ca5d41bda9960ee20bfc66908be3704248874d0c1502a614c835481074f64170806f0fee07443ee87390e12143c0f48a6c80df1bc4023825d0dde2b8436b86f10a2e011e36b86f1002204545368643008e06b430980110212044c08a80d3037a06c40d781ab04ba1b4c36b863f0832271c03786d30dde02a4250808281531b4c3778d39010701442ac406f93a2020c1ae842d088602a403785af0fe502a6127825306ee111c1e687d715d2319c8ba4047a70600440238109022a070c37886d30dae1bbc2d282991a72032c1b888d10ab1011e0e1801104ba1bc436b86ef06aa011c4ba8298808f16943698847019629f2008d5530de2190c0bf8047086206ac4b080a9002216120bfc30f141a5bdc36a825d0e5e1b4cab886f10dae1bbc321862f145e05fc06980cd0c26274403e8a652a5e5eda0bfc32b06860dfa023c6d50da60c3cab886f10dae1bbc321817f12c20cac63a8a1f008e11da0bfc30f2e8a2834b7b86d504ba1cbc36995710de21b5c37786430dc2034c066809313a25edc9e684d914c61674be7817f04261a440fc8a6d04d20a5c14d891e852f43646ce913484271b4c401829704de289a0fcc33103aa2bac6cf81f90c21)) (q (ReplayFast.packedGroup 6 0x37e3668069063604bc00c8bcb17d22e542088aad166e534c37d80df177101a65e5812f003204d459b8069172a2dd40de843b170d06f636683e3177101a609a8b3703562f2c09780190d9a0fa40348b872e8214c2034c713026a2cdc0d586cd179605cc3d094d30882246c37d80dd0eda2dd451d8069037a240c487888511760c1c1d58456837b16349918009275a0ee209ac12f00322f2c0de8b870e261b3409a8b95087a1db45ba840d142104d609a86cc837b04bc00c86cd17960ecc212848f026e52645ca8135977214fc27d412f8e261b345e585eb1206241448781010d4622ec0de812f170e344459b8425026a537c5a64135970e267c3669441172a2ee43b68457075e5d0c0a58135154607f41dc8559053a138400441bd979617ac48788bb0d9a06f41609489172906f6366841b2a762cdc2138b74825f1c4c2f18b370eda04bc5f48b94825f06a4366842117962ee429f860f0bfa4ae44818905120e255c08086a311a60b04a03858f037a2ee45e586cd08ae0ebc3b2812f00122bb425a829d096e092c0fe8b4c825f052c09781c28bd7183c5dc453187724c8c48788bb123a2dd21a3c653068e1ba2286c2230ec20c4c3c444ef89de5c4a071c8950a62038ca118e110bd6143213fc41104fe0c349184415855a234433387f92eda10543f747b990122f323dac139022203822e6c7590f2605f206ac0d50b990d0e06a8342869703541a5459f81aa167a2b5c0d50ad50f6606a83d8870303541c042ab81aa0aaa3c8c0d50f211eb606a897486f303541bc41d181aa07423c5c0d51aa91e2606a8a74885b035421646fd81aa1bf23bdc0d529f11dce06a8a288edb03543c4476181aa34da18cc0d50631015e06a80568e7b0354738472b81aa2612384c0d514ad1bfe06a89f28deb0354560433981aa0ce21a0c0d506811bce06a89bc8ddf035473246eb81aa3362372c0d51cd11b3e06a8aa68d9b03545d146bb81aa2de235cc0d517111ad606a8b988d63035459546af81aa2d02354c0d517411a9e06a8cda8d4b03545cd468f81aa38ca339c0d51899192606a8e068c83035473b463f81aa321a319c0d51a8d18a606a8c488c3b0354629461381aa30a2301c0d51c7117b606a8e2e8b43035461b458581aa38d22bcc0d51b85159606a8dd48a6f035468f44e381aa376a25dc0d51b7d12e606a8b668927035460c444381aa338a211c0d519bd0f9e06a8ce087ab035465c43a381aa33721c7c0d5198d0dee06a8ca885df03545ec424f81aa0f9a104c0d51c19081606a8e7c8373035473d412b825640ba0c3c747030d0696ae9862881230244004414f83fa0f241bd414589b60022097c14b0ee2138423b814f028a081207ad193231612b48c04095812a002204bc42701c614e438084b903a6025c25d85970bda28f2078d5710011037e29f975d2352183a03ccb8f0e9a25ea011c3c115b5007606a8dde8013007403c950b0012007403c87f705be178437281a514b50076011801d19d62b5421880de803b0354011807901e239040d480090842072c07a880928c623443fc82ad1d3207543b3801b07824cdc322815d013e01c442d8911113a007421a878d072e1ed41c58209071e08dc6ab849306121ae420883f309c607f41658443235d0076011807901e2390400480f528c6075421081a910123a6432281370ff20ab4368801d1759045e1e482ee803b5864460801c81eb008c07881cb00f203d40ea81171d320e8c2ab411781e2008c1d88bac81eb00242b2802301e201e4720809f0202240c99194e71d2103c607880090fee0b7c208917481e303c403c8b8a81e3035403c87f7001204bc2bc917481bf008c5d6407993aa035403c802319d62eb409794451d3101e621f8c5701e2008c4ea8bac804703d45b48009022e008c2b281b901ea0f8c5d2402381aa06e40048117076605e412780df01ea0f5401180791012108c20d843f195633b43c685c70c0611c40fc88b50ece0d14a2e87c906f1108e40481b90012045c1d9842301be008c9f583450dea32ac67684538f1a07e208bc0f5022e037c21f953b1625045e0118b2d01eb093c42f80df81aa093c06f81b9001203d461c8453022e371471d83e30ac9114e06f8b8a81eb008c06f8cc928c629fc5e185651b8a38f406e85b51c76179c48188951566114c07a8b8a8847037c4278a88849f093c688802301be1682127d44500120c6c0dc8023049e14dc5ed8ced0b8e1e342c288d10ece32ac21184708b0b15940118ced001206e418d80bb195514de004831b01be06e40f38e43187235042b280bb1b89093e00483b50b09037e29b80df1a82159206fc24f07aa51140048537049e06e420e8d1101bd182e4f190dc81bf002406f8baf076617042edc78d001914de12780231659093e1f4824f0a6e159406a861c8a6f0354011824f00f20fa42ab8ced001206e420e87131956110c18a80bb17b6052c462970d2ea210446aa928a849f06e40048431158a296c6a0856507c634444e141b980f2008c65d8a7108622dea011c0d500f2008c5bd812f288a3852011c009049e12a429b944518be2ebc56c81b91d26008ca718d588a6f0024127842502c60c545b48537049e00241d98425091e04dc0b1831b039601e406b8c510aad14de004824f084a058c18a84a91bc9093e2b28809049e2ebc0578ba4849f) (q (ReplayFast.packedGroup 6 0x1af4238845703f21d9c45a834528ba1f241bc4257886a2df45c1853f0269077e0d584411236534c07b856f0d9506ce13f827d035651140348179042a065c3fb83810782021409c87d70366077c20d825706aa03ec1364257a89e0ee4b7b825684db09f413f8085032a0394022848884af4394a0d81c083bf08540cb87d7032a09f40d58179288a01a43fb83810baa513c1dc96f721d2342c3f181730d96534a0d9c27f010a04e4037819501ca09f40d58179288a01a410a81970fee0e040a0841101a2036437b81b304ae1ff40ef421396e2114c5c1419584fa05e4a228069042a065c3fb8381032a084a12bc62b092e1b2c3f941b384fe02140bc944500d208540cb87f70702050420880d901a2039413e844104261222072c27f04fa06ac10a81970fee0504195855f01ca021409c837f0de22e7477e8f591bba0fcc22087691e7d039610a81970fee157c195827f04fa06ac0e5944500d205e41c083c10a2a0d0411181b3249e475c960825704da09549768ff5243e0a1433c80e510c6431435092f11eb25cd20d9c215032e1fdc184855f065609fc13e81ab288a01a40bc83810782050418381b30fce110415881350d7a2ed45c18bbd0e025d0493683b907e60fe41fd84611136008a158d44500d205e410a81970fee0e041e085c716c6176c5b841b383660ac2183c215032e1fdc2af832b04fe05e4a2280690702171c0a0841f07de0fc41f68b6b16e22db479288f685630d04111851523c24b2c92d825704da09541f993031f46489495d86510cf21d8c1ae837d132909fe13e81ab0dba17e413f8307115a0ac2183c27f04fa06ac36e85f903da51140348179042a065c3fb838107820c1c3f082e301a203640e1848906de0cac2af8f4c860f09f40d586dd0bf215b42d487d5042a065c3fb8179288a1f5c37893d926b60a540e4891b03ba0284bda87e72b1a2864273824f1ed23c5c76f82230ba509fe13e81ab0dba1f541dc944500d205e410a81970fee0e041e0851505920b2c0e487e1026e1d9c4a08bb50bfe579449e427d82f251140348215032e1fdc1c08141166609f459a8df5176d09f60a08215032e1fdc0bc944500d20e0413e8b2f15de227a13ec215288a01a40cb8b3302f21fdc1c081410a7e13ec5798215288a01a40cb8b3302f2183c48788bb0fee0e040a0853f09f60f0456e8456842b511403486071a82006c4b680af1319065e8ba944500d205e40cb83c102821f743ef916506c60dbc8aa81c907e64f648984213932e25f44cd897907c626320cbd44500d21cac2f0838082830504a228068828326043d2801b172217845c98141264616340de83b88283242449f890f117626042f08b930d72065c00c83c102822ca44e28b64828326043d2801b172217845c98b8d0a7e05045bb819700321ae41e081ab088205cc48d94d329e20b8437d86cb18ba3d341e48b3e828326042f08b930d72065c00c87a500362e441e0878d2aa2002450683b92646243c45d81408037006c20a4197a88a01a4a318b9104262ddc2f18b290296070c0d181c90d721e842df89810bde01fca5683cb04fa2e4c59f85d9032e5ecc19983be84271ae4a318b91288a01a42548d11165106f6506800882f7159c2e08601096212ac25985ab02f60f7a0a0c91d16c904d6a4690dc825f126c0044117895235d421a40ff964e2cd45978699071103e65908b3d09522d2206fc5d10011006e6a0830f003635040418add003601a43038083078e181c18a84728037234415686670dc21d9c6a087f90836518c00c808300d2037c37d801b0d521ac425c815d01f21ae407f86a512aa140c00487750d6a1a5c1dc853d088a16da07fc1a901061aa4a3386b481f3350435888d1055a199c3b3806928c600642e380832aae1aec1dd888d077203e4473813481f305742f240df8fd6348c37e8779092d006ea3180191a82020c20d80df166a05745b987f90fd2006c2e889550c2a2efc5db852d2b91006e15686d30106106c06f8b731a822cd4a31801900d20f043fc88d10012006c07c8b930a1e4cdc227845100e210445a58215022d03e600486fb28c600646a08083166a057446882ad0cce171caab84350f1a03e407f8bbe81f303e44df40dfa8c6006403483c10b8e033e15686e111a21d9c3fc847108ae1e1c45a88b70fd6244449f86fb0f621cb434b852d016b345c00440698d9a267c03480830f72518c00c80b5019e2e5406f8441166e2dd40ae940710ba238c46887f90eca1e0c368850317825e9c5dc40df80d2267c20a40cf97d202d603494630032020c4cf86cd170e0ecc06f812f03621db4067841511a20ab43fc86f70de20c8c24b813518a20da42079603016a03fe1ad8502816b03fc1db8ee7016904d615687f906461bc437b88d10362034410982d72bae05041b1870f1e5a13ba097c12f00d2267c2878414825f350403440df80d2518c00c86cd0766020c3dc831b01be2e54208844f166e05b45ba851511f609fa06fc06901061fe435b406981be01a416f8bcc81bf1b343d386cd01be28ec5e586cd026a00642e0812f135217f45dc413581be2e5409a8d11166d04d65e586cd0a222dd2097c6cd08222e5406fc06913aa2f32034cbcb0d9a04bc00c80df170e01a45ca97430a6101a609780df00321b345c383b300d20c6c5e5841108b252c409b94e50771) (ReplayFast.packedGroup 6 0x4a4197833502ce1d5c08a87510aaa0af400486f9171d059e19a832f02521c4c03486f9028e4be47fe922325e6477c25981658ca200b45434147866a0cbc03486f901ca29020a0cfc91ff63fd468e8f9082531d548ba411f9f3e3e5c4658fa51f563e9c3648723068d046608f8018818f143c3bd80c681f3048c00c406585c64d6c042400582760724b2881c502da03e408c838306e20d9423b87e1059e0dac0a0810900ce01941d4850f06860064094800482830064b2881c902320d940e2813b070611dc030837101f21f841b5805f07520b3c0b680050a1e0d0c094d159065a442a08cc1c501f217d4b2882da8213046400c407380e6006207cc1b1035e07244b9838313ea081c149817c81cb03e406b8109025a04a40f683d1022645ac06b80cd01a6106410386f922de19bc8b480e511c213cc004833d00fa21844a9412d88b629b2084c0f901ae0424536841915c9042607c812902124d84096410983da035c06680d30dae4f6478181410e9a0424997971302fe1b641cd414180d211ac5e3412d837e035a094c0d7101629b40df87470cbe1aaa08bc73b1a7903fe92683fd216d03e606680d70f163c0c3a781a115c903de06b80471b81004633480d700223702072d16b22d212b48b64079825a01e2054c5f3038501fe7fd92e909624bda036cfc9243a12c4910406989b625ec004401f8862190c0f486350356035c00f846f030a1fdc43a401f83ce075c08a81070b5216b40ed8b9d159e14a447387e7028d006e00d83390df240a408a811109b6002400f8069095e45fa034c01b067240a408a9182803f006c19c902902223e9200dc2d320510066036884f0032202400d401980da01fcb28801f0fc20b4428280e500d206c40e1840f06c252241c0806d00fe007c0548069166659443f082d12f7e106c16b85050362070c09b80190782123c56e913481cb007c42840a980fe01b4b28801f0fc20b446b9401f8efa01a40369743077206c4a078767038604dc00f8941166501fe03681b113be01fc03681b103860da4207407f80da06c40e19651008a1f743f0807f0e9e21c40548365081d01fe3f0806d2ca201bc0d881c3008a3704438866b0a2a02a202dc4b1001100ae04281290375008e991890511b2364409b807e803f0064036801f001227541c080e50782171c036843b2e86008c1dc85990b2a1e349918855086a241c0bd85411222234caed84b50aee5532011c06d2e860ee42b383c10b8e18042fd93231206241448388d9122251743db891502f6119409b807f16f9007e00c806d13aa0e0421d80e500da06dc1a2843f13aa129442781b100560ee40119323086a2df44818359112a079c5b1892f003e0cc406e80f715662dfa015d74300d9008e0af878d0c020f042e383b90c4a159c99188550b36240c483802b11320f3c4888023071a016c55d8917046e1a32072c3c100da06dc1a289d50d7a10ec109407f8a7621b423d8767033d01b60368019029634440728215288a01a40a081c90bde2ccc03f80ff0bb203e4a56872b12da045c4b8407f80da00640a581c30bea07241d2882100fe1e6c0f7897681ff00240368019029607242f7944500d21b0407f977f0d3903fe10a806d0032052c0e485ef0ac6150c8c140f983862aac1fa847681cb01b400c8165029605ac072974d07ba0ebca65821502ce16bc39e944500d20504599862502d203e408b80fe82d301b400c94cb042a511403481670b5e05ac39e8b330c4a05940a580e52e9a0f741d786a90d761e4429a86ae81cb01b400c81e90706032e0b48477074e0712036c2150282065c3fb827d035603940f481730382032c03685f9070618ac276832b0abe06ca0e0c0e5042a065c3fb92150f5228ca036c17301ca09f40d58215032e1fdc0bc94450282032c2fc806d065613ac0e0824f032a2704100879b075907060bc944500d208540cb87f7070205cc03687e303ba07040f9860516e507ce072944500d205e410a81970fee0e040f9830d03f907ce0b9944500d205e410a81970fee0e041e080bb04ad070603681dd02f251140348215032e1fdc1c0817304fa0cac3f18543093606ac0a080e5019617e4275852d07821af40e08b7103e607e4131826909b507e60ee8215032e1fdc072944500d205e41c083c113824d2a0f9c26504a649ec3f3884883bb05e4a228069042a065c3fb838102e61f8c07283c106820fac28682b104ae082c05d920d03e607e2036c27d0356050410a81970fee03940b980cb0bf25114034817907020f040d985630abe146c28c81dd0fc61f942618abd077201b4208819503fa07e409a850d053107e610a81970fee0d040b9944500d21af45b88b8326e62d22036d41b16e201b454b8261068106ce0a08215032e1fdc072817301965114034817907020f040d992c1049e065410082610f360cda0d9c17301ca51140348179042a065c3fb83810782050420881b3032a4ad41b281c905b2077e1b387e0836710441f99245032b07f412740cb81963bf43b485430ac63cfc1f98f5882e7039413e81ab042a065c3fb8141088205cc48d94d30d965a3c17080cb0a863772072c27d035608540cb87f704fe03940ca81b30a2a07e4220817329a6077c365870f01b215b419d41f982f251140348215032e1fdc1c081b30a2a0c241e085c70fc60ac412b878d0176))))) (q (q (q (ReplayFast.packedGroup 6 0x1de009801700ea03dc313401380ea005c3358dc10daa21d408180ab008e299c604801311220024296801f2e260f640da86fd0ff21cbc1c1852680eb005c023800900fe01dc4488079017201d408887b28173202c1a586c080ef002407087b500560a8c25784b3017201dc1bb407984ca098c03ac02b00ea28fc03c84af0552498a03fc07f0042033600981a080ff011c00483750222041c0568c6300561f84336807f002e1f7c3df8196808f14b400c801702ce044406680470365033600c81670a5a04440a380d3141a05a4ba78b59022203340f685e9093e186426c4169941a35c426d41479006051c26d4167803214b40b48167002e283480281ab09b505a600c816702d2071c0db80e1118600640b3816902f6071a0dbc019002e14b40d986d502f506ce6e088ed146905ee2968705141a054c2fc85a52ea905ae29c85330dc905a62fa81b110ed059e00b808900fa00840e29651035a11dc3ff81e910ea03820b2c339002e003a0a0d0791f12420402dc4db00b504fe2a28008825322844158397045e207a07fd03f2026078c81840c9806a13d406440fdaba604b2072c5d90011035622189490c3902f612d89ec80a746148c387192279006e8c585a7232d005e029801b002e1d3c519401b865e005c5208052802f014c3ab87550e861d3c1978335020e039400d80bd03da4ef4627862f002d02f6029874f065e0cd43a187550eae041c072801b0df22d6200dc0d5017a136c00480fd00fe4d8403a801a81fb035426d8009017a02dc9b0801b011737e4154808a816f136c0048a1501160aec2ba408b93224c2203fc07f096612b47dc82bb200501fe03c82bb23d247dc7dd83fd215d01e680484af261501d625984ad20060aa47eb401781a606c4ab38491002e070a036cf87057e400a034d67b22e9014e00f87df13aa1ce40e8401f803e05b2025c08b00950116430848480734a6c25892a0805f44dc7cf824922d900ae03c802b005e00e44018069022a14540158039005e01e44018069022a059c19c4039805600bc01c8c63008a1cfc572865f11cd0116015802f007201e403481150e8a145201cc039005600bc03c807500d2045419c805304aa313c47d863710e22584022822106a60dca01cc02b005e01e403a8069022a03f428a802b005e01e403481150672088c01c806d053d01d601580750252145203ac02b005e041c08a805300fe088c12c95d322de01d40a08ffb0e2e3fd203ac053005600bc08a807f189e1b14ae9916f04b2088c083807922e201d497290c3243a1c5c145407f81ca45d203ad16f020e04548b583fd2139014e0298039005601d428a807900d2197c01c80f7005d01d60298039005e1eb40154053a1e600bc015916f05020a9492b8053022a0792029d16f054a00ac03c802f0546495c034924f0eaa03fc0838514805f00bc0298f03037500be811802f1c35014e0178374807301e4029802a805f01e40158039005e014e3a8874b00d100be01c807900560594017806904ca28c2017c52d00560c240f880390dc2014c162888312763e7c0d9904700aa01e4834802f021e405c05b906d02f612c411b8075105a2464b4a872c80a700ac7cf81b30072014c2cf8079005601a43358515021e430c86390b52c06131419f90b705f64322029cf9f007219ac0d9807900a604fc034807f098a44240b4830305f249520b4c47d119d01fe03c807e827f00e405bc59f0055014e01c80b7005500e67cf81b300f206dc015916f00d204fc8ba807f007241a490e92e70a2a08dc02a8029021e11f428b90c306024ba43f392dc807314540878039080a232441a8053218e42d411b8b6e80a7101446488351a0a088c0074039805e405c836904700a608dc01c8517060241c43f39066827f01e40db806900561d143ab916f03663e7c0b5816925d64be4839922325fe04fc32541b7805604a40d5802a836700ac9bc8ae50056093403c800f10821d4403441ab84ca003a0b3c24d02cd01e603c8049009a072203cc07929ce039e603849080f3039c03c97d082cb145401540e780f25ed40e440798cd200ac03c81b30ea21d2c2534079978e19a4015849f093a12fc25e81b30e9e059410e8335003100ae01580e7138e01e20c2c4dd001101e6073802b003201e407b866b2ba629b203cc01901ce00ac03c80090aaa128c50e81ab2c0e01a4b638184836701bc6e041ab80d2581c40540e79e0638040df80a90be60d9407341979b320a42015c2b7005615720b9c891028f2834802402b828e4854015414782e600640a381970aaa00240c2889100f1065e08e87930eb5051e0b980190e9a051a0bfc65f1b8105ce32f86d7003223cc08e87491b81048e4aa800881fb07943d689610ea21d145c7922325fe29840048303015a151c07e90cc80db048c03680190eae155407282771122002403fcf9f22da12c48b4406d82461d348b787410eae0b8c0b980190e261554448800900da01fc0bf8fdf1f0a3fcc139803504b905fe02a817f25221b8c946417f85e22eec662417ba0d21b8c836417382461d343ab82b6828f047447985cc8247051c00c812301ca09ec13b855b00d1051e0a3801882cb059400492f91ffa12cc979416ba5f23ff411b922282cb1294034871300320cbc19a86f925f2477c7fe81652445059e0b3801882d312944488b8e82cf) (ReplayFast.packedGroup 6 0x349918941120624243b385ed020224fc3f0853f0af2544c18281cc80ef200403b80b4828f051c010800883e3035c0e44167815e17b2021c04302cd01e606f8078812f011c04b418987961dc204bc1c70312025c3038c3b015e202462240978b4201640f88c3d003e2f5c04b8c1683e7024c08441f19876016429f800f03e204bc00f8bd701ae04742d08c17084e500c635852283e3539c02c8c3b08d2241461f8af10b561d9c3f086e1086d062600f8bd682a3011c0c48151003e0df42ab418980b2007c0c4415180b212a40a88c4483d30c2400241c7832e00320ccc0e5012206620d3c5b5034d06265eb8151832e005202cc01f02a2016433d4151831234ec2c2804718820ef400f8cd10b0e393c2dd800f01ae00140e48017026e05440064189803e19ea0b1c00f01ad0546a63945d116a27146e64059900e003c549858500b207f462080bb1bf6035c0ee82e304ea0702073c12f0a5101e603c86168177003400a80bb001e035c21283b302be07240e2813703463b74aff93690b8a0c24002809301f201e46e640bb803e00541d9800d19a2003c40480d719aa072409b8ccb01764d9430b8ccf0c76037a05dc80919aa079403c8ccd08aa1bec0284015801a003c06b80150b820ecc0af80bb01ce10942478959138a04dc0e381a32b62372a073c01f0766333c991890f117623d465340bb801a007c00a83b30176332c2e0815f0bce14fc4838151026e52dc66a878d2aa202e455440bb801a003c06b80150b820ecc21284a9091e04dc0e381a3264e040448185e70b0e392a00ac00f01ae170420e800d0766057c05d801508ba062418a945d1056241c4af90dd0e4e361c00f9445196902ee0068071083a003c00f80bb02c613ec184831d062a14b429f802b12de07f469040bba88a039c305853f195a02ec67940e7a88a17041848315101e32d40fe80e70bce32b2073c903120e22644888397092a26e2063c39f01ce031c13c400d803e003208dc12f0a49006608d80188243048400c411d823a0062044c0890031024e049801880fb01f400c40918122006206bc0d70031079e2a7801883cb153400c4107820e0062086c10d0031044608880188227044c00c4087810e00620eec329003101ee03d8018820b041400c40f381e60062076c0ed0031042e0858018803f007c00c4017802e00620edc5fd0b9d075e0f5847480db01b47f9412b825645d20b1c42502c50756631893683a323a422141c1801e0b9a096c12d0ab906ee115820c80b3003c02c41b7801e1a520dac00f064506ce007892c83570f9416641a1801e119a07dc00f01f5065e00782de8317003c378417b801e1bda0b4c4a50bb9059e252848a82c31294360400989be00220a3c4d70011050626c800882531324004411d8a920022044c0890011045635980088127024c004410f8d5a0022081c4c7001103de26a800881cf133c00440d3899a0022066c4d30011031e268800880fb01f4004408181020022046c08d001102e62e58008816f127c00440ab893a0022037c5d70011004e2b8820e801b004c006806f288a0812045c5910031004e045800d001e1fd43fc86bd008e07540ae801900de3aac2fe978f12060404a038e59117a04dc6198be90025022e3ee87770f061df404580730d79022e006806f16023aac04785031be20f4c758400d801a539c67d400d811610d405b85571a061e341f383b519a6107403986bd0b6a003c02381d5264600340af8903120e243c184812910aa2264488887b191a01c41cb8d87032a1252045c00f140a511468183e7016e022c03986bd008e075499183c1121e22ec22b80ab0bd20062039c00f00e502de05b88df003102dea228d0317d210d4ba18cfb001e1af42fd86bd008e07542cd8137117a0062055ccb307ce0c4400c81611919023e00783230fbd022e57a8cd280ff003c34940798012154c00c40778aa2002203ac08f003101be1d88018808f003c01cc8c5003100ae08e80188043010c0078021091a1e0430640218042010c50680e68043288c5068e26802710d40ea83b307760812007c00f0031004626d80090022004c01c8fe4802712b42598fe28023136c00492a11fce12bc94e400f801e004470080a900221f840078592802300440078a4514d90046008841903d201bc2f089c08023003c15b800f0aba13040dd400f802201d431380750022004c00783390a2a07241318371005600843a787510799008603a801100260ffc3ed400f802e003c1308887002e003c126826104c6099400f81e900ea00440099005008e043c01081c52ca207241c1837106ca11dc10187e1018e144c47387f2808f136c023800880eb0a34008c077022a00440568075019a004c5054077802202b403a87df00ee00ac0098ba90f52012403c80b70eaa145203cc07503ca1f7a03bc111125501d600880ad0315004600980790032005c088807500de23b407b80110cd6022a03ac019022201e40098a0700ea01fc03b408b80560e8426d80091bf20a842ba407f828e0024448808b005501e603c87510f5901e63d687570fbd01de934931105524bb203ac5831006281a023c02b008e05041538df8808f4bb484082a724d1004e00c8075148a004c03a8047001201dc32f866900f204443134079805601e403f84af23d20a84931407f886600aa03cc9ab0055)) (q (ReplayFast.packedGroup 6 0x43ea05ec0a9298a43c2056c067007b00c4161403780ce00c41618067015200c4883802f04461f1401b86c3221d00de0178067015200c488387c52206088c01b8747240a003438f9114806f00bc03380a90062441c3e290eb1df6440c0f6806104460b8c01e9113015a1c94006873b222a1b1c01b824f0afa57dc6ae89a5221900de77d8191031e4354afb80371aba2974279910c815300c40549103047243aa054c22d044e43ba053c22d1e01026e01884e8813300c401787c309d1017e01782230136017c6b395f70d7e1e643dd850680ef050c0cd401b822a1f1400d800c80df0104037818f00be026a037c0410cca57dc35f87bd07c2359c04d4067805e088c14b8004806300bc033802f0d0e088c9c6802f021200c41118665128e035a033c68704465aca030c02f037e1b5c0c3817e8063088c002803101fa06fa018c22301ae0012017c22300ee00c40178b8500de1a7c033803d00c207ac09c82e3015a009c2b7969f0131019e033802f170a00c4037869f00ee02f4017803100de1a7c067808280df08c411290f880cf019c16880da80cf0694017c07704460534037802f083219ac033812d0cfe099c084406784460b3c04183931596029c033402f80de053403b8223015200bc20086890c3e5a1404182cd2d660422017c0a900de053403b802f01b60b3405e808281b7088c002402f815201bc0a6803100ee088c01780eb02fa0424b5b938d01b618dc21d8c2c81d70b341b6811f049246348c8915102a244a2054c07704460dac054812c80df0534018807700de048409382b501d608c48c6412780ee00c40a6812106da04f4037822306d631840938231220a444c391815122020b34002415187e61b241a34127a31a44448a88005059a44a417283f314aa2432090c12106da04f40378223083219ac1b5826718c20b3c0938231205244a48a880a505ca0fcc52c4127a20a406c880875f024e02941f983512d4a225a0a6c35f00ed04f688b823123210486090824916310486888822f1f4901be884823122d900c603b913f00de204c881822b21de0db48a282230242053420c901f06d60d7c86c91332c62049c0188e51112e209409e857114460a6a0a6c223045643bc090911b025a0db48a2864d226e4504364835f226658c43af8347082e1a64a2b406f9dfe01dc11180cf00de0e4c0418121170a0184b4f8099034a0b44002409985c6026404b4121a6c2001206dd6852cb2100404b81e7001901be067913700ee088cb5896bb2d6e2e14084914300de10649b0836d22821004b1891450d8e0d1a067c07704460e441af96b1170901be3e982510df235fc0c2806f01ca093a03bc223184e01dc05dc419000901de03b913f226a092c7cc8223046a440c030969f012e02d6089800480ef309c1118077016a02ec15a824704621c8c408910700c25a7c04b916302261b1c81084cb090e456a05dc077016a309c8af844d048a08b47d2911100c208743448097231e043408990a32052132c17a917e816b4584123918c814f07ac16c810900c201042bd40978f5602d203bd157048e45b2033d6b700ce016403b909d07e6425203bc0672d7604b402c9631012e232c0848245049208ec09080a7225243b477e8077223d029e1f980a722ae3c0c8b6917121e628b4343821f0e0e19941b5836d10fa1afc40c88d6812f0164b5f8097069245b204bc059048e08f404b911f07e6455a04bd6bf2d7604b402c809701760fcc781917101320bfc8b540bba1da3bf4896841901321c7405ac7590019025e096817d012e44b438e800d1c12046204bc05907e6029c33a917081070e14204805880ef1a1c10f866506d60e6412786bf0331019e03b911d226601641c2806721320ba409680832d66086c7cd81090726452412289828107029c344868722a619d48a84067a296019cb42938d22a61a1c10c82eb22a20e4c8a4844d048e14da03bc00503564f640df80d680b3511404b80b500b202ec05a808300b301dc067809701b6016402b8df680b302d404b80cf01b60f0403b8059001e035c0e48137186617f46fb40cf816a033c04180770299033e03b80cf029b007c65b40cf819e02d206dc0b500ee37fc06780b500ee37fc041c08302a1033e05d809680ef025c3d0801f019e2a6c7258cd502ba374403b801f019e335405a8dd1084e036c09b809702ba392c54d80592f1e213424785c107a6240c4828183077a393408086a300e234fc0e9816f02ae054c06e8e5302e204bc08e8175029a149206dc0cf1ba2025c00f80cf19aa05747258a9b0f42059c02c807780ee00343fc82ad0da2062c06d8e4d0e1e102a03bc01f019e335405a8427012e392c2a580770f2a39320b3c01f019e335405a8427012e057472585fd2c6a240c08081cf0346070a067c1c7012e02d41e085c702ce181c9f3841b032e02bc06783151b8d065e0b393e7083602d404b83c10b8e007c6538315019d059e04b80b50b8e016400f8167199611fc484893f120e5174488853f13de003c1e087a1194e0c5409a841b07b21bec8ce8c5d0dc232143f0876710461e740ed8137199a070c38681af035a11dc14a855903fe03820b3c097016a016400783c101ae025c0ae81c9038a04dc0d18c331dba17f46e340b5801e035c301801f071e059c0e281c9034604dc05a94e70d1d02d604b815d032e) (q (ReplayFast.packedGroup 6 0x409c02f90a100de4f44323910f10d203bc4559187082e0fb4635409980ee485c7d18663007a010450f90f722d6006c0428647006e0124b7b886918f615c4455894d021e462c3eb8417231200bc32d876f03de1d740d04077807a010450f90f72306194403b801b0272021401b96f70cd2012463d81f510d22534010965f013101de020803d00ee038404dc6692fa257f40e44099a31602e42b8804121ee460c328818b0fae051c8c480ab0ede1d7422f409785f6443a03bc017007a010450f82d7230a00348c18715230e31ac01e912722d6019e20d83ed2f7e0162020c00f00820b4c01e916b03920d94017805baca20162029d1831f46016c8be4041806e003c0fe403d82c6409c020803d21ee162c02982cb003644f408c80f912de00dc1f4967910d222ac03391830e3a461c1f4916b276231aa033d16b04e24e1c8ae4053808200f487b8163204e461417180531f46017c850806f0f4621ac41e88691156010401e8163204e162c033800280df08a4121910f27a2460a033c163008200f42c582e303ba014c7d1805f2142461487b916b08c60724026841707d230b4317863718f64e34030c387221d017e06e801880a7010401e816305c6461481390f70066162c08590a101465a9c020803d21ee195c0b190270066162c0fd403d82c6003c16382cf227a03e48c2803704d600f2020c00d0082005c89e40418082058c184800f006e07f4184800d05c61cd48c5404182c60c2407c801b001e00dc813916b230e014c87b82e3006601048be81f70cba21944448321064a0bc4226910f04b64572029c2cf04d6025a020c669006e03e4049808718f500f6392851e806f058c002403181be185a017d12707e6453a00dc223006200dc096801b00e200f4020802f00a608bc8849101221e03e420c836d22260d7c88b872502a24412029c01b007a01041b58052805f006c01e804106d600bc029c05329320162029c0370082006c01e835f2c6100be00d803d044600c4117802f0176444a017c031005e006c01e804106d6435401b910122121b840be836d06be1c1c88b9105221a194c2bb83f30ebe1dbc9be8e508083006c0188041045e09148834041803600c488182332269006e01b8061008205f40898077003600bc01b804102721994033800d0062088c029939500be01bc3df914680ef006c020803122264504116916080df00bc0308067044600dc02081390cca0034029868107b6034c9ca87a5003604b4018805f2206446c89a9145227626843648653069e1bb486c892906ca223cb1892392265017e392910f045a457200dc037008204e40308067001a00bc111801b0f8a045cbef805380a60a3c8a187252329006e01b804102720184033800d005e088c00d8d3d2fbe0c2a00dc04100c200bc3e3805f019a006a02fc02f006e010409c806104463c3c03740418082088c01b80bc8083010480f8037010a00bc32f8061015201dc066805f227901de01b911b203e029401891031dfe01840338223025a00bc0b083db01321a04064914321b229440ec405f806e446c052802f044604b4069913b09ea00d4062883b106e206443c84810c421964143914506ce58c2020c02f00c200dc04280410276197c0338031044602a4053805f240a1cdc34086d3013204641ed84fd08be198402e8103012216c404d813306ae009c076817680bf00c40538067001a017c03b822d222a1c7c88740779572458a02fc02f00c200dc04280410276019c11197df021a033404c83db0d061a1402f8d6700ee009c472880907ed029e0538efa819300bc01b80850082017c0c695f6815300bc0308037010a019c111812d06d60db41af89e9242e020c04d80c90f8e02a403780cc8193058407b810301220e540ca40a9805e1f14054409b8276197c34086d32a62117a030c2230062018405d80c880cf088c01b812d00621c4c033809b1f2e01847cf8f991f2a03e411684191f3a3e9c1b6835f1f5605447cd409b805e026c3a380c9806e05f411180bd825a035a04dc06700620b0c111802f013610643999217015300dc8a39131205e462c8cc80c92301026e3898223006e04b48ba9131232e026c1b6835f233605448aa4067806e00bc3a4875302fa044c7d64037806200bc111803700c20a5c08480671f3e3e647bf82b3059e3e9c07c851d1f521c6400687531f59019e01b8223005e00c403082970212019c881910920360acc16780f92226147488a8719001a1d4c88c4067844600bc018803700c20a5c3328233045e44d407c8067056e1d243554067806e088c017803100c20a5c08480f90a3a450c80f82cf22821b1c8a387c50ea60584094876b227501861a6803d807a08a411790ee807b00c43459102806f00c4017822300ce0184054803701ee00f488387c702c20b0c067802e807b00bc01b80f700ce018411180bd0f8e058401e80cf8e8e02b606b82e2806f019c030802f044600dc05680bd0f8a1b0c06790ef227a036c0b080d3227600ec32e89d910d6231c24089a109ea03ae168901e81b7088c01787c521de1b0c38987470e7645048a186c701b6485c4d040db805e297401d92172275033e111802f015a019c01b80bd0f8a1b0c030822521ee033c00687470e760b8c87d90fd0d8e485c87a865509e6078449488ff0cfa142c0829090819f1c7c39290fd240a) (ReplayFast.packedGroup 6 0x4a6400782cb0042004401d80a10146005c4ec8869115603e420b403b801e00ce32896c28017194400796c50022003c1658021002e194484b8033001e0b4404d82cb03da043405992a70e065b0c43180070016223c02e80bf21ce00fc013813124ee1d7c0328350802f4a6c08690ba8023054401d8017001e0b2c00880212275004600b800f05a2026c1658151028e14b43488011110200ac021905d238a3fa45f980071a0d010e29080bb006d005e0a8803b029a005c94f804f008602b200bc04f058e0b2449b8147029a14b4348908703b21944b6296c321a2001c0858d07002d013e0a68147009e01ac631919480d705340a3803b00d602ac3c98407261e0294802406b809e05348b7803b0a5a1a440b2806b20f60ae48f5826300da12cc0a2406b8a5a00640358374809f00ec0a8814d0a5a06ec94f87930e160b8c338804f0df200ac63d8092807705440a6852d007602240f081bb0f2642f4061870b20b5078634884790a5a12b40a2808901260592044c03b0d2211e429684ad028a193c0a681ed17fe07841648ee300fa0224a01896683c300ec0a681510c9e12b45ff80d720b500ee256864f02a2051c00782cb05a22ffc82e800f05a2054404d82cb0c9e12b45ff90350076415c0f087e720b22764598894f10c621a40b088ab107e105c05d841f084203a480a41e1a0be471c0198bf8838f035c02d413d8fbe023c37086fb027900c601881c680b301640e34015802a071a00bc017038d05ae0b581c683b70b740e341d98a02071a0e9cb5b038d074630781c681c303840e341cf886e071a0e6c2f7038d06fe2e181c68377274c0e340d381a6071a0dcc609038d06de2dc81c6819303240e341b1901e071a060c0c1038d06be61881c6835734640e341a59036071a0d1c677038d067e31881c6833b112c0e3419b8932071a0cccd75038d065e16081c6832331740e3418f938a071a0c6c8b3038d061ea3381c683072acc0e34181a33a071a04dc09b038d05feace81c682ef55340e34097812e071a0b8c71d038d05b634c81c682cf0c740e341618a66071a0a9c53d038d054639381c6829b1c840e341478e36071a0a1c53f038d050639481c6827b1cb40e341398d36071a099c697038d04b62a081c682571c040e341298626071a093c315038d048639881c6823f003c497411981ca52b2016c02d0009045e0818422822b003c06b813a822710bc6af410382061b92082c36705c5040e05781b881fb000c01540318e2600c202cc71307ed00961f48024802b0fa438980148047008c02c40f987d25ef2032c3e900c903de1f485568097012c02c40f587d2085a077c3e90ad503b61f482da81c31c4c38840db833e0162069c713064d033e1f48768819b0fa445740c98e262ada062c3e903a103063899394817b0fa421640bb87d25a3a055c3e90f1d02a65518058814f314402c40a5ae86016204dc713242902665f48058812f1c4ca9a409187d24ce2046c3e9052902060d8805880ef0fa4287406f89623e2a035c04304c61be2034c0e501220502033c28900b1018625080f30a49017e049802a80ab10ec02c405381ae07242c087e101ae026a026c277000901260db870f011d010e802815703e1010621e8058806f5c4c02c40318ff220249fc8fc6805f02340408026805303940ce4025863255043244017a01e1c84805400387d225ba000c001006e003c06b81c9280604ec07c8119007e017404984770faa010c07a826b004a0212000c01700023eb4001800d205e006401494e9226204ac05281dd05aa030487f883b106e2fcc41891930cbe4f4488c8db30d42015464b91990d020f6a006c00f05ad000e00b800d000600bc06b40038036005c00691970e42464c0008fad22ea40bc0e482bf09ee000c41d881911e2460402697d12e9d000600d87df022240bc08590a70146302487f806900660b2c0609131107620dc000936d23321c0cb50919b22320be40dd86232326089c34083d722c900be1858c631b4100b604980f88037462c01e8041143e449c024801b00a60184431887900d64574016957f2d42035c8c381c927a6264c850402d80d64574030886b118e014c038804900360c2411189d7001a010487b802d22fa197401d803d143e449c8b586910f8a05840178031090646243f0857310a6019c37082d700be18445f7816d03022baa035c06110c621e40298049003600f40208a1f21ee449c12082272306443cb5093d1230e4f4c850402f808243dc03089d70092088c4318879007a287c893916b06c64f7c439802f229e1a1c8c380970505018602090f7005a45f401e8a1f13b1014e024801b0446275c02090f7005a45f401d803d143e449c7d18053045201bc11f910f2142457434387c51b464f7c8c291890e06218c43c82fd108a45e2024c03d224e45ac0338049227a1b7c02090f7005a45f401e8a1f03ee218c43c91270d424f4c88790a127a2042c029405f808243dc016917d0cba00ec01e8a1f129e45aa024c041007a0c240428a1f01ad00b603b8663007a010450f90f71e12485c7d1805f027203848c2804918f6462c3aa802d00d60182016c041007a017c09c807721ee485c7d1802d143e461432b81fb10c621e448c912722d6088c137825922ba443c10886a10dbd017e03b92171f4600f40208a1f21ee449c8b5809905ae)))) (q (q (ReplayFast.packedGroup 6 0x67431f81fd07ba24d43b3829d0f5e04bc01c402f80421bfc1e581b7005305bc0a5812f01ca5c1c017896480470084015801f022e00dc04081430bfa10a44838911001e16fc37f809907aa067431f94cb023e02a40a583dd0746032c0688023009600a201bc021010217f417781c3026e166c04c83d480570084a31801f08860bbc01b85c901be00ac636818c806f0084a31801b08861bfc17788d10ff20c5c3b3813f00920634015401b801e006c00f8037055a2344a3b805101c21a240f8836906de5f0a01bc0fb00360ab4a8a94772c9201dc2ce803680370084007801f022e050c2fe801b0066011c07780190082184c1ea89490975010601081430bfa10a4484893f120e244448288d90b7e067401d80d7003e18fc1bd812b000f07740fe802109ca058417188d50dc2001c0a04019804217f400c401b8086010400d81030f42003c07d803301ae07240108137035213940a185fd03a2240c482890701c65644a2e84930e1200742b089870786106c3b9882310c1010e01080410036040c0a181cb0bfa03bc019401b80364b44353401b804201040b0801f08460bbc22185fd0852003c4818907112a244406b801b00b20dec0c1812b01ba11b40e6863f03ba07ca00dc02102c2006a020c1190042016401ec153003500e634880e5012a00e201dc021085656a40e8402f93d20344017403980a60612018c1e5003500ae010864100ae0e8a010c0310042011c3144021806200ac00780d70d9e03eca0181c9004214b40b586ef006b01844304021801e035c02d802b00621b9400f86eb00424372015c031003e1bac007946300f2071c314815d0056554a018c01f006a00e46788031101233ca018c039006a00c46784039806a00e401d804718c900eea318031101231a2018c2ad02f61fe403c81330062464a01cc035006600e4a228ea9113e049c6f44039813e216ca2e815d00f21b9c01c800f1012035c01d8d608073027c08088b1035210843228197011500d601c8035006613ec04f812d020206f44819323067900e601a8039067a4c8c48788bb007a51146798cad0782049c20f8456807b00d400780d700720cf401e8099197900f600a81a7026e029a01cc0350b0e33cc1e0819f037900d601a94e7067900d601a8033084217ec0d48957032e00f401c8c1c807b10842fd81a912ae065c0c780d7288a5c3463489cf007707140ee81fd0bea03b201ac04717b900ce00781c68057079437781af0ac900864818101268a159200cc0d50039005e094816d0241004606b8569055e4f3c00c400b823a03c2003c00f05a200440058171002e194411e80070b7a00cc01a8021210a422c029907f03ee218c43289191112078c015904920ee025c3448041023a5ebc0374021800e005c005800f05a20084029800f05a21f5c01a80170ca2002c11e80070b7a1f9c01d907520fa00ac9c493b48077194411e85bd03ee2194444802b204900d600780170ca2002c11e80070b7a0b448114033801e005c328800b047a001c2de817105a200d4019907120e6014c83481f710c6219448c883f1112078c82387e7012e419c28482f301d2108418f4035801e005c328800b047a001c2de82d101360b2c3eb8ee501d900ce00780170ca2002c11e8033089a57b2019c035001e005c328800b047a001c2de82d1276a0084019886310ca419448c888903c600ac82490770726033201ac00f002e1944005823d000e16f4168908d0067003c16880070016005c11e86512d8a07d44328889004200ac3f39024805711249d34021801e1944b6281712059001e0058171004200ac08690a50056003c16580210016005c11e80b5010e01ec08680530ca20b440f6803300ce009c0928035202e433486188dd0b461f5c43180072196223c05f908f02625b6c85f4035847a194400790a710ce003c20984490fce427a019c02b0042002c00b823d0ca2043400782d12022168c05080908057003c16882cb0212003c168881700b50086008803c802f005c0108093001e0b4416580048043004401e800b02e2026c87e80170042026c87a802b0016003c168809b006643ac01a90188067026c00b810d212100ae00b800f059602d4043807b00ea043401080710016026c04b825b2ab607940eb90f521220df40998139001e0b4404d82cb21fe003c3f3844700560bcc2b284e309260dec80c81c909f21e5a015d03b239e5b0445183c4802f002c0b8800f05a2026c1658691002e00ac029898f02125134026402b801605c400782d101360b2c008802a802f002c0b8800f05a2026c1658011002e00ae0158f17008647ca00bc00b001e0b4404d82cb0d22014c08e80170066025c7d9803b1f1a3ee47c08faf006b00d42d993b280771a4442b803b2166404c854804f067e42b2027c2ed0fce42aa01dd6ad105a20bc48c8839276603fa019c17123da3efc8589043006a092447c4017801e0b4404d82cb002d002e00782cb0016026c877400b801e0b2c075800f05a2026c1658011001600cc9478fe5050a21a445580fd082d00ce00780330142003c165800b00a6028c027803b2275013e04d86d7001e0b2c3488223048604e44918f8f023a5adcb2c808d00a900ee05180070d22003c165800b007612c47cc403b801e0b4404d82cb023a34cc7c78017800a09dc00f96588017003c165800b0fae) (ReplayFast.packedGroup 6 0x48bc87192810aee00c401a816d24f20fb41fd84ff19f9001e0028b47000614ba002c0090ff2007c023800517a6003400e8007002a2f7a003c12b000d007600f8005008e2f8c00d944517ce00b421489071222066c37087e10ece05dc02183af110e2f82003c00f003e001402380090ff22f8c00d944517ce00b42148909127e01445e7890511b2035c003400980120014023801f17be008c4d1808f0df600745f180211272225402980788043011c002801f1346023c37d87df0dc251145f381a300f100760238005003e1f7c3708023288a2f9c0168429121224fc0308bd28013001400f804713461f7c04780090fb90016023802100d60044484893f1206040400d803300ae03740028309135e00743fa813c800b003c06b81c50bea500c0e48115000a00bc084401d801e2164a73806b0022240c080803300ae037401d80d701f6008448289af184a305460f804500aa007403e80b702ea2faa010c033001e01ac0108001023a035c0e281c9026e00e400785f500d6016c0088903020200dc0ad803b0042011c48788bb009e0ebc4438859185e273423b94450f4212840b485b08043003c03580470022243c45d8021001a242449f801b139204f43fa8c7100be2fdc06b803303ba07f477f80ec80d7011c02d81cb288a2baa02dc00f0c0e518c02487f910120ab44ee81b50df601e40f8861b2cda04dc0f28c7700b631c2034c1dd1375019e0fe82aa802b04740004003802a000a032c1350005018e27d800280c3076c001402180420f4c001405f936e000a02ec1b10005016e3bf802080b306940014057959a000a02ac1990005014e6c9802080a30644001404f831e000a026c18d0041012e0c38020809302bc010404390da0082020d46d004100febb88002807b5bfc00140399b22008201bd407000500d62788020806313e4010402d8bfa0082015c3bd000500a61e08002804f059c00140258842000a011c1610041006e0a180208033107c001400d824e000a005c457000500263bb870f0341000600d80090002008c00c800f03ba009400694030015009632f87e729160302011c01b0032008c00580e70bee041c0e240238012000400c800f0fc207744394009803604bc0118009028a02e400780d701f607140e4940310b206b4afe80610c6a009a011c0190222042ca01811a803700f4010401982c6008401e802c802f03cc6444013996204ac67a401183a20082001d4450066005c0e5800300220ab408b40118042000c0128153001e004c00c80170036181c2fe8a8f01f6240c482890701ae040446981c90fc200743b381ab0f0e16543c681bf00e2008c37986730c2615fc0ac81550afa032400840238fc2003c0d489871d1e106c06e802b0fe607540844003801e035c0e480210dc200940078019003600a401185fd0336500c0e283090bea04ec017810901e602c41c18002805f01ec01f89668047005c0e58023003500a637080250032005c0e5801b0052008e0118116805300842fe81e9033500960078013003603ec01286f3023a035ca0180350391009601080250032050c2df96631206040400b80fb003604bc0d489871d1e106c06e80290fc200ac04686db1a7100ae07d800f010617c41b481c3039206b406c80f48053008400b80250286006c4c3841b01f6072c0bd818b01f2020c0f784030e1e070405e4025802e072c00d81170ff2048a009c029023200a40de80210026005ca318103028600642fe8429120604040d480248027008400c801728c600a408181430bfa10a448286a30b7e004c00d4029801e008400b94630206050c00c85fd0852241400e80292996008400b94630206050c00c85fd0852241c48885bf0c921e340ce81d3035618cc1d78767029606ca014c0210032518c00b8103028617f42148905003a03ec00d87a10312018c06b9403039207140a4819301e612840ba81090a5618cc18486fb03710076010818d146e073a00cc021002e072c37a802b0206050c007802f0032007404e80d704be190200ec021003a006c01580170206050c0e5802f0032003c37a8028805f026400e402b8036008e0f29552803b008400d802302a600c4010801d0ece008c00b810310da1e1432040238412005c03c8103007600ca00ec209002e2344081801d0046190401d80a4804700842fe8a8f120a23640a18d9108f604dc01d80da803b008400b88d10206050c2fe801b003a187463f86412b6616d448286a3002704bc08e801300d1007601080170206003c104801b02f25e3c481890700760404a2e80810386007409b81130ac2035c08e80dd0556077402f4017802e007c2214017804200ac00f802f05de045c0a185fd0852242449f89050d46006c011813702ae0e8c5588d910ece1f8400b859b07a9005e0bd86e1025e1bfc3b281c106f6140c00b863f021e53d2011c0210056007c01782ef022e050c2fe8429121224fc4838911001e1bfc00d81c30bea17dc0118765006e1d9c3c1878502fe140c1d1863f181606340fe897707920e7409780c701e100de1bd800f0fc2053c37080170c7d008e010802b003e00bc1778023022e050c2fe8429120e24444818899001e0f543c6932902be0eec3b38379068a02f41c5402f804200ac00f8117028617f4214890711a6244448286a3001e16fc00d94cb02960e8c01783d50f1a)) (q (ReplayFast.packedGroup 4 0x517400a803d0b2e003200accf700c232d2006c0050052576c0058171001a01046574009800a00cc00f80091a02057401281a9002a3abc0258dee802b001c31e86390c5a004a004c0070c7a18e431680090027140c00780d701f60724a01801710c10026024801f00120034658400980121b84024801f000200cc0028cf5005232c400c8061128a22ec0054009801e012400f800101ae1f8400e87670025001e00f9445000e0006296801b0046000467a80491d5d001e002800700125114019801f002a018c01081a1022a2824184802900ca00644f34021801e00cc06b801f0fc200743b380050022241c4888063004200a40bf805d190200640324021800a018ca228c8f004e00ac0628064802b003c00280d7003e00540ae804915fa068400e8b47004e00ac01f4015801e035c00f8a011a0201fc0d084390fc21d9c0268015003a004e5a3805912b624fc0098050803b003c03440098eee54c2003c00f008e00240ee81ef0066007ca22801d004207046d180bd00ee0aac12780070436177a010c00f01ae1f841b481c8803b003c16a81de8013003c0f780d70012070408287e08013003c00f80d7006603dc00480cf01da026c0ef4009808e003c002817d010a05ec0c5817300ce06541b289cb0b1207f40698007004e4a1c795927d20aa) (q (ReplayFast.packedGroup 2 0x18b401980d70012008400980050022242449f890f1176240c44a86e1120e0004031800d026e27a40018005001e0054014800b061201740fe80ec8007001400786e10006018c20d80190fda1fcc65a87d7194a1bec0a7805d03010036002945d0002003420d80190fe632bc65a86fb007a165c020400d800a) (ReplayFast.packedGroup 0 0xe65114007801f0002001c3cf863d0c72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33215 : (runProg 6 (evenMask 217) (s33215,get4 s33215 0) p33215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3298 127),Z6858,(R u1 Z3 1)⟩,⟨(R u90 Z923 90),Z4234,(R Z7492 u94 94),(R u90 Z923 90)⟩,⟨Z1488,(R Z4952 u87 87),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5663,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,Z3525,Z7022,Z176⟩,⟨Z1063,Z4502,Z7647,Z1063⟩,⟨Z1754,(R Z5194 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R Z5790 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3756,(R (R Z7307 u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1165,Z4710,Z7798,Z1165⟩,⟨Z1966,Z5304,Z1966,Z1966⟩,⟨Z2797,(R (R Z6254 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R Z586 u16 16),(R Z4006 u8 8),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z586 u16 16)⟩,⟨Z1362,(R Z4843 u8 8),Z1362,Z1362⟩,⟨Z2201,Z5448,Z2201,Z2201⟩,⟨(R u126 Z2989 126),Z6716,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,(R (R Z6922 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z988 u87 87),Z4280,(R Z7534 u94 94),(R Z988 u87 87)⟩,⟨Z1575,(R Z4974 u87 87),Z1575,Z1575⟩,⟨(R u49 Z2491 49),Z5693,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3579,(R (R Z7062 u16 16) u80 80),Z194⟩,⟨Z1100,Z4554,Z7673,Z1100⟩,⟨(R u107 Z1828 107),Z5218,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,(R Z5823 u102 102),Z2652,Z2652⟩⟩,⟨⟨(R Z404 u80 80),Z3799,(R (R (R Z7323 u16 16) u80 80) u94 94),(R Z404 u80 80)⟩,⟨(R Z1224 u8 8),(R Z4768 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2038,(R (R Z5332 u87 87) u102 102),Z2038,Z2038⟩,⟨Z2852,Z6394,Z2852,Z2852⟩⟩,⟨⟨(R Z617 u80 80),(R Z4040 u8 8),Z7400,(R Z617 u80 80)⟩,⟨Z1399,(R Z4864 u8 8),Z1399,Z1399⟩,⟨(R u107 Z2229 107),Z5475,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z6771 u16 16) u80 80),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,Z6942,(R u65 Z64 65)⟩,⟨Z1004,Z4346,(R Z7588 u94 94),Z1004⟩,⟨(R u127 Z1617 127),Z5007,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2516 113),Z5721,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3633,(R Z7128 u94 94),(R (R Z268 u8 8) u14 14)⟩,⟨Z1117,Z4578,(R Z7735 u94 94),Z1117⟩,⟨Z1867,Z5253,Z1867,Z1867⟩,⟨Z2679,(R (R Z5966 u16 16) u80 80),Z2679,Z2679⟩⟩,⟨⟨(R u78 Z486 78),Z3830,(R (R Z7339 u16 16) u80 80),(R u78 Z486 78)⟩,⟨(R Z1252 u87 87),(R Z4789 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2066,Z5373,Z2066,Z2066⟩,⟨Z2874,Z6514,Z2874,Z2874⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4084,Z7429,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1432,(R Z4886 u8 8),Z1432,Z1432⟩,⟨(R u43 Z2249 43),(R Z5527 u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3093,(R Z6792 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R Z6992 u94 94),(R u65 Z117 65)⟩,⟨Z1026,(R Z4396 u87 87),Z7612,Z1026⟩,⟨Z1669,(R Z5029 u102 102),Z1669,Z1669⟩,⟨(R u113 Z2550 113),Z5757,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z317,Z3683,(R (R (R Z7187 u16 16) u64 64) u80 80),Z317⟩,⟨(R Z1146 u94 94),(R Z4628 u102 102),(R Z7774 u94 94),(R Z1146 u94 94)⟩,⟨Z1889,Z5273,Z1889,Z1889⟩,⟨Z2734,Z6082,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z525 43),Z3866,(R (R Z7358 u16 16) u80 80),(R u43 Z525 43)⟩,⟨(R u90 Z1336 90),(R Z4810 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2100,(R Z5394 u102 102),Z2100,Z2100⟩,⟨(R u113 Z2928 113),(R Z6594 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4192,Z7462,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1455 90),Z4931,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2299 45),(R (R Z5551 u87 87) u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z6821,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3302 126),Z6874,(R u1 Z9 1)⟩,⟨Z936,Z4242,(R Z7500 u64 64),Z936⟩,⟨(R (R Z1514 u94 94) u125 125),Z4957,(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R Z2456 u64 64),Z5667,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z180,Z3546,(R Z7033 u64 64),Z180⟩,⟨Z1076,Z4518,(R Z7651 u64 64),Z1076⟩,⟨(R Z1778 u102 102),Z5199,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2614 113),Z5797,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z3761,(R (R (R Z7311 u16 16) u80 80) u94 94),Z383⟩,⟨Z1201,(R Z4736 u8 8),Z7819,Z1201⟩,⟨Z1996,Z5316,Z1996,Z1996⟩,⟨(R u127 Z2818 127),(R (R Z6270 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4014 u8 8),(R (R Z7386 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1382,(R Z4849 u8 8),Z1382,Z1382⟩,⟨(R Z2206 u110 110),Z5455,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3002 43),Z6725,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R (R Z6927 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z992,Z4298,Z7547,Z992⟩,⟨Z1583,Z4992,Z1583,Z1583⟩,⟨(R u49 Z2499 49),Z5699,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3601,Z7068,(R u65 Z221 65)⟩,⟨Z1104,(R Z4560 u102 102),(R Z7677 u64 64),Z1104⟩,⟨Z1843,(R Z5225 u87 87),Z1843,Z1843⟩,⟨Z2662,(R Z5829 u102 102),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z420 1),Z3810,(R (R Z7327 u16 16) u80 80),(R u1 Z420 1)⟩,⟨Z1239,(R Z4773 u8 8),Z1239,Z1239⟩,⟨(R Z2047 u111 111),Z5354,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2861 u64 64),Z6450,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4060,Z7412,(R u45 Z634 45)⟩,⟨Z1410,(R Z4870 u8 8),Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R Z5482 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3056,(R (R Z6776 u16 16) u80 80),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R Z6958 u64 64),(R u65 Z68 65)⟩,⟨Z1008,Z4351,Z7593,Z1008⟩,⟨Z1627,(R Z5013 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2521 113),(R Z5728 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3641,(R Z7142 u94 94),(R Z272 u14 14)⟩,⟨Z1124,Z4594,(R (R Z7740 u64 64) u94 94),Z1124⟩,⟨Z1875,Z5259,Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z6002,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3843,(R (R Z7343 u16 16) u80 80),(R u78 Z496 78)⟩,⟨Z1267,(R Z4794 u8 8),Z1267,Z1267⟩,⟨Z2082,Z5377,Z2082,Z2082⟩,⟨Z2878,(R Z6534 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),Z4094,(R Z7435 u94 94),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨(R u90 Z1441 90),(R Z4894 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2269 107),(R Z5535 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3099,(R Z6797 u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R Z7002 u94 94),(R u65 Z127 65)⟩,⟨Z1030,(R Z4412 u87 87),Z7618,Z1030⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5033 u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2554 113),(R Z5763 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3691,(R Z7257 u94 94),(R Z324 u8 8)⟩,⟨Z1151,Z4652,(R Z7779 u94 94),Z1151⟩,⟨(R u45 Z1905 45),Z5280,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2756 u62 62),(R Z6134 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3974 u8 8),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u107 Z547 107)⟩,⟨(R u90 Z1343 90),(R (R Z4817 u8 8) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5408,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2949,Z6630,Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4200 u87 87),Z7469,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1466,Z4937,Z1466,Z1466⟩,⟨(R u45 Z2308 45),(R (R Z5561 u87 87) u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 Z3255 127),Z6826,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3306 126),(R (R Z6885 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z962,(R Z4258 u87 87),Z7507,Z962⟩,⟨Z1521,Z4962,Z1521,Z1521⟩,⟨(R (R Z2460 u16 16) u64 64),Z5675,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z185,Z3555,(R (R Z7053 u16 16) u80 80),Z185⟩,⟨(R Z1091 u87 87),Z4533,(R Z7655 u94 94),(R Z1091 u87 87)⟩,⟨(R Z1782 u102 102),(R Z5208 u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2628,Z5803,Z2628,Z2628⟩⟩,⟨⟨Z391,Z3765,(R (R Z7315 u16 16) u80 80),Z391⟩,⟨Z1206,(R Z4741 u8 8),Z7833,Z1206⟩,⟨Z2018,Z5320,Z2018,Z2018⟩,⟨(R Z2836 u87 87),Z6302,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z605,(R Z4024 u8 8),(R (R Z7390 u16 16) u80 80),Z605⟩,⟨Z1388,(R Z4854 u8 8),Z1388,Z1388⟩,⟨(R u43 Z2216 43),Z5464,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3019 43),(R Z6739 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,Z6932,(R u1 Z40 1)⟩,⟨Z996,Z4324,(R Z7569 u94 94),Z996⟩,⟨Z1601,Z4997,Z1601,Z1601⟩,⟨(R u113 Z2508 113),Z5710,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3614,Z7079,(R u65 Z231 65)⟩,⟨Z1108,Z4566,Z7682,Z1108⟩,⟨Z1853,(R Z5230 u87 87),Z1853,Z1853⟩,⟨Z2670,Z5847,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨Z1244,(R Z4778 u8 8),Z1244,Z1244⟩,⟨Z2051,Z5360,Z2051,Z2051⟩,⟨(R Z2866 u64 64),Z6462,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4068 u87 87),Z7416,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1418,(R (R Z4876 u8 8) u102 102),Z1418,Z1418⟩,⟨(R (R u107 Z2241 107) u111 111),Z5494,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3074 u64 64),Z6780,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3434,Z6965,Z88⟩,⟨Z1018,(R Z4376 u87 87),(R Z7600 u94 94),Z1018⟩,⟨(R Z1647 u64 64),Z5017,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2526 49),Z5739,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3653,Z7167,(R u78 Z281 78)⟩,⟨Z1131,Z4602,Z7749,Z1131⟩,⟨Z1881,Z5263,Z1881,Z1881⟩,⟨Z2705,(R Z6026 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z500,Z3854,(R (R Z7348 u16 16) u80 80),Z500⟩,⟨(R Z1279 u26 26),(R Z4801 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2092,Z5383,Z2092,Z2092⟩,⟨Z2882,Z6554,Z2882,Z2882⟩⟩,⟨⟨(R Z748 u16 16),Z4101,Z7448,(R Z748 u16 16)⟩,⟨Z1447,Z4922,Z1447,Z1447⟩,⟨(R u107 Z2273 107),(R Z5539 u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3103,Z6808,Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R Z7006 u94 94),Z141⟩,⟨Z1035,Z4478,Z7623,Z1035⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5039,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),Z5770,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z3716,(R (R Z7297 u16 16) u80 80),Z331⟩,⟨Z1155,Z4674,(R Z7784 u94 94),Z1155⟩,⟨Z1950,(R Z5287 u102 102),Z1950,Z1950⟩,⟨(R u126 Z2769 126),Z6206,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z3986 u8 8),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u107 Z556 107)⟩,⟨(R u90 Z1353 90),(R (R Z4821 u8 8) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,(R Z5421 u87 87),Z2155,Z2155⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z6650 u64 64),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z883,Z4212,Z7475,Z883⟩,⟨Z1470,Z4942,Z1470,Z1470⟩,⟨(R u45 Z2312 45),(R Z5581 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z6844,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R (R Z6917 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z983 u87 87),Z4272,(R Z7521 u64 64),(R Z983 u87 87)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R Z4969 u87 87),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R Z5682 u102 102),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z190,Z3572,(R (R Z7057 u16 16) u80 80),Z190⟩,⟨Z1096,Z4540,(R (R Z7659 u64 64) u94 94),Z1096⟩,⟨Z1807,Z5213,Z1807,Z1807⟩,⟨Z2646,Z5811,Z2646,Z2646⟩⟩,⟨⟨(R Z400 u80 80),Z3774,(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z400 u80 80)⟩,⟨Z1214,(R Z4745 u8 8),Z1214,Z1214⟩,⟨Z2025,Z5324,Z2025,Z2025⟩,⟨Z2844,Z6334,Z2844,Z2844⟩⟩,⟨⟨(R Z613 u80 80),(R Z4032 u8 8),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z613 u80 80)⟩,⟨Z1394,(R (R Z4860 u8 8) u102 102),Z1394,Z1394⟩,⟨(R u43 Z2224 43),Z5468,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3035 107),(R (R Z6767 u16 16) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,(R Z6937 u94 94),(R u1 Z44 1)⟩,⟨Z1000,Z4330,Z7573,Z1000⟩,⟨(R u127 Z1608 127),Z5003,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2512 113),Z5714,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R Z7109 u94 94),(R u65 Z239 65)⟩,⟨Z1112,Z4571,(R Z7700 u94 94),Z1112⟩,⟨Z1862,Z5248,Z1862,Z1862⟩,⟨Z2675,Z5863,Z2675,Z2675⟩⟩,⟨⟨Z463,Z3826,(R (R Z7335 u16 16) u80 80),Z463⟩,⟨(R Z1248 u87 87),(R Z4784 u8 8),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2057,Z5367,Z2057,Z2057⟩,⟨Z2870,(R Z6490 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u109 Z663 109),Z4080,(R Z7422 u64 64),(R u109 Z663 109)⟩,⟨Z1422,(R (R Z4880 u8 8) u102 102),Z1422,Z1422⟩,⟨(R u43 Z2245 43),Z5500,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3078 u64 64),Z6786,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,Z6974,(R u1 Z100 1)⟩,⟨Z1022,(R Z4384 u87 87),Z7605,Z1022⟩,⟨(R (R Z1651 u16 16) u64 64),Z5023,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z5747,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3672,(R (R Z7176 u16 16) u80 80),(R u78 Z290 78)⟩,⟨Z1140,Z4610,Z7759,Z1140⟩,⟨Z1885,(R Z5269 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2719 113),Z6062,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3861,(R (R Z7354 u16 16) u80 80),(R u90 Z505 90)⟩,⟨(R u90 Z1286 90),(R (R Z4805 u8 8) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2096 u102 102),Z5387,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2889,(R Z6578 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4106,(R Z7456 u94 94),(R (R Z773 u80 80) u111 111)⟩,⟨(R u90 Z1451 90),Z4927,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2277 107),(R Z5545 u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),Z6812,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z172,Z3517,Z7016,Z172⟩,⟨Z1039,Z4494,(R Z7643 u94 94),Z1039⟩,⟨Z1731,Z5047,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z5779,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z344,Z3722,(R (R Z7302 u16 16) u80 80),Z344⟩,⟨Z1160,Z4694,(R (R Z7790 u64 64) u94 94),Z1160⟩,⟨Z1961,Z5298,Z1961,Z1961⟩,⟨(R Z2783 u102 102),(R (R Z6234 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z565,(R (R Z3994 u8 8) u87 87),(R (R Z7371 u16 16) u80 80),Z565⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4839 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2176,(R Z5428 u87 87),Z2176,Z2176⟩,⟨(R u126 Z2983 126),Z6682,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z907 u26 26),Z4220,(R Z7482 u64 64),(R Z907 u26 26)⟩,⟨Z1474,Z4946,Z1474,Z1474⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z5657,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6852 u94 94),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3299 127),Z6865,(R u1 Z4 1)⟩,⟨(R u90 Z924 90),Z4236,Z7493,(R u90 Z924 90)⟩,⟨Z1490,Z4954,Z1490,Z1490⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5664 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z177,Z3528,Z7023,Z177⟩,⟨Z1064,Z4504,Z7648,Z1064⟩,⟨Z1755,Z5196,Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z5791 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3758,(R (R Z7308 u16 16) u80 80),(R Z352 u87 87)⟩,⟨Z1167,Z4712,Z7803,Z1167⟩,⟨Z1967,Z5307,Z1967,Z1967⟩,⟨(R Z2809 u63 63),(R (R (R Z6258 u16 16) u80 80) u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4008 u8 8),(R (R Z7383 u16 16) u80 80),(R Z587 u16 16)⟩,⟨Z1365,(R Z4844 u8 8),Z1365,Z1365⟩,⟨(R Z2202 u110 110),Z5449,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6721,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R (R (R Z6923 u16 16) u80 80) u94 94),(R u65 Z30 65)⟩,⟨Z989,Z4288,(R (R Z7538 u64 64) u94 94),Z989⟩,⟨Z1577,(R Z4975 u87 87),Z1577,Z1577⟩,⟨(R u49 Z2495 49),Z5694,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3582,(R (R Z7063 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1101,Z4555,Z7674,Z1101⟩,⟨Z1833,Z5219,Z1833,Z1833⟩,⟨Z2653,(R Z5824 u102 102),Z2653,Z2653⟩⟩,⟨⟨(R Z405 u80 80),Z3800,(R (R Z7324 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R Z1225 u8 8),(R Z4769 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2043 u111 111),(R Z5335 u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2853,(R Z6398 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z618,Z4054,Z7406,Z618⟩,⟨Z1407,(R Z4865 u8 8),Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z5476,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),(R (R Z6773 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,Z6943,(R u65 Z65 65)⟩,⟨Z1005,Z4348,Z7589,Z1005⟩,⟨(R Z1619 u87 87),Z5008,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2517 113),Z5722,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3635,(R Z7138 u94 94),(R (R Z269 u8 8) u14 14)⟩,⟨Z1119,Z4580,(R Z7736 u94 94),Z1119⟩,⟨Z1869,Z5254,Z1869,Z1869⟩,⟨Z2680,Z5974,Z2680,Z2680⟩⟩,⟨⟨(R u90 Z488 90),Z3831,(R (R Z7340 u16 16) u80 80),(R u90 Z488 90)⟩,⟨Z1253,(R Z4790 u8 8),Z1253,Z1253⟩,⟨(R Z2072 u8 8),(R Z5374 u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2875,Z6518,Z2875,Z2875⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4086,Z7430,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1433,(R Z4889 u8 8),Z1433,Z1433⟩,⟨(R u43 Z2250 43),(R Z5532 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3095,Z6793,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z6996,(R u65 Z118 65)⟩,⟨Z1027,(R Z4400 u87 87),Z7613,Z1027⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5030 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),Z5758,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z3684,Z7228,Z320⟩,⟨(R Z1147 u94 94),(R Z4632 u102 102),(R (R Z7775 u64 64) u94 94),(R Z1147 u94 94)⟩,⟨Z1890,Z5274,Z1890,Z1890⟩,⟨Z2737,Z6086,Z2737,Z2737⟩⟩,⟨⟨(R u43 Z531 43),Z3868,(R (R Z7359 u16 16) u80 80),(R u43 Z531 43)⟩,⟨(R u90 Z1337 90),(R (R Z4814 u8 8) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2101 u102 102),Z5403,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u113 Z2934 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4194,Z7463,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1457,Z4932,Z1457,Z1457⟩,⟨(R u45 Z2300 45),(R Z5555 u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6822,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3303 126),Z6875,(R u1 Z12 1)⟩,⟨Z941,Z4244,Z7501,Z941⟩,⟨(R (R Z1515 u94 94) u125 125),(R Z4958 u102 102),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R Z2457 u16 16),Z5668,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z181,Z3547,(R Z7035 u64 64),Z181⟩,⟨Z1077,Z4520,(R Z7652 u94 94),Z1077⟩,⟨(R Z1779 u102 102),Z5203,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2616 113),Z5798,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z385,Z3762,(R (R Z7312 u16 16) u80 80),Z385⟩,⟨Z1202,(R (R Z4737 u8 8) u87 87),Z7823,Z1202⟩,⟨Z2006,Z5317,Z2006,Z2006⟩,⟨(R u127 Z2821 127),(R (R Z6274 u16 16) u80 80),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4016 u8 8),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z591 u16 16)⟩,⟨Z1383,(R Z4850 u8 8),Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z5458,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3007 43),(R Z6730 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R (R Z6928 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z993,Z4300,Z7554,Z993⟩,⟨Z1584,Z4993,Z1584,Z1584⟩,⟨(R u49 Z2505 49),Z5702,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3602,Z7074,(R u65 Z225 65)⟩,⟨Z1105,Z4561,Z7678,Z1105⟩,⟨Z1847,(R Z5226 u87 87),Z1847,Z1847⟩,⟨Z2663,(R Z5832 u102 102),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z423 1),Z3811,(R (R Z7328 u16 16) u80 80),(R u1 Z423 1)⟩,⟨Z1241,(R Z4774 u8 8),Z1241,Z1241⟩,⟨(R Z2048 u111 111),Z5357,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2863,Z6453,Z2863,Z2863⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4062,Z7413,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1411,(R Z4871 u8 8),Z1411,Z1411⟩,⟨(R u107 Z2238 107),(R Z5483 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3061,(R (R Z6777 u16 16) u80 80),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,Z6959,(R u65 Z69 65)⟩,⟨Z1009,Z4352,(R Z7596 u64 64),Z1009⟩,⟨Z1630,Z5014,Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R Z5729 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3644,(R Z7143 u94 94),(R (R Z273 u8 8) u14 14)⟩,⟨Z1125,Z4596,Z7742,Z1125⟩,⟨Z1876,(R Z5260 u102 102),Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z6010,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3845,(R (R (R Z7344 u16 16) u80 80) u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1275 u26 26),(R Z4795 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2083,Z5378,Z2083,Z2083⟩,⟨Z2879,Z6542,Z2879,Z2879⟩⟩,⟨⟨Z724,Z4096,Z7436,Z724⟩,⟨(R u90 Z1442 90),(R Z4895 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2270 107),(R Z5536 u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3100,Z6798,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R Z7003 u94 94),(R u65 Z128 65)⟩,⟨Z1031,Z4470,Z7619,Z1031⟩,⟨(R (R Z1677 u80 80) u94 94),Z5036,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2555 113),(R Z5764 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3707,(R (R Z7293 u16 16) u80 80),(R Z325 u8 8)⟩,⟨Z1152,Z4656,(R (R Z7781 u64 64) u94 94),Z1152⟩,⟨(R u109 Z1930 109),Z5281,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2757,(R Z6166 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z548 107),(R Z3976 u8 8),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u107 Z548 107)⟩,⟨(R u90 Z1347 90),(R (R (R Z4818 u8 8) u87 87) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5409,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2960,Z6634,Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4206,Z7470,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1467,(R Z4938 u87 87),Z1467,Z1467⟩,⟨(R u45 Z2309 45),(R Z5573 u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z6828 u64 64),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3309,Z6886,(R u65 Z22 65)⟩,⟨Z970,Z4266,(R Z7511 u64 64),Z970⟩,⟨(R (R Z1540 u14 14) u26 26),Z4963,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨Z2478,Z5676,Z2478,Z2478⟩⟩,⟨⟨Z186,Z3557,(R (R Z7054 u16 16) u80 80),Z186⟩,⟨Z1093,Z4534,(R Z7656 u94 94),Z1093⟩,⟨(R u43 Z1789 43),Z5210,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2639,Z5804,Z2639,Z2639⟩⟩,⟨⟨Z392,Z3769,(R (R Z7316 u16 16) u80 80),Z392⟩,⟨Z1208,(R Z4742 u8 8),Z7834,Z1208⟩,⟨Z2020,Z5321,Z2020,Z2020⟩,⟨Z2840,(R Z6314 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z606,(R Z4026 u8 8),(R (R (R Z7391 u16 16) u64 64) u80 80),Z606⟩,⟨Z1391,(R Z4855 u8 8),Z1391,Z1391⟩,⟨(R u43 Z2219 43),(R Z5465 u102 102),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 Z3028 107),(R (R Z6764 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z6933,(R u1 Z41 1)⟩,⟨Z997,Z4326,Z7570,Z997⟩,⟨(R u127 Z1602 127),Z4998,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2509 113),Z5711,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z7081 u64 64),(R u65 Z232 65)⟩,⟨Z1109,Z4568,(R Z7684 u64 64),Z1109⟩,⟨Z1856,(R Z5231 u87 87),Z1856,Z1856⟩,⟨Z2671,Z5853,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z446 65),Z3818,(R (R Z7332 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1245,(R Z4779 u8 8),Z1245,Z1245⟩,⟨Z2052,Z5363,Z2052,Z2052⟩,⟨Z2867,Z6470,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z657 109),Z4074,Z7417,(R u109 Z657 109)⟩,⟨Z1419,(R (R Z4877 u8 8) u102 102),Z1419,Z1419⟩,⟨Z2242,Z5495,Z2242,Z2242⟩,⟨(R Z3075 u64 64),Z6781,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,Z6967,(R u1 Z89 1)⟩,⟨Z1019,(R Z4378 u87 87),(R Z7601 u94 94),Z1019⟩,⟨(R (R Z1648 u16 16) u64 64),Z5018,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z5740,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3654,(R Z7171 u64 64),(R u78 Z284 78)⟩,⟨Z1133,Z4604,(R Z7753 u64 64),Z1133⟩,⟨Z1882,Z5264,Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R (R Z6038 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3858,(R (R Z7350 u16 16) u80 80),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1281 90),(R Z4802 u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2093,Z5384,Z2093,Z2093⟩,⟨Z2883,Z6562,Z2883,Z2883⟩⟩,⟨⟨(R Z749 u16 16),Z4102,Z7449,(R Z749 u16 16)⟩,⟨Z1448,(R Z4923 u87 87),Z1448,Z1448⟩,⟨(R u107 Z2274 107),(R Z5542 u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3104,(R Z6809 u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z161,Z3501,(R (R Z7008 u64 64) u94 94),Z161⟩,⟨Z1036,(R Z4484 u102 102),Z7627,Z1036⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5042,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z5774,Z2575,Z2575⟩⟩,⟨⟨Z333,Z3718,(R (R (R Z7298 u16 16) u80 80) u94 94),Z333⟩,⟨Z1156,Z4676,(R (R Z7786 u64 64) u94 94),Z1156⟩,⟨Z1955,(R Z5289 u102 102),Z1955,Z1955⟩,⟨(R u126 Z2771 126),Z6214,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z3988 u8 8),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u107 Z557 107)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4822 u8 8) u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2169,(R (R Z5423 u87 87) u102 102),Z2169,Z2169⟩,⟨(R u126 Z2973 126),Z6658,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z904 u26 26),Z4214,Z7476,(R Z904 u26 26)⟩,⟨Z1471,Z4943,Z1471,Z1471⟩,⟨(R u109 Z2322 109),Z5653,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z6849 u94 94),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R (R Z6918 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z984 u87 87),Z4274,Z7523,(R Z984 u87 87)⟩,⟨Z1572,(R Z4970 u87 87),Z1572,Z1572⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z5683 u102 102),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z191,Z3574,(R (R Z7058 u16 16) u80 80),Z191⟩,⟨Z1097,Z4542,Z7667,Z1097⟩,⟨(R u107 Z1815 107),(R Z5214 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,(R Z5817 u102 102),Z2647,Z2647⟩⟩,⟨⟨(R Z401 u80 80),Z3793,(R (R Z7320 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1216,(R Z4746 u8 8),Z1216,Z1216⟩,⟨Z2026,(R Z5328 u87 87),Z2026,Z2026⟩,⟨Z2846,Z6354,Z2846,Z2846⟩⟩,⟨⟨(R Z614 u80 80),(R Z4034 u8 8),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z614 u80 80)⟩,⟨Z1395,(R Z4861 u8 8),Z1395,Z1395⟩,⟨(R u43 Z2225 43),Z5469,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z6768 u16 16) u80 80),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z6938,(R u1 Z45 1)⟩,⟨Z1001,Z4331,Z7574,Z1001⟩,⟨Z1610,(R Z5004 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2513 113),(R Z5717 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3619,Z7111,Z244⟩,⟨Z1113,Z4572,Z7706,Z1113⟩,⟨Z1863,Z5249,Z1863,Z1863⟩,⟨Z2676,Z5915,Z2676,Z2676⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3827,(R (R Z7336 u16 16) u80 80),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1249 u87 87),(R (R Z4785 u8 8) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2060,Z5368,Z2060,Z2060⟩,⟨Z2871,Z6494,Z2871,Z2871⟩⟩,⟨⟨(R u109 Z664 109),Z4081,Z7424,(R u109 Z664 109)⟩,⟨Z1423,(R Z4883 u8 8),Z1423,Z1423⟩,⟨(R u43 Z2246 43),Z5503,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3083,Z6788,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,Z6978,(R u1 Z104 1)⟩,⟨Z1023,(R Z4386 u87 87),Z7606,Z1023⟩,⟨Z1656,Z5024,Z1656,Z1656⟩,⟨(R u49 Z2531 49),(R Z5753 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3675,(R (R (R Z7179 u16 16) u80 80) u94 94),(R Z296 u102 102)⟩,⟨(R Z1142 u94 94),Z4612,(R Z7762 u64 64),(R Z1142 u94 94)⟩,⟨Z1886,Z5270,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R Z6066 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z3862,(R (R Z7355 u16 16) u80 80),Z512⟩,⟨(R u90 Z1287 90),(R Z4807 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2097 u102 102),(R Z5391 u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2891,(R Z6582 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4108,(R Z7457 u94 94),(R (R Z774 u80 80) u111 111)⟩,⟨(R u90 Z1452 90),Z4928,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2278 107),(R Z5546 u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),Z6813,(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z173,Z3519,Z7018,Z173⟩,⟨Z1040,Z4496,Z7644,Z1040⟩,⟨Z1742,Z5048,Z1742,Z1742⟩,⟨(R u49 Z2587 49),Z5780,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3733,(R (R Z7303 u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1161,Z4696,(R Z7791 u94 94),Z1161⟩,⟨Z1962,Z5299,Z1962,Z1962⟩,⟨Z2787,(R (R Z6238 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z567,(R (R Z3996 u8 8) u87 87),(R (R (R Z7376 u16 16) u64 64) u80 80),Z567⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4840 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2177,Z5443,Z2177,Z2177⟩,⟨(R u126 Z2984 126),(R Z6686 u64 64),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4224 u102 102),Z7483,(R Z908 u26 26)⟩,⟨Z1475,Z4947,Z1475,Z1475⟩,⟨(R u45 Z2330 45),Z5658,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6853 u94 94),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3300 127),(R Z6868 u64 64),(R u1 Z5 1)⟩,⟨(R u90 Z926 90),Z4238,Z7494,(R u90 Z926 90)⟩,⟨Z1503,Z4955,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5665,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z178,Z3536,(R Z7026 u64 64),Z178⟩,⟨Z1065,Z4514,Z7649,Z1065⟩,⟨Z1756,Z5197,Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R Z5792 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z3759,(R (R Z7309 u16 16) u80 80),Z380⟩,⟨Z1168,(R Z4734 u8 8),Z7805,Z1168⟩,⟨Z1968,(R Z5313 u87 87),Z1968,Z1968⟩,⟨Z2810,(R (R Z6262 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z588 u16 16),(R Z4010 u8 8),(R (R Z7384 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1371,(R Z4845 u8 8),Z1371,Z1371⟩,⟨(R Z2203 u110 110),Z5451,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z6722 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R (R Z6924 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z990,Z4294,Z7540,Z990⟩,⟨Z1578,(R Z4976 u87 87),Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z5695,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3589,(R (R Z7065 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1102,Z4556,Z7675,Z1102⟩,⟨Z1837,(R Z5223 u87 87),Z1837,Z1837⟩,⟨Z2654,(R Z5825 u102 102),Z2654,Z2654⟩⟩,⟨⟨Z406,Z3805,(R (R Z7325 u16 16) u80 80),Z406⟩,⟨(R Z1227 u8 8),(R (R Z4770 u8 8) u87 87),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2044 u111 111),Z5352,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2856,Z6425,Z2856,Z2856⟩⟩,⟨⟨(R u45 Z631 45),Z4056,(R Z7410 u64 64),(R u45 Z631 45)⟩,⟨Z1408,(R (R Z4868 u8 8) u102 102),Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z5477,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3052,(R (R Z6774 u16 16) u80 80),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R Z6945 u64 64),(R u65 Z66 65)⟩,⟨Z1006,Z4349,Z7591,Z1006⟩,⟨Z1625,Z5009,Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z5726 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3637,(R Z7139 u94 94),(R Z270 u8 8)⟩,⟨Z1121,(R Z4590 u102 102),(R Z7737 u94 94),Z1121⟩,⟨Z1870,Z5255,Z1870,Z1870⟩,⟨Z2681,Z5990,Z2681,Z2681⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3832,(R (R Z7341 u16 16) u80 80),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1254,(R (R Z4791 u8 8) u102 102),Z1254,Z1254⟩,⟨Z2080,Z5375,Z2080,Z2080⟩,⟨Z2876,Z6526,Z2876,Z2876⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),Z4088,Z7431,(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨(R Z1435 u26 26),(R Z4890 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2251 43),(R Z5533 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3096,Z6794,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R Z7000 u64 64),(R u65 Z125 65)⟩,⟨Z1028,(R Z4404 u87 87),Z7614,Z1028⟩,⟨(R Z1673 u94 94),(R Z5031 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2552 113),(R Z5761 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3686,(R Z7229 u94 94),(R Z321 u8 8)⟩,⟨Z1149,(R Z4636 u102 102),(R Z7776 u94 94),Z1149⟩,⟨(R u45 Z1892 45),(R Z5277 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2746,(R Z6098 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u107 Z542 107),Z3875,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u107 Z542 107)⟩,⟨(R u90 Z1341 90),(R (R Z4815 u8 8) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2102,Z5404,Z2102,Z2102⟩,⟨(R Z2942 u125 125),Z6606,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4196,(R Z7467 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1458,Z4933,Z1458,Z1458⟩,⟨(R u45 Z2301 45),(R Z5556 u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 Z3244 127),Z6823,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3304 126),(R Z6877 u64 64),(R u1 Z18 1)⟩,⟨Z959,Z4254,Z7502,Z959⟩,⟨(R (R Z1516 u94 94) u125 125),Z4960,(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5669,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z182,Z3548,(R Z7036 u64 64),Z182⟩,⟨(R Z1089 u87 87),(R Z4524 u102 102),(R Z7653 u94 94),(R Z1089 u87 87)⟩,⟨(R Z1780 u102 102),Z5204,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2617 113),Z5799,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z386,Z3763,(R (R Z7313 u16 16) u80 80),Z386⟩,⟨Z1203,(R Z4739 u8 8),(R Z7826 u64 64),Z1203⟩,⟨Z2008,Z5318,Z2008,Z2008⟩,⟨(R u127 Z2827 127),(R (R Z6278 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z593,(R (R Z4018 u8 8) u102 102),(R (R Z7388 u16 16) u80 80),Z593⟩,⟨Z1384,(R (R Z4851 u8 8) u102 102),Z1384,Z1384⟩,⟨(R u43 Z2213 43),Z5459,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3009 43),Z6733,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R (R Z6929 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z994,(R Z4316 u87 87),(R Z7560 u64 64),Z994⟩,⟨Z1586,(R Z4994 u102 102),Z1586,Z1586⟩,⟨(R u113 Z2506 113),Z5708,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3603,Z7075,(R u65 Z226 65)⟩,⟨Z1106,Z4562,Z7679,Z1106⟩,⟨Z1849,(R (R Z5227 u87 87) u102 102),Z1849,Z1849⟩,⟨Z2664,Z5843,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R (R Z7329 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1242,(R Z4775 u8 8),Z1242,Z1242⟩,⟨Z2049,Z5358,Z2049,Z2049⟩,⟨(R Z2864 u64 64),Z6454,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4064,(R Z7414 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1412,(R Z4872 u8 8),Z1412,Z1412⟩,⟨(R u107 Z2239 107),(R Z5484 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,(R (R (R Z6778 u16 16) u64 64) u80 80),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,Z6961,(R u65 Z70 65)⟩,⟨Z1016,Z4358,(R Z7598 u94 94),Z1016⟩,⟨Z1636,Z5015,Z1636,Z1636⟩,⟨(R u49 Z2524 49),Z5735,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3649,(R (R Z7144 u64 64) u94 94),(R u78 Z275 78)⟩,⟨Z1127,Z4598,Z7743,Z1127⟩,⟨Z1879,Z5261,Z1879,Z1879⟩,⟨(R u49 Z2699 49),Z6014,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3847,(R (R Z7345 u16 16) u80 80),(R u78 Z498 78)⟩,⟨(R Z1276 u26 26),(R Z4796 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2084,Z5379,Z2084,Z2084⟩,⟨Z2880,Z6546,Z2880,Z2880⟩⟩,⟨⟨(R Z746 u16 16),Z4098,(R Z7444 u94 94),(R Z746 u16 16)⟩,⟨Z1445,(R Z4898 u8 8),Z1445,Z1445⟩,⟨(R u107 Z2271 107),(R Z5537 u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3101,Z6801,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R Z7004 u94 94),(R u65 Z130 65)⟩,⟨Z1032,Z4472,Z7620,Z1032⟩,⟨Z1678,Z5037,Z1678,Z1678⟩,⟨(R u113 Z2556 113),Z5768,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3708,(R (R Z7294 u16 16) u80 80),Z328⟩,⟨Z1153,Z4660,(R Z7782 u94 94),Z1153⟩,⟨(R u109 Z1931 109),Z5282,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2759 u62 62),Z6178,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z3982 u8 8),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u107 Z551 107)⟩,⟨(R u90 Z1348 90),(R (R Z4819 u8 8) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5419 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6638,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4208,Z7471,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1468,Z4940,Z1468,Z1468⟩,⟨(R u45 Z2310 45),(R Z5577 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z6834,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3310,Z6889,(R u65 Z23 65)⟩,⟨Z971,Z4268,Z7512,Z971⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z4967 u87 87),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R (R Z2482 u110 110) u111 111),Z5677,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩⟩,⟨⟨Z187,Z3559,(R (R Z7055 u16 16) u80 80),Z187⟩,⟨(R Z1094 u87 87),Z4535,(R Z7657 u94 94),(R Z1094 u87 87)⟩,⟨(R u43 Z1801 43),Z5211,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2642,Z5807,Z2642,Z2642⟩⟩,⟨⟨Z395,Z3771,(R (R Z7317 u16 16) u80 80),Z395⟩,⟨Z1210,(R (R Z4743 u8 8) u102 102),Z7837,Z1210⟩,⟨Z2021,Z5322,Z2021,Z2021⟩,⟨Z2841,Z6318,Z2841,Z2841⟩⟩,⟨⟨Z611,(R Z4028 u8 8),(R (R Z7392 u16 16) u80 80),Z611⟩,⟨Z1392,(R Z4856 u8 8),Z1392,Z1392⟩,⟨(R u43 Z2222 43),Z5466,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z6765 u16 16) u80 80),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,Z6934,(R u1 Z42 1)⟩,⟨Z998,Z4328,Z7571,Z998⟩,⟨Z1604,Z4999,Z1604,Z1604⟩,⟨(R u113 Z2510 113),Z5712,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R Z7086 u94 94),(R u65 Z233 65)⟩,⟨Z1110,Z4569,Z7691,Z1110⟩,⟨Z1858,(R Z5232 u87 87),Z1858,Z1858⟩,⟨Z2673,Z5854,Z2673,Z2673⟩⟩,⟨⟨Z455,Z3823,(R (R Z7333 u16 16) u80 80),Z455⟩,⟨Z1246,(R Z4780 u8 8),Z1246,Z1246⟩,⟨Z2054,Z5364,Z2054,Z2054⟩,⟨Z2868,Z6478,Z2868,Z2868⟩⟩,⟨⟨(R u109 Z659 109),Z4076,Z7418,(R u109 Z659 109)⟩,⟨Z1420,(R (R Z4878 u8 8) u102 102),Z1420,Z1420⟩,⟨(R u43 Z2243 43),Z5496,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3076,Z6783,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,Z6972,(R u1 Z91 1)⟩,⟨Z1020,(R Z4380 u87 87),(R Z7602 u94 94),Z1020⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5021 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z5743,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z285,Z3656,(R (R Z7174 u16 16) u80 80),Z285⟩,⟨Z1134,Z4606,Z7754,Z1134⟩,⟨Z1883,Z5265,Z1883,Z1883⟩,⟨(R u113 Z2713 113),Z6042,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3859,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u78 Z503 78)⟩,⟨(R u90 Z1283 90),(R Z4803 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2094,Z5385,Z2094,Z2094⟩,⟨Z2884,(R Z6566 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z750,Z4103,(R Z7452 u64 64),Z750⟩,⟨Z1449,Z4925,Z1449,Z1449⟩,⟨(R u107 Z2275 107),(R (R Z5543 u87 87) u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3124 45),Z6810,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3505,Z7009,(R Z164 u8 8)⟩,⟨Z1037,Z4488,(R Z7629 u64 64),Z1037⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5043,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z5775,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z335,Z3719,(R (R Z7300 u16 16) u80 80),Z335⟩,⟨Z1158,Z4680,(R Z7787 u94 94),Z1158⟩,⟨Z1956,Z5293,Z1956,Z1956⟩,⟨(R u126 Z2775 126),Z6218,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z3990 u8 8),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u107 Z558 107)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4823 u8 8) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2172,(R Z5425 u87 87),Z2172,Z2172⟩,⟨(R u126 Z2978 126),(R Z6670 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z905 u26 26),Z4216,Z7479,(R Z905 u26 26)⟩,⟨Z1472,(R Z4944 u102 102),Z1472,Z1472⟩,⟨(R u109 Z2324 109),Z5654,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6850 u94 94),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R (R Z6919 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z985 u87 87),Z4276,(R Z7532 u94 94),(R Z985 u87 87)⟩,⟨Z1573,(R (R Z4971 u87 87) u102 102),Z1573,Z1573⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z5684 u102 102),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z192,Z3575,(R (R (R Z7059 u16 16) u80 80) u94 94),Z192⟩,⟨Z1098,Z4544,Z7668,Z1098⟩,⟨(R u107 Z1818 107),Z5216,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,(R Z5818 u102 102),Z2648,Z2648⟩⟩,⟨⟨Z402,Z3794,(R (R Z7321 u16 16) u80 80),Z402⟩,⟨Z1219,(R Z4747 u8 8),Z1219,Z1219⟩,⟨Z2032,(R Z5329 u87 87),Z2032,Z2032⟩,⟨Z2847,(R Z6366 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z615,(R Z4036 u8 8),Z7398,Z615⟩,⟨Z1397,(R Z4862 u8 8),Z1397,Z1397⟩,⟨(R u107 Z2226 107),Z5470,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),(R (R Z6769 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,Z6939,(R u65 Z62 65)⟩,⟨Z1002,Z4332,(R Z7577 u64 64),Z1002⟩,⟨(R u127 Z1611 127),Z5005,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2514 113),Z5719,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3620,Z7114,Z247⟩,⟨Z1114,Z4574,Z7707,Z1114⟩,⟨Z1864,(R Z5250 u102 102),Z1864,Z1864⟩,⟨Z2677,Z5954,Z2677,Z2677⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3828,(R (R Z7337 u16 16) u80 80),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1250 u87 87),(R Z4787 u8 8),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2061,Z5369,Z2061,Z2061⟩,⟨Z2872,(R Z6498 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z702 78),Z4082,(R Z7425 u94 94),(R u78 Z702 78)⟩,⟨Z1430,(R Z4884 u8 8),Z1430,Z1430⟩,⟨(R u43 Z2247 43),(R Z5521 u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3087,Z6789,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z6979,(R u65 Z115 65)⟩,⟨Z1024,(R Z4388 u87 87),Z7607,Z1024⟩,⟨Z1658,Z5025,Z1658,Z1658⟩,⟨(R u49 Z2532 49),Z5755,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3680,(R (R Z7182 u16 16) u80 80),Z300⟩,⟨(R Z1143 u94 94),(R Z4624 u102 102),(R Z7769 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,Z5271,Z1887,Z1887⟩,⟨(R u113 Z2726 113),Z6070,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3863,(R (R Z7356 u16 16) u80 80),(R u43 Z519 43)⟩,⟨Z1306,(R Z4808 u8 8),Z1306,Z1306⟩,⟨(R Z2098 u102 102),(R Z5392 u102 102),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2893,(R Z6586 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4110,(R Z7458 u94 94),(R (R Z775 u80 80) u111 111)⟩,⟨(R u90 Z1453 90),(R Z4929 u102 102),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2294,(R Z5547 u87 87),Z2294,Z2294⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z6814,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z174,Z3521,Z7020,Z174⟩,⟨Z1041,Z4498,Z7645,Z1041⟩,⟨Z1743,Z5051,Z1743,Z1743⟩,⟨(R u49 Z2588 49),Z5783,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3735,(R (R Z7304 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1162,Z4698,(R (R Z7793 u64 64) u94 94),Z1162⟩,⟨Z1964,Z5300,Z1964,Z1964⟩,⟨Z2790,(R (R Z6242 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z573,(R Z4002 u8 8),(R (R Z7377 u16 16) u80 80),Z573⟩,⟨Z1360,(R (R Z4841 u8 8) u102 102),Z1360,Z1360⟩,⟨Z2178,Z5444,Z2178,Z2178⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6710 u64 64),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u90 Z920 90),Z4228,(R Z7485 u64 64),(R u90 Z920 90)⟩,⟨Z1477,Z4948,Z1477,Z1477⟩,⟨(R u45 Z2331 45),Z5659,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3295 127),(R (R Z6855 u64 64) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3301 126),Z6870,(R u1 Z8 1)⟩,⟨Z932,Z4240,Z7496,Z932⟩,⟨Z1506,Z4956,Z1506,Z1506⟩,⟨Z2435,Z5666,Z2435,Z2435⟩⟩,⟨⟨Z179,Z3545,Z7031,Z179⟩,⟨Z1067,Z4516,Z7650,Z1067⟩,⟨Z1772,Z5198,Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R Z5793 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,Z3760,(R (R Z7310 u16 16) u80 80),Z382⟩,⟨Z1173,(R Z4735 u8 8),Z7818,Z1173⟩,⟨Z1969,Z5315,Z1969,Z1969⟩,⟨(R u127 Z2815 127),(R (R Z6266 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z589,(R Z4012 u8 8),(R (R Z7385 u16 16) u80 80),Z589⟩,⟨Z1381,(R Z4846 u8 8),Z1381,Z1381⟩,⟨(R Z2204 u110 110),Z5454,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2999,Z6724,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R (R Z6926 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z991,Z4296,(R Z7545 u64 64),Z991⟩,⟨Z1580,Z4991,Z1580,Z1580⟩,⟨(R u49 Z2497 49),Z5698,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3598,(R (R (R Z7067 u16 16) u64 64) u80 80),(R u1 Z206 1)⟩,⟨Z1103,(R Z4558 u102 102),Z7676,Z1103⟩,⟨Z1841,(R Z5224 u87 87),Z1841,Z1841⟩,⟨Z2660,(R Z5828 u102 102),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z414 1),Z3806,(R (R Z7326 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1238,(R Z4772 u8 8),Z1238,Z1238⟩,⟨(R Z2046 u111 111),Z5353,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2859,Z6426,Z2859,Z2859⟩⟩,⟨⟨(R u45 Z633 45),Z4058,Z7411,(R u45 Z633 45)⟩,⟨Z1409,(R Z4869 u8 8),Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z5478,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3054,(R (R Z6775 u16 16) u80 80),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R Z6950 u94 94),(R u65 Z67 65)⟩,⟨Z1007,Z4350,Z7592,Z1007⟩,⟨Z1626,Z5012,Z1626,Z1626⟩,⟨(R u113 Z2520 113),(R Z5727 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3639,(R Z7140 u94 94),(R (R Z271 u8 8) u14 14)⟩,⟨Z1122,(R Z4592 u102 102),(R Z7738 u94 94),Z1122⟩,⟨Z1873,Z5258,Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R Z5994 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3842,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u78 Z492 78)⟩,⟨Z1266,(R Z4793 u8 8),Z1266,Z1266⟩,⟨Z2081,Z5376,Z2081,Z2081⟩,⟨Z2877,(R Z6530 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4092 u102 102),(R Z7433 u64 64),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u90 Z1440 90),(R Z4891 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2252 43),(R (R Z5534 u87 87) u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3098,Z6795,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R Z7001 u94 94),(R u65 Z126 65)⟩,⟨Z1029,(R Z4408 u87 87),(R Z7617 u64 64),Z1029⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5032 u102 102),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2553 113),(R Z5762 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3688,Z7232,(R Z323 u8 8)⟩,⟨Z1150,(R Z4640 u102 102),(R Z7777 u94 94),Z1150⟩,⟨(R u45 Z1899 45),Z5278,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2750,Z6122,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z545 107),Z3881,(R (R (R Z7362 u16 16) u80 80) u94 94),(R u107 Z545 107)⟩,⟨(R u90 Z1342 90),(R (R Z4816 u8 8) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5405,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R Z6626 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4198 u87 87),Z7468,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1464,Z4934,Z1464,Z1464⟩,⟨(R u45 Z2306 45),(R (R Z5560 u87 87) u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3246 127),Z6824,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z3305 126),Z6878,(R u65 Z19 65)⟩,⟨Z960,Z4256,(R Z7503 u94 94),Z960⟩,⟨(R (R Z1517 u94 94) u125 125),Z4961,(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5674,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z184,Z3553,(R Z7044 u94 94),Z184⟩,⟨(R Z1090 u87 87),Z4528,(R Z7654 u94 94),(R Z1090 u87 87)⟩,⟨Z1781,Z5205,Z1781,Z1781⟩,⟨Z2626,Z5802,Z2626,Z2626⟩⟩,⟨⟨Z389,Z3764,(R (R Z7314 u16 16) u80 80),Z389⟩,⟨Z1205,(R Z4740 u8 8),Z7827,Z1205⟩,⟨Z2017,(R Z5319 u102 102),Z2017,Z2017⟩,⟨(R u127 Z2830 127),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z599,(R (R Z4020 u8 8) u102 102),(R (R Z7389 u16 16) u80 80),Z599⟩,⟨Z1385,(R Z4853 u8 8),Z1385,Z1385⟩,⟨(R u43 Z2214 43),Z5461,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3015 43),Z6736,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R (R (R Z6931 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z995,Z4322,Z7568,Z995⟩,⟨Z1589,Z4996,Z1589,Z1589⟩,⟨(R u113 Z2507 113),(R Z5709 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,Z7077,(R u65 Z227 65)⟩,⟨Z1107,Z4564,(R Z7681 u64 64),Z1107⟩,⟨Z1850,(R Z5228 u87 87),Z1850,Z1850⟩,⟨Z2666,Z5844,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R (R Z7330 u16 16) u80 80),(R u65 Z437 65)⟩,⟨Z1243,(R (R Z4776 u8 8) u102 102),Z1243,Z1243⟩,⟨Z2050,Z5359,Z2050,Z2050⟩,⟨(R Z2865 u64 64),(R Z6458 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4066 u87 87),Z7415,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1413,(R Z4873 u8 8),Z1413,Z1413⟩,⟨(R u107 Z2240 107),(R Z5485 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3073 u64 64),Z6779,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R Z6962 u94 94),(R u65 Z71 65)⟩,⟨Z1017,Z4360,(R Z7599 u94 94),Z1017⟩,⟨(R Z1646 u16 16),Z5016,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2525 49),Z5738,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3652,(R Z7151 u64 64),Z276⟩,⟨Z1128,Z4600,Z7748,Z1128⟩,⟨Z1880,Z5262,Z1880,Z1880⟩,⟨(R u49 Z2700 49),Z6022,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3848,(R (R Z7347 u16 16) u80 80),(R u90 Z499 90)⟩,⟨(R Z1278 u26 26),(R (R Z4799 u8 8) u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2085,(R Z5382 u102 102),Z2085,Z2085⟩,⟨Z2881,Z6550,Z2881,Z2881⟩⟩,⟨⟨(R Z747 u16 16),Z4100,Z7445,(R Z747 u16 16)⟩,⟨Z1446,Z4921,Z1446,Z1446⟩,⟨(R u107 Z2272 107),(R Z5538 u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3102,Z6806,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R Z7005 u94 94),Z139⟩,⟨Z1033,Z4474,(R Z7622 u64 64),Z1033⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5038,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),Z5769,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z330,Z3712,(R (R Z7295 u16 16) u80 80),Z330⟩,⟨Z1154,Z4664,(R Z7783 u94 94),Z1154⟩,⟨(R Z1939 u102 102),(R Z5286 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2762 126),(R Z6198 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z3984 u8 8),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u107 Z554 107)⟩,⟨(R u90 Z1349 90),(R (R Z4820 u8 8) u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5420 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6646,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4210,Z7474,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1469,Z4941,Z1469,Z1469⟩,⟨(R u45 Z2311 45),(R Z5578 u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z6839 u94 94),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R Z6892 u94 94),(R u65 Z24 65)⟩,⟨Z982,Z4270,Z7517,Z982⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R Z4968 u87 87),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R Z5681 u102 102),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z188,Z3560,(R (R Z7056 u16 16) u80 80),Z188⟩,⟨Z1095,Z4536,(R Z7658 u94 94),Z1095⟩,⟨(R u43 Z1802 43),Z5212,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2645,Z5808,Z2645,Z2645⟩⟩,⟨⟨Z398,Z3773,(R (R Z7318 u16 16) u80 80),Z398⟩,⟨Z1212,(R Z4744 u8 8),Z7843,Z1212⟩,⟨Z2022,Z5323,Z2022,Z2022⟩,⟨Z2843,Z6326,Z2843,Z2843⟩⟩,⟨⟨(R Z612 u80 80),(R Z4030 u8 8),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z612 u80 80)⟩,⟨Z1393,(R Z4859 u8 8),Z1393,Z1393⟩,⟨(R u43 Z2223 43),Z5467,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3033 107),(R (R Z6766 u16 16) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,Z6936,(R u1 Z43 1)⟩,⟨Z999,Z4329,Z7572,Z999⟩,⟨(R u127 Z1605 127),Z5002,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2511 113),Z5713,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3617,(R Z7098 u94 94),(R u65 Z237 65)⟩,⟨Z1111,Z4570,(R Z7696 u64 64),Z1111⟩,⟨Z1859,Z5247,Z1859,Z1859⟩,⟨Z2674,Z5857,Z2674,Z2674⟩⟩,⟨⟨Z459,Z3825,(R (R (R Z7334 u16 16) u80 80) u94 94),Z459⟩,⟨Z1247,(R Z4781 u8 8),Z1247,Z1247⟩,⟨Z2055,(R Z5365 u102 102),Z2055,Z2055⟩,⟨Z2869,Z6482,Z2869,Z2869⟩⟩,⟨⟨(R u109 Z660 109),Z4078,Z7419,(R u109 Z660 109)⟩,⟨Z1421,(R (R Z4879 u8 8) u102 102),Z1421,Z1421⟩,⟨(R u43 Z2244 43),Z5499,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3077 u64 64),(R Z6784 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R Z6973 u94 94),(R u1 Z92 1)⟩,⟨Z1021,(R Z4382 u87 87),(R (R Z7604 u64 64) u94 94),Z1021⟩,⟨(R (R Z1650 u16 16) u64 64),Z5022,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z5744,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3671,(R (R Z7175 u16 16) u80 80),(R u78 Z287 78)⟩,⟨Z1137,Z4608,(R Z7758 u64 64),Z1137⟩,⟨Z1884,Z5268,Z1884,Z1884⟩,⟨(R u113 Z2714 113),Z6054,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3860,(R (R (R Z7353 u16 16) u80 80) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1284 90),(R Z4804 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2095,Z5386,Z2095,Z2095⟩,⟨Z2886,(R Z6574 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4104,(R Z7455 u94 94),(R (R Z772 u80 80) u111 111)⟩,⟨(R u90 Z1450 90),Z4926,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2276 107),(R Z5544 u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3195 126),Z6811,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z165,Z3506,(R Z7015 u64 64),Z165⟩,⟨Z1038,Z4490,Z7637,Z1038⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5044,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2578 49),Z5776,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z341,Z3721,(R (R Z7301 u16 16) u80 80),Z341⟩,⟨Z1159,Z4684,(R Z7788 u94 94),Z1159⟩,⟨Z1959,Z5295,Z1959,Z1959⟩,⟨(R u126 Z2778 126),(R Z6230 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z559,(R Z3992 u8 8),(R (R Z7370 u16 16) u80 80),Z559⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4838 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2175,(R Z5426 u87 87),Z2175,Z2175⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6674,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z906,Z4218,Z7480,Z906⟩,⟨Z1473,Z4945,Z1473,Z1473⟩,⟨(R u109 Z2326 109),(R Z5655 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6851 u94 94),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R (R Z6920 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z986,Z4278,(R Z7533 u94 94),Z986⟩,⟨Z1574,(R Z4973 u87 87),Z1574,Z1574⟩,⟨(R u49 Z2490 49),Z5689,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z193,Z3578,(R (R Z7060 u16 16) u80 80),Z193⟩,⟨Z1099,Z4553,Z7669,Z1099⟩,⟨(R u107 Z1819 107),Z5217,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R Z5819 u102 102),Z2651,Z2651⟩⟩,⟨⟨(R Z403 u80 80),Z3797,(R (R Z7322 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R Z1222 u8 8),(R Z4748 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2035,(R Z5330 u87 87),Z2035,Z2035⟩,⟨Z2850,Z6382,Z2850,Z2850⟩⟩,⟨⟨(R Z616 u80 80),(R Z4038 u8 8),Z7399,(R Z616 u80 80)⟩,⟨Z1398,(R Z4863 u8 8),Z1398,Z1398⟩,⟨(R u107 Z2228 107),(R Z5473 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z6941,(R u65 Z63 65)⟩,⟨Z1003,(R Z4338 u102 102),Z7583,Z1003⟩,⟨(R u127 Z1614 127),Z5006,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2515 113),Z5720,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z257,Z3632,(R Z7119 u94 94),Z257⟩,⟨Z1115,Z4576,(R Z7711 u64 64),Z1115⟩,⟨Z1866,Z5252,Z1866,Z1866⟩,⟨Z2678,Z5962,Z2678,Z2678⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3829,(R (R Z7338 u16 16) u80 80),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1251 u87 87),(R Z4788 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2063,Z5370,Z2063,Z2063⟩,⟨Z2873,Z6510,Z2873,Z2873⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4083,Z7428,(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1431,(R Z4885 u8 8),Z1431,Z1431⟩,⟨(R u43 Z2248 43),(R Z5522 u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3089,Z6790,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R Z6981 u64 64),(R u65 Z116 65)⟩,⟨Z1025,(R (R Z4392 u87 87) u102 102),(R Z7611 u64 64),Z1025⟩,⟨Z1660,Z5026,Z1660,Z1660⟩,⟨(R u113 Z2549 113),Z5756,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3682,(R (R Z7183 u16 16) u80 80),Z314⟩,⟨(R Z1145 u94 94),(R Z4626 u102 102),(R Z7771 u94 94),(R Z1145 u94 94)⟩,⟨Z1888,Z5272,Z1888,Z1888⟩,⟨(R Z2731 u125 125),Z6078,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u43 Z522 43),Z3864,(R (R Z7357 u16 16) u80 80),(R u43 Z522 43)⟩,⟨(R u90 Z1335 90),(R Z4809 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2099 u102 102),(R Z5393 u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u49 Z2902 49),(R Z6590 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z776 u111 111),Z4112,(R (R Z7460 u64 64) u94 94),(R Z776 u111 111)⟩,⟨(R u90 Z1454 90),Z4930,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2298 45),(R Z5548 u87 87),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z6820 u94 94),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z175,Z3524,(R Z7021 u64 64),Z175⟩,⟨Z1044,Z4500,Z7646,Z1044⟩,⟨Z1749,Z5193,Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R Z5789 u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3737,(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z350 u87 87)⟩,⟨Z1164,Z4700,(R (R Z7795 u64 64) u94 94),Z1164⟩,⟨Z1965,Z5303,Z1965,Z1965⟩,⟨Z2791,(R (R Z6246 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z579,(R Z4004 u8 8),(R (R Z7378 u16 16) u80 80),Z579⟩,⟨Z1361,(R Z4842 u8 8),Z1361,Z1361⟩,⟨Z2197,(R Z5446 u102 102),Z2197,Z2197⟩,⟨(R u90 Z2988 90),(R (R Z6715 u16 16) u80 80),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z921,Z4232,Z7489,Z921⟩,⟨Z1487,Z4949,Z1487,Z1487⟩,⟨(R u45 Z2334 45),Z5660,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3297 127),Z6856,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33215 ok33215)
