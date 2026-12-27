import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s21249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954849988058529820) (lf 57349) (lf 57349)) (node (lf 59927477723179) (lf 15839518828) (lf 59927477723179) (lf 59927477723179)) (node (lf 581655) (lf 103365502009386) (lf 581655) (lf 581655)) (lf 1693419988264583272)) (node (node (lf 1006739467) (lf 10603626526) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 6272631652368769122316) (lf 11879686289) (lf 11879686289)) (node (lf 15101305037) (lf 13153992772) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 44533509398541) (lf 1135030259721961524) (lf 44533509398541) (lf 44533509398541)) (node (lf 97926681115941660810297348) (lf 801728704534691860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527) (lf 3342697)) (node (node (lf 105014166282383) (lf 1135019264605519936) (lf 105014166282383) (lf 105014166282383)) (node (lf 130305886822541) (lf 1062957274937262148) (lf 130305886822541) (lf 130305886822541)) (lf 132507192090831) (lf 17047249022))) (node (node (node (lf 1089541) (lf 442396) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 10738532360) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777753) (lf 7231970450385677025328) (lf 1777753) (lf 1777753)) (lf 14020088513050675347548)) (node (node (lf 42334217707533) (lf 139648580960286) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325524299813) (lf 7231916387398939181068) (lf 64325524299813) (lf 64325524299813)) (lf 1585320401457348696) (lf 3350935)) (node (node (lf 720655664502898824) (lf 139646432968758) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 13490512007) (lf 104463537258516) (lf 13490512007) (lf 13490512007)) (lf 1925227) (lf 3539321)) (node (node (lf 1400995) (lf 1135039055815114816) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 93469494558756) (lf 131405532684431) (lf 131405532684431)) (lf 62129856913457) (lf 927820693310242832))) (node (node (node (lf 11074183301) (lf 123151745286172) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 8560081958509419560968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 761883) (lf 127555160834096) (lf 761883) (lf 761883)) (lf 14093884496544902398014)) (node (node (lf 918813498284261508) (lf 11543150636) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2064573) (lf 9395896332) (lf 2064573) (lf 2064573)) (lf 1925351) (lf 3457357)) (node (node (lf 1237139) (lf 116561923440716) (lf 1237139) (lf 1237139)) (node (lf 128106595131529) (lf 765703206855852070) (lf 128106595131529) (lf 128106595131529)) (lf 62129722466349) (lf 107212047908880)) (node (node (lf 11879637129) (lf 9298240000213807661152) (lf 11879637129) (lf 11879637129)) (node (lf 53331750395977) (lf 8707745998485074772004) (lf 53331750395977) (lf 53331750395977)) (lf 1085498367919587504) (lf 109960827043856))) (node (node (node (lf 1188959098322862084) (lf 1144026463994478620) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2886000655) (lf 720654015100207116) (lf 2886000655) (lf 2886000655)) (node (lf 2056395) (lf 1062952873400860732) (lf 2056395) (lf 2056395)) (lf 3326217)) (node (node (lf 113810124955783) (lf 16107044916) (lf 113810124955783) (lf 113810124955783)) (node (lf 17047216286) (lf 8560027918612425900046) (lf 17047216286) (lf 17047216286)) (lf 15906709733) (lf 3424599)) (node (node (lf 10671579275) (lf 16107110512) (lf 10671579275) (lf 10671579275)) (node (lf 1679437) (lf 1062946279820984368) (lf 1679437) (lf 1679437)) (lf 139104127590605) (lf 10939269174)) (node (node (lf 1400875) (lf 950362886474530852) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 7231970444888118886438) (lf 1744981) (lf 1744981)) (lf 139104664461525) (lf 1143993478645547024)))) (node (node (node (node (lf 1138821) (lf 11543085084) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 6493884492663606050824) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827033) (lf 8707746001783609655338) (lf 1827033) (lf 1827033)) (lf 1693419988130267224)) (node (node (lf 10403029131) (lf 10603642910) (lf 10403029131) (lf 10403029131)) (node (lf 131953275011216) (lf 738667310071709708) (lf 131953275011216) (lf 131953275011216)) (node (lf 16980353229) (lf 15838576720) (lf 16980353229) (lf 16980353229)) (lf 3522847)) (node (node (lf 10035389090457605750792) (lf 16107044918) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 117111478853765) (lf 738671708118220820) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959) (lf 3375473)) (node (node (lf 8191210140627843104918) (lf 1080977167783411776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1062962225558880396) (lf 1062977066146562152) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203773485263) (lf 112163272884288))) (node (node (node (lf 4630585349) (lf 13690830876) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884139) (lf 8560027915313891016712) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510288969) (lf 8781496952580097933360) (lf 6510288969) (lf 6510288969)) (lf 139105067245805)) (node (node (lf 81000834017446539126980612) (lf 954849988058808350) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503480342) (lf 96766418878476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1013431976714764448) (lf 3473729)) (node (node (lf 792721505079361672) (lf 13690830912) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1646665) (lf 134150351650836) (lf 1646665) (lf 1646665)) (lf 16846266603) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 7600977402648716738632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998018190) (lf 7010564478907416199204) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129722499121) (lf 1134986279256293392))) (node (node (node (lf 1105927) (lf 139646432968732) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 846751502105542664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 614427) (lf 103366038880306) (lf 614427) (lf 614427)) (lf 140204578889919)) (node (node (lf 918828891648401540) (lf 138550008840236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35738356211743) (lf 129751768203276) (lf 35738356211743) (lf 35738356211743)) (lf 1925315) (lf 3440975)) (node (node (lf 10671546503) (lf 139651667968076) (lf 10671546503) (lf 10671546503)) (node (lf 8560262138234951729288) (lf 11141382182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110016824868412175078228012) (lf 13086752796)) (node (node (lf 15637733513) (lf 1062972117136277518) (lf 15637733513) (lf 15637733513)) (node (lf 53331750395921) (lf 8707908128071660404772) (lf 53331750395921) (lf 53331750395921)) (lf 16577896691) (lf 123154966773776))) (node (node (node (lf 1188989885118226436) (lf 1144027563506122780) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449403407) (lf 6936615359831718608908) (lf 7449403407) (lf 7449403407)) (node (lf 1810525) (lf 8781695117560772362300) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 927828394321764490) (lf 112155286831156) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1441187619047702576) (lf 6936768483318561112078) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16443613413) (lf 3318163)) (node (node (lf 10478164998020038606868) (lf 918844280247222336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 59928820162573) (lf 1098976176351641650) (lf 59928820162573) (lf 59928820162573)) (lf 9298240007368016167116) (lf 548928)) (node (node (lf 1053936882281627786) (lf 1004399485335765034) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726248130400632852) (lf 134151559610406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706416615636) (lf 8265060158517142978576)))) (node (node (node (node (lf 1138823) (lf 1080958476085461020) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 76974940848136) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728711) (lf 11409162282) (lf 1728711) (lf 1728711)) (lf 8523833451)) (node (node (lf 11476787339) (lf 10603724830) (lf 11476787339) (lf 11476787339)) (node (lf 133052920774802) (lf 6936723446222775697420) (lf 133052920774802) (lf 133052920774802)) (node (lf 778271) (lf 130857453863016) (lf 778271) (lf 778271)) (lf 3326245)) (node (node (lf 88520417992841) (lf 109955995140150) (lf 88520417992841) (lf 88520417992841)) (node (lf 7822338331541218279556) (lf 6936768486617095995412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528037642313) (lf 3506545)) (node (node (lf 15100813471) (lf 116556286296128) (lf 15100813471) (lf 15100813471)) (node (lf 1695823) (lf 6936723459416915230756) (lf 1695823) (lf 1695823)) (lf 1144046262788374734) (lf 131954482479168))) (node (node (node (lf 4630814725) (lf 16107044892) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 7231889363602151653384) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564368585) (lf 104465416306736) (lf 14564368585) (lf 14564368585)) (lf 1139548161054703836)) (node (node (lf 95117487743115) (lf 1144001175226941470) (lf 95117487743115) (lf 95117487743115)) (node (lf 68723839311925) (lf 8707709956493916209164) (lf 68723839311925) (lf 68723839311925)) (lf 843877) (lf 3195205)) (node (node (lf 7748434236364146507923) (lf 16107044928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535120437257) (lf 801730904363253796) (lf 44535120437257) (lf 44535120437257)) (lf 16040943819) (lf 3383707)) (node (node (lf 15369347237) (lf 8855365006862502707272) (lf 15369347237) (lf 15369347237)) (node (lf 62127843434573) (lf 846766895268331556) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488242360368) (lf 7600833256674315042832))) (node (node (node (lf 11208302727) (lf 109959216431132) (lf 11208302727) (lf 11208302727)) (node (lf 3288686607) (lf 103363220307976) (lf 3288686607) (lf 3288686607)) (node (lf 1810635) (lf 11946033202) (lf 1810635) (lf 1810635)) (lf 1148555360443547838)) (node (node (lf 5301739535) (lf 4295409716) (lf 5301739535) (lf 5301739535)) (node (lf 69823350956063) (lf 738678309348737038) (lf 69823350956063) (lf 69823350956063)) (lf 7315726437) (lf 3293521)) (node (node (lf 1220745) (lf 131955623329876) (lf 1220745) (lf 1220745)) (node (lf 5302231115) (lf 882798996190953514) (lf 5302231115) (lf 5302231115)) (lf 139104127639757) (lf 89620801388574)) (node (node (lf 1351817) (lf 116010423418930) (lf 1351817) (lf 1351817)) (node (lf 62127843385361) (lf 129753378816036) (lf 62127843385361) (lf 62127843385361)) (lf 16846315699) (lf 139647641436176))) (node (node (node (lf 13490004103) (lf 1135023662652096540) (lf 13490004103) (lf 13490004103)) (node (lf 3288702993) (lf 738678309214519308) (lf 3288702993) (lf 3288702993)) (node (lf 6510321693) (lf 130854501072956) (lf 6510321693) (lf 6510321693)) (lf 3440913)) (node (node (lf 9346855575561) (lf 138546787123252) (lf 9346855575561) (lf 9346855575561)) (node (lf 175926223011888) (lf 7010609502809062080526) (lf 175926223011888) (lf 175926223011888)) (lf 16443547813) (lf 3473761)) (node (node (lf 34636696870935) (lf 109959216431168) (lf 34636696870935) (lf 34636696870935)) (node (lf 100344827939109294114947084) (lf 1062952876890751036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298226494919463764140) (lf 13826023502)) (node (node (lf 26941055131685) (lf 950362887279837232) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406036) (lf 96768432144426) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523817079) (lf 1008885489422041104)))) (node (node (node (node (lf 1204363) (lf 116553870114844) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 738678308946083848) (lf 97318390292645) (lf 97318390292645)) (node (lf 2023623) (lf 130853293113386) (lf 2023623) (lf 2023623)) (lf 17114816755)) (node (node (lf 7453250302387237781643) (lf 123155906297886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 8560054939110678544396) (lf 29140480991253) (lf 29140480991253)) (lf 1826975) (lf 3309873)) (node (node (lf 97316510998665) (lf 123151745286198) (lf 97316510998665) (lf 97316510998665)) (node (lf 1630279) (lf 97866467393556) (lf 1630279) (lf 1630279)) (lf 16175145189) (lf 3408249)) (node (node (lf 303139) (lf 123153356161088) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465358) (lf 7231889378995314442276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946281) (lf 9663905808))) (node (node (node (lf 13221568645) (lf 109955995140124) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 93467615510536) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777865) (lf 107763951239216) (lf 1777865) (lf 1777865)) (lf 9335178535360133824700)) (node (node (lf 112709673787525) (lf 7822347315643144585246) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661785629) (lf 8707745985290935238668) (lf 33538661785629) (lf 33538661785629)) (lf 1925349) (lf 3424585)) (node (node (lf 14295408773) (lf 113263120072776) (lf 14295408773) (lf 14295408773)) (node (lf 99135754527527676485877768) (lf 90170691551268) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9224444023324234301610) (lf 3506559)) (node (node (lf 1368229) (lf 8855446073854818779212) (lf 1368229) (lf 1368229)) (node (lf 44535523123217) (lf 103365099356196) (lf 44535523123217) (lf 44535523123217)) (lf 132507192074417) (lf 1134986279256490000))) (node (node (node (lf 11208417415) (lf 1008918473160097820) (lf 11208417415) (lf 11208417415)) (node (lf 7449485351) (lf 882780299124572168) (lf 7449485351) (lf 7449485351)) (node (lf 1826971) (lf 8781505966376422457404) (lf 1826971) (lf 1826971)) (lf 3514795)) (node (node (lf 87420906365063) (lf 13690830900) (lf 87420906365063) (lf 87420906365063)) (node (lf 8523341855) (lf 855771899660582926) (lf 8523341855) (lf 8523341855)) (lf 7315693637) (lf 3473749)) (node (node (lf 972865490509791368) (lf 131956428636256) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 15772278987) (lf 11409817642) (lf 15772278987) (lf 15772278987)) (lf 132507057823949) (lf 1597492)) (node (node (lf 1908913) (lf 1826976) (lf 1908913) (lf 1908913)) (node (lf 1745107) (lf 6936768496512700645414) (lf 1745107) (lf 1745107)) (lf 68727597867061) (lf 1008885487811166224))) (node (node (node (lf 13490069641) (lf 1135039055815114780) (lf 13490069641) (lf 13490069641)) (node (lf 35737416605713) (lf 882793497290637324) (lf 35737416605713) (lf 35737416605713)) (node (lf 8389369933) (lf 1044939574134571070) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 44531361898505) (lf 1008919572671742004) (lf 44531361898505) (lf 44531361898505)) (node (lf 1663171) (lf 855761999895183374) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3162467)) (node (node (lf 10551960982613777367054) (lf 954875276826345536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713566560397) (lf 104464342712382) (lf 112713566560397) (lf 112713566560397)) (lf 8523751535) (lf 1335416)) (node (node (lf 33538124898341) (lf 14966734898) (lf 33538124898341) (lf 33538124898341)) (node (lf 729111) (lf 846770193803214890) (lf 729111) (lf 729111)) (lf 17114783975) (lf 86865713807388))))) (node (node (node (node (node (lf 90117) (lf 1008893184392282140) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 16376291444) (lf 59926403964941) (lf 59926403964941)) (node (lf 974871) (lf 104465013653546) (lf 974871) (lf 974871)) (lf 1693419988264583256)) (node (node (lf 2885787659) (lf 86865713987614) (lf 2885787659) (lf 2885787659)) (node (lf 16174686381) (lf 6493992581253686394892) (lf 16174686381) (lf 16174686381)) (node (lf 16980386013) (lf 8707908145663846449220) (lf 16980386013) (lf 16980386013)) (lf 3440927)) (node (node (lf 44533509398537) (lf 524342) (lf 44533509398537) (lf 44533509398537)) (node (lf 117111747322053) (lf 1098966279941685268) (lf 117111747322053) (lf 117111747322053)) (lf 16040911047) (lf 3178861)) (node (node (lf 105014032031887) (lf 1144026463994478656) (lf 105014032031887) (lf 105014032031887)) (node (lf 130306960629901) (lf 127554087092304) (lf 130306960629901) (lf 130306960629901)) (lf 140203907735783) (lf 109962102112320))) (node (node (node (lf 872488965) (lf 4295409692) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 6272631650169745866760) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510288981) (lf 846773492338098224) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675216444)) (node (node (lf 42334217805837) (lf 900806791725056030) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299797) (lf 792710505600253964) (lf 64325524299797) (lf 64325524299797)) (lf 1585320401457348688) (lf 3375425)) (node (node (lf 792713258540826760) (lf 1144030862041055286) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 15503843527) (lf 1098959680724140052) (lf 15503843527) (lf 15503843527)) (lf 7449976939) (lf 3187075)) (node (node (lf 1466531) (lf 138546787582016) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 6936768495413189017636) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129856716849) (lf 1008885487810871312))) (node (node (node (lf 13221666949) (lf 131948912050204) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 8707655911099364409352) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 680011) (lf 129754184122416) (lf 680011) (lf 680011)) (lf 14093884496544365527102)) (node (node (lf 7527046280383705464964) (lf 11543167020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16912982188) (lf 8707908114877520871436) (lf 16912982188) (lf 16912982188)) (lf 1990887) (lf 3490125)) (node (node (lf 1302679) (lf 123158993305676) (lf 1302679) (lf 1302679)) (node (lf 1044953874296258756) (lf 792724804620124198) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 68726792233005) (lf 1335324)) (node (node (lf 15637815463) (lf 116007872626700) (lf 15637815463) (lf 15637815463)) (node (lf 62127843418185) (lf 1062939679261327396) (lf 62127843418185) (lf 62127843418185)) (lf 132507124990128) (lf 112159850332176))) (node (node (node (lf 9740205138888510980100) (lf 954876376337989660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449436199) (lf 6051171644292049518604) (lf 7449436199) (lf 7449436199)) (node (lf 1663131) (lf 1071960072789819452) (lf 1663131) (lf 1663131)) (lf 3178765)) (node (node (lf 711647915559436422) (lf 983092) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 17047216286) (lf 90169483231246) (lf 17047216286) (lf 17047216286)) (lf 16443580645) (lf 3490135)) (node (node (lf 33537050976269) (lf 16912449656) (lf 33537050976269) (lf 33537050976269)) (node (lf 59928551710789) (lf 1071953479075741744) (lf 59928551710789) (lf 59928551710789)) (lf 139104127590573) (lf 10939727926)) (node (node (lf 10994736873683535806474) (lf 1004406082002976804) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 64327135043605) (lf 8781496947082539794470) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980628) (lf 7527172381168909221904)))) (node (node (node (node (lf 1204357) (lf 900814488306286620) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 6936606350433440595976) (lf 33538393350157) (lf 33538393350157)) (node (lf 1777863) (lf 107763548586026) (lf 1777863) (lf 1777863)) (lf 2056315)) (node (node (lf 11476770955) (lf 86865714003998) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 8560027917512914272268) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 15972810832) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 79724190736521) (lf 983094) (lf 79724190736521) (lf 79724190736521)) (node (lf 125908377247941) (lf 90169885884436) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 3441009)) (node (node (lf 8191210140627843104910) (lf 1144027563506122816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1062970472097464460) (lf 15570567272) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140203773452495) (lf 113260637044800))) (node (node (node (lf 2483134469) (lf 13825064988) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 8707601867903835865096) (lf 130303739125901) (lf 130303739125901)) (node (lf 8120967257) (lf 9002857881465015205936) (lf 8120967257) (lf 8120967257)) (lf 139105067245757)) (node (node (lf 81000834017453136398098442) (lf 1008893184392560670) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1548349) (lf 7231970430594467725324) (lf 1548349) (lf 1548349)) (lf 1013431976714764448) (lf 3506497)) (node (node (lf 10403094675) (lf 13825065024) (lf 10403094675) (lf 10403094675)) (node (lf 40136939708425) (lf 747687708834709540) (lf 40136939708425) (lf 40136939708425)) (lf 15906726091) (lf 3441021)) (node (node (lf 10773348927598900822020) (lf 8265060189303468556360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8781650092016033906830) (lf 801730898994544676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129454063665) (lf 86871082516496))) (node (node (node (lf 1006706695) (lf 918844280247222300) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 8560136001704948105224) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1007643) (lf 9002866889763781591090) (lf 1007643) (lf 1007643)) (lf 140204578824383)) (node (node (lf 1171471) (lf 8855355984270085161004) (lf 1171471) (lf 1171471)) (node (lf 69823350956087) (lf 130851279847436) (lf 69823350956087) (lf 69823350956087)) (lf 1925283) (lf 3457359)) (node (node (lf 1237141) (lf 123159127523406) (lf 1237141) (lf 1237141)) (node (lf 1044953874296258696) (lf 792727003643379754) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104396091627) (lf 112161125400604)) (node (node (lf 1450149) (lf 116009215361044) (lf 1450149) (lf 1450149)) (node (lf 62127843418129) (lf 8781695104366632828964) (lf 62127843418129) (lf 62127843418129)) (lf 16846332147) (lf 131951059927056))) (node (node (node (lf 9731907719) (lf 1008922871206674460) (lf 9731907719) (lf 9731907719)) (node (lf 11142328850567661961230) (lf 639588118269378572) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 6510321749) (lf 127555966140476) (lf 6510321749) (lf 6510321749)) (lf 3326221)) (node (node (lf 927828394321764486) (lf 116553870213172) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 175926223028284) (lf 792711605111881742) (lf 175926223028284) (lf 175926223028284)) (lf 15906676933) (lf 3375457)) (node (node (lf 10478164998020038606860) (lf 954873077803057216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 59928551661581) (lf 11946688562) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167084) (lf 1597504)) (node (node (lf 1053936882281627786) (lf 1004406082405629994) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 134704470204565) (lf 6936768498711723900970) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980628) (lf 8855355968876922372112)))) (node (node (node (node (lf 1204359) (lf 426012) (lf 1204359) (lf 1204359)) (node (lf 59927477723173) (lf 720654014831771656) (lf 59927477723173) (lf 59927477723173)) (node (lf 2023635) (lf 8707908131370195288106) (lf 2023635) (lf 2023635)) (lf 17114833147)) (node (node (lf 13624270987) (lf 112160789856286) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834789) (lf 6494019602851450667020) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843423) (lf 130857722298476) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 97316511015049) (lf 112155286831158) (lf 97316511015049) (lf 97316511015049)) (node (lf 8412634141899923931268) (lf 96766955749396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282160193960349040712) (lf 3539313)) (node (node (lf 123705863954577) (lf 1135023662652096576) (lf 123705863954577) (lf 123705863954577)) (node (lf 61028331806735) (lf 91270471270436) (lf 61028331806735) (lf 61028331806735)) (lf 1144046262788341966) (lf 711647907975233552))) (node (node (node (lf 9463472261) (lf 983068) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 765686708812726280) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777877) (lf 882802289357127728) (lf 1777877) (lf 1777877)) (lf 1139548161054703804)) (node (node (lf 112709673787531) (lf 7822320294045380313118) (lf 112709673787531) (lf 112709673787531)) (node (lf 35738221912093) (lf 8781496932788888633356) (lf 35738221912093) (lf 35738221912093)) (lf 876647) (lf 3227973)) (node (node (lf 1220629) (lf 983104) (lf 1220629) (lf 1220629)) (node (lf 57729259970569) (lf 846766900637040676) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 3408255)) (node (node (lf 1026915284114751620) (lf 8855446071655795523656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535523155985) (lf 8560136017098110894116) (lf 44535523155985) (lf 44535523155985)) (lf 13577312604388730732592) (lf 9664102416))) (node (node (node (lf 10134610055) (lf 1135017065582231580) (lf 10134610055) (lf 10134610055)) (node (lf 7449485355) (lf 7231979435594699227144) (lf 7449485355) (lf 7449485355)) (node (lf 2056413) (lf 130853829984306) (lf 2056413) (lf 2056413)) (lf 1148555359906676926)) (node (node (lf 5301854223) (lf 8053506100) (lf 5301854223) (lf 5301854223)) (node (lf 4228309023) (lf 747685508603494414) (lf 4228309023) (lf 4228309023)) (lf 7047258181) (lf 3375445)) (node (node (lf 1777813) (lf 14228062292) (lf 1777813) (lf 1777813)) (node (lf 13893214411) (lf 1044928582776586282) (lf 13893214411) (lf 13893214411)) (lf 139104127639725) (lf 954852741804097566)) (node (node (lf 1908901) (lf 122608164274236) (lf 1908901) (lf 1908901)) (node (lf 62128917192721) (lf 130852890460196) (lf 62128917192721) (lf 62128917192721)) (lf 9224480056519836713138) (lf 900799095143661584))) (node (node (node (lf 9731907717) (lf 1135030259721961500) (lf 9731907717) (lf 9731907717)) (node (lf 4362477585) (lf 765699906978791436) (lf 4362477585) (lf 4362477585)) (node (lf 6241820749) (lf 134153036005436) (lf 6241820749) (lf 6241820749)) (lf 3457297)) (node (node (lf 26939175854093) (lf 139646432968756) (lf 26939175854093) (lf 26939175854093)) (node (lf 565315) (lf 7231970431693979353102) (lf 565315) (lf 565315)) (lf 15369543845) (lf 3490145)) (node (node (lf 10551960965571011592206) (lf 1135017065582231616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939107644646129676) (lf 1071960076145508412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9298240007367613317292) (lf 14228676692)) (node (node (lf 33538393350187) (lf 1004406082808283184) (lf 33538393350187) (lf 33538393350187)) (node (lf 9002984002601856041108) (lf 97867943788586) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147447) (lf 1134986279257047056)))) (node (node (node (node (lf 1335435) (lf 8053489692) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 747685508200841224) (lf 103915728511147) (lf 103915728511147)) (node (lf 1630359) (lf 134151828045866) (lf 1630359) (lf 1630359)) (lf 17114816747)) (node (node (lf 1155085) (lf 131951999451166) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 8707628891700623392780) (lf 64324987412517) (lf 64324987412517)) (lf 1843297) (lf 3359031)) (node (node (lf 97317584773261) (lf 131948912050230) (lf 97317584773261) (lf 97317584773261)) (node (lf 5302198343) (lf 9002857866071852417044) (lf 5302198343) (lf 5302198343)) (lf 15638241481) (lf 3424633)) (node (node (lf 352291) (lf 1135030259721961536) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 765702101975515172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946257) (lf 79169132396560))) (node (node (node (lf 10000375941) (lf 112155286831132) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 6936768480020026228744) (lf 130304812884133) (lf 130304812884133)) (node (lf 761939) (lf 1044931877553176624) (lf 761939) (lf 761939)) (lf 1139544861982818492)) (node (node (lf 112711552868493) (lf 9371900839435329765406) (lf 112711552868493) (lf 112711552868493)) (node (lf 68723570810909) (lf 107761535320076) (lf 68723570810909) (lf 68723570810909)) (lf 1990885) (lf 3457353)) (node (node (lf 116558232961156) (lf 123158724870216) (lf 116558232961156) (lf 116558232961156)) (node (lf 128106595147973) (lf 1062939682751217700) (lf 128106595147973) (lf 128106595147973)) (lf 1941613) (lf 3539327)) (node (node (lf 11208532105) (lf 9298113889528636407886) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192783) (lf 9002866882067200196644) (lf 62128917192783) (lf 62128917192783)) (lf 132507057856689) (lf 9664118800))) (node (node (node (lf 13356032135) (lf 1080976068271767580) (lf 13356032135) (lf 13356032135)) (node (lf 7449600049) (lf 8707745983091911983112) (lf 7449600049) (lf 7449600049)) (node (lf 1728715) (lf 104466221613116) (lf 1728715) (lf 1728715)) (lf 3211529)) (node (node (lf 113809185431687) (lf 13825065012) (lf 113809185431687) (lf 113809185431687)) (node (lf 1564830) (lf 1071944681774759950) (lf 1564830) (lf 1564830)) (lf 7315693605) (lf 3490133)) (node (node (lf 1269787) (lf 15033368672) (lf 1269787) (lf 1269787)) (node (lf 13893197963) (lf 846773497706807344) (lf 13893197963) (lf 13893197963)) (lf 139104396091597) (lf 10939727924)) (node (node (lf 15637815433) (lf 1004396186398179364) (lf 15637815433) (lf 15637815433)) (node (lf 1728707) (lf 96768163708966) (lf 1728707) (lf 1728707)) (lf 66528305913909) (lf 1080943082922835984))) (node (node (node (lf 13490069641) (lf 1144046255204073500) (lf 13490069641) (lf 13490069641)) (node (lf 62125695672337) (lf 87970326118412) (lf 62125695672337) (lf 62125695672337)) (node (lf 6241755165) (lf 1098982770468323390) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 44533509398543) (lf 1008922871206674484) (lf 44533509398543) (lf 44533509398543)) (node (lf 1613893) (lf 9530114062) (lf 1613893) (lf 1613893)) (lf 16040927463) (lf 3211625)) (node (node (lf 88521357615247) (lf 1008918473160097856) (lf 88521357615247) (lf 88521357615247)) (node (lf 130305886871693) (lf 1062953976402378814) (lf 130305886871693) (lf 130305886871693)) (lf 7584211023) (lf 1597560)) (node (node (lf 24741897609229) (lf 1062972120223285308) (lf 24741897609229) (lf 24741897609229)) (node (lf 680007) (lf 8560136020396645777450) (lf 680007) (lf 680007)) (lf 139654554599654) (lf 900806791724777500))))) (node (node (node (node (node (lf 90119) (lf 1134993975837704220) (lf 90119) (lf 90119)) (node (lf 33538393350181) (lf 16376389748) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511432038938879508502) (lf 882798990822244394) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13872496543863466164312)) (node (node (lf 2885804043) (lf 954849988058710046) (lf 2885804043) (lf 2885804043)) (node (lf 132503030833297) (lf 6936714439023520940044) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804045) (lf 129755526299716) (lf 14832804045) (lf 14832804045)) (lf 3473695)) (node (node (lf 10035244958226898321416) (lf 14227767350) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 112713432342661) (lf 10738630676) (lf 112713432342661) (lf 112713432342661)) (lf 16040911015) (lf 3244397)) (node (node (lf 105014031999119) (lf 954876376337989696) (lf 105014031999119) (lf 105014031999119)) (node (lf 1062970472097464516) (lf 129753110380624) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192058063) (lf 109964249595968))) (node (node (node (lf 1409359877) (lf 524316) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 6936714436824497684488) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973385289) (lf 8560136023695180660784) (lf 5973385289) (lf 5973385289)) (lf 14020088513050138345532)) (node (node (lf 80999653353768227677749252) (lf 918821190502973470) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987297813) (lf 8560081960708442816524) (lf 64324987297813) (lf 64324987297813)) (lf 1585320401457315920) (lf 3408193)) (node (node (lf 792721505079378060) (lf 123153356161078) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 13893165191) (lf 9932767252) (lf 13893165191) (lf 13893165191)) (lf 7315742763) (lf 3219847)) (node (node (lf 1351717) (lf 139646433427520) (lf 1351717) (lf 1351717)) (node (lf 999912930287337614) (lf 8707655926492527198244) (lf 999912930287337614) (lf 999912930287337614)) (lf 62129722695761) (lf 1080943082922541072))) (node (node (node (lf 13221798021) (lf 8053587996) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 96766150443016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 679963) (lf 130853695766576) (lf 679963) (lf 679963)) (lf 14093884494345342271550)) (node (node (lf 918828891648401546) (lf 11543248940) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564735) (lf 127552744914956) (lf 1564735) (lf 1564735)) (lf 1892547) (lf 3359055)) (node (node (lf 1237127) (lf 13691191372) (lf 1237127) (lf 1237127)) (node (lf 972888033719779464) (lf 846768000148668454) (lf 972888033719779464) (lf 972888033719779464)) (lf 110016824881924623630630956) (lf 1597468)) (node (node (lf 1368201) (lf 14161117196) (lf 1368201) (lf 1368201)) (node (lf 44535388905489) (lf 1098968476817162276) (lf 44535388905489) (lf 44535388905489)) (lf 132507124957360) (lf 113259361976336))) (node (node (node (lf 1188989884648439812) (lf 1008919572671741980) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7449436175) (lf 6272532573176966791180) (lf 7449436175) (lf 7449436175)) (node (lf 2056347) (lf 12617121852) (lf 2056347) (lf 2056347)) (lf 3195149)) (node (node (lf 7600770206283894702214) (lf 16912449588) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 17047216286) (lf 6936723447322287325198) (lf 17047216286) (lf 17047216286)) (lf 15638241477) (lf 3359067)) (node (node (lf 10478020865789331144716) (lf 17046683768) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 59928820162629) (lf 11812470832) (lf 59928820162629) (lf 59928820162629)) (lf 130307497500845) (lf 524323)) (node (node (lf 94569476931722) (lf 14161313828) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726248130400632900) (lf 103365233573926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 138554908754148) (lf 8265042144118633463824)))) (node (node (node (node (lf 1335429) (lf 918828887084204060) (lf 1335429) (lf 1335429)) (node (lf 59927477755949) (lf 7231754255613330292744) (lf 59927477755949) (lf 59927477755949)) (node (lf 2023641) (lf 1044928579018293290) (lf 2023641) (lf 2023641)) (lf 8523849851)) (node (node (lf 13624254603) (lf 954849988058726430) (lf 13624254603) (lf 13624254603)) (node (lf 12013813906) (lf 8707601870102859120652) (lf 12013813906) (lf 12013813906)) (node (lf 778319) (lf 16375513168) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 88520417992845) (lf 16912449590) (lf 88520417992845) (lf 88520417992845)) (node (lf 117111747289221) (lf 91269397528596) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642343) (lf 3457393)) (node (node (lf 8191210140627843072142) (lf 1008922871206674496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8707854107422429315212) (lf 15839002732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1144046262788374758) (lf 123156241842240))) (node (node (node (lf 4630618117) (lf 14227767324) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 6936723444023752441864) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120901705) (lf 103365904662576) (lf 8120901705) (lf 8120901705)) (lf 139104664527037)) (node (node (lf 81000834017453136196747268) (lf 86869472182302) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35738221977645) (lf 846753701128798220) (lf 35738221977645) (lf 35738221977645)) (lf 123709958095008) (lf 3522881)) (node (node (lf 12013707411) (lf 14227767360) (lf 12013707411) (lf 12013707411)) (node (lf 57729259986953) (lf 765702107344224292) (lf 57729259986953) (lf 57729259986953)) (lf 15906726059) (lf 3506557)) (node (node (lf 88255274414894044026257412) (lf 8855355999663247949896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535523156041) (lf 97867541135396) (lf 44535523156041) (lf 44535523156041)) (lf 13577312605488510992432) (lf 711647910256951312))) (node (node (node (lf 2617319431) (lf 927851479636181020) (lf 2617319431) (lf 2617319431)) (node (lf 3288686631) (lf 8707709954294892953608) (lf 3288686631) (lf 3288686631)) (node (lf 104576584825608356753915930) (lf 104465550524466) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310388927)) (node (node (lf 2080514063) (lf 8855364991469339918380) (lf 2080514063) (lf 2080514063)) (node (lf 4362592287) (lf 134149814779916) (lf 4362592287) (lf 4362592287)) (lf 1990851) (lf 3490127)) (node (node (lf 1319063) (lf 131955220676686) (lf 1319063) (lf 1319063)) (node (lf 1044953874296242312) (lf 846770199171924010) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507057873101) (lf 112163272884252)) (node (node (lf 11879620745) (lf 116009483894820) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192777) (lf 127554355527716) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515) (lf 9664659472))) (node (node (node (lf 9731907719) (lf 1080980466318344220) (lf 9731907719) (lf 9731907719)) (node (lf 1450033) (lf 78074720927756) (lf 1450033) (lf 1450033)) (node (lf 6510321741) (lf 8781713131959281877052) (lf 6510321741) (lf 6510321741)) (lf 3375377)) (node (node (lf 927828394254614662) (lf 123151745286196) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1441187619047702576) (lf 96766553096206) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906676901) (lf 3408225)) (node (node (lf 10478164998020038557708) (lf 1008916274136809536) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 100344237589254090412032012) (lf 855787294031331388) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8855504637150434525356) (lf 13423370312)) (node (node (lf 128654337392778) (lf 1062972119015325738) (lf 128654337392778) (lf 128654337392778)) (node (lf 9003002018649834406084) (lf 8560081977201117233194) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 138554908639444) (lf 954842293893496848)))) (node (node (node (node (lf 1335431) (lf 4295393308) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 6936615357632695353352) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728663) (lf 127554758180906) (lf 1728663) (lf 1728663)) (lf 16980599027)) (node (node (lf 11476885643) (lf 113260301500446) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 6936741460621285212172) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827023) (lf 134156391448686) (lf 1827023) (lf 1827023)) (lf 3457327)) (node (node (lf 97317584773263) (lf 113254932676662) (lf 97317584773263) (lf 97317584773263)) (node (lf 8412670170696942895236) (lf 7010564470111323176980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175145191) (lf 3252619)) (node (node (lf 15100813457) (lf 1144030862041055296) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465414) (lf 6494019616045590200356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758) (lf 774698303697944592))) (node (node (node (lf 10000343173) (lf 16912449564) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 8560054936911655288840) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101272265) (lf 8560172052492199690288) (lf 15101272265) (lf 15101272265)) (lf 1139548161054572732)) (node (node (lf 112711552835723) (lf 900806794946347038) (lf 112711552835723) (lf 112711552835723)) (node (lf 68723839311917) (lf 103363488743436) (lf 68723839311917) (lf 68723839311917)) (lf 106994141370981130044981282) (lf 3293509)) (node (node (lf 46732801187861) (lf 16912449600) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729796874249) (lf 855774099891798052) (lf 57729796874249) (lf 57729796874249)) (lf 16846250155) (lf 3441023)) (node (node (lf 126455045701766) (lf 8265069198701746569292) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750412361) (lf 8707709969688055742500) (lf 53331750412361) (lf 53331750412361)) (lf 132507192107241) (lf 79169132593168))) (node (node (node (lf 11208351879) (lf 1144024264971190300) (lf 11208351879) (lf 11208351879)) (node (lf 4228259879) (lf 8560145008904202862600) (lf 4228259879) (lf 4228259879)) (node (lf 1810587) (lf 134152364916786) (lf 1810587) (lf 1810587)) (lf 1148553160883421374)) (node (node (lf 87420906365067) (lf 139646432886836) (lf 87420906365067) (lf 87420906365067)) (node (lf 8523341879) (lf 792721504877281294) (lf 8523341879) (lf 8523341879)) (lf 7047258149) (lf 3391829)) (node (node (lf 1319049) (lf 138552693194836) (lf 1319049) (lf 1319049)) (node (lf 15772262603) (lf 1062942981286101034) (lf 15772262603) (lf 15772262603)) (lf 130307900154029) (lf 954870333990141982)) (node (node (lf 15637717129) (lf 129757338665068) (lf 15637717129) (lf 15637717129)) (node (lf 101553901283135817486237712) (lf 134151425392676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007157) (lf 918813493921579024))) (node (node (node (lf 1122437) (lf 1144037459110920220) (lf 1122437) (lf 1122437)) (node (lf 7583834161) (lf 792721504743063564) (lf 7583834161) (lf 7583834161)) (node (lf 8389369941) (lf 882809985938522174) (lf 8389369941) (lf 8389369941)) (lf 3522833)) (node (node (lf 44531361898509) (lf 109959216431156) (lf 44531361898509) (lf 44531361898509)) (node (lf 1614019) (lf 846754800640425998) (lf 1614019) (lf 1614019)) (lf 9003074085041038983332) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 1144024264971190336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344827939109294114897932) (lf 1098981673909780540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1957999) (lf 15033720928)) (node (node (lf 26941055131661) (lf 14966718512) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 7010609518202224869418) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523800631) (lf 86865042718748)))) (node (node (node (node (lf 1597579) (lf 138546787024924) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 765699906710355976) (lf 97318390292621) (lf 97318390292621)) (node (lf 2023575) (lf 97868346441776) (lf 2023575) (lf 2023575)) (lf 2072701)) (node (node (lf 24740957921293) (lf 10604183582) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 93467883945996) (lf 64324987412501) (lf 64324987412501)) (lf 12986944728738600517712) (lf 3424567)) (node (node (lf 97317584773257) (lf 8053588022) (lf 97317584773257) (lf 97317584773257)) (node (lf 13893181639) (lf 103364025614356) (lf 13893181639) (lf 13893181639)) (lf 16175145161) (lf 3449251)) (node (node (lf 1351843) (lf 1144037459110920256) (lf 1351843) (lf 1351843)) (node (lf 100949364644899552838074382) (lf 8560054952304818077732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856946225) (lf 900799095143366672))) (node (node (node (lf 11074117765) (lf 113254932676636) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 7231916385199915925512) (lf 130303739076749) (lf 130303739076749)) (node (lf 761931) (lf 11811815472) (lf 761931) (lf 761931)) (lf 2089087)) (node (node (lf 112711552835717) (lf 1008893186003435550) (lf 112711552835717) (lf 112711552835717)) (node (lf 68723570745373) (lf 1062926485121794060) (lf 68723570745373) (lf 68723570745373)) (lf 1876163) (lf 3375437)) (node (node (lf 1237015) (lf 131954818023496) (lf 1237015) (lf 1237015)) (node (lf 110514274869385) (lf 1098968479770247204) (lf 110514274869385) (lf 110514274869385)) (lf 68727060930637) (lf 13087408144)) (node (node (lf 15637733541) (lf 8855446074954330406990) (lf 15637733541) (lf 15637733541)) (node (lf 53331750412305) (lf 104464611000356) (lf 53331750412305) (lf 53331750412305)) (lf 132507124990184) (lf 1008885487811084304))) (node (node (node (lf 7305658333200028598407) (lf 112158239719452) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485327) (lf 9127460872) (lf 7449485327) (lf 7449485327)) (node (lf 2056403) (lf 107764756545596) (lf 2056403) (lf 2056403)) (lf 3227913)) (node (node (lf 113810124972175) (lf 14227767348) (lf 113810124972175) (lf 113810124972175)) (node (lf 2080959) (lf 10738581518) (lf 2080959) (lf 2080959)) (lf 7852564517) (lf 3359063)) (node (node (lf 2080612379) (lf 138553498501216) (lf 2080612379) (lf 2080612379)) (node (lf 15772246155) (lf 882802294725836848) (lf 15772246155) (lf 15772246155)) (lf 139104396091565) (lf 1335350)) (node (node (lf 1908873) (lf 950356289404665892) (lf 1908873) (lf 1908873)) (node (lf 1990867) (lf 97867675353126) (lf 1990867) (lf 1990867)) (lf 68727329169461) (lf 79172890787856))) (node (node (node (lf 1646729) (lf 138546787581980) (lf 1646729) (lf 1646729)) (node (lf 62126769446929) (lf 1062937482385784844) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389369885) (lf 129755123646526) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 26939175837705) (lf 1080987063388209204) (lf 26939175837705) (lf 26939175837705)) (node (lf 46734412161093) (lf 738678309751390228) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375) (lf 3228009)) (node (node (lf 105014166282395) (lf 1080976068271767616) (lf 105014166282395) (lf 105014166282395)) (node (lf 130306960629957) (lf 12751994942) (lf 130306960629957) (lf 130306960629957)) (lf 8523735119) (lf 16913031292)) (node (node (lf 59926403964965) (lf 14161510460) (lf 59926403964965) (lf 59926403964965)) (node (lf 778263) (lf 8707709972986590625834) (lf 778263) (lf 778263)) (lf 66528440393833) (lf 918821190502694940))))) (node (node (node (node (node (lf 1106053) (lf 1144001175226662940) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 720652915320127496) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777875) (lf 8560172049193664806954) (lf 1777875) (lf 1777875)) (lf 1693419988264484952)) (node (node (lf 9597722763) (lf 86869472083998) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 7231862344203410636812) (lf 16174686353) (lf 16174686353)) (node (lf 16980353237) (lf 15570108496) (lf 16980353237) (lf 16980353237)) (lf 3490079)) (node (node (lf 10035389090457605750796) (lf 15033172022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 125908377215173) (lf 7010501419716539875348) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927) (lf 3342701)) (node (node (lf 8191075032088930599054) (lf 1008919572671742016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 990904631520952460) (lf 1310800) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203907735759) (lf 112161125400640))) (node (node (node (lf 2483101701) (lf 13422362652) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 7231862342004387381256) (lf 103915460059277) (lf 103915460059277)) (node (lf 8120901717) (lf 8707709976285125509168) (lf 8120901717) (lf 8120901717)) (lf 14020088509751603462204)) (node (node (lf 81000833945388945089052676) (lf 927828389891932190) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 8707655913298387664908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123709958095064) (lf 3440961)) (node (node (lf 792721505079378056) (lf 13422362688) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8486430125394151096454) (lf 130851816718356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 3391869)) (node (node (lf 10773132750418740527108) (lf 1144052852273938496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1071978770998050958) (lf 96768029491236) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 62129722695729) (lf 79172890492944))) (node (node (node (lf 7231862348606289805445) (lf 138546787123228) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 7231970428395444469768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1007691) (lf 134152230699056) (lf 1007691) (lf 1007691)) (lf 115457101795695841518534718)) (node (node (lf 918828891447050372) (lf 123156845821996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362592311) (lf 8781713105571002810380) (lf 4362592311) (lf 4362592311)) (lf 1990891) (lf 3408207)) (node (node (lf 10671546515) (lf 138552156323916) (lf 10671546515) (lf 10671546515)) (node (lf 1044945627757707400) (lf 1071947981517602854) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 110016382146554406048989228) (lf 10939269148)) (node (node (lf 1908903) (lf 1004392886386851854) (lf 1908903) (lf 1908903)) (node (lf 62128917192781) (lf 11006509092) (lf 62128917192781) (lf 62128917192781)) (lf 132506990739632) (lf 116557896908816))) (node (node (node (lf 1188989885118226438) (lf 1080977167783411740) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449600039) (lf 6493893502061884063756) (lf 7449600039) (lf 7449600039)) (node (lf 9224371956932425629850) (lf 8707908141265799938108) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244301)) (node (node (lf 927820697673220230) (lf 109955995140148) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1441187619047702576) (lf 6936741461720796839950) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638241445) (lf 3391835)) (node (node (lf 10478164980977407000588) (lf 139654889193596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535388872717) (lf 846774597218435122) (lf 44535388872717) (lf 44535388872717)) (lf 139104127393965) (lf 1335360)) (node (node (lf 128654404575394) (lf 14966620196) (lf 128654404575394) (lf 128654404575394)) (node (lf 102762089264516544363790356) (lf 11140726822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 138554908754132) (lf 8855337954478412857360)))) (node (node (node (node (lf 1597573) (lf 927836086473162780) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 8707493781512778776584) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777815) (lf 1062942977796210730) (lf 1777815) (lf 1777815)) (lf 8523833459)) (node (node (lf 10403045515) (lf 86869472100382) (lf 10403045515) (lf 10403045515)) (node (lf 16241811618) (lf 90169349013516) (lf 16241811618) (lf 16241811618)) (node (lf 1040479) (lf 129757942218856) (lf 1040479) (lf 1040479)) (lf 3309861)) (node (node (lf 97316511015053) (lf 17046683702) (lf 97316511015053) (lf 97316511015053)) (node (lf 8412670172896167502018) (lf 93468420816916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642341) (lf 3482023)) (node (node (lf 10805829777) (lf 1080980466318344256) (lf 10805829777) (lf 10805829777)) (node (lf 1062970472097415308) (lf 16375873652) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1080995317913796814) (lf 131952334995520))) (node (node (node (lf 2483200005) (lf 15033171996) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 6936741458422261956616) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272277) (lf 855780691592855600) (lf 15101272277) (lf 15101272277)) (lf 139104664395965)) (node (node (lf 81000834017453136398098436) (lf 1134993975837982750) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35738221977629) (lf 8560136003903971360780) (lf 35738221977629) (lf 35738221977629)) (lf 123709958062240) (lf 3547567)) (node (node (lf 12013723795) (lf 15033172032) (lf 12013723795) (lf 12013723795)) (node (lf 57729796874309) (lf 792723705108496420) (lf 57729796874309) (lf 57729796874309)) (lf 16846282987) (lf 3359103)) (node (node (lf 11611185285) (lf 8265069196502723313736) (lf 11611185285) (lf 11611185285)) (node (lf 53331750412365) (lf 7231970443788607258660) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510795824) (lf 711647914015047696))) (node (node (node (lf 9597689991) (lf 1080973869248479260) (lf 9597689991) (lf 9597689991)) (node (lf 4228259883) (lf 8781496930589865377800) (lf 4228259883) (lf 4228259883)) (node (lf 1810643) (lf 1098976173398556722) (lf 1810643) (lf 1810643)) (lf 1148555360443678942)) (node (node (lf 43432789811215) (lf 442420) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523358271) (lf 81373390077966) (lf 8523358271) (lf 8523358271)) (lf 8929278100447367282850) (lf 3244369)) (node (node (lf 1319061) (lf 123159530176596) (lf 1319061) (lf 1319061)) (node (lf 1663051) (lf 855777398426681386) (lf 1663051) (lf 1663051)) (lf 132507057873069) (lf 13087522846)) (node (node (lf 15637815461) (lf 122606553661476) (lf 15637815461) (lf 15637815461)) (node (lf 53331750363153) (lf 8781713118765142343716) (lf 53331750363153) (lf 53331750363153)) (lf 16577880243) (lf 138548129792016))) (node (node (node (lf 1122439) (lf 116556286296092) (lf 1122439) (lf 1122439)) (node (lf 4362477613) (lf 6936642381429482881036) (lf 4362477613) (lf 4362477613)) (node (lf 8389402717) (lf 129754989428796) (lf 8389402717) (lf 8389402717)) (lf 3408145)) (node (node (lf 1187857) (lf 131948912050228) (lf 1187857) (lf 1187857)) (node (lf 175926223028272) (lf 97866064740366) (lf 175926223028272) (lf 175926223028272)) (lf 16443547845) (lf 3440993)) (node (node (lf 1302559) (lf 1080973869248479296) (lf 1302559) (lf 1302559)) (node (lf 100344827885064449117683724) (lf 103364831084604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9298240007368015970476) (lf 13691805772)) (node (node (lf 1417261) (lf 14161362986) (lf 1417261) (lf 1417261)) (node (lf 8117540287063797563540) (lf 8707655929791062081578) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543) (lf 8855446040869469945872)))) (node (node (node (node (lf 1597575) (lf 113254932578332) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 78074452492296) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827015) (lf 129753781469226) (lf 1827015) (lf 1827015)) (lf 16980599019)) (node (node (lf 13624500363) (lf 116558836432926) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299827) (lf 765688907835981836) (lf 64325524299827) (lf 64325524299827)) (lf 2089183) (lf 3211569)) (node (node (lf 88520417976457) (lf 116553870213174) (lf 88520417976457) (lf 88520417976457)) (node (lf 8412670172895966150788) (lf 801722102901522452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257865) (lf 3375481)) (node (node (lf 123156108132496) (lf 1080987063388209216) (lf 123156108132496) (lf 123156108132496)) (node (lf 100948774286038799349235726) (lf 6936741473815424745508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1974385) (lf 79168461307920))) (node (node (node (lf 11074084997) (lf 17046683676) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 8707628889501600137224) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843417) (lf 8707746005082144538672) (lf 1843417) (lf 1843417)) (lf 1139548160517701820)) (node (node (lf 95117487743109) (lf 918821193455861790) (lf 95117487743109) (lf 95117487743109)) (node (lf 68723839311901) (lf 104463000387596) (lf 68723839311901) (lf 68723839311901)) (lf 1892581) (lf 3342661)) (node (node (lf 14295408787) (lf 17046683712) (lf 14295408787) (lf 14295408787)) (node (lf 99135754527527676485877828) (lf 882795697656070180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15772246187) (lf 3473791)) (node (node (lf 11879637157) (lf 8855365009061525962828) (lf 11879637157) (lf 11879637157)) (node (lf 62127843434569) (lf 8781496945983028166692) (lf 62127843434569) (lf 62127843434569)) (lf 132507192107185) (lf 79172890689552))) (node (node (node (lf 13355835527) (lf 927853678659469340) (lf 13355835527) (lf 13355835527)) (node (lf 3288653839) (lf 104462731952136) (lf 3288653839) (lf 3288653839)) (node (lf 2056415) (lf 855787288662622268) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 113809185431691) (lf 524340) (lf 113809185431691) (lf 113809185431691)) (node (lf 69823216672799) (lf 846764700405825550) (lf 69823216672799) (lf 69823216672799)) (lf 7852630117) (lf 3424597)) (node (node (lf 1777825) (lf 139652204838996) (lf 1777825) (lf 1777825)) (node (lf 13758980235) (lf 1098971778305130538) (lf 13758980235) (lf 13758980235)) (lf 139104396091621) (lf 89620801847326)) (node (node (lf 1450121) (lf 1728672) (lf 1450121) (lf 1450121)) (node (lf 696403) (lf 6936741474914936373286) (lf 696403) (lf 696403)) (lf 68727597867093) (lf 927820693310537744))) (node (node (node (lf 1187977) (lf 131949449314332) (lf 1187977) (lf 1187977)) (node (lf 7583703057) (lf 846764700271607820) (lf 7583703057) (lf 7583703057)) (node (lf 6241820701) (lf 8560172060188781084734) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 26939175854089) (lf 112158239719476) (lf 26939175854089) (lf 26939175854089)) (node (lf 1630403) (lf 103363622961166) (lf 1630403) (lf 1630403)) (lf 7449944167) (lf 3539297)) (node (node (lf 10551960982613777399822) (lf 927853678659469376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130305886871749) (lf 12617777212) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574799) (lf 15033983072)) (node (node (lf 59926672416811) (lf 14161428530) (lf 59926672416811) (lf 59926672416811)) (node (lf 974937) (lf 7231970447087142141994) (lf 974937) (lf 974937)) (lf 17114783987) (lf 10603446300)))) (node (node (node (node (lf 7158066364012550996100) (lf 139646432870428) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 792721504474628104) (lf 130304007577771) (lf 130304007577771)) (node (lf 9076798002143725928598) (lf 7010609521500759752752) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727329366077)) (node (node (lf 42333143965709) (lf 138549069316126) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661720085) (lf 6936768482219049484300) (lf 33538661720085) (lf 33538661720085)) (lf 12986944728738600517712) (lf 3506487)) (node (node (lf 6493974569610265067656) (lf 138546787123254) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 15503794375) (lf 9002866873271107174420) (lf 15503794375) (lf 15503794375)) (lf 1080992019110461640) (lf 3506553)) (node (node (lf 1368227) (lf 131949449314368) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 8707628904894762926116) (lf 131405532717199) (lf 131405532717199)) (lf 62129856913489) (lf 918813493921284112))) (node (node (node (lf 13221601413) (lf 116553870213148) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 792708306576998408) (lf 130304812884109) (lf 130304812884109)) (node (lf 1007709) (lf 8707908134668730171440) (lf 1007709) (lf 1007709)) (lf 14093884496544902529118)) (node (node (lf 774698310208405636) (lf 1134993975838441502) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1548460) (lf 1098955282677628940) (lf 1548460) (lf 1548460)) (lf 1876131) (lf 3391821)) (node (node (lf 3691241495) (lf 13422755912) (lf 3691241495) (lf 3691241495)) (node (lf 128107668906181) (lf 11007164452) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930605) (lf 89619861864464)) (node (node (lf 1450151) (lf 9298167936022699835476) (lf 1450151) (lf 1450151)) (node (lf 62127843434513) (lf 8560172045895129923620) (lf 62127843434513) (lf 62127843434513)) (lf 1085498367919587504) (lf 9664200720))) (node (node (node (lf 1122313) (lf 1135019264605519900) (lf 1122313) (lf 1122313)) (node (lf 4228210727) (lf 8707908112678497615880) (lf 4228210727) (lf 4228210727)) (node (lf 1728667) (lf 1044938474622943292) (lf 1728667) (lf 1728667)) (lf 3293449)) (node (node (lf 113810124955787) (lf 15033172020) (lf 113810124955787) (lf 113810124955787)) (node (lf 17047216286) (lf 6936714440123032567822) (lf 17047216286) (lf 17047216286)) (lf 6778560549) (lf 3408215)) (node (node (lf 10671579283) (lf 139653010145376) (lf 10671579283) (lf 10671579283)) (node (lf 8634004080183119200394) (lf 1044931881311469616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057627309) (lf 1597494)) (node (node (lf 1044931881714614408) (lf 1004399484933111844) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728659) (lf 7010609516003201613862) (lf 1728659) (lf 1728659)) (lf 139104664576213) (lf 1134986279256588304))) (node (node (node (lf 1138699) (lf 1144052852273938460) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333661712) (lf 10738565132) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101305045) (lf 134153170223166) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 44531361882121) (lf 123153356161076) (lf 44531361882121) (lf 44531361882121)) (node (lf 97926681079912863791333380) (lf 765699907515662356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 3309929)) (node (node (lf 105014166282391) (lf 112158239719488) (lf 105014166282391) (lf 105014166282391)) (node (lf 121509793800333) (lf 107762877595716) (lf 121509793800333) (lf 121509793800333)) (lf 140203907735787) (lf 17046986878)) (node (node (lf 33538124898317) (lf 14966816828) (lf 33538124898317) (lf 33538124898317)) (node (lf 974919) (lf 8781496949281563050026) (lf 974919) (lf 974919)) (lf 13872496543863466164312) (lf 927828389891653660))))))
set_option maxRecDepth 524288 in
private def p21249 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37b604f816a9b6f12446db4deb8cf21a926f4c6c50cd9370623d8dc08e1716cc38d871d0e15379e0ca8cda8cf711dc33d4de5826a19ea6f1c13502d133b60d08cec87e30f6424383f09bc304cc0b44c9d89220b5c64e4d9d892236726c1c31d1b05377e20d81588db7053c58946af8dea1b6a33ac6af0ce91b1639886c49bbb00cc05f4dd9891e17c46ec4cfb834233ea6edc4830957124c0c884aa9bb315e42d886451aa21c2234dc69b0d45375e225843f02d137561eb8427026a176c23b83e887db0f641f64dd3813e0ecc0834d2587b234926e8c6f71b9f1ab417842e7858e0b9a6e6c48b1b3634ec6de470d8e1e1c326e5c4890ab618c26e4c4890c61369e2458da69b731a8c1774da79b4e366a34ac70f0d2934b62488d2c8e4f36e43934d75892209cc0668d7505d932d62478cb49b8f36cc3014d49891e35226e2c60d1b870aec2ec8cc09b83027c0b34dbf86a6119a699c42b193e176c6994dbd855e0baa6ccc48b08de18346cc4dbb826a11dc2ed867a9b731ca438c4cb5996a05d26d0c4971b4136de0ba8d2b9a560bba255c437095536d669482ec895b124c2564db399961c62035c07300d6007a6d8c5db0c0536be2f88d269983122c215846f198136b61eb82fd07c91a6e398869a9b57354438b46dd8e621b742024da98bee17e42674da79a760bba6a5c44b1a950fc621983f09b4b124c21a84a68d5b1abc3564da38e6e1b2e38786ca9b43184c3284d9f858e0baa33fc15d092219fa6c3c49105ae361a33fc47109421bac398867f1b3b0b4c64e4d9b885611c42504d998c82354c2504d97885a36562888606893b10a41e6849c9b27037465f4d918c1a352a6c3c60d1b0e32726b1c429079e127a379c6a30d561cc437a867f0de6358c0ba4d8f8af216c2344c6af0d11363624084a89b17119431a4d89854e1a7638e869c9b0f32cc6a54d2d9a5a05d26c2c6a30d561cc437a867f0de605d422084a09a9b0b2c6a38d4c9a5334a43974d838b0e0e8a6adcd5b0cfd360630d8619099d35fe1ee86190ba535f61328c289af703741d24d7987b212141f84d7787b20fc21f6c30307d935d6355868702ed35ce1ec83ec9ae31bd43794d6f8a4e16d468d4d6d825a0a326b5c321083d35a624186349acf09cc1734d65892203340bc4d6387f212826b0c27505dd19ee1eb867a9abf0ac45bb4d5d8afe160c2674d39891e34e26adc7310dd534e625086eb0e6219fc3978d389ab3058406a81869aaf327c6aac2eb1a771bcc37a86aa8dab34ec36a4d538dd63546398872e9a9f12242ad86369a9b123c2fa82cb0c81352e24785f505ae19026a4c6411a8f1cbc39886a305d535162bc86429a8709d41764d41863a0d2a69fc7290e4d34f639583e90daf1c7436b4d27891e183469386410e4e34ee39487329a7305d420186408cf70fa436b871d0cf605a2660c623094233043934d378896188a343c6f50d0d19e639486789a6b120c2554d338c0634c637986f50e3d34be1648ca91a5b0bac695c67f1a531cc43514d278c1a188a2b9c4930ae506a601881a89a4b121418183ee8a13022c67645078a12141c20f4d238a661632690c03b018d347e04580be9a3b13bc1f585ec9a3713842b64697821e02fa0f5c52d011608ac0f5468b8d2e1a2a064c09508cd031606280090191346629681e69a2f13bc2f24cdd8816103466e4d1589f61632689c09103d134462338c9906f2031a687c00701c51ad637486b49a1b0c7c1a54d0b8a4a1522684c21d03d5341e190801e9a0b020c05643e385e60f8c1804d03810203cc0524d0180860fac09d4cd18086334237ec7150df933fe293856a8ccb1c943324723898e1632381c4ed0ad51be60c280e2862f0bd41c0831686ef0df41bb84668c7711841c544b5896a1c0c39186f88c6718cc229863a99fb0bd418b470780b6107a34bc7250d2d195e32b870699f714b40f44cf9871e198a67bc2f5008a13cc189469385ea01142798314871f1c8c3494389871e11441c44cf586ae0e2a334c6e90cd133ce33386b38e2a1aca678c7050d1b1c5434641ad89b600bc0d64cef8a6e025c0f54ced8a6607a2675c6930e461c0a2b9c47f085e12a22b7c56f097215ca674c66d19cf1cc433f47f389ca147a075c4eb0c6103a6074801101d51fb63db87ed0bba1fca672c09708cd338e048852d03d933861778cdf8e361c743534cdd8926193c23083a28d771c3c35d4cdb892610d42544cbd892632f265dc49519753366045821d017d0cfe19f833b083d335e299858e99ab14d40f44cd382c2007a1a6c31f064206d21a3c34d08160d1a668c2f507d613bc18b4ccf8a6214bc2334ccd8dda332e39486d49993058404c4cc782ce331636b871d0cf5330e33c8cc18e521bb25aec35106d92cde59b81cb16b91b3653881cb14e9196632c86cc87fb100c1fe8640997f125418e8cbd86a60e9265dc31d075132e62498481094d32de1a983848b2714cc0f645918b2613042c84cb58c8232ce34386f50e7132c629b84668a8b14942a24caf89c6147a2a8c5510ac2133a656c82f0566231a655c27d0796027c0834ca9892205746524ca78aa6158c2674ca585923272651c59f0b36319a650c07702b1327e245842308d6128264ec13f02e9326e23683c906d93266044808d08cd325e0cc81a8950f2a1c015802714192a1e5438023144d) (ReplayFast.packedGroup 6 0x398a762cb751d8a2da2764c5db08e6398a1f3c2fd07cd1ee62ed87b89b5718346d586409d8f180c698cd31093d1b0617e86c09d8b0a4c59e42a185422cc25b3cb6705362cca6c4c4270bae11d473147358bea362439a4a6194c2284c07e8ad49d870f4c251448b859204fc24582ea9d83156c65b4ead827e3ab2666cccd1ba93afe244855b07093af62eb86029d7700f405f4d8f84ee363a75cc091003d3ade27086329a7b183469e47038a5a1c0a75ac451094d393e72786ea9acb0b646b24eb388d6127a758c58707453abe67386eb0dd1042613b80cd021136662fa8d989d5b0b4c6b24eab9b02193a6a5c69f0d3a1a1c39a8d4a9d5313b4753c03d03653a9628b851b099d3a8e67982f29d43033c0b94e9f8a7a20322c5c6b70d2116262c58589099d3a766bb8d730c6204e474dc4eb062532760ae8c9c9d3305740ba46c188e62d7436083e48c0b18141f24a7985fa29e2371c6e30e3d39c673881729d2f03340bb4e958a3a0d2a749c613090e10cc6bb8e0b0c9e10742a5815903ba075c2df4e9186ae0e32747ce831d1b330c2504e8b9ae212822e5c5cb0bc93a2604380be9d0f0c741d14e8580de05140ac4dd78cf234fc6eb4e8382ba05a22a5c5570a953a06206841d02b139fe01f83109cfb0c6c3984e3388d6108c1e082fd1c6539ee18a84eb071539e602a81b49cef03441cb44b5896a152273ac4f319f939ce2f98d329ce310041cb4e6f858a1942736c5270ad939ae21a84ae9cd30bec2ea8d729ccf027c72c4e6585f60db2731cdc707d1398601f83129cbf0bec09983ee9ad7014c6b54e5d8c2e119a72dc4030c05396623d86790d7e059c72bc44906d939566ea85db1b8d394e2a88e5186aa0e1231fc4470c7d393e6738d511a97352c64e4e4d86b216041d14e4b8c1a39262f8863e9c8f033416c81791966190236fc3d706960d1c18c82fb0dbe332c1f24caf89c632bc26185e28e1f024467646c98d061b243874e458be21902721cccf073e0d7a720c31d074938fe1ab83869c7b0c6c1cb4e3b80720c4271cc087018d38de30686209c6b33341f246c18d821b62710c46b0bb63882719c3e719961bb424f46598cb21c42718c147003d38be2f8860d0c81375e6eb86229c5b14f42d7432b9996101419583e69c5713bc1894e299b660f92713c353074517b624184ac8bcf17b425d85e68d17325c345827e9c4b0d441cb4e23819605ca710c49f199a0fa270fc1470261387628281b49c37333c2c74e198c26194a707c5790c89366e04580c69b0b366c2ff4d6388fe10bc25343f58dca358c6c282fb0baa0fd26fac0451be313cc0d94de59a62078a6cdc3ff066d361628886089ac71ae43728511066e0ffc3034d198c26193a684ce0b0c9d1cc61a883948e53010c189472586a60e9238ec4e5061d1c6e3478669015d1c5618e8342806b00d401c83ee8e1f123470747019be237d237ac4771bc9122e2458d848de7122c37946e98916358a0d4c4df03511b9e2458d9a833f067c68c44a58342346217fc1a11a1106b60cc81ac82ef12440bb41e3891612920cdc19b03c50bce17982fe86030bcc1804397891a0e5a1f4c3d707d10f961eb83e48947122c2514641891e19020b9c49102e505e624881788c87123c321463f891e18fa323c48f0c8d0e76246839c873712341cd4395891a0e521ccc48d073106ae0cc81aa834f06640d346e38dea1b8a33ec6f50cf9197638a865c8d631c9435846c18e1e1b02339c70f0ce5101638e84048dcb1c7438d46e18e521b8235fc7290d7d1136398844c8d431a8438046b78d421ada368c6e90da1197e374865e889b1b9422646e18dce1132202c6e108091b8e37184048dbf1b7c202449d891612720bac49102e9127e245849e87db10c424283ec9c2f050c0c44645891e1912652c491194937f621c8dfc9adb068c6b64d35892e34d2689c1a11a2514260d0850899c70684671434d833e0d3266ac1a119a9164e0d08592836706740d9430f85ea0c3a18ac2f50629174e1ee85d282630f7c09841b5833e06d20f2c1a103c912a624984a8894f124c25343f587b20fd21f7c3d907dd0fce1ec83f286bf0be41af431185ea0c42189c2f506250e9624a83a4895f124c257432785ee0c9a0f6c1a103d9079e0d081e683d306840f443a7892a0e9a1d1c49507450ea624a83a8875712541d5464f892e193a329c4970ca50a460d18290851b068c146428f83460a3a0c6c4990319061e24c8186831312640c4418b8932062a328c4970ca1195624b86549c2b10d46c64d7f8bee35fa0f5c1a103d533be0d08cee9c2710d465c4e1182820562707c17308920e5a706c353071536ae6d586029c1717842ef8d5c8a97152c6d44d9985aa36626acc4991ab10d3e1a7809b071534f62ee8d3c9b1b124c6c64d8782ba361a704c72d0d871bd43614d3d87ae11f415d8623026a34f2302cdb30c09381e06a80d9003d128624584a09c0b05746ce4e038be6180a700c35309020e1266fccdf05d137fe69482ee8c2f185c30a84ce8d731c7435c4dfd8286063c03c81589bf70b1c1774df9890636926fbc4930906129a397c6070e2e1cc4247872f0c8135162498d349a73123c6a24cb59a720fe41fb8cb49beb125c2c382db0ca535ee24c831d1af537ce2f986069be312642c380dd0c9e10641d44def8172007a1f3c3d707cd)) (q (ReplayFast.packedGroup 6 0x1a6c1534fc9974a3b5c5f743db85ee0f6c20f4fc39f860ebc4264fc7892e0f64243861319313f1605880b7003d384621981371c213f0e1d683c110c938a62138e289f83103420e8ca09f7f051402e4ddf8816377a7dec32100b93eee1a583451f73139467e4db1887201f40ac4069884e36c2033c3d708e61b82000c067000201a2300c60107ee1822714ce290c113c0e17d8f029f6f051403881589b8f10b423982fd0bb6371a7dac5f105a2349a7d9c47905fa3bb27d8c40b09513ebe254840b081e0e94231818687cf11cc1f34f79842a3de2727c4711c9d37b623d8dec9b2b10a46ca4e21885638826bac2cd1ae92c062968b009f230b2c7c849b1935226c27b7c3bb1edd3b5e0f88ed69d0711c47414f5d81163d726c1c09103c906a624b8d82833306640d4419f843e067a7a8c21f094927ce21789f29e330ea41d383251e31390e2fc85f71b0235743294395876a0c6c1ca409388ce024c72145e585ea133425e84330bca35ca7a5c46d1e952a265448f509f5b100c0ba41a5834a3d041098f4e9f530bd417c8ebe9d630bd417b807908720d12716c2f905ee3ac2580c21f0ad92bf6580829b15f90bfe04582fe86b7035c1ad83a493f70f2c71649f388fe0fba4f5c4fb0a5e133a4f4c4371a69277e2518d5b02ed276e18a838493ab27544ef89eb040a276a4efc1f31f5127564f989df03f227a218bc03f09d60c5a4e9c9e713fe08144fa49cf93a6275410989ce93db27b44f581fd13f527b60fc821313d93eae1778d290c893ea60f889e2801b00340634fa7811607927d2cdd1193d3e8e08a80e89f431a3c32f80609f3f197c34744c1898215b27cec8a905fa228a7cdc5230a8d3e6665986469f2f3b840524f95892612640cb4f938cd2029265ac60d19693e4616b88909f1f1494041819a9f1b0b3c16688a09f170cd42894f8981de03a27c3c4f70a253e1624a84970b6a16422aac555099d3e0e24a84970a663e0a0b3c15d08e2059a759c4231d653e0e28285949f0300ac0d34ee7826a3b9a7bfc02d05e633cc0534f7d804e325a02dc05b00aa0e927bdc52d043e344a7bcc4db1eee33c42a34f0b89ee13547858f778056325a259c50505ea068467686170012025404b8f5b08cd12c625884b30a8d3dd635b86609ee710dc7b8c1951b193cb62bd83bb073126de019810b1e5926c64d889ad076a26da4d4c3c713513dbe1d883b7135526a61dd83cd135126c61d783c113613db629385689ed7161419183a28ab312141a9855906160e1272ec4891cb90d061a084e500720c521f4c3e9198a37027b4c429076a127a7b3c42903c53d9614285c080e710cc039813902b13d8e54f8ba3042a309a778cef103cd3d8601c84e506820c4a7afc52d09da08942b64f5d844600f40634f5b890e122467e4f59801a006c05f4f5789d613bc3194f559eaa30b45d3821115513d567aa8bb9040e2ad27aac20504162a3a687cd0f018117a627885e89ea7002c0604f459e8a2e8454e821118013d167a281ff03f22a3a7a2cf4517712a265448bb103f62ab2544c1ff03f22a227a8cbf9152e08445cd4f419ea23d0454a81fd15093d061018f409ea32ac45da81fb17f93d3e7a781ff04222e7a7a7ca9b03f22a327a6c20318c13d2e21583c71d8d3d263ae875f1b513d1e33a86f69e8b2ad40fd8c009e8729cc0fc8a709e8308545cb40eb890e17840758d7296530a6c5944f3f974e2a3c1078bd09a6334c43034f3d8a66079a79dc01902753ce664c8f11017d36ee2138dba9e6f00ec09d4e798a0a39e279acee1192d05b6463809d0f9105960b2844102d93cce21584a08aaf121c2ab85e10c613cc628e8d4081bf038406f801e9e5f00fc796c08701813cae2ea83ec9e53022c0604f038a163c0a793c041008a0fba792c4b90b1d3c8e1818edc9c9f393c2504f219c1634242e14f1f8c6e342431a4de588560f346f28d9488871a1436586830922033c18d840508860e5a2e8c4e90bc9173e14785d10b9e194278ec00701813c6e28381b49e330d6c00f4d258862349278bc43106953c560f485330a5a170a5a3c257168d3c4e260851e9e2300ec01f83ee8317387c0c54d098c26152c684418b9c0e387c0c6818b0292334a32acda90ca93b3601e8ecc9e1f021c0734f0d80f6049a785c5131e131a843484f0788c20e12782c0910b253c0e207841b06913c0619280db07493bfe26385e89dbb01ec76e4e1f82be051c0c4458b8b160bca393c15f1c3d189e30187270c4d3bf62448efb8ace18da77cc51300c63bde32f86fe9deb057c2334ef386a20e62778c24b011607b272ac4271ca93bbe2ae86369d2b10d474a4e31829238c2371c6e30c0d3bb62eb8dc69dd712042564dc79b8e0f92774c4c70ad93b9e2ee8b1e9dcb179c5c74ee38be63622646cc8d18a20a6c5e34ee18d1a199a76fc24119c6092a76ec51d068d23ee2ec85d711f53b6e2ae824a9dab3b5476e8edb17d608445494edd83e2081c1028a949db707e40fd8a9e9dab3b545d18a8303fe2e5276aced51502082c5cb4ed983e208241028bfc9daf07e40fe8c269dab07d40f98a849da70104768c4f103653b3e16982d51141354e21f84a089ff19146a9849e89fb13fc27e841e9d8b11ac1f44eb789c63ada5b3c1f9040a2fc2150cec516ce0a5c1504ecd89da08f40d942e58932125c1724ecb88d6) (q (ReplayFast.packedGroup 6 0x39be219846d08560b244218823078e17cc24f86eb0dde1b1437286070a1635047e7417580da121c219846d0856184c1648db11f8235dc09e85d51d92057425086eb19ce39bc0ba4ec990863d2c2f988228db310cc243846d085624444b785f312d23d2c24f85d50dda35cc6bb86791072010c0998e8306260aac36c4e219c4220523c2c3c71c6903b621582c900da05bc14380ed0f0a1e0c47389110be63c844b58ec9026a20e2790c613090e10cc7908e9ca0a3184c2ab8e0b1afe3572827c2c9125d413621589031c9e24da825c2c9124d41263098d4e8e03184c38050479932031a822c6130aae390a821c07b05021a7a729c48900f60fb418185df068e145c7298ea49f9f3f3c41e4e439c861942820c3531e012e0e5c1902d82e607648164969879a0f1c4b44dcb8c260a1c6e5503f876a262281ec4eb19f9408616488249f8f07f45a64e8588663a141f7830d003d3cc669782ea87eb0f34216848707e93c361e681e29b973c846e54ca58c061c5c652871e9d173a2c355472f8be21cba6b5c2d1106d354e24480bb0ace3832206c3cd10610b2603685ed059103b6076840c9a5f10ac697440d9dba14741438129062e171a01ac439027200d2076c3d9092e10e403c8f0d081a3cc480b8d6b1f8e03b2697c6a30d5632966a88d711aa50b26164882f120e34bc245c2af11bd0b26164829720422082164c8cf054f204c6548d5b0dcd0a5e21582c90916329414b82a69e1b0a1c786503b85022d9281cc6131b9540b6065812680db01b481650378abe0a14125502f85b205da714cddf1c520d1249ece11003d01b6036893d058240bc5bb503589d613a46b950339b3a246a818c5d91c0540be15d88d6a05b01b449a440d88321034732c51d1fdd0fce2ea83f2929b0d44732493d80da209249cc939079a0ed44a6493992720eec49e5029a0521c7a80bc077202d40ae2f99024a05335c43795017850e04a275ec4271d7940062eb86ba9f6710b47d94d539aa6391273dce7b070d36de164813f1b6d3fd680081769fe33fc41754f119a5e241a73ec437095d38a617d8e289a8701ec09440479e22030201ac309006a3c44793804699bb33742c3845108a60e8c20c864e91b30eb473e46f3885640a22d8c3b70b611a1e66f860080db01b434388e48d3f02ec094406d80da405a092c6f31a8501b67fa86870d3e2364242816f11be10ac81486f70d5a0b34815826d205a09cc13787b31182157c05d838b025204941ab835300da03b2816c27511c140ae17688dd856e204a34fc6870ae61a7c2eb88dc9c4f12047d88e26928f34ec814469f8ae63b92343cdcf128e25741668dcd10690a9e2f9813f054d11061578d2e854f0a9c34f8d710d0e1102652ce030e2e1c7c6738d710883329422084a08b97179c23084530b960c2c2748384a05311bc250502788de40962158ec6a0470abc41a49479b9e3fd477589469b9f0b347e847219b9e1c827e8c2b10bb20bac35386e51cb63f442208d2c9cb70fe472d4ff19fe234b27facff511ca3fd440982b720370b045bb4ff5a0363fd441a501ba0363fd4810895c9a2f0fbc68b8d76a03715cc80d4ff5859a0ac42ec8ff505d63fc635383f91fe140861668dcca03f144421686e5066e0ffc6cb501d82ba35d280dd01b202f405c2f382c111ba17641588b74a037255480bc5e70582405c2eb8b7520330adc1588812a02f239433d88348d770f0c35d467b884e176c33d5015856e34ba33dc15d026a0abc33d50138856122a385c5f30e15404616b8902a01f0bf48064dc7923623bc4b785f31b8d1aee23982fd0a221aea1cbc351072d4036213847307c9402e5548a4501e22bb24dfc07d1e6123ee4df88fb1201030e11180c2861f13ac18746bb885a1aea313c5f30c4d40266838348a00f0b7c6c2cc4d16420a645de49bf91f6176c4df4605884e181236cc4eb0c711aee1f286d919961aec38c8d8499c33384301500584fa0bc25aec3b316b9400e13981069fe31b9472d4dff84e637fa1cbc3b3072d3a5621a831d0689341e17b8d069cd30c6474a46658c2e3fc232dc05f1f951826332865a866f1b9435c86091cd20cda800cce9020d33762c38cdd094d3ffe28e85c09ffb07c45dc4ffb89c2147a7fcc2d91c5d3fde2f08d769feb11e47e84ff38c263bba7e7c3b101a63f3a7f8c6370c6a177c6534fef80f60d2a7f6c4271cc5013e043804f01c539d60228e749fd713a45804d4b9a960b5c15344cb810e038a25fc4bf099615b22e8c5110ba13fa625b85fa9fcf025c0f64ee989763ba26ecc20517a10dd60ce81a104810dbe1b7843d06e9174613b8dd8898f131c2e84569843a030a204c40908cd131e25d84c70ad13bce2be80d11de53f9627681b28187022c061406780ce1cca7f1cc0117e208145d04fe1864a0eaa7efc6130c6d3f76215846d0bb618827edcc65182208046444e378bae150c71b4fd98b0e184c327854b0c6d38d61d7898886c70c741ad40679a7e332c23c84270bae0f941b180668c430f0417e8e35093d0d8e1b1862080a301440da4eff89723bfa7ebc3c10fcd3f5622581769fa700d40ac4fd185620bac69686a5089634fc7d5c2b10bb2188a6ffc2cf1bfe38ba4fdc2750be215e41678faa8cb30f2c2bd8fcf0cb227ea7e7c57b1de53f36003800901c53f2e21a8d408e171c2c303469b85de) (ReplayFast.packedGroup 6 0x16dc68c46e18c1a34e2342c5f11a4d0fee74582ec873b1a0434286e10d960fec1ce4e8587fe1baa741c5790f1939c66378bb903fa3002737c0b5017a007a731c36506620bca5b1c1ef0ad90f562cd839307a92d1e0f781e4967b0a6414e8b3c835b084c0d64adb8abe0e22569cad316c62d1c56d4ad395a609741348b4295a72b5412c8ad29ca73d047a7821704022a020d5c4dd054a00bc0d54e0f8052383c0314e3f8b0e36a47554e298872341c00f8071068936e60af8186827b1b14673815d027905160a2818f01b2061a6a5c079087212141818d25006a0d1409b8d07016638fa685c2d107fa09cc6dc4c498bea352a14ac1fd1a15024e30980930c9d0a4e624829316160a545d64293853e0a4c58c4c4997722c7414c8c489c4729441998c5c9c430c7c1a440e78026006407347e78b560cd43f345a18b42169c649412f851a35b409781589c1f3e7c0cc4d31885634c24efc15d13bd37a66b08f47020d377e7ba82f29ba310cc09c8fd29b9717341474dc78096008c07880629b7f02440f64d798012039a3c4cd790f110ce61fc8401067136ce1e28a5c87ff1b146a883fe9b3b0e8c1d3832501c535e66bc8d9d040a081c5584d9d9af22a9c1088f629af3084c10a8209153d1e266bc87891506085c7b14789841a1e226bccba5151a082c5da4d658c2635a229ac53503cd358623683c90945356e1a883b301a20e646f48dd29a9b121c30986308bd70f641ee85ea9a4f0b3c7074a8585ba2a12666c07d1f952e0e1638d6087ff0e6c1cc83ff0c7d246e06e891b0326114422a83a515d7106c0c34a85828606440c64a6f86660bca4b6c28d051e004c26181b4887703bc21d896d07a2265a535c135057229ba52cc27d1ba23b0a4c7c3f71a4d26362968d1292f311c4250496b926e15dc498491b83263eba488c4231d890f9e21283e691df10e47db45378a6e3f9a1f4c47707d123ae1ec8f3891d3121c74e44b39f0612ca221c3b90885239e2138eca8fa70d5429c43fd85b20ff23c8c5dd12a50ff667383fd019a3f523c7c3cf1ecd1e366738d510c8619142258fac8f1718341588d4c87fb354467382d907fa35923c4c20f15091e0e37584a28ec33ab46ad84a28e9329ac07e8aea8e8f0c8c1d246e386a63f82135c0cd04e609aa153c0cd2005030e01e80c2852f0a5c153409986ae026236fc1ff17e11b662af838a83c70f4c0f1443b88761f4c1e9896e8cff140c2c740158c26193c2c38583092e0f642198e0b083e0054193443b879e0f343ed43f58ace18e21adc5db1c050cde1a983a6865b12546df42c9861a0fba0d4ccbf0a3d05ce35886fa82cf175c2ff413d86a2033c73840ed86a606a2034c07700d1035e2ed8dd51b661802036c4711d1d01a603482c91ee624bc036817301da10b416480d70a220f3409e815d08e2127c6f286eb0806339c5c1413d907e208c40a846b0bb640aa06bc67f108501b60b980ed085a01b40348489059212442198e11027a04cc09c8167066e1d243a3832d06a63c0400f80b301ad0cde164806901da10b40b98e1100da124409e81330272059c219848902ba11c424f86eb0dde339c80f9032865b10b42488823108620f409f85f30a220c6c19b86e30dde10ec24e4167879a0cb442187910f1e0d4c0b38f010136007c06bc0d7024104f670884330912377c6508d7907de04f42ea82f50db20fd4238874706b61b7a1fac42d204a127c2f986ef07ea246a36fc42d1046210c41e85f30a220c6c763843b0dc51b6621983ef05ea0f34196878f06b70d6c742467f91de1e244c7432d879a40fa0b9c0ed085a01a41648287202e049c04d80bb01962314810815d08e2128437586ed19ce19e40b9816b027e0ae4468416788e23a340b340ed80d23dcc16480ed209601e433f88ed123226342ed84271c061c646658dd5065919fe034904b00f203b47b982c908560cb40ae84712086128446286eb0dda339c33c867f02663a0c0b382b901362344090813f1c4519fe21c80791b62377c09e902d06950cb621c8491102a208c41f88410bb604fc2f9842708d6398c36f81330a1638a2076c0691ee60b24036843301da0cb403c8eb107da0c0c2ea83451ca60c743c6878f0ec21e2c3a3842b0be60eec2388ec6865b01a47b982c912da2444215867f107103b60348f2300da0b24034832d1ee625b44ba8911085603b2196cfa91b963c8c3c141758bb61aea034c06d059201a42f6892e80d30b2436c806902ea244c739897880d31b6424d8069065210ac164849111d223ac46883c108da0f5c17e813f0be6127c37586ef0dba1b9403b8d970c0e371c196828714b239fc0944789999a327a36cc49b00d20ca421582c900da05d43c48787122617cc41d8de512fa0a1c7908e4f130505d624d806907822e1a034c2c9125e01a4164904d204103b6727883880d3413c164806900f2249a034c069059224a2034c42b059211b407681750db201a40ae84a10dda19e447381331d91239e236842b09421bac67382c91b62367447340698592210c1e380690266388441f4069885611b41e3849f0dde1b941648db111ce17cc40a8069107d239e37786e50dda332c46889170bb6403478186008db3239c488896f12d617cc2ed8f4a82eb0b24076846d085601b430986d902ea04cc73784a10dda19e4764c1670136028c46282810251)))) (q (q (ReplayFast.packedGroup 6 0x11e471b465981a219623c1c43311d11df609f8c488eef126c7e14773817640da1adc42706b51dc62148f0c8edf120c777470785a24042172c15503bd016617281b500b21c1a3b6c3c91bd11d663558d711d851d3e0a1807303151cf60198e888b17137c2c581988dc300fc18b83811e2e3a6a313c4db192d17ee2fd8ee11a7117ee015836901ea02a22f2c299053a2f52164c4850591178e5948b0a899b2e141b58b7e8993136c7be44c5987a2b041078c88897b2b046448215178d0f6e45788a90bae22b213cc573090238544ed40e5859e1b82067c27905660bb200bc09d020d003e25e877707b61dec0ad83db097a1ddc0b78771003a005c072873d019e10dc65c873d001e0074060878314d912f63b583db0ee212f43a28eb10eda0ed423880d3059a277a25ec3db093605bc0cb83db02de1dc400e801701ca35e439e43e381a22bda1edc74f02860f8c24c877b0992133425e8777086e06441ed85ef0ed6131469a8f490e8a1df42f2847d056e1dcc2f18d890c4e109c2eb81331dda3a0425584550902061c3b789b706d62b32262c143093210dc1ed84cd098a17ea2fec477026a3b121f1c77b0e8a1b9c37786e508560f8c701875e87c71dec3a286e70dde1b9421583e30c0e17cc3af43e38baa0bd42fe87590bb234cc3be8773090e0f8a750c57d059e1912742c2cf1d9105de0ae8176993b0b5c2fa8f991939394e0108b608f071d1404f876e87ff0ffc3c14df1958203cc61e4d79819e2b72690c27d05dd34460c98eea9987300461681f718dd2b6e05d8ada97b30eb41a8831b1ced18862af8ed68847108c31041a5834a394a5afc4650c61179623f85e496af3d2c7a74b53890e35ca0b3c4250a22059a503c0f3140d2d460438f1d1e1d17262e48fe90bc52d2e09d80071af124462ee8910968712241964b41877615dc742444584ea111259bc18708c635ea596c5d50c6123264648b2b89062bfe21b84a695ab00240d94ad19cea077a50ec2af05e1239e50e8d608f1b027c6b08cc302c918462ed85f311cd183e12e878c896b16bc3078611096929d60a182dd0311189e21385d70c4d11166da86428887110c20284451d4129c60ae8f031b8129be7938ed0943f0f7c77a4a1d998637b250dc4891d8114e62298538943300a45374a1397b22ba41308bea8087010c18846fb890e184c78f456b89c216d42b546cd8a4e16dc2b646b99b3a03a2358c3a50b2919c601f8d10804b139473040218042009410181f71ee607bc59f86cd1d4e13cc59b4021804a080c0fb8f7303de008459f81cb14ea2d045af4021804a07dc7b98021066619c40e581d1143d19c659781d714310f8e2198d72860304640624021804a080c7b981ef0602008401486710d620f8c5388a1902323a241308ad087c719c4358820303ee073413083e28ce3080c0fb8b2f143e06ec338826116850c0601281f71ee60c0427c86b903963dcc18084f9037e2caa180c02503ee3dcc18086b903963dcc59f46b9965e06e45a146b18d62286c0db8a188d6307040e68b2a8ce307bc5978a7515aa00dc7ba4301804a080c0fb8f7304c20c041f18b65039a2cfa1f1c1ef1432287c5038a13007a1a5a180c04d06021bfc32f80648603013426c85130a823d8c53740258d622d4426c8f73165a14ec0f781d10396074c50e86b916962d4c012867107c61bec57f803d06011ac67b98b2d09af01140f78df086031ac40148333060229bc1f0836102760064690402583de3dcc596853b0d7219c401e8b4b1da22d5c26b80250d6a1bfc1f14b4189ce3a9a1f1c1b903a62d045a984f90666169c2894025804a07bc7b98b2d0a761ae4338803d1da22d5c26b83e30666074c5a94f7582163a2234bc0870d2d3dce0fe8b589ec71adc33080649e9f2cb459d820116653d2e7a582131f8d3d2e5aa81f916e1346e2dd8d1a9e8f00e474d4eb396b207ec59f4ceb99d62cb41088b4c99d707fc0fd8b3294fb29fc5b281f516b129ce0f780c48d731ae4107820316951ae65aa81f516c119c653a8a7d03ee29ca0cdc19b09b633ac14a415b832a01a20a2c169003e056c0a24339886a3ad474341799c62107a084c3d102120334336867119ce1ae419c817887370c6c1dc839a9d0b3a14759463f8be218fa697c2731a5e0bba6d5c4270bae17c46d5463f9ed215f437586c51aa218fc1ca4da7858e09cc6d34e0984de0bc230fce090c490dbe30f836e8c8f15f43234f4188f6027c5ae4f39890e119a74ccce71d313c8e0ca8e7c9e430ca417e83c514f639fc5bf46c1885a175c3604ce9819a40ba153ce9719d20a9a781c13d0ced3a5e1668e9694df134c5374c058be21912519cc05066628ca5f3cbe704d22bea543c029150d3b5e242830307093b566388c011d97098c5f24ec58be23b12764c4750bae36ba763ced504822312762c5db1fd936de0ae8db69d57238c3c8c79112c50a461ee82909d3b050c0c34d4994ea03c450f4d2d859a0b1c4444ccf99e602b23f6c20317291ee63f687b90f8d19fe20f8ccf0cfd328e0a182da8f73175c3dc440385a2057430682b71a92100c6964c699a5e0bb25dacbb51946317c2cc8c60976b318c63485a518d92e8e5d18ed91dae2faa5d1cba3176a07dc5cb4e8f8b023a1a6f1c4771bc53a360c88e7c9d1706047d1414d82ae053420f4d3989b608547bb4d278a96) (q (ReplayFast.packedGroup 6 0x3b0a760c45308c20e1a757ceaf19d13ac605d856504893a667aa8e9183d62d9a6f7c0b31bdd3a0e16c8e829a43078c69d8d209d1f063c5754d7582ba0abc6ba4a8b9d1e3a445d9821715153a461098215155d3a3e5618bc90422319a745c4370322050c0ac48e591ba235a158c2b12045237646e88e49caf2ad463782031801378606e818f02862bac0c6858705b9006e00d828700d6049a6ebcab102452bae06e83a70752118c5754bff971e0a945824ba59fca3b443194ba38dc20d1a27cc04d09f23be25cfcaf704a22ffc12e8ae68dbf2a5461686df1551006e17c801a952b2a54600820b15392d9e7f18b671ffa30b25b3cb6703e62e9a17bc2f705f20e8c0074b959746375c5ca81f3041a2e7a5cacba504022e526ebcba31db2084c7e44db5811607ac66a863698b3022c62c4d5d8746345e3878cef074911ce5fe84ce884b11cc2124d158b8613ec2e34bfd890e18542ef863480370bdc1d2800e801b006c0064ab183aa171a54dcf050b852a560fa81f315692a362308f6b0c2d07de54681f7152a07d45584a9583ee2ff41058a9a83ef083410781f7152933165ac8b6504a22b7262cc033018d2f5e12b8bd696ab0f6479c40078026001c09d4a8180422d52361ca810d8507960f28d8315ab02540c34a9383ce079425c8ad494df29bc6b9420783e2081c54e4a8398b22e9a3f6c5270b6a3452361c6c3150608543f64a83950607f45494cc18032002c05f4c5997e207ec5544c57988608545544c2780123cea60fca8f174e07d45d044f189e23a9a5fac26d020603dc3a44b8984da3cfc104820715912e065c48b81065e2e125f3cbe719151c8e00c8f5288cb119422a8efa8987130c39143f589120fd25f7c42b1c052d2e2428e908ee7157c56d80bb0ee6091c3498537184d039e0738b4a954f118c22a80b901ba0e1c01c81208d872a045d28bef03f62a9a33ec09f0cfa1b0c72b8dec8d3709cc163869a97bf09cc1678db51c5d187e23e83cb013e14f430f8dec96db238c15788328bf708542fd4af19a5a240c169889094f7121c7fb49d788fa375a1f3c2af026a378c66283e6928f16647cd44d989b200b4179490d8b720d2a47cc4d5192d147e0268062898312dc260433f883e04544eb418589120e2a047c10f1e1d014e27d85270b1a19343258f8509ca0cfc0c280531f9a023c23383771eb63db219fc4e5067e147a37cc4851c19014e02986f890d712241c344cd899a29ea30fc4490896187c1b84655936e294230dc6190c36357432a472d8cee0fe474c46af95ee141e12b8be48757097c5a440598756141c23e80590c32184c30584531266235c2ec82bb0c461cb433e86af1baa24b4435889111f2370c49748f9885e064422984a890d7235c15d847d02ba37847774759885617648148e028c9303343cc450780b22092210c4e509c635ca1d5c0590c2624d202cc61310d60164472417f8eb2359a02cc86b11ba184c160817f0a0e016416d8b6d10d6237430982c102fe141c02c82db0c363ac45fa8c1f18b211840cb811518ae0e9c578839311b501660bf8eb10c362f7c0bf842116ee19247588461031e060402c87c915ee102c06883ab11f110863248b7700b20bac21089468a0f21ac46e8613058205fc747819105b6316a0bfc2c7119d016622e849718b63ac40bf818100b231c457b826917c90166283805890d724341588613058221ac1f085dd1d812f7e62c8e8b17ea2f7c0df8c1e90d721ac66086130c32114c68b4ec18bce31ca68bc14f1dde254a435ccc11d82243415886130c32182c2298fd10bb20bac3528d3f1f5611d423e814f02ae345c4354d5f80d60562660c90d0c260b046af43278a060c9a435c80110de0644660886a9ddf10cc68b4189828606440c44eed80aa3c6a760c2c71d813b1673c8be49d830b34162890d10422224232860b028606240c889071b86242a747c4530959243674782db12192fd662c825304ba2fd2758c64b18b52f8e130826517c53a3e75886131d1e06444ae4e8f9d1e24341628dcd0c26258a486c61320460b0448682c718b53ac6309902320353a3e30988349d1709a41318bf595e236fc5fa429187be0a42744c1ef1e79398e1ec8411080e40f41878039069533e667c80a89c6f00e481e4e2d89aa13e42894de98b6e149c2c74dad809603dc03145eb8c5a17aa204c40708111b3e07c86ce984f12141c546cf86ca1b3a558c1f315612a365468c271526080454f4c27842e080c5f54a8d954e2fbc0ff8c2695032a04103820f03ea2e7a540ca81151a07c454d4a8183ee082454045eb89d217aa4d6c4b70972163232dc3cf07a626b2212c4251b59041632d81049b1310e403e8d40935726ac1e583c70fc926ae3f183d31355113e6248181022a3a2c24a8197089e10dc253845108a6321432783a10299321620c864d07452aee6c48abb19020da46424d899b1232241b38ac89b130d941b58ac09af302440714c4983020b825eacb2b032d113e227811503022bfc0cb4b7f804603fc03146cf959a0cc435986cf07a92ca613982750fdd2c2e197858a84f7175c807401784f6005a3f3c1030fcd196613b86588b1700c42c54acd89b2398a14ac4db05292a1e1038f76884711b42114703844a1c0a2b5c5270ad50a7e02f8a86809f042c02741ad853e06b24efc3591d1d276e716800e91d3) (ReplayFast.packedGroup 6 0x407415b89bb07660a9a44bcd63112e22760c886a88cf7358c4ab45db9ac6176c33d807102b61f1c6ba85da911f3c8c3e345db965601c41578d630bce0b0444781350bb62c6c0a78b74911f358c7468896910f25344f9474f831e1d3a3e6c3b314e11ee617b8f188f6f02cc67a47af850e2542158c2b111b91eae26889468d9f00a436745fb810217ea3c8cda700e104f61d9813c8ef7009c47c44d986d6136239ec10b0e791de60148acc8ee31354543467b8cf601c23b0cdcd00e10b2621982c88b071b9c038457f8b0615fc2c3800f099d1ba61f08f208127125c04946c18b6e37c233ec2cf1a5d188e1d686c08acb0974311444194c2352407b8a06885f11fc217824b0486011e045804687f709cc3e840f381e6285a1aecaf704ae30b21a7c6ad1b3d0b463d590150f750b2e69682ea8317027c1e5847b200a1a9435586790cfa397c0b2407180e20b444a94139885e3dc2038cd6300e2256a092c57d069d01c61688953031611c4092844112161f341ae8b6d11c604e4038896505961bd46de89450d5634946b8856480e310cc2438d771b961c9c53d877b0ef2184c82290511a120fec68c86ab1b5235c403885658dd224fa09cc35d16da062c3e6812502720fee45d8d66827304e4099877b0ef211c435286ab0cf235c40b286e9013e24fc3b1894486bb15940c587cd08e20d7448588bb04e61e441fd86ab085235c449f8d611a4a25121aec9630aca062c3e681330f1a25144858471117609cc3c883fb0d4a10a44eb8f2b127d01c621983ef028612641ec8db1061206040be846706ba007c0388fbd037e1d823b1c55b0eb63b5a0c5c2d112a622ec2388125086611040c781431ab201cc0c585650ef20bac3558d71094210a449f82e79bfa04dc6838e64831711040a1818f00e63564219812505ce35b409b8de1001e062c16e877920a2007c68c80d9050e152c5698761838e16fa0c5c77903151106485844111c50ffe1de857d07fd1d6e1ab8d25060604dc714462386a2188a3abc2511801128e0a1818f1ab2357a0a2c9db1a4d04964b082d1020e0494168810708662db44ad814509460b9e0a1818f1941051645d8b6d08e205fc0998139026e050c3bc877b12161f34173818f0d4a356433c81448883110444e44a388e229643e641258f7211c43ad82af0eae128c092888e89470abc238844114b22e0c13a82c70f5e1aac1fd8d710852128c45a83c71a9622da3adc471110e1d6c4698ca90ec2339c3db86eb09461dc41e388f51a9623da3abc75708821d8a3dcc8ff117a1104492412582ba0492311c3ad1c790b2609c82c88b6315ec2d84125859a0492225c6791a7e34dc6f643f39ac21e3447387b90dda04cc22582fb1a7e0fcc31147b9813e358447386ed08921afc64d46f59aaa35822eec2611801103e4a588d912750ec61d8894a87cf103c0c342d18dea25543dc815d05a2238c2ee89631bf210dc49f8cb907ce25123dcc95517d61bd44aa83e10bce1ee45b682c103223aac5ba46d989021b623dcc8870f7222fa1a6c077050e399476e851d069930be1e08c2e9a7b11546c54d35877a39da37ac6f512c926fe21c89be99e30adc4b34cab81461fa256ac2c7121d263e09a88de929f064416e818908aa12b23dcc2cf0bb91e461638d668bbb0adc23b85dd131e34f2222c579059e183422246f5929e10dc6fb8b6d11c61e440ae8de30cee339c56a83e1059a3a5c3dc86f48f23253c3c88beb9bb622723c8c89d07c2238c5b685e70582253c0c8879095ab238c5b6894f07c206544f485e705821e463c88b7495a30c6c1d686c51c4927ee0a1818f1ab2061c22a815f0c6a18c40358235023d2556471895b193e1bdc35688bb1b79254628e85c6929f2db445d8d5712b524e60c786a89247161c65d4565856e258a2aac5650aa924060c88b7691c307945a648bb858e242a45cca95185922ce68c85531b5122365748d7d17d522062c98f0515a91d560aa8b76869b0d34568472d855e220237ac15d1bc61cb437a40e781ce3a2a3a9ccf105291c9615788e08d530b045bb8685855e2392339c0d11e59181e49c8959127224ec49c83b7129518062b38dc88b5f037419b451b81ba1c921fcc33509f10b9e13a82e6873715ec1ca4359855e0adc48040cf819e1a8c3528d510cf23914225843f02d5041e0838950869f03441cd410792a624b42d78437129e3c8c3e38107069e064454280cb1b1a2504655866d0ce6354435486851706248a1a7c9fb1175041e49685af1e461f1c4a78437020e0d640c88d8d1a6a0d3a1acc7550ea622342f98b830d4e1b946cb88b31b12142c28d86010c0e17541fc869b051635fc752858906b23a1a083c92d0b5e3c8c3e3894f086e041c0c88d3511720d3e4a0834f12a922e649685af1e461f1c4a78107090212aa083c27d111a22e40838b82929f056c3e3827d1b6e241230fc4371971041e2bd81071ab62502083c4810d461aa436286730e1a041a2d7c92d129e1b9c37b86ad170624121dfc0d900b90e6613a8a1c869f0adc8028deb0c3d041e2bd83bf01a216bc1cc81070a760d3a072cd5101c93bee794824295f30ecc57c4ef99dde1f1a536caa914da03ec560476d813e1db277ac45108c218d2777c15d196733a46598ff89c873e9c55a461b8c36390a2e8c3d10ba13b662158d208ec30f4c3b04ec388e2))) (q (ReplayFast.packedGroup 6 0x1d7e1b4875e8eeb30040e681c104922f944db876184c22bda3afc0ff0f3d1d767bd8af68e5b113c5bb47258182022c3ab472184b22f921f1c3e3120220ba38ccbe50db709a4638469f8d3e2092354c825059e20da352ce2318d51a7e16388208d37120c7ef468784ee09d43cd457b8af215ea342cf6f135e0f0c4da45d987861fa22c1c1d903ae072c0df8c6b14a22ee45f284d51efa3c2471643e38bb21fdc4178f230b0633741f1467b84a63002337c66f019a034c3eb466f8f5a03444534565820203ec08185648c93217c6d5885c87c719241f1465584ca30021f1c7ff0f2603a41f1464981d2192457b457b90f615ec43445db83f62ad2067c24d04a2094c06745d98fee20bc2ec819500d220ca2ecc83110521e641e58c648b0720946b582e118b5159657b86551569150e2b2881110b6150c43c45658aca23242a0885e8acb14fc74f447d802a11ec23e89808947268c03488ae89173e74452444b802a1eb404f88a4881f00845b8440383de0a221fdcdf514dd04b60968f368147028c29f85411301028e4d0854312f9027600a809d01461f520abc1f51656055a1ccc015124d062600a892a82af0624159826f05d20054383815712650d6e1288af686b32f9412b824d04b22bdc60082ef9e0a31c2174c01512690b2e00a88908567005446b42af802a24ca137c015126d06260c481f5802a24ba0abc5d902ad062600a894f112105b600a893082af11f46d740cf98e200d67628af6802b00d42c186eb19ce033c65488cf006a00546968760819f00d42c186f70d5a005439682ca806b00d40c4848a806b00d40c48f1080e3307414c8ba6806b062444c8015802a00d42c186f70d5a1bac6a880710be2033c1678ea105de301446d82730aea3a3c3d940cf859e1d8201ac015006a033c167818f056601c40c4826f05d234a40ab40cf856607bc0388189059e1f240b680ce806b005401a84a300e20624167848b031e351c0abc5f1180a3a842ba8aeb129500d60c482cf0c7a055c46388df05ba241c2458273006a0a0c618415783120b3c1ac82eb00e2062416786a31aa238bc4ae4015802a055c2c186f70d5a0acc70441e580e624f20abc01502ae050c0c782b303de079401082bf11c22dc40fa8b5b037e072c5a28ceb14ee09840878ad683eb07bc0f881f516663aa453b415787f6005424c8059055e062413782b303de0a2415f8b5b029e055c588835b02da2a7a1adc1ef0312062c4c78106855f09bc24c818903de0afc02c82b3055e41240628ab5013a32aa157c071031207bc15f82b30f9202741578a9f16b6055c0c585e711f630aa157c1890f9202740e588df03de0afc15986a9156a053c660828d0525062e062848511d501966fe81371a0d0056032818b06b6100c2c186f70d5a1bbc37286ed199601c42158015055e367c5c18724855f233c1cc8908802b01c400a8e031b3e175415582af0c661574460401580e21d7c46787bb0eba230c6ea8077050a157400a89048807160c37b86ad0dda332c03886851b3e1d7c46787bb0eba1d846ea82c50e9e24121adc5830dee1ab41398791143a233a0c5c06505ba2b540c587d1031e2df20c5c791121d0596004867a802b1ebc0a1818f1ab201cc6a68e11002a382c00f84190b7e03640e3805c80cb06244838065031224e44af81650312063c4ac88c704ea40ea0b2c1890916063c3808b77057e15743d7818f050e2d940c4848b16ee0afc03b82d11b3e1a8c3628943129624ec2b2840e80cb0624483840303122ca403281890946231c0c4848b11be00d6163807105e21a9c37286a50cf217cc0c4835b020e10cc24389590eea365c0c5893b128601f469283ed060600d42b38133026e17540b286870136142c5a5900880cb01c40c4848b05e21a9c37285f305821aa4616814f02aa06fc0ec81cb163a29445f28c6b177200bc026877b0d1e197c032842d1b2e1c844e085d911f9100e0c488c70312241c0c488df0312122c0388d9f0d4e1b9425182730896100a251c1890f91112e16385f304e60a0c6188b6502aa060436d900b04722e9c15282991cb61a6a201c28318590fee0c4895e869f156c2e042d1850a1a7a166c34f0ded0ade23b847b1281010e71d80431d1506265958188854f17cc670418980e206240ad82a70312100c68587ce831319bc15382cd056e01c42ed8d63086e065425484550c7a0b740c48f8d1d922212166c2a7056e358c0388bdf1d0a1f1a153cf23054e112c3e742a7854e0b4403885d7056e05741668ff085a30a9c22583fb1e460b4415b807109461eec2eb8427058e1c6413a87ca894706440a1807119ba3bac2558e6b08aa061c06587bb0bae109c70187170f861f1456887c087f70a9c15b80710bae11dc21385db15aa0b7421b88d50be61c647f683fb026622843bf8781032a387c251471999be380a225c273089605741668d2b1d2d19ee1ab8e7a8897112c337c89d113d112e33d82a7086e1c64225866f04fa226a337c719056e01c42eb84270e422222225c0710bae11dc66e8cb904e60adc449844b0cde22540688dd28e3301c42eb8d630e311c862f986028cf733c44b3867b054d1c660c88ee48cf701c42eb8477084e19ec45046038e42180a33dc43700e206446c6894908961c64701890e854f358c447889702ba358c21b81070cf6337465c8941013e) (q (ReplayFast.packedGroup 6 0x41898bb918ca1d7c55a8f550056001462e8f611e8e31ac19485ab0ee23c2c347869118e219a43508d031c5a00d2002cbb9005615941b380af0cce1a34444400186262944000800509da08c43668c7100962ad463282f70356225c62e8e750862073c0db834b17ca0c7c13181a70a5a3002025c4ed04621b347ae803d18021a5c0db8be315ed00160008a5106260f8c5dc8c6500962ad43ae800518d60294194889d18ba137c449400594a231940258ab501fe0004189875d17720cd43f1800518ba13ac45040a58b7613840e18b010fa22f94600826318e20a046b7404b80020c4c11b80c5021e2bdc02580a5068e00fc27580c70d9a022c32a40a595ee319418983e30b7635bc6388cbb0726215c1e3886680970c4c0008237018a319452883e30f96212c1e38287109d00160138f970ef50006528831307c630b4002804b156a31940d58199068e0bd473a84311a820d2c18f8001034e068c2968a94800306ac19480fd00460c4c05286670cba00020ccca51000a012c55a8313185a09fc091819906b6263454a435b98ca30b418981991ade31c42d18a51000a012c55a81ab0a3a20420ccca51000a012c55a8c65035630b418984ed033a08940cc8c0118ba0bd473a825318e216d427d8f6d17fa329a13fcc65035630b407e83e30f3e0f1c28e87a4835733dc62e83670662212a052c1ef044a02940418c00834f13b40ce84730ae1068e40683af101d012e61680051eba3004189823d007a38e41ad400594a22ee439280ef03560ca4632804b156a3d5400287eb18ba1a3c7bb8f8109ba31cc6688dcb0525012e528872503560ca45dc8c2d009631ac1a3803f034607bc6cd8b668347009c13f877a809730b418983e31d220ca45dc80270a3a15b40258c5d05ea09fc7be81a709ba31cc66882930346173428b8ca7098d09fe347865f0f89012e077804a83571c940778a51185a2ee4632875f156a3d5409181ab18d60cd43b887eb0d1d06ae7aa8ab501de30b45dc802707c606ac42587eb10160f1c3bb868f0d32213c06e81a704fe3b6c3fd88531b9e21420d5c31309c203bc01383e307820ed41e683310e961d34057880d10ae216c62e86670cd2153c2ae80dd0a2a1ca434686991c7e217c3fe885d163a06ac13f886108de3ed23afcc2d062607ac067472594a230b45dc83e30e4a2ad47aa80fd0f3e1d7c1948c650fd60f1c34787a50ee21474635475f87c61e7c3ce83c118c91c96616831307c61c9463285650f3e0ebc1e387a10f4a0c7428e8ba28e4b30b45288c650aca1f2c3ce43138eaa0c4a1b2c09113be07b2189cc6f06ca2ad46328369062629443af872518d61694143885a8e4b1c940e783128f0304545bb472586ca2ad443c8c6e86270d9455a8c6f185a083c63283690f0220342e1824704960c4c0dd8f050d5d1ace12b8af686270d9455a8c6f185a083c6328369101a092c3c085c709ce1c940778a51004602bc33386b30ef206bc28e831318b91c966168365156a31bc632856506d21e7a1b2cc6f07c61c943e4810f0232319457b83651eba300413081b717c90d965288bb906ca07bc0fe8c01011633b40638c71007e1b3c62e47c98e4a31bc1f180c5043a1dd43c8c0c5045e07bc1b28c648e4b1f243c887c9136e2bdc019872518591f2661687e71eba00f460087c9117a03023f3ca51185a31bc5dc80270412132434786b50cbe22fc61687e706521f166d687c4917f29446378c2d17720824264868f0d6a0314121808b018200fc62e877918c922f6043835a8fd3149c2e2456d89c2319428e856d1cda14ac6388e870b461fa2025ce0f00961f1232ac65518e1033e0678c009177263457b47d18fa2196e1e4865a9173169463247e991960ebc46647e7985a31bc63287cb0ef236b462e8af7004a2ddc63585c7021a1f9a2b4c5991f0d0d965dc836518ba00fc26d8a51004e132434786910cbe195c2b487e909ca31ac19a85a50b051fa601f8a511cc233f4194843100c60124025804d15ee2f940e18d41011d15a607783c907a615a43f4854686cb2ee4528833106ca162a45bc24d03762f9245ac0a5079202b23f5c0230cd2197c3f580a4913b2ad452884eb0652228444e80ff18c922865dc8a5103de07ec3668c0118e214b47bd8b011a362bdc2cb8c6b09aa13dc6e38ef70a25227655a875d1772008c05286670d1a19743bd8c6b0386147c5f2487998ca2ee410a84db14a2008c07f836910f122166168ab518ca040444281ef117207547af8c6b0b8a1f8c387808115ed221644e84d31109227e26c8c00913b00b408083671d4602ba44dc0f50fc522660168ccf05e506661948a5101fa066463782fb068e1364600851d1ebd136612681bd17c90666016820f06d6136467980ae800b2ad461680fd005a2ee47aa81991c1e1a3c0028f92912f0bec44ac1cf068d224e07f83671efd223e19782f2911306645dc488583aa31aa43dcab5004630b407e8bb91eaa137c43ccf35015d1fae0028b7e8fd3149460047d18fa20f1c7eb47e3865e0d9c2698f7e8ebb020c040875d18011f5e63280ff06d21f463f583cd0fc51f3e2758e608f970cd41988c6b004a31723e4c2510f8b2bdc3e1c10d16ed1f0608e8b768f770da41b38c6f1e8e31723d9c5bb18d51e4608b8b768f030da42d4885a8eff1dfc1b38c6f1c6e31723bfc36918c9) (ReplayFast.packedGroup 6 0x169407f83f8815b00140db807f97720004002803118de012c635802f156a00ac10a83611a721a3c3348111015a300403f8592805f00bc5dc822f007a06dc5f280611802098434b8af6834f03e4632402f80c23004292836103fa067c5288061180207f429284d118ca16942a387050d1a189c01781511639067e26883610ef61a4432b88b90a8d012e002804b039e2ee2025c001000a00c40258be5014e2ad427d85b918de0d8410a802b1a721a3c3348111015e300466b86f918ca0e2407f834114a1029e0308c010ec2018460080a596ee113c12f8c5a80c314cc17f4031800a31c4030803117ca09a457b8f7b1da900c600281b700c231c400280011772029c0528c6b033e2f940d38af71ef630040fd8ab5070200c46328c5d0d6a167c19786ff1c59069e0cf8718806313541b0838118ca3174018888e833f31c40528c6b09ee2ee426a80a700c200041b0819f180207ec55a838118ca31742cf8031065e0bcc35a86ff0a25067e030819f00090206635800106c229440788081066a3192053cbb900c200041b080a518d613540538c01034e2ad40888ee11eed069e1b0838104c63192053cbb9014a029c0308bb918d61354000836103d633ec55a807f00563cd405640a780c20014000836103de08dc10f8ab518020444333868d1daa070c0d54061814e07bc6388005034e018460081b71d95018600281b700c107260b9823d007e1a5a0d3cc6f014e2ee40fe8c01042a07bc721417394a205cc62e40a798de02940538c6a8333073452840a7814e31c4002819917ca09a476a8af70432360a0ccc1b70009029e638800106c21eac382868d000a2ee43bd8a51014e30040e08eca822300ac68240a780020d843d587050d1a2ee43bd8a51000a029c5f28d3904d22ad457b821d0e79029e5dc877b14a2070400240a598e202940258be4814b0014134826715ee1cb462d406197ca09a40d3404b8386001661680610096029c0028199044a1c3c0884061814e3a645dc8c2d014a31ac63280a700020d840e4404b814e00146168c7100c2012c74c4061985a31c433d8c7100c209042e280a718ca30b42d182251021018663280a7185a00041b08bb900c231ac0e4c1c9156a0e04131cb0b18b901866168c7100c21c8211ec26915ed044657b81bb0a0d029e0028c2d18de08f41318c6b0b4e31942e380a7156a04040dd8be504ae2bdc3d2811116ed09fe111850884c708f4120c1d5000908f66378c2d00020d845dc820918ca029463580a7156a0726080802b0e361dc2053cc2d014a171c6378c650b5200140538be504ae2bdc08581a38f4a09cc42140a7838a0012052cc2d06b201860e48005985a00041b08a51000a018405281ef18ca040c0148ab5152a14b40d18c6b066a02046898af68103008c0408dc70c12029a0d1ca51000230b40028061014a07bc6328029152a06f45f280cf84b231c438786b28053040c1c08c5d00520cc40e98c6b0b56134c27c81a2814b01840028a51185a00041b08c650206029455a8023015e199c32e80cf18d60cd45bf804d034706e45f240cf800a30b444f80610002001461680a5019e089438781a2819f30b4638867b18e230b45288c65020608944c68af702460cdc1c987b0814b29446328001070208f462e8331014a0d1c40540a5837a2f9412c80a518e101860028a51185a00041b08c6f019e2ad4011820f01fa02bc333866b0dfa195c63285a90962018463584d11f15018655a820f004600041b080fd015e199c32e81bd17ca013403041a395ee06f428340cf98de001461680cf03de330c2848a5118ca040c000836118e2068c63584d1066a15a437f86d107aa069e6c18af682e7388c50c81730ad1068e0de8720819f31bc6168c650b52068c40885c30b8e00140678c2c834730b45288c65020631bc2d48005000202ec11187a51802171c00284d91859033e0de8be5014b142401ac24d180100165288c2d00020d845dc8027000a00d455a8f5510f603f462e80af09d6199c34687711efa3e0463584dd18e6068c0528c710ad6033c4fe870f09661aba052c253014a30020d1c2f5185a00d41ba82410ace029463884fb0aaa173468e8292814b09746718af6806b30b45dc802706c20e046328c5d09be0cc42c582f303de2d9c35b86611b5a22ea002c00106c230b46378bb909b6082452880270c4e1a4432b8c650b52151c29085251de23002000c001000a07340028313000200d455a875d17723194052826304fe31ac0d181fb18023dec57b80f51136317427586cd18e232ec1c987c10f41068e1318c65014a0ca45dc80050626000401a8ab50eba0f8c0d1880d034e0c741e4877f18ba1e5418381130d9a0ea213fcc65014a0ca45dc80050626000401a8ab50eba16ec2708f611602317460081fb034d098e63280a506522ee41898001000a00d455a802b0eba0f8c0f788b50cce1a340d38c5d1ec206ae63584d51eed069e26f8367113102961898001000a00d455a83e31e8e1eec62e884b079a0cbc3d9885a806b08dc180400580020c4c1f18c2d000a00d46358c650aca16ac3af80a50652221462e833d034e01ec3ca879f0f4a2a541d785c51a2e1e820d3c00500020c4c6168225033322dc60040a58ebe2ad4632803518d600140008cf70f763174197884a809706ec3904035800a07540004005985a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3412743a1802a240a1cfc015104d0dd600a883480a711d4029435d802a20647e8834086b724746c389a486b31e1c00a874a868322a400a8800867b03dc3df43138f5a00543c94301914600543fd42898e1216b2131c15d1121097e59e8b69054a2cc212ac4b91e25093e49b87071f22222a11ec015106508de00a87f683b7005441b41ab855611120d3c0151025053600a882881ef00543cc405586ae02d436c405388f22502017c015104100ae07f8a66804f009c1d440298fba25c41e2897e804f0e9c2058451095100065288001002a00bc01380ef034e2bdc0148c65087603fc1a38ab507023cba014c1d90051009e0148a510002005401780551ef6300401581c3036e31ac5dc802701ee1f6c3ec828903de08dc3bd8ab50d1e1d7433481aa805700a401780551ef62f9476a8c6514a2013402a802900020054017805318d60cd43c087db0fb20a241e381ef046e2ad43ae8023015218240154053805e149c7bd8c01000200544fe84e1039e13ec3f68bb90b1e0e7c07b87410fb61cfc3ec82891b5236041e683c703de19442c5805318b903de00080150502043c2ed88c480ab00a402a81bf17c9015657b8263005330b4528823d01ee30b45288001002a00bc632805518d616ac12f802918ca30b402a8c6b0b562944000801503722ee45b381da805300bc02a8c65185a31ac2d58001002a294419a896f068e13ac07b8be503be09646388029118a09341128c0080ab03dc017814d037a338c6168001002a3004763824f00aa316a0a6c02f01ee30b44ff89fd17ca096463884fb049a300466b83a1073e1fb412a8c5b190a05345bb40f7985a29440008015005e2bdc07b830118d631942d58335132e1f6c4b78123068e0e04370897d063a38d2180c35d038e2f9212fc98d04be07bc0ed8bb8805330b401781ef0e1e39b45b380291529098e0178f510bb906a627086cd09f606a46f4425f844a2632062cca70189097657381fb15bd079e0f38a0a84b70ecc1e48986843f0f7430c821f0ca1095e4cf801510ed09064d889b313720eb44de4223820e21b210fc4970c960c0210ec6170ba6329a0f4c9a90d09079e51781fb1449076e26a80270d1507260a38db8838300544c3401d803a28ec54f80ff184503167ac85510189067e2a58d18819f33ac53b40338ac622ca017c033037200ba019cbb918de00cc6168209019e000400a88c50496022c2c98033000200545dc8c6f185a0824462824b005e31c412d825d18b62bdc02ac05516ed00ce5dc8c6f019e00cc0308ab51e0a087a019c02f038631ac6378c710b32148c0e08a51019e000400a819f132e00cc55a82151ef23c2c462836106520a043eb403398e216640008015043a00cc677810f15ee31941d383931311067e0008015050e0a0c01988c502e7085455a40cf819e31bc0b9825f185905ce0678c6f005e070c0ed4055821a0152067c001002a00bc06781b7037a06ec6168cc314a2231412b824715ee171c63281030f861f6a067cc6f180214940008015005e2ee40fe88c50492090c0e181c105060a046358a51132e067c3c84081973e223202ac0550302132a002c005010228ea053c79f002a1f5201ac1ef03d100ce2688509018a33646388361007e00cc0b9402f800200545f28c6f005e30b401a8ab5041e23141318246806b1d54120802f185a2f940ef80350446033a017c1cb005e2ad41208c6b000200546378bb9042a34e4462869105060a04124865703ce2bdc7828c710b321eac04f8292805f09046358001002a31bc0538119039a00cc66c8bb9180207f44628775005e3b52053cbe5039208bc01e8697014d07266358be5177222e40e483131802018410e8c7104d22bdc087828886272944000801503fa149413088c50b06067c57b82811e5e388a0e4c4d1050e0a0c0628361005e072463842578eae30b2120c001002a07646168c6f04822ad410788c503a6092a120c1d9185a2f9412b8af7048200d43e18306806b00d4616424198de2f94616825715ee000400a8bb9041223141218f050481029e57b80a70db50c1e04582231d750c0623380950b250bde32787d31b5102060408c2285eb2fe47a68aac85e7184c77e42ef804e3e8426442938f4a00543ed426384ae09641778af684bf16a4632424184b231c211ec10318c9017e02f8a12817f07bc05f421f95ee079e2fd8c6483b722e463541ab81520f1c63241a3809a00aa0bcccef0b22348c38781788333114c31d41798a060e92088c3d1135502b60568c66815f289452681fd145d02ae0558c60815b2ecc0fe8bfa81572fe40fe8bb0814b185475b89ea810303e4574404b8d0e068a00ec04b003901fe0f781e680c712640bc405f80be2b9c1268ae480bf09445eb404b820603f455640319e0a14cc29b86b0800b001452480fb1429000e0558003015d00ae0118062803b282c0808a5c800b040c07b8af4800300140e58bb9009600140008361003a29440188c0100be2ad401581fb0222199c3468c9709aa076c635405f83822f943b082370e7900c60258f5100090076002805f00fe2f9400e8c0104c2029457b401d809600c4002800113fa27fc0d0821f1ef607ac67d8cef15ee2ad400e80950102138427d8e5d0ad501fe0df8004809701fc0028199000200140188c6f009631ac0178ab509a2008c0568be518ca) (ReplayFast.packedGroup 6 0x18ee2b4874e8c4f15a437d46218ad238c230cc56920a1185e2b48fd88c1f15a47e246098ad23a922c4c5690b11180e2b4861680d715a403545fd8ad236a2267c569099d007e2b4801e8bf729242cf8a4a8bcb17945e481f91825179610982011739178e0f58a348bc330fc61282171549177667681a48bb7229400a87fc87570eac5be45d9958a2f340fd8c1489f30cd426884f882e705cc5dc8a8f042e2f420b9c5d902e631ba2ecc21304222b222e5c3d51ad115762ae85588b5b2cfc5b5829b171d16ae3b380150e85119623285588b1f17942f1424384862e542ac458b896e3c922c1c4531e0d15b62b481a11d7115ae72586d504f515a63a280150ed515961978a548a1f084c5d343ef87de103a0fbc1f7048f091c2ac42498a1e330c5f88201188508ae1158d9a834b09240d2855990120054462450f998607cc1068c1689fb39c427e8bd104022e8227ec1f90426305a1d8c3b109e907060e0886489eb25ec00a88588843005442b430b890e1784210830b09e9132e11e8932893f0054007892e88bb0ae41568824830b02cc1ab818488af10ac30143ff801e055a1f9c84905b21fe21f7ce5303e62a02102c3ef040a084c5b043ef965e083459d43ed842e310a010c02117010fae6fa83890b8e146475343bf8f12347c5ca40cf99d63d0c067411182221f443f285d90fdd0e3624386648717117422b84fd0c2d04d623b8dd5026a331a1a4c797001e1ef217cc7a7001e1fc217bc5f1085634c421f872e8223196c08889b3078a26e2173d00b01e72fd407942d78b4a3092137cce705b2183c817419f8556055a0c5c3a5074e0c8c69141679862295c07e8ab681db207440d8dab103d03ae09f82d70e6a3642032c2bb02ad016e1c281eb070d005e2f98166801f03b4007801708e200543b3876b126624dc46b805900b624ac2c38e8f0f7e240c03287590be624d48128487033e2cb202dc017002a24dc02c88d712661dac3b380ed0866003c24c8471031603bc37386ed0d7e03ac49382e712523d0417d826f126a121c37d805b07dd09be15d82f881d700544998471001e03b400b893711ae01640c586e70dd61b143b5876706360bdc49a86fb057e03ac13742f7802a235c4998dc3088e34d20c5c42b0b2e062c4938f690dde240c37290311c0624d42ea90390f0509be5ec892881db0054499892d1206111446b406587920f3c0768928801f005449989310856003c3df83d31d861bb437786e500ca10cc137892711ae240c8188e03126a17541f88b5307da04cc17d8e67125109be00a8931001e1efc4998ec30dde1b9448185f31b29019600a89331262003c3df85651d85003e00a893308561d9c0a18471031e3564265849f0dda1bbc35f86e504de10cc03989030be6365469889270a1601dc6a58065001e143c1a4892901362534495426f88e20054499842b0996159424f41e5802e09ba0c5c767126207943df405b82660aac3c64017893211c400a8767077e24cc2f883eb01de3ccc376805b071624b400b82e712520f240c54017802a0e2c49683bf126611c41f58f330dda17c449883d305ee005c494818b813e062c2ea90248717005449984711e661bb466583fe802f016c1f5801512660efc30e87690eca32fc065801680b70054499847107d63ccc378870d0dde1b9437680ef08561d9c1df876b124e0f3c2b483f312620e3402d8929013e062c164c5d51c06240a0c5c43307e22d4c09982fb1cb1016e219848707b2050c24c82c906a615642ad8f6b07162a3472e818b016a057c00f80df00de0c9402d805c87e7249c1e783f28ad3005449984711e6615963768ccb125a0ffe6ea88d6871b0054238838c87e714446c743eb802a24cc2f8842b0ece18f43b5814308e21efc1f5818f0e9e0b141f9850f03ca24ac498896b099613fa1f9c9330be2249c29089311bc20e3217bc2f712550fae00a8933125a17f446b43bf802a24d449980151b8a235a1c6c933124e18fc49542f988e20fca17bc0d107fd03ae21980eb0aba35342ef857f1a3217e470c84871fe60f6424c8fa905ee14dc1138e5d071a05f41f58e9285cf10e4120848506060fb417c83870b9618840c541e58286063c03984331ab20b9a007cdfd026e050c0c780730a1e003c03c8d5903ca0efc06c81bf023d154677d824a877f007c68383be8a9f063c53a450f81ba2cda286c143030e3efc66944b596ce36d47aa40178dce1bc438686f70cea1bac6a883d304ee005c3b68d8f0af209dc287850d096a3922290c3cd0a2234c228ac5f505aa191a15ec015057a24d217cc2f90a4109067d4851483d307a4120411181de04422a5c3d50edd151e1c087ce8a470f546b2452185921d6a28ac2c90ec5144e14287728a0f0d8437444f787aa316a26ec3531e020cb40b0815f154e007a26cc41d1946194226ac0151059134e00a8fa51059132e26583cd124d132e1dd83c71256364c49444c7900e005445844b9822a170a259c3bd12ed12c60f78207094a2e2462b8f3e840f2a0c1038c1e88eb22ac00a880282db05b4418447387aa24ba076c0ed124d11162f98e5487ab2cac16040d381a60f52161c1ef0585110e5678aef05322b8a21dcb59169209345b240f381e628421fcc60d10690f8e2b9810687ab0c6c2168491027e17cc22186c8875f21f400a89a2875b22bc00a8804849f)) (q (ReplayFast.packedGroup 6 0x62e0c58bc517560a74584418b8316313c14c8b2283572f1c592829918a1067e1528b1883170a6c1528b1682c305843ec83cb12b105861e483c70fb5057e246839c8293165c1e383bb08421e141dd8976828f0a444e689cb05322742078c02f002a0f5441780150556404c41940e58bfa194206ac2b3102502665fa874901e22a8a040c2c7125d01ae333892e80bf0af4397403783ea20ba001c01b000607940cf803700be03741a9851b1e0235ec20d83230316163404085270a5e0e1c22a8485030e1a4c1c480bb0236092202fc0370036164201bcd11003605b4001801503ca267401b819f01aa31c415d88ec806f15d42bb85af130d000e00d816d000615d42d7857a8007035400d816d1a22000c43a884904ea00dc06e833706a6146c6bd850310aa16341e68527187a322429f8280806f05b42c881bb10d1000e06a801b02da344402f819d058a000c42080370b2206ec41e40379a2221040b680dd066e0d4c0c58d7b135a026441c80bb079a0b0c2ac8fda8007035400d816d00be03bc0ce836100d600dc20d8149028e146c31f8591159606ac63882b50006198c1c78275188a08641188c191f1e324a035cd110582057c0b0806b0562000201bc16d059e11bc07286d30dd612740c78187019603742c881b9048e00dc64542479a96091a162c2c5059f344441742c5890a11a422a860d02da063c0a18e17030e0b1406580dd0c8616443998739199635c424e81b9048f218c0ddc3bb191506e65a0884d1bfa04cc488881681ab006c0b68d1100be1b24439887f108e035424288710af20b3c64f86eb1aa20fe432140d59a22017c00d86c9108e21fc0b6857901aa02ec16181b9135a1ac20dcc72918e10356688805f00361b2443f816d0af2067404c8acb01aa0b0c638821703fe324c3818c1881ab21fc423857904ea0a0462240998b2226b4261851b1c1a0c8c2ac855480bf34440dc805f01aa08b43748099002a006c0b682750b2215ec62241b9857e017c37f803d03961b7a06ac56701760a041234099925e003c412405f8de2159c05d822103321c3201bc3cd0776213200dc0d500360a142af80bb1bad006e00d855b006e135c1c4403789ae006c2ad80d5050e00dc2448a1b070a0d542789039036612dc2738595069d006e1438099057a0354161801b1d12003c00a805f0376049c0c9892e813306e406a82c300361cbc744805e810302cc0b080988037035400d838301660b0c3978b4701010e0e06a812303aa171201bc03d006e048a00dc0d500360d5c0598cc9024607542e0854d00fd006e15e800f002a067406a82c3066e006c0c9898715ee31941c98c708037072400d40d581aa14c42af86d107d6122439682c3022a0e0c36f472d8a62157c1f5838309da0a1c0948037036514c61f584850a621224161872d021a04541c481f70d261a5c7ff472d87d61214396837f0d260a1c6a1472d87d6122429882c30712043c2e1869707dd1b2600a800f133514c61f584850d921ebc34943eb8e5a0a1c1f581d30b810fae39682871a2a1cb429883eb03620a1c06e819d0b2a171c30d81d503020b421f5c28707d514c606a80d90a6214bc1c3472f8e522092396c0d50abe1b442ad82871d9a0b0c36f43878932287c0ce801f0c7e01141c34729856a20d2392d0350ae117762f8842b194907be0f785dc8ab307bc67f438d871a15621f5c1ef07d50fee0f783fa877f07bc1df47219dbe1562325c64b0ab115462a88558896b07bc25a41a983de06a238dc1ef1bb9015602a855882f307bc0bc421d843a156238cc1ef18b10bce17985588e1f07bc6b7454383de150a168c2d10ab110be21785588c8f191c2ac45558aaa1562019c0330ab11b6636c85588c0318042ac470d9dfa1562383c1ef208d1bfe0f78ba4801b07bc00646fd9d62156237dc1ef1ab913060f784c089e307bc27846f983de3aea378c1ef15251ba66a985588a27144c2ac46db83de3e9a368c1ef19f51b360f7898c8d932b6c2ac46b583de39b2359c1ef0d9919c60f786708d6307bc753453583de14d2357c1ef1da1152e2a585588d433fcc2ac44a583de129234cc1ef1dd112fe0f784be8c1f183c2ac469783de1c3a347c1ef19d91a2e7b285588d0f07bc78a468583de360a33dc1ef1da514260f785088ceb07bc677466983de33522a9c5530ab108ee11d8558846308c42ac41af835e15620d9c1ef036508d611a8558845b08b42ac423f847e156211cc2390ab1089e1138558845f08bc2ac42338466156205ec0bd0ab108a61148558844b08942ac42218442156210cc2190ab1086e10d85588ccf07bc65640b5816a1562142c2850ab10a0e14185588abf157c2ac456f83de15ba2b8c1ef0ae1031e0f780c68497092c2ac4245848a15622b1c5630ab106c60d88558857f07bc15f428185021562058c0b10ab102de05b855887eb0fd42ac45678ace156205dc0bb0ab1199600789588cbf27bc32f81f303e2278232fc9f103f2277232ec20d1585196e32e865b187d19760f9820d1825196e1008bec840b08145b88b3304122d6a32ac533099d15a62b48e06871715a41c5438d8ad20e32325c5691cdd037e2b480de8a1b15a428644dd8ad2137210ec569043903162b480c4814b15a405240638ad2018a323c56913f515562b48554806715a4019463f8ad237ba30dc5690c35) (q (ReplayFast.packedGroup 6 0x2f0a0d4ca23040228aa0bbcabd03fe303a09ac25d026905c60b88a99042e304a0b8c20103fe2b0a0b5cac718da08445e7414182e61b6c27e413594ca298c0fc8a68825b15bc2958ef509d22d8a056c5e50159041624184091bed03de1008ac8819319d429a80c9168d03b60d3881481d730b41f68aa881b7187c53940d78de634ec6fd40d38e121c443628d71073610f424e40c38772034a052cef1048502662b0830a812306840fa40678d860912032c6130b5618642ab85cd0afd017623f834080af16dc0d440558bee087a029c4390699013e1d98afa808f3c8c07b403b8f12092a00fc05d003d00ae1978335146207e451340299d1a187c0188cdd165600ec0278029107e22a44ca8ef9132500a601888250062224401887bf165611f421b847f008e3374018804f00a600ac1ea809f00aa269c4df8029155a0aec4794055819a027c0ae85f107fa33a465982d90cda19dc35e86891b821cec0998e450c8a27cc223857505f60dcc1b6853b078a16fc4b9826d0209014e452883b1302260c77787d4809f00c44228b2b0062337412f403b807600ac02a804f006225fc027803119ba269402780310fba013c01888ad07c2013c02b80530062211416c80cd02ba027c0bb86810cf21afc665816b07320f1417e836f0849015e59580311345013e5958031009e0eb442389810fbe057404f813511e101560aa8fca809f10dc015803119ba24dc02788910c1a17c42eb83e100a6109c1fe8cb31c8e1b4c224815d08020f9441d817105f61c5441c404f8c1a123c3ea87ad0f363fe40ae806680772cac0188cdd0ae600ec3f087df0f5a1f1c3ee82d91b5500ee2b98b2b00623374265803b107e22a44ca8eef132500ee5958031126a132c0188cdd0076229441d8eef130500ee2658437095211440188cdd1122175c213803b10920fcc6d5403b82ba027c1f48507026601944778d791c8100ae01585b904762bfc04884510d7100ae5958cdd07aa00ac027803b01223f342a887ed014900ee01d8099074900ee595802b009e0f5402a8551049600ec217803119ba06842058419064608ec29984a708a6146402b4065907201944b8402980520f1441c830100cb3bbc4ba40578a16133c2f382e30ba60a2c03280c300ae1df448f40c38ff222b41a080d7110501964d28849132a035c479405781d60b6441188d11dce245a02accdd0fda08ea027c23f04a500ae02780c3165600c466e849b0a3a075401582e70f6a01943ef402b907620e43cd802b1b65013e0488056806300c41488091009e015402bc0e300ae0502052c6b90133114457f404f809e00c4048848106a61b643688e0c80ab04b414280db00aa358c0d0809907aa15742a580a50b85026638e804f00620a4466e83d51f1a005439082251576026407641419c9a36fa096c0310cea1bec205812d022a12ba096c03101221a1a06dc0310122036c34b86d10b79036e14280db044a171a06dc285009e00c41ea872080ab0d94018404f8062013c02a803101220a441a98f051b39015608680bb0d2e389a027c03105220244687804f0d0a02da027c03105220244687810d0ae617b406d8f5d009e33747c6801507aa15b421b814102b204b42f382a100a903b600a887106ba21ba02ac0ed103100c601886751d120e9a018ccdd03b633741488f8d05320c74018801503c2015411e8d63047615d460287330e6e332c34a826b100a176c400827b060109ae6b1801504d63c8c3d4879f0f3a09ec3e34055866e01542c942998a6e0e92018ccdd1bee08ec205858500610a461488df7081639346df83a508c219d42a542918996246c19e83751bfe33740ed4171885a17c4306848f08f20f5c13d86d31aa2113436e81711c5d097e456835b075d0266324894880570264015425387aa1e241df8a73007e380211fc52d09c215c211dc3a9074e102c75a4235908a003c4cc423194fe2e341078b6483eb13ec32a41e588ba03520ddc919001e208a0dcc7d9001e1e6a091c6cd0245062e30986008207005407887f6806700cc2ae82c0813303e404c402b8e92040c015411185b62bc4088414b832e052a088c1f503c9012e088818a806708c40dd8033047608d406a83d50372063c6e5821d00960054332800f04ee1f62118c03304760b0406a862d033d08a65d08229161d06e6019823b01aa372c0dc4229854a306a0ddc033045208ec11a80d5037601c411f8231161e094c1268251164e2c3473c8ace847f035411a823b006601c41148ba104a609341288bd3172639e4571423181aa08d411d803300e208a414c8bf304a609341288c5317ba39e457741bb847606ea10ecba716260a9462341bb85b606ea0a5c25f15fa2c0a019c153029e052c1148235006617ac6628b5913b22d94776824d169100ce01982c0831b2e9c623829b183900ce0a9814f02a2052c11d823f046a16ac06a82ab1ada0a44159803305ba08c40c683ff0d3e0af40b380dd0f3100ce2a98563006617f420f850304390af60b685910af62f4c629829b19290a4606a829113ee279414d8a02856b0eac5ac42b393f2279c14d8a0480e301c45894247849e401a0cfc58f175a067c62a4231849e0b7c63f8bbd053631320fac1f517760a745d441f5854a0a6462541e5962a2c1c14d8b1e837735b46e580d50b9e093c63f8bbd054a2c820dccbff167d) (ReplayFast.packedGroup 6 0x2c1ef812b0392037478d80831c3e372431880930c9e018c19380530446162c7ad80a7047209d401640a781aa09d40c640939afe019402580dd057e0a040198091002216ac06a83d50c9a17e414884cf0362077c304851903d23232041c0110b5618bc77f846701060d7c2fb85fd0bd21bf2041c64f01260b4433f404180223cdc020813a80e7050c0c782810b5638440398569024d01b600a836500cb01943fb806501e22092032c3d5006e005444882af01aa1b9c3768ccb1baa005449682c108560aac03681330dce1bbc372801505920fc2025c2ab00960f540cb806507fe20bc16082ab00960f540cb806507fe0cf4072809106aa078c6ab84d5010609b4079818102cd020e2d582ab0dea0bac0bf814d0d5605b46b8824110661e3c634885480cb0b0403280e5057e08b4048808305ce0cf2041c04b07aa065c03282bf00b23e542d581810ca2194c2e784130a02020c0d8861a810706040bd81430b56053c09881af01be386c3178487053a0aec34f4065857e0b0402583d5032e0d6c1ea882f00960f540cb80e500a209b4019808300b20aac0538d4d0baa1a7c41282f10d4e1b9426584571db22fbc2f7890900ca193a053c3d5014e0c4c11a40a78556134a041c04b07aa065c06a82ab0f7e0be41a480150be61e8c699875908ae1f1c3d485d51a99012e16082bf0c3a039453f80a7012228841168b6501fa00cc5c6861d004600445ac804b0a4a020c054866b0cae09342a48b4909a206f45c540a780662e340088b5901ca29fc59f80a706c20a54382868d1a71029e0488a2101ca29fc5c380ff06d2029a072c091002203ec07282bf058208cc019861d16b2288459f8b65171a132426d86910cae15142d48b8681f70afc11c40e587aa065c06a82bf046603940a7833d1b9601c41ad869f1b0a06040d580fb00a903960a780d5033e0394391828c81cb0b0415f86010c2a053c06a828f033d02565ac8b3f03e22d92048c1550022075c0e2843a80a30044103805080ab110c06a405180660912025c369170d004600882bf058200cc113821b0b560f54025835500a2077402a8091067a153c08f82dd1b7e0d3c31d8efe81230b740b34055857e01440ee804b00220f541aa82270436063c19e82e71892059a028c2bf0096050c110822704360dac7828881031e0b9419e850500a20b9a025c4cb02062094155801102ae11c415f82c104c6088406a8dbb0dce24b4376867902d204cc1f88dcb048d004615f8221043604dc02580110122050c02a40918022024425d804b057e0b0409b85330c26125c110803304360b940ef828f02a201dc0a5862f028e0252008c091096e04dc2c980110369024609b8593002238741608613057e04dc26c853301ca012c110821b05b601561728880809704dc299804b00aa0b6c07240558976012c15f81371e0a089c10d81dd051e080c15f82210096015406a814f0221012e15f82c10c2601543008033069e088409b8f050a66089c2d580d507aa050c3238187029e164c00c828d1afe024430485190095015609b8533058216ac31784e30bfa015209bc2c10c260afc17a81dd0c9e17dc1478653092e088406a82db026e067c740817d061504de16086130ca60b6c29b82f5038e077432785f70832107424b85ab029e07b42438b551ba204dc0c1850c83db0afc147822101aa309c0f68eff0b590bd61608613057e194c019821b07aa16fc17a895905b6003c418436b857e00cc10d85bf02da0bd617a8c91191e167462040e58b56016407242f58b42310c2cc85a71889097612e8934859f12947a240eb859e03aa0bbc2f502ee085c1008a96828f051c06a4365801e11ca0a5c0d507aa052a152cb93054a2fa2016cc43155230e45f8802d01063e3c1b58cf886bb0d54127429d81aa31fc626829d16410d6e1ea849e86ab127c354434f88aa2d7a1a6c34d14ba31d41998c78869b0d34529833518ed0d3619885648647082c50742ed841a085c50442d785da16a416b42ed98be169c61142e39cea38543494203823e11041714095812a07b2033ca3104062832020c04100cd078e15583ff104905fe00a82ab04fa05fc176843f0d461aac6a88d7103c60fdc3208836862703541ea883f108239cc41142c790620b1c21584ca858f20941638d2084c7098c412430b8c5618bc27185ab00aa104c65885fc80ab3464048853700a9025664c809504890c0623a83c70bb50b8e18980f10f7d05d64228839107e05d441d425790de00544c8422381aa0f544ac890904ae184411142cf859e083e107820b057e31ba167cac9041a0afc55a40a187660282162c2bf09e207da161c333190d025604a8ce4857b03541ea8823046a2104308883e857703541ea8015020e08d422281ba856728044fa820913cd0a8605180150a8506a629385fc814311ec04f87cd027a04cc35e8886813b027405040af815e06a410981f9146d0a6e56e80f514fd096e12d84f481431e6c050883a85332f1c1088ac08523114429c428b84222712135c08b018d097e1ea869a84bb0aec41242538822101c0e981d10695092e20884071fdd08fe00a885e847b0f1c1e9879e847727944f38466844b28a40fc8a3482d716942cf816a843f297c5258201146907d659c8b8504262dba00fc41508220f7c00f40ab815607860f0820104262e6a0f0cc0f03f2)))) (q (q (ReplayFast.packedGroup 6 0x20940078ddb006d006e00d8239067a00dc265828d104a05140c8828f0c3e3374494892b0ae6027c311892c851f10dc0c88145085a24c41e885111b1a24a413b89030a7a1c2a146c01b006e132c00a8145104217cc0c8861f105215cc7d9882c84871ab46fd423980363c8c01b401b828a003c214846f003620c4265849d0a221bbc3728df31041006e007801b104a08e4265401b801e209480c801b1042090c747882a848720942378145059a3da200dc46f028a15d42c3882b076a0c6c7b486eb0dda1b1469f8731072a20a4223824300361894744853b015508e600a882101ae0cf2103c015081a00da0a2c39f124d01ce24182070472051403940d784e6035a140c5f11f6505060a78141066206920d7c1af016e0cc4088425b84b60f2425941d78236075a049c969078e0f34049427f84361294008425d88460a8c71940f781e2038612e80e101ee029a070c0e11bb1097605880e1188509465398032849b129410d4007800e0b5a09ac007026905de003817683eb001c0fa421f800e087a057c007015d05ae003816a800b001c00241e7800e079a056c007015902ae00380aa825b001c0964249800e1192123c0070dfd091600386a48487001c2894241800e12d211cc0070d4107be00381ee846b001c2f04233800e17ea116c007071908a600383be844f001c2a8401d800e0072111c00705e50886003840e843b001c69e421b800e1b7a104c0071515081e0038fde83ef001c0fb4205800e189a101c0071da907fe0038bb48077001c01d41f1800e41220f6c0071fb507a6003861683c7001c4e941df800e27b20ebc007139d07260038f56838f001c54440a5800e02920e2c007152106fe0038b90837b001c4f141bb800e2aba0dcc0070c6906d60038aaa8363001c57941af800e31720d6c007148d06ae0038bf6834b001c610419f800e2f820cdc0070c7106360038636830f001c6314183800e30a20c0c007149d05fe0038ab282fb001c638417b800e2dca0bac007176d05ce0038b9682d3001c5d74167800e06920abc0070485054e00389fc829f001c611414b800e29da0a3c007145905060038a3a8277001c56f4137800e29a2098c007169904ae0038c008253001c50a4127800e2b5a08fc007156904460038c648207001c63540fd800e2bda07dc00718b503de104809081e7001c5bb40e385da290a070c20d0a1d00b6003802d1cad033e60881ff158102f625280128177005400789868083046c02040b5816a30240fc8bc0816b084c1008b98810b0d4c3a34065800e2dba009c00700ca035400984fd1e8a2d9c2ad810f02360dec036816d1dd6021415682b910820f341dd88391c8220f2032c00700ca004c27e855b0805019603280128003001c0004085800e02140004099800e3d12042c119023a033a009c0070ace0bcc04c801306c202d430e835d010902d600385670912069405d84ab17aa12b2042c00716422ef46018c5b010a31f204cc00705e60b72042c7530359004e003856704860a0c009406f800e353a009c0070912159c04281a50026038c05e813b086602642d5864b016a188405d806f01c20bcc00380150b5605b435486370c660e341c58d011c4203ca070c007086602642d58567091206e411a8037001e210c07086a9109218dc319838d0ba20e2c6808e211071038600383d3001e08d430983f5037617542ef85f317de03848128717107a10f4362867281c7122425540e181c216243714085800e159c0d28085048602ec0df819705b60ad2042c14f091212b2009c61f000e0bcc0038567034a02ec30e8361016a004c042814f05ba387a042c19701c60b841278b4f166a2dec56c8525010a066a079c833106e209c2e8833c81e3001c74c40eb800e0b3a072c0df01ca0cc451c81f31489039661c81f31815037e61e81f31821011e02387be81031a7c00a800f010206ea06cc00701d609fc12440b7800e2942058c007185902a60038be4814f001c5dc409d86620d9c6ef8dc6812700544254091800e31ba039c00709063f7c30985cb00e60054824809d14e629ac06a4073800e19ec0398f548107001c1ee865f034214b42674073800e19ec7484071800e121c5aa840907f62752036c007178e31940fc8c1080cb001c5b3406391ca0ac412e4059800e0fba02ac0070491014e003863280a306841d187b9064a15b2026c0070281012e00384fc8093001c1024041800e2d5a019c00702e500b60168c17042e2a72016c1ff01ed004600380ea80170f2c1e48958800f024402582bf00ca063c0038239045a04a2003c007026600b40258065057e002c14280510b561c9c30780d900aa03540388251057e012c005828500a216ac003813300ca00b4393860f009200cc07780910022305c51c82ef174100b602582bf00160a140038133002203546e5821d045225b412682a501a9002e0168091000e04cc02582bf006603bc06a8281188601c44b6800a805b01941ad806500960afc1368051016216ac05b86210176001c099809101aa063c0ac8dfd086600b40ba8842805b09d4418400b948a2f6c02682ef174d001e003800b00ca0afc02580330b56153c140812b05ba18ec0204007800e002e032804b031e2c12003c2bf00ca01b4048804b00b20b0403982bd0286063c6ac8281093200cc07780110b5635b40a980070082) (q (ReplayFast.packedGroup 6 0x135c275802d017e2d8c2528071000e05b40448309028a095426585110bb10226016808f017e022407d80db1d3502fe04484a5000a072c0094089805a13ac2ac84a5000e001404481e70302073c119816c811301c4016856f0606051418684eb094a001c00280bf039e022205fc1b3038e0cd42ec4071800e13ac0388693062a00243688089828a00140e381e7066a07642ec4071805a02241be8070811f00b42018004811b10441ee860906950226016856f01f601c66d28000805b001c00ec005023e044405b80ff050e0cf2003c0050702151c003801d0b761b8200ec56f09821a6425f80fb01b60312003c31707b2151c1c0803f09d6001420b8321063e0c74003856f097e03ec3018706800f023c07e8111016e0a1c07c833c800b00740038005007e0e042a384eb062e10c400680c7045602240468071005a105c18f833b01e62d5407a40718ade13043018070805b00740038005070229cc2a3831708623992002c02d000a0002058c1490761021e0f58012800b00b40b68075000a145c27d814501b20502002c075005a001c00284351ff500160038005005a3dc46fb856e805b042c002c007003a0cf400280870df203c2003c007067a09c40584007812200b4081816d017e001c27d87f3020606bc0a24103805a02440008e13086a37dc150402d820600b4085c1af1dba0512081c01d020303dc7ae8054803b007400840a3847e028a07dc483000103d63f4857081e7114c29486030e49007610d81230039036e6f3800081b304442d1817c803b007419e40d3891219a40cd40c1828e06041348128815302a42dc817d04d203f4079844f04ce03ea05fc0bf0b52166c0c140bf829e16740c340a580d2176a03fc12704ca04c203ac347048a0512037c57305c5017e2858511199a0512026c16112f61f541e9897c8097229c00a87fe808f097c29184e91b4206a470c404185260f1401dc85b002a25f2018ca6d006203d40808aec80631b0457d402990d200544c540278c3e3374025805f00520104023805d00620134142803b0216009c08b85750bda132c03783a508a202fa037c4cb0ae6246c18e8145094601a42ed84c706820f6c03f842480bb055c08c8166808303bc014805f0096187c02080750506089a020c05f0096036c019402980de01746b1804100be012c30f80a500c216e40608285005103060a281ef041212f40048335065e0c440d68a2704222832052c05d0096017c2c080a480df01746b1805f0096187c18e84351d2a3eec486803f007501760208029009601bc22883a7097201bc2288e87028a120c234891b1ac60104018804b19ba187c26580690946176c263805d09160f6c13d85f10dae1814395850b11d21a2a037c04b0082017c037867501a501be1d183a7081612a408a810d0075013602f804b0099010602f804b02ce055c30f806f00820a12037ca730505017e025861f15fe11fc73a80c100de051406c810300be0a0c0e7806680bf040c06c806f028a187c57f847f1cea120c10c81cf00be0912081cf23008e0364060804b05ce2a6c0fb40d9809607540e685c680df030430f8aff08fe39d4228804b063a10d47208e87068616e403740c18c3e2bfc23f8e7508a2030472089b71d29030630f8aff08a2120c66e8145018226dc1d3857501b2246c08b84cb00d2176c26383ad0ad6017206cc61f0182012c539822f15610306791861f007a011c53980c1045e021c0028aff0906018a05fc91b0ae6336c03481450bb6131c1d6856b068101fe36a8e4a80cf09140bb8171065e0cd40338a5a80df3c140fb404b95fe012c03785b509060ce40a2861f1ac60c3c03181ae80df0774025c04b19ba0b72025c61f00963f2c6b1830f028a0d3466e8e8d049d009e0858117004d00d629680350d9a002400c87b88097055473e402d805a15341c0802300fe086a016c0230022008c01681570a12170a016c02301b2170a011c023005a00fc044804a805b01bc011845908be1154016406f870215342ad85b700fe01bc0db805f040501be03f809880970a1c05f40238046012c26b80ea805b03240164023809606242cb8011036e073c0e6806f023e02a405b81030122044401180ff09f101be025819900de017a0c4c04b0065054e019837d06ee08ec145815280970e04025837f0f6e0624143866900a9012e0258307070201540e5804b870200fc1148381007e336402541898702062402683d904a61a4a0c4c38106f20dfc196846709ae0acc0eb84d701aa12640748189055a19bc4e48213138d062626b82b3007e06f466c81de801f2124007899c80f301e40a2413d831220aa061c45108c20632050c923003501ce00d889100e63c8c023861f104a05140d380a112fe030c489407399ba209400d81451e4601cc49580470c3e0adc09e82570186245a09ec0470c3e04f4494407399ba187c03941a799ba24aa039c751115a229422588a7115201cc31188ae827b027c09e82fd0d7a2d720c9c5ab0409034e14285c2803708e400a801b028a20d4069833d1bb600dc1398015079e3d9c37b86ad1bf62082069c18f0472132c0a2801b002a20d40c980370e860a3441580d3106207c41028829105a3f740d340d38a2209d406985b0851b20842f986130e861c0406e88311d3a148422a845f08da13744144193832627a211cc01b126a) (ReplayFast.packedGroup 6 0x140578331066a02b401280b48033073c0e68005003a087c01683310402301a004ce8900060a1c005803b02da05141db83c30012006404b8051002710844bb4003850e002c0018185008a004c069868f004200cc104816b02d900ce14381450236046408780b9000a0cdc019860709de023a010c003002600c426b83891ca20bfa009c0450006002c0a28013039a013408d84d700410136009814509ae019a022c003030a00ec0e78012807700c400fc6690319000e2b0806f050e002c018801f0c06000c08d810f095a02143034003803e000c7608287001605140b683cd017a01ac0e680708007007c3098cb91dd6358c2058115197a000a00fc00b0062007c231803b1dd6358c08d8e7b10d6011405e403b850e002c0a2803b023200140b683cd00d500ee43584d70179007e026806f003e12545a1904106a60f7c0e5863f007621aa00fc2870016181c08283570396007a026c0310371000e0058145050e05b41db80290996144429d826d0062059400f8003009615e47418288803f1b44009400b8016007c009804d00f6073c26b8346803f002c026828702da01ec002805700de00c433a805b060a01fc203841508261044125808d067e070c2968185003d01fe018804d050e05b403d80050192015e249849500ad01be0ce81a10025015e03583bb0279013600584030ab6008c28e8ebf07120d1c1ab871a807718a40a9400b9bf2015c19e80310016132c037804d00fe13d41ac83bd10ae07a401d407f867a0ecc1e489bf038101be005833d002a26fc12d404d90760f24420403b8cfa2522005c33d009a002c00a84f5047a00ea02bc0311bce0a1c0b680310162015c08a8e41025a030a02bc28700de05b40588e4108c6118422d831d092a01ec09084cb0ce2015c1f3834480df0a1c0b680b101ba01ba018c4510912120c03f809900620a1c0b680b1012239046bd811500df015c26540318062121c24480931cea01fc05480a700de0514055832f0112028c10781a4815708d4107865d0375029e018848900fe024c2438e750152029c04c8f5d022e0162053c005068e05140538f5d003a196a054c031090e12240498e7500fe075403781450202029e00280a30662038c1768322814702241078217186d01be04980990062121c2448e7500fe120c2288edd02da132c0588e871c8235ec34b806f00ad026601884870912024c73a807f09060cf4539809d028a028c0084031890e12240498e7500fe120c04c833d14e602740a280310147073444a4031867a086c7af80310a3a1712018c21b0d2e00c204ec3cf078a13d204cc093091201fc241845101320744276809b0246086a04dc2870d6605b40588e8701210266766809380fe120c24484510136024c04e8099023603c204cc09909623dec143816d01623904048409d94e603aa049c07f09061224228809301c1026e07b807f09061224228809b013a0a1c0b680b101223a1c72086b30e1e044c0e48346813b0cf453980991ef60a6a04dc07f09061224228809384a20a1c0b680b101223a1c7208363021e07ba048c14501260f0c27a407f80fe026c24480910222082c14c80cf187a13b40db8f7b0d662f9a048c07f0136131425e81cd00fe001410b8c8880ff1224560848700fe051473f8c810222024403680df039e07341618a5c812307ac0888c8903da084c7ae8bc680ff2b040488489013a1c6403f409d800a2b04048848901ee3d7406f4091891229cc24382870232024418b8347039e1384580806c812329cc08c811b01220d1c0e781f4812329cc08c80051cea00fc13581e081132a8455c820d036901fe06f811080eb01a423782d902de098c65a406f821a07da034c2e91069019621c814480c31fd400a888a80af05b40348300806700cc19a832f144e084c52d4033805a084c5df8bcb14521b3c570402d94be0cc4641401d866a0cbc52d82011461001e6198333187500160038005003a073c03a401d800a00740168061006616e402b82210236001401685b90805015e27080a2805b001c03a8005005a070c0548402805b001400e810f038603040168005003a07ac0e1810f000e015c03281b104d2067a032c0910236043c03286cf024d015e002807f003900b600e8005005a01bc02b840300ff046c0bd4057805a01bc0028403003a0014087811b00fd00b6053809103fa04aa00ec02d003a015c09d808902e6027413081be813b001c03a81c30009015e02b8089894a022202bc057016e0074016813503f6001c0d584df053e02740e3401d811200147bd8057003a00b420181151d65015e0028057026e007420181150295028e35a80130ab1015e0038089000a01d406581c3038a015c134817e8113007405b8007005a0a7c0028091011201d425e877906621adc33080a30386100c0e280ef0a3d028e04887790d6e1984198821501fe070c0d181be811306d410a816880df001c00285bb00e900ce0038074805b001c03a81cf0009001e0168005000e072c019402d805a00140378023080501be539802d800a0a1c003800502da00b401f811b000215cc037808909ca3ee4047c37904f1022604881ff00c202ac2d280ac805b001c0198007012205b429f8541005a028c038c0011c2604e4349402d89ae001c016825f000100b6003816702da05e404884bd0b3605fc10a8174800f))) (q (ReplayFast.packedGroup 6 0x121c01b84cb052e10ac2f9800f004600bc0c9816d0042379413a8029054e04bc2ea8009000900be01184cb006e0d740068a750bba175410e402d80c6000600084ca8037003400a878b01d90006000802d002a00dc00d806903261a7c798800c803700dc3ac80d4800300dc015801b000100b600a882d0042355c01b402b802a0b1a002cd73000a16b2014c0790679009606e833c8047063c19e402181022bc200bc01700a5000e0018248803f000c2b3401780061572009c14d125100460178902801f08dc448400d83b624da005c015001e0e44246800b001a187c791833d01a200440398d6309963a34074804f1226176c4a0813f1d5a17cc1eb84270d06101403e8e688023003c1c8800d1e460cf430f8437002a00440c88a851a8a2d4423e8017122624840108012802f00340088a850322003c1c8800b1e460cf430f8015003e260c00b85150e6e1b2c092814500fa15cc073401f8016003430f8437002206446a2847d001e0e447918a8516a2050c19e8015013e007c2b989950046008601086c680470ecc6a2806901a2124c1cb83191386132c20f85d70b922afa010c3b3013e0d4435f8b5d06e20bec29d84cc803f005c0098da30a2900460078391001a3c8c19e861f01d2004400783910016003479180e905be0cf430f8015003e0b4c01089830afa005c64e402181a22be200fc00f00160034791833d02ba034430f80151226248423d83510afa005c0af902e80230b7c06880610bb63b3c57c400b801605b2007c00b02da003c0a289bf003200540e080bb122a00440254019804e04f2007c00b0032003c00f816d004e00a200fc00f0652002c00a80731261003e007842d0995003e0078036803701dc19e400f802a240c23880190652003c25086eb19ce3814165400f802a006c00740198032007c24f800b0c7a05b416f802100c211d42fa82d508e210a401180030aba132c01285db078213fc2ba8b7d032e1a2c28582f6804b000c374833d032e0f3c5bc402380c211d46cc8068804318f416f803705b20574005816d002a11c42148eaf00ea25e4727833d00061ba43758913050e09bc617401f802a070405d89150852393c0254019801605b400a861f004e25dc00c833d032a358c26585ed130a0a040344019802a002c31e816d0c3e009c4bb83c5013e03bc194801903222a145a88573130a010c53c4019802a002c0b6861f004e25dc04f80ef122a0b542fa80170cde012c0ae8e05027e32747fa868304b21a7415440178c16183403480030a95004e1d98ef28017132c00c8597020e0e8400680130016111400a815b1105002e00c83a10026003400581450996165c08385f3002e381434186e51bf23af403440178996165c0838445002a220a005c00d086e0cf41d080190026005c578800a802f132c28880190b2e041c21383a10be6004c00682df0042008c70286830dca005c00f85fe804732e42ed4021a0021aec00fc0690baa148a005c4cb0ba20f4428883290b2e041c21385f3002a007c3a884c7008e01a400590010bb5002e265800b18f632bc63c401f87a209dc23b83d70922057409f80cd1c0a042427b8ff50d021a0c0b1832a803b3c8c19e40199ac60032009c013001a165c0c883e28027132c1d0844501a9003624f800c8023381467386eb0dce132a006c3a10596132c7028ce70dd61b9c01b400b8baa175c03480098006062a003c0030445001600284f31cea33dc00181d3033a08b42188d0c800b00e4002807d1c5500160298e3702a20fc2001c005000600c41204005800a001c183800304fd001e001821b007a091a002c00b0022001c2a381450012045c00181eb01ca0012003c0070a2e0044766800d010e0042006c0030022001c27080190026003476681e28033094c041400d8006006400640138022001c27080030c06067407b400d80621c1a003c0110012002c08b80070a8e0e0418b803f09d61b847318417063e0034218803101e61c1a003c0090016045c0028003000e07cc1a381450022004c00e801f066207ac606401f83d6301a00ec117000a07cc2f14013822e00140f98347028a004c197833503d628c2009c11703d628ca003c347028a004c00e8007147d007619783351479004e1a380130289002e0058010802730ec52083311869004600180110026000c02a40138062004c059801e8027000c08040098006002402c8009002600740018f5d009100760098003017200240598021003a034a010c009000600c40ab82c509ae160c0cd401d8d5e012200cc03d01ed0026009800900263b3400180948027000c1188003094a29f2005c0030499002604586d08007000c0e681e50009000e004800300d9002629a8031094a0632001c0090c3e0024005814500060cf41dc83d1079e00c44ac855b004632dc0e0400980160514001833d013a002c0a28003067a0ee41e283d10082009c00940038006002414380191fd612fc260800b028a05b41e183b70122004c2918d230069006600e800900060a1c0058145006205b400c83c3076e024427084eb0026008448d84cb023a0292010c005004200941988bbf03f2301a012c225000900860158004803b0024001800b028a00c42768019850e2d8c29586b302da026c1e183b700260e9c1d181151f610026001800b028a002400e8cf7003100760a2816700ba) (q (ReplayFast.packedGroup 3 0x641280010021000e0058824800300dc000802b002a000c265842b0be600144168c9f0dde1b947018ebd0baa005c03440058056132c0c980d700d1000e01b8001001a19f42654001800201a400d800100d200dc00a8005105a11ac26582970be6175c0078ee31d7a409c011814302661c7c00f8d71040e3da409e80250141000601b802d002a001441680370042008c0a1801f000217542118013000e000a000c0210046050c00f8015000a20b401b80010012004c12e80d4803f019401481588007000c53a4009803e00241a78a74805b003c14b84ca80430054002882d026600dc06a86110995001601680d50866) (ReplayFast.packedGroup 2 0x401b800302da009c09e800501a2187c00980071d1a3e2457d4003800200dc21b80050012004c6fb80690016000c00080370996004402f8009002610dc6fb80690a7a001c002827d0b66090c389400b8cb204f2004c0010c3e00da003c001006e00141e583b3003205b2000c49b00160002002c00b003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21249 : (runProg 6 (evenMask 217) (s21249,get4 s21249 0) p21249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h64 h76 h78 h84 h87 h92 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u84 (R u76 Z1447 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1453 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1456 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1459 76) 84) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5067 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1104,(R (R Z6700 u64 64) u128 128),Z1104,Z1104⟩,⟨(R u43 Z2223 43),(R (R Z7604 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5236 u29 29) u90 90) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1239 84),Z6933,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2357 109),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨Z369,(R Z5645 u90 90),Z369,Z369⟩,⟨Z1755,(R Z7177 u16 16),Z1755,Z1755⟩,(R u113 Z2612 113),Z3800⟩,⟨⟨Z758,(R Z5766 u96 96),Z758,Z758⟩,⟨Z1988,(R Z7379 u16 16),Z1988,Z1988⟩,Z2816,(R (R Z4552 u29 29) u93 93)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5127 u29 29) u78 78) u91 91) u93 93),Z35,Z35⟩,⟨Z1126,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1126,Z1126⟩,⟨Z2242,Z7653,Z2242,Z2242⟩,(R Z3179 u64 64)⟩,⟨⟨Z263,(R (R Z5267 u29 29) u93 93),Z263,Z263⟩,⟨Z1325,Z6975,Z1325,Z1325⟩,(R (R Z2458 u16 16) u64 64),Z3613⟩,⟨⟨(R Z401 u104 104),(R (R Z5671 u91 91) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u107 Z1819 107),(R (R Z7271 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2681,Z3864⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5784 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2041,(R (R Z7422 u64 64) u128 128),Z2041,Z2041⟩,Z2847,(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5152 u78 78) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,Z6824,Z1142,Z1142⟩,⟨(R u45 Z2301 45),(R (R Z7681 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5432 u29 29) u90 90) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96),(R (R (R Z7026 u64 64) u104 104) u128 128),(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96)⟩,(R u113 Z2511 113),Z3675⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5726 u29 29) u93 93),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1879,(R Z7307 u16 16),Z1879,Z1879⟩,Z2750,(R Z4012 u96 96)⟩,⟨⟨(R u84 Z1021 84),Z5864,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2060,Z7470,Z2060,Z2060⟩,(R Z2889 u104 104),(R (R Z4850 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5171 u78 78),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u23 Z1160 23),(R Z6885 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z2325 109),(R Z7783 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3359⟩,⟨⟨Z344,(R (R (R Z5604 u29 29) u90 90) u93 93),Z344,Z344⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z7077,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,(R u113 Z2549 113),Z3719⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5747 u29 29) u93 93) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1943,(R Z7339 u16 16),Z1943,Z1943⟩,Z2777,(R (R Z4474 u91 91) u96 96)⟩,⟨⟨Z1042,Z6314,Z1042,Z1042⟩,⟨Z2155,Z7532,Z2155,Z2155⟩,Z2989,(R Z4867 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,Z6719,Z1108,Z1108⟩,⟨(R u107 Z2227 107),Z7614,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5247 u29 29) u91 91) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z6940 u104 104),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 Z2363 109),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3467⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5659 u29 29) u91 91) u93 93),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1772,(R Z7196 u104 104),Z1772,Z1772⟩,(R u113 Z2617 113),Z3826⟩,⟨⟨Z773,(R Z5770 u96 96),Z773,Z773⟩,⟨(R Z1992 u104 104),(R Z7388 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2827,(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5140 u29 29) u78 78) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,Z6788,Z1130,Z1130⟩,⟨(R u43 Z2247 43),Z7657,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3189⟩,⟨⟨Z270,(R Z5271 u96 96),Z270,Z270⟩,⟨(R Z1385 u28 28),(R (R Z6981 u64 64) u128 128),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R Z2483 u104 104),Z3617⟩,⟨⟨(R Z405 u104 104),(R (R (R Z5709 u29 29) u93 93) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1837,(R (R Z7292 u64 64) u128 128),Z1837,Z1837⟩,(R u113 Z2712 113),Z3875⟩,⟨⟨(R Z906 u20 20),Z5789,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z2047 u104 104),Z7436,(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2856,(R Z4766 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5156 u78 78) u96 96),Z88,Z88⟩,⟨Z1146,(R Z6850 u104 104),Z1146,Z1146⟩,⟨(R u45 Z2310 45),(R (R Z7704 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3250⟩,⟨⟨(R Z299 u78 78),(R (R Z5462 u29 29) u93 93),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1578,(R (R Z7033 u64 64) u128 128),Z1578,Z1578⟩,(R u113 Z2516 113),Z3683⟩,⟨⟨(R u107 Z556 107),(R (R Z5731 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1887,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1887,Z1887⟩,Z2759,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u84 Z1025 84),Z6156,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2064,Z7479,Z2064,Z2064⟩,(R u113 Z2921 113),(R (R Z4854 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z5177 u78 78),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u23 Z1167 23),Z6892,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2329,Z7788,Z2329,Z2329⟩,Z3378⟩,⟨⟨(R Z350 u87 87),(R (R Z5609 u90 90) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1647 u28 28) u64 64),Z7109,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u113 Z2553 113),Z3756⟩,⟨⟨(R Z694 u16 16),(R Z5753 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1959,(R Z7351 u16 16),Z1959,Z1959⟩,Z2781,(R (R (R Z4515 u29 29) u93 93) u96 96)⟩,⟨⟨(R Z1091 u87 87),Z6404,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2178,(R (R Z7566 u64 64) u128 128),Z2178,Z2178⟩,(R (R Z2996 u90 90) u124 124),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5098 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,(R (R Z6730 u64 64) u128 128),Z1112,Z1112⟩,⟨(R u107 Z2232 107),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5258 u29 29) u93 93) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1304 u90 90) u91 91),Z6950,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7847 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3496⟩,⟨⟨Z384,(R (R Z5663 u91 91) u96 96),Z384,Z384⟩,⟨Z1779,Z7229,Z1779,Z1779⟩,Z2645,Z3831⟩,⟨⟨(R u76 Z810 76),(R (R Z5776 u96 96) u124 124),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1996,Z7402,Z1996,Z1996⟩,(R Z2837 u87 87),(R Z4576 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z6811,Z1134,Z1134⟩,⟨(R u107 Z2270 107),(R (R Z7666 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3205 u128 128)⟩,⟨⟨Z276,(R Z5276 u96 96),Z276,Z276⟩,⟨Z1532,Z7005,Z1532,Z1532⟩,(R u49 Z2490 49),Z3633⟩,⟨⟨Z455,(R (R (R Z5713 u29 29) u93 93) u96 96),Z455,Z455⟩,⟨Z1850,(R Z7296 u16 16),Z1850,Z1850⟩,(R u113 Z2719 113),Z3881⟩,⟨⟨(R u84 Z922 84),Z5798,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2052,(R Z7455 u104 104),Z2052,Z2052⟩,(R Z2865 u64 64),Z4806⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5162 u78 78) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1151 23),(R (R Z6855 u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z2315 109),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u23 Z310 23),(R (R (R Z5588 u90 90) u91 91) u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1582,(R Z7053 u16 16),Z1582,Z1582⟩,(R u49 Z2523 49),Z3694⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z5739 u29 29) u93 93),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u45 Z1892 45),(R Z7325 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2768,(R Z4214 u96 96)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z6250 u16 16),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z2068,(R (R Z7485 u64 64) u128 128),Z2068,Z2068⟩,(R u113 Z2937 113),(R (R Z4858 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5181 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u23 Z1204 23),(R Z6917 u16 16),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u45 Z2333 45),(R (R Z7795 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3394⟩,⟨⟨Z354,(R (R Z5615 u90 90) u96 96),Z354,Z354⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z7137,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨Z736,(R (R Z5758 u96 96) u124 124),Z736,Z736⟩,⟨Z1967,(R Z7366 u16 16),Z1967,Z1967⟩,Z2785,(R (R Z4528 u29 29) u93 93)⟩,⟨⟨Z1096,Z6458,Z1096,Z1096⟩,⟨Z2204,(R (R Z7577 u64 64) u128 128),Z2204,Z2204⟩,(R u43 Z3005 43),(R Z4895 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5121 u78 78) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,(R Z6764 u16 16),Z1122,Z1122⟩,⟨(R u107 Z2238 107),(R (R Z7631 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z244,(R (R Z5263 u29 29) u93 93),Z244,Z244⟩,⟨Z1315,Z6966,Z1315,Z1315⟩,(R u109 (R u107 Z2421 107) 109),Z3550⟩,⟨⟨Z391,(R (R Z5667 u91 91) u96 96),Z391,Z391⟩,⟨Z1784,(R (R Z7247 u64 64) u128 128),Z1784,Z1784⟩,(R u84 Z2667 84),Z3859⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5780 u96 96) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2020,Z7416,Z2020,Z2020⟩,Z2841,(R (R (R Z4757 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5148 u78 78) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R Z6817 u64 64) u128 128),Z1138,Z1138⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7672 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3209⟩,⟨⟨Z286,Z5292,Z286,Z286⟩,⟨Z1536,Z7018,Z1536,Z1536⟩,(R u113 Z2507 113),Z3654⟩,⟨⟨(R u76 Z500 76),(R (R Z5718 u29 29) u93 93),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1862,(R (R Z7301 u16 16) u104 104),Z1862,Z1862⟩,Z2731,Z3885⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),Z5828,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2056,(R (R Z7460 u64 64) u128 128),Z2056,Z2056⟩,Z2873,(R Z4836 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5167 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1155 23),(R Z6863 u104 104),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 Z2321 109),Z7773,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3337⟩,⟨⟨Z331,(R (R (R Z5600 u29 29) u90 90) u93 93),Z331,Z331⟩,⟨(R u23 Z1592 23),(R Z7060 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2528 49),Z3712⟩,⟨⟨(R u76 Z613 76),(R (R Z5743 u29 29) u93 93),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u109 Z1930 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2772,(R (R (R Z4428 u29 29) u90 90) u93 93)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7503,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2959,(R Z4863 u96 96)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5188 u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1215,(R Z6925 u16 16),Z1215,Z1215⟩,⟨(R u45 Z2337 45),(R Z7803 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452⟩,⟨⟨Z360,(R Z5633 u90 90),Z360,Z360⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7146 u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2579 49),Z3765⟩,⟨⟨(R Z749 u16 16),(R Z5762 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1976,(R (R Z7371 u16 16) u104 104),Z1976,Z1976⟩,(R u23 Z2796 23),(R (R (R Z4542 u29 29) u93 93) u124 124)⟩,⟨⟨Z1100,(R (R Z6532 u64 64) u128 128),Z1100,Z1100⟩,⟨(R u43 Z2214 43),(R Z7599 u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3042 107),(R (R Z5063 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5068 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R (R Z6710 u64 64) u128 128),Z1105,Z1105⟩,⟨(R u43 Z2224 43),(R (R Z7611 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u1 Z200 1),(R (R Z5237 u90 90) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1240 84),Z6934,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2358 109),Z7823,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3463⟩,⟨⟨Z372,(R (R (R (R Z5653 u29 29) u91 91) u93 93) u96 96),Z372,Z372⟩,⟨Z1768,(R Z7186 u16 16),Z1768,Z1768⟩,(R u113 Z2613 113),Z3810⟩,⟨⟨Z764,(R Z5767 u96 96),Z764,Z764⟩,⟨Z1989,(R (R Z7383 u16 16) u104 104),Z1989,Z1989⟩,Z2818,(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5128 u78 78) u91 91) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z6780,Z1127,Z1127⟩,⟨(R u43 Z2243 43),(R Z7654 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3181 u64 64)⟩,⟨⟨Z267,(R Z5268 u96 96),Z267,Z267⟩,⟨Z1326,(R Z6976 u104 104),Z1326,Z1326⟩,(R (R Z2459 u16 16) u64 64),Z3614⟩,⟨⟨(R Z402 u104 104),(R Z5697 u91 91),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u107 Z1827 107),(R Z7281 u104 104),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2682 49),Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5786 u96 96) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z2043 u104 104),Z7425,(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2850,(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5153 u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,Z6825,Z1143,Z1143⟩,⟨(R u45 Z2306 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z296,(R (R (R Z5443 u29 29) u91 91) u93 93),Z296,Z296⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),Z7027,(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,(R u113 Z2512 113),Z3677⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z5727 u29 29) u93 93),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R Z1884 u104 104),(R Z7308 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2754,(R (R (R Z4146 u29 29) u78 78) u93 93)⟩,⟨⟨(R u84 Z1022 84),(R Z6078 u104 104),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2061,(R Z7475 u104 104),Z2061,Z2061⟩,(R (R Z2890 u104 104) u128 128),(R (R Z4851 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5172 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1161 23),Z6886,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z2326 109),(R Z7784 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3372⟩,⟨⟨(R Z347 u87 87),(R (R (R (R Z5605 u29 29) u90 90) u93 93) u124 124),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R Z7081 u64 64) u128 128),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,(R u113 Z2550 113),Z3722⟩,⟨⟨Z688,(R (R (R Z5750 u29 29) u93 93) u124 124),Z688,Z688⟩,⟨Z1949,(R Z7340 u16 16),Z1949,Z1949⟩,Z2778,(R (R Z4502 u91 91) u124 124)⟩,⟨⟨(R Z1067 u29 29),Z6316,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2175,Z7536,Z2175,Z2175⟩,(R Z2993 u124 124),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5093 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,Z6722,Z1109,Z1109⟩,⟨(R u107 Z2228 107),(R (R Z7617 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3105⟩,⟨⟨(R u65 Z226 65),(R (R Z5248 u91 91) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z6941,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3489⟩,⟨⟨Z380,(R (R (R (R Z5660 u29 29) u91 91) u93 93) u124 124),Z380,Z380⟩,⟨Z1774,(R (R Z7201 u64 64) u128 128),Z1774,Z1774⟩,Z2628,Z3828⟩,⟨⟨Z774,(R Z5773 u96 96),Z774,Z774⟩,⟨(R Z1993 u104 104),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2830,(R Z4562 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z6789,Z1131,Z1131⟩,⟨(R u43 Z2248 43),Z7658,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3191⟩,⟨⟨Z271,(R Z5272 u96 96),Z271,Z271⟩,⟨Z1519,Z7002,Z1519,Z1519⟩,(R Z2484 u128 128),Z3618⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5710 u29 29) u93 93) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1841,(R Z7293 u16 16),Z1841,Z1841⟩,(R u113 Z2713 113),Z3876⟩,⟨⟨(R Z907 u20 20),Z5791,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2048,(R Z7438 u104 104),Z2048,Z2048⟩,Z2859,(R (R Z4773 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5157 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,Z6851,Z1147,Z1147⟩,⟨(R u45 Z2311 45),Z7710,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3252⟩,⟨⟨Z300,Z5484,Z300,Z300⟩,⟨Z1579,(R (R Z7035 u64 64) u128 128),Z1579,Z1579⟩,(R u113 Z2517 113),Z3684⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z5733 u29 29) u93 93),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1888 u104 104),(R Z7320 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2762,(R Z4158 u78 78)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R Z6170 u16 16),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z2065,Z7480,Z2065,Z2065⟩,(R u113 Z2924 113),(R (R Z4855 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5178 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u23 Z1172 23),(R Z6895 u104 104),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u45 Z2330 45),(R (R Z7790 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3380⟩,⟨⟨(R Z351 u87 87),(R (R Z5611 u90 90) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7112 u104 104),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u113 Z2554 113),Z3758⟩,⟨⟨(R Z695 u16 16),(R Z5755 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1962,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1962,Z1962⟩,Z2782,(R (R (R Z4516 u29 29) u93 93) u96 96)⟩,⟨⟨(R Z1093 u93 93),Z6416,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2201,Z7569,Z2201,Z2201⟩,(R Z2997 u90 90),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5116 u29 29) u78 78) u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,(R Z6732 u16 16),Z1113,Z1113⟩,⟨(R u107 Z2233 107),Z7623,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z233 65),(R (R Z5260 u29 29) u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1312,Z6959,Z1312,Z1312⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7850 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3517⟩,⟨⟨Z385,(R (R Z5664 u91 91) u96 96),Z385,Z385⟩,⟨Z1780,(R (R Z7237 u64 64) u128 128),Z1780,Z1780⟩,(R Z2651 u20 20),Z3832⟩,⟨⟨Z812,(R Z5777 u96 96),Z812,Z812⟩,⟨Z2006,(R (R Z7410 u64 64) u128 128),Z2006,Z2006⟩,(R Z2838 u87 87),(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5145 u29 29) u78 78) u93 93) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R Z6812 u104 104),Z1135,Z1135⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7667 u104 104),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3206 u128 128)⟩,⟨⟨Z277,Z5279,Z277,Z277⟩,⟨Z1533,Z7006,Z1533,Z1533⟩,(R u49 Z2495 49),Z3635⟩,⟨⟨Z459,(R (R (R (R Z5714 u29 29) u93 93) u96 96) u124 124),Z459,Z459⟩,⟨Z1853,(R Z7298 u16 16),Z1853,Z1853⟩,(R u113 Z2720 113),Z3882⟩,⟨⟨(R Z934 u90 90),Z5807,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2053,Z7456,Z2053,Z2053⟩,(R Z2866 u64 64),(R (R (R Z4827 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5163 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1152 23),Z6856,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 Z2316 109),(R (R Z7731 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u23 Z320 23),(R (R (R Z5595 u90 90) u91 91) u124 124),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1589 23),(R Z7054 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2525 49),Z3707⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R (R Z5740 u29 29) u93 93) u124 124),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u109 Z1918 109),(R Z7327 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2769,Z4230⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R Z6260 u16 16),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z2069,(R (R Z7487 u64 64) u128 128),Z2069,Z2069⟩,Z2942,(R Z4859 u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5185 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u23 Z1209 23),(R Z6919 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u45 Z2334 45),(R (R Z7796 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3395⟩,⟨⟨Z356,(R (R Z5616 u90 90) u96 96),Z356,Z356⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7138,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2558 113),Z3762⟩,⟨⟨(R Z746 u16 16),(R Z5759 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1968,(R Z7367 u16 16),Z1968,Z1968⟩,Z2786,(R (R Z4532 u29 29) u93 93)⟩,⟨⟨Z1097,Z6460,Z1097,Z1097⟩,⟨Z2205,(R (R Z7587 u64 64) u128 128),Z2205,Z2205⟩,(R u43 Z3009 43),(R Z4901 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5124 u78 78) u90 90) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,(R Z6765 u16 16),Z1123,Z1123⟩,⟨(R u107 Z2239 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z247,(R (R Z5264 u29 29) u93 93),Z247,Z247⟩,⟨Z1316,Z6967,Z1316,Z1316⟩,Z2435,Z3572⟩,⟨⟨Z393,(R (R Z5668 u91 91) u96 96),Z393,Z393⟩,⟨(R u43 Z1789 43),Z7263,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u84 Z2670 84),Z3860⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5781 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2021,(R Z7417 u104 104),Z2021,Z2021⟩,Z2843,(R (R Z4758 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5149 u78 78) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z6820,Z1139,Z1139⟩,⟨(R u45 Z2298 45),(R Z7673 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3210 u128 128)⟩,⟨⟨Z289,Z5302,Z289,Z289⟩,⟨Z1538,(R (R Z7021 u64 64) u128 128),Z1538,Z1538⟩,(R u113 Z2508 113),Z3656⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5720 u29 29) u93 93),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1866,(R Z7303 u16 16),Z1866,Z1866⟩,Z2734,Z3886⟩,⟨⟨(R u84 Z1018 84),Z5841,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2057,Z7466,Z2057,Z2057⟩,Z2879,(R (R (R Z4838 u29 29) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5168 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1157 23),Z6865,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 Z2322 109),(R (R Z7775 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352⟩,⟨⟨Z333,(R (R (R Z5601 u29 29) u90 90) u93 93),Z333,Z333⟩,⟨(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96),(R Z7065 u16 16),(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96)⟩,(R u49 Z2529 49),Z3713⟩,⟨⟨Z618,(R (R (R Z5744 u29 29) u93 93) u124 124),Z618,Z618⟩,⟨(R u109 Z1931 109),(R Z7334 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2774,(R (R Z4458 u90 90) u124 124)⟩,⟨⟨(R u84 Z1034 84),Z6300,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7511 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2962,(R Z4864 u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5189 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1217,(R (R Z6926 u16 16) u104 104),Z1217,Z1217⟩,⟨(R u45 Z2338 45),(R Z7806 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454⟩,⟨⟨Z363,(R Z5638 u90 90),Z363,Z363⟩,⟨Z1731,(R (R (R Z7162 u64 64) u104 104) u128 128),Z1731,Z1731⟩,(R u113 Z2602 113),Z3794⟩,⟨⟨Z752,(R Z5763 u96 96),Z752,Z752⟩,⟨Z1979,(R Z7373 u16 16),Z1979,Z1979⟩,(R u23 Z2797 23),(R (R (R Z4544 u29 29) u93 93) u124 124)⟩,⟨⟨Z1101,Z6588,Z1101,Z1101⟩,⟨(R u43 Z2216 43),Z7600,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3047 u91 91) u124 124),(R Z5064 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5071 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1106,(R (R Z6712 u64 64) u128 128),Z1106,Z1106⟩,⟨(R u43 Z2225 43),(R Z7612 u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u1 Z206 1),(R Z5241 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1243,Z6937,Z1243,Z1243⟩,⟨(R u109 Z2360 109),(R (R Z7829 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3464⟩,⟨⟨(R Z374 u16 16),(R (R (R Z5657 u29 29) u91 91) u93 93),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1770,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1770,Z1770⟩,(R u113 Z2614 113),Z3813⟩,⟨⟨Z767,(R Z5768 u96 96),Z767,Z767⟩,⟨(R Z1990 u104 104),(R (R Z7384 u16 16) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2819,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5138 u29 29) u78 78) u93 93) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z6784,Z1128,Z1128⟩,⟨(R u43 Z2244 43),Z7655,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3182 u64 64)⟩,⟨⟨Z268,(R Z5269 u96 96),Z268,Z268⟩,⟨Z1327,Z6977,Z1327,Z1327⟩,(R (R Z2460 u16 16) u64 64),Z3615⟩,⟨⟨(R Z403 u104 104),(R (R Z5699 u91 91) u124 124),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u107 Z1828 107),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2688 49),Z3868⟩,⟨⟨Z883,(R (R Z5787 u96 96) u124 124),Z883,Z883⟩,⟨(R Z2044 u104 104),Z7430,(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2852,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5154 u78 78) u96 96) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1144,(R (R Z6828 u64 64) u128 128),Z1144,Z1144⟩,⟨(R u45 Z2308 45),(R (R Z7686 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5454 u29 29) u93 93) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1572,(R (R Z7030 u64 64) u128 128),Z1572,Z1572⟩,(R u113 Z2513 113),Z3680⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z5729 u29 29) u93 93) u124 124),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1885 u104 104),(R Z7311 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2756,(R (R (R Z4148 u29 29) u78 78) u93 93)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R Z6098 u64 64) u128 128),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z2062,(R Z7477 u104 104),Z2062,Z2062⟩,(R (R Z2891 u104 104) u128 128),(R (R Z4852 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5173 u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u23 Z1164 23),Z6888,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 Z2327 109),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3373⟩,⟨⟨Z348,(R (R (R Z5606 u29 29) u90 90) u93 93),Z348,Z348⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),Z7086,(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,(R u113 Z2551 113),Z3733⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5751 u29 29) u93 93) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1955,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1955,Z1955⟩,Z2779,(R (R (R Z4513 u29 29) u93 93) u96 96)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R Z6346 u64 64) u128 128),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2176,(R (R Z7538 u64 64) u128 128),Z2176,Z2176⟩,(R (R Z2994 u90 90) u124 124),Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5094 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,Z6724,Z1110,Z1110⟩,⟨(R u107 Z2229 107),(R Z7618 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z227 65),(R Z5252 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z6942,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3491⟩,⟨⟨Z381,(R (R (R Z5661 u29 29) u91 91) u93 93),Z381,Z381⟩,⟨Z1775,(R (R Z7214 u64 64) u128 128),Z1775,Z1775⟩,Z2633,Z3829⟩,⟨⟨Z775,(R Z5774 u96 96),Z775,Z775⟩,⟨Z1994,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1994,Z1994⟩,(R Z2835 u87 87),(R Z4570 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1132,Z6797,Z1132,Z1132⟩,⟨(R u43 Z2250 43),(R (R Z7659 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3202⟩,⟨⟨Z272,(R (R Z5274 u96 96) u124 124),Z272,Z272⟩,⟨Z1530,(R Z7003 u104 104),Z1530,Z1530⟩,(R (R Z2485 u104 104) u128 128),Z3619⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5711 u29 29) u93 93) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1847,(R Z7294 u16 16),Z1847,Z1847⟩,(R u113 Z2714 113),Z3878⟩,⟨⟨Z908,Z5792,Z908,Z908⟩,⟨Z2050,(R (R Z7443 u64 64) u128 128),Z2050,Z2050⟩,(R Z2862 u64 64),(R Z4774 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5158 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1149 23),Z6852,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u45 Z2312 45),(R (R Z7711 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3255⟩,⟨⟨(R u23 Z308 23),Z5490,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1580 23),(R (R Z7036 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2518 113),Z3686⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z5734 u29 29) u93 93),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R Z1889 u104 104),(R Z7323 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2763,(R Z4160 u78 78)⟩,⟨⟨(R u84 Z1027 84),(R Z6234 u16 16),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2066,(R (R Z7482 u64 64) u128 128),Z2066,Z2066⟩,(R u113 Z2928 113),(R (R (R Z4856 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5179 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1201,(R (R Z6900 u64 64) u128 128),Z1201,Z1201⟩,⟨(R u45 Z2331 45),Z7791,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3392⟩,⟨⟨(R Z352 u87 87),(R (R Z5612 u90 90) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2555 113),Z3759⟩,⟨⟨(R Z697 u16 16),(R Z5756 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1965,(R Z7362 u16 16),Z1965,Z1965⟩,Z2783,(R (R Z4520 u29 29) u93 93)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z6436,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2202,Z7573,Z2202,Z2202⟩,(R (R Z2998 u90 90) u124 124),(R Z4891 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z6739,Z1114,Z1114⟩,⟨(R u107 Z2234 107),(R (R Z7626 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z237 65),(R (R Z5261 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1313,Z6962,Z1313,Z1313⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7852 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3540⟩,⟨⟨Z387,(R (R Z5665 u91 91) u96 96),Z387,Z387⟩,⟨Z1781,Z7240,Z1781,Z1781⟩,(R u84 Z2661 84),Z3854⟩,⟨⟨(R u76 Z821 76),(R Z5778 u96 96),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2017,Z7411,Z2017,Z2017⟩,(R Z2839 u87 87),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,Z6813,Z1136,Z1136⟩,⟨(R u107 Z2273 107),Z7668,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3207 u128 128)⟩,⟨⟨Z283,(R Z5282 u124 124),Z283,Z283⟩,⟨Z1534,(R (R Z7008 u64 64) u128 128),Z1534,Z1534⟩,(R u49 Z2505 49),Z3639⟩,⟨⟨Z478,(R (R (R Z5715 u29 29) u93 93) u96 96),Z478,Z478⟩,⟨Z1856,(R Z7299 u16 16),Z1856,Z1856⟩,(R u113 Z2725 113),Z3883⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5818,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2054,Z7457,Z2054,Z2054⟩,Z2867,(R (R Z4828 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5164 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1153 23),Z6858,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z2317 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z328,(R (R Z5597 u90 90) u91 91),Z328,Z328⟩,⟨(R u23 Z1590 23),(R Z7056 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u49 Z2526 49),Z3708⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z5741 u29 29) u93 93),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u109 Z1924 109),(R Z7328 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2770,Z4232⟩,⟨⟨(R u84 Z1031 84),(R Z6280 u16 16),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2072,(R (R Z7488 u64 64) u128 128),Z2072,Z2072⟩,Z2946,(R Z4860 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5186 u78 78),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u23 Z1210 23),(R Z6920 u16 16),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u45 Z2335 45),(R Z7797 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3399⟩,⟨⟨Z357,(R (R Z5622 u90 90) u124 124),Z357,Z357⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7139 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2574,Z3763⟩,⟨⟨(R Z747 u16 16),(R Z5760 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1969,(R Z7368 u16 16),Z1969,Z1969⟩,Z2787,(R (R Z4534 u29 29) u93 93)⟩,⟨⟨Z1098,(R (R Z6492 u64 64) u128 128),Z1098,Z1098⟩,⟨Z2206,Z7597,Z2206,Z2206⟩,(R u43 Z3018 43),(R (R Z5061 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5125 u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,(R Z6766 u16 16),Z1124,Z1124⟩,⟨(R u107 Z2240 107),(R (R Z7642 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3158⟩,⟨⟨Z261,(R (R (R Z5265 u29 29) u93 93) u124 124),Z261,Z261⟩,⟨Z1317,(R (R Z6970 u64 64) u128 128),Z1317,Z1317⟩,(R Z2456 u64 64),Z3575⟩,⟨⟨Z396,(R (R (R Z5669 u91 91) u96 96) u124 124),Z396,Z396⟩,⟨(R u107 Z1815 107),(R (R Z7264 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u84 Z2673 84),Z3861⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5782 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2022,Z7418,Z2022,Z2022⟩,Z2844,(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5150 u78 78) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z6822,Z1140,Z1140⟩,⟨(R u45 Z2299 45),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3211⟩,⟨⟨Z292,(R Z5304 u124 124),Z292,Z292⟩,⟨Z1539,(R Z7023 u104 104),Z1539,Z1539⟩,(R u113 Z2509 113),Z3671⟩,⟨⟨Z512,(R (R Z5721 u29 29) u93 93),Z512,Z512⟩,⟨Z1867,(R Z7305 u16 16),Z1867,Z1867⟩,Z2748,(R (R Z4008 u29 29) u93 93)⟩,⟨⟨(R u84 Z1019 84),Z5843,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2058,(R (R Z7467 u64 64) u128 128),Z2058,Z2058⟩,(R (R Z2887 u104 104) u128 128),(R Z4844 u91 91)⟩⟩,⟨⟨⟨Z139,(R (R Z5169 u78 78) u124 124),Z139,Z139⟩,⟨(R u23 Z1158 23),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z2323 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3353⟩,⟨⟨Z335,(R (R (R Z5602 u29 29) u90 90) u93 93),Z335,Z335⟩,⟨(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96)⟩,(R u49 Z2531 49),Z3716⟩,⟨⟨(R u45 Z622 45),(R (R Z5745 u29 29) u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u109 Z1936 109),(R Z7336 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2775,(R (R (R Z4470 u29 29) u91 91) u93 93)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),Z6302,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7521 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2965,(R (R Z4865 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5190 u78 78) u124 124),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1221,(R Z6928 u16 16),Z1221,Z1221⟩,⟨(R u45 Z2339 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3456⟩,⟨⟨Z365,(R Z5643 u90 90),Z365,Z365⟩,⟨Z1742,(R Z7173 u16 16),Z1742,Z1742⟩,(R u113 Z2603 113),Z3795⟩,⟨⟨Z753,(R Z5764 u96 96),Z753,Z753⟩,⟨Z1986,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1986,Z1986⟩,(R u23 Z2807 23),(R (R Z4548 u29 29) u93 93)⟩,⟨⟨Z1102,(R (R Z6598 u64 64) u128 128),Z1102,Z1102⟩,⟨(R u43 Z2221 43),Z7601,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3054,(R Z5065 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5072 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R Z6715 u16 16),Z1107,Z1107⟩,⟨(R u107 Z2226 107),Z7613,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5244 u90 90) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1246 84),Z6939,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 Z2361 109),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3465⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5658 u29 29) u91 91) u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1771,Z7194,Z1771,Z1771⟩,(R u113 Z2616 113),Z3817⟩,⟨⟨Z772,(R Z5769 u96 96),Z772,Z772⟩,⟨(R Z1991 u104 104),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2821,(R Z4558 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z6786,Z1129,Z1129⟩,⟨(R u43 Z2245 43),Z7656,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3184 u64 64)⟩,⟨⟨Z269,(R Z5270 u96 96),Z269,Z269⟩,⟨(R Z1383 u28 28),Z6978,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R (R Z2482 u104 104) u128 128),Z3616⟩,⟨⟨(R Z404 u104 104),(R (R (R Z5708 u29 29) u93 93) u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1833,(R (R Z7291 u64 64) u128 128),Z1833,Z1833⟩,(R u113 Z2708 113),Z3874⟩,⟨⟨(R Z904 u20 20),(R Z5788 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z2046 u104 104),(R (R Z7433 u64 64) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2853,(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z5155 u78 78) u96 96),Z87,Z87⟩,⟨Z1145,Z6849,Z1145,Z1145⟩,⟨(R u45 Z2309 45),(R (R Z7687 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3237⟩,⟨⟨(R Z298 u78 78),(R (R Z5459 u29 29) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1577 23),Z7031,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2515 113),Z3682⟩,⟨⟨(R u107 Z551 107),(R (R Z5730 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1886 u104 104),(R Z7317 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2757,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z6112,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z2063,(R (R (R Z7478 u64 64) u104 104) u128 128),Z2063,Z2063⟩,(R (R Z2892 u104 104) u128 128),(R (R Z4853 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5174 u78 78),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u23 Z1166 23),Z6889,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 Z2328 109),Z7787,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3375⟩,⟨⟨(R Z349 u87 87),(R (R Z5608 u90 90) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1646 u16 16) u28 28),Z7098,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u113 Z2552 113),Z3735⟩,⟨⟨(R Z693 u16 16),(R (R Z5752 u29 29) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1956,(R Z7344 u16 16),Z1956,Z1956⟩,Z2780,(R (R (R Z4514 u29 29) u93 93) u96 96)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z6348 u64 64) u128 128),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2177,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2177,Z2177⟩,(R (R Z2995 u90 90) u124 124),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5095 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,Z6727,Z1111,Z1111⟩,⟨(R u107 Z2230 107),(R Z7619 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z231 65),(R (R Z5255 u91 91) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R Z6945 u64 64) u128 128),(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7845 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3495⟩,⟨⟨Z382,(R (R (R Z5662 u29 29) u91 91) u93 93),Z382,Z382⟩,⟨Z1778,(R (R Z7226 u64 64) u128 128),Z1778,Z1778⟩,Z2639,Z3830⟩,⟨⟨(R u76 Z808 76),(R Z5775 u96 96),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R Z1995 u104 104),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R Z2836 u87 87),(R Z4574 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,Z6809,Z1133,Z1133⟩,⟨(R u107 Z2269 107),(R Z7661 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3203⟩,⟨⟨Z273,(R Z5275 u96 96),Z273,Z273⟩,⟨Z1531,Z7004,Z1531,Z1531⟩,(R (R Z2486 u104 104) u128 128),Z3620⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5712 u29 29) u93 93) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1849,(R Z7295 u16 16),Z1849,Z1849⟩,(R u113 Z2718 113),Z3880⟩,⟨⟨(R u84 Z921 84),Z5797,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2051,Z7454,Z2051,Z2051⟩,(R Z2864 u64 64),(R Z4781 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5161 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1150 23),Z6853,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z2314 109),(R Z7721 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z309,(R (R (R (R Z5587 u29 29) u90 90) u91 91) u93 93),Z309,Z309⟩,⟨(R u23 Z1581 23),(R (R Z7052 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2521 113),Z3691⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z5738 u29 29) u93 93),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1890,(R Z7324 u16 16),Z1890,Z1890⟩,Z2764,(R (R Z4212 u29 29) u93 93)⟩,⟨⟨(R u84 Z1028 84),(R Z6236 u16 16),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2067,Z7483,Z2067,Z2067⟩,(R u113 Z2934 113),(R (R Z4857 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z5180 u78 78) u124 124),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u23 Z1203 23),Z6908,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u45 Z2332 45),(R (R Z7793 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3393⟩,⟨⟨Z353,(R (R Z5613 u90 90) u96 96),Z353,Z353⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7127 u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2556 113),Z3760⟩,⟨⟨Z724,(R Z5757 u96 96),Z724,Z724⟩,⟨Z1966,(R (R Z7364 u16 16) u104 104),Z1966,Z1966⟩,Z2784,(R (R Z4524 u29 29) u93 93)⟩,⟨⟨Z1095,(R (R Z6446 u64 64) u128 128),Z1095,Z1095⟩,⟨Z2203,Z7574,Z2203,Z2203⟩,Z2999,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5120 u78 78) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,(R (R Z6747 u64 64) u128 128),Z1115,Z1115⟩,⟨(R u107 Z2235 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z239 65),(R (R Z5262 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1314,(R Z6965 u104 104),Z1314,Z1314⟩,(R u109 (R u107 Z2420 107) 109),Z3546⟩,⟨⟨Z390,(R (R Z5666 u91 91) u96 96),Z390,Z390⟩,⟨Z1782,(R Z7242 u104 104),Z1782,Z1782⟩,(R u84 Z2664 84),Z3858⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5779 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2018,Z7414,Z2018,Z2018⟩,Z2840,(R (R Z4756 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,Z6814,Z1137,Z1137⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7669,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R Z3208 u128 128)⟩,⟨⟨Z285,(R Z5289 u124 124),Z285,Z285⟩,⟨Z1535,(R (R Z7015 u64 64) u128 128),Z1535,Z1535⟩,(R u113 Z2506 113),Z3641⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5716 u29 29) u93 93) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1858,(R Z7300 u16 16),Z1858,Z1858⟩,(R u113 Z2726 113),Z3884⟩,⟨⟨(R u84 Z1016 84),Z5819,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2055,Z7458,Z2055,Z2055⟩,Z2870,(R (R Z4835 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5165 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1154 23),(R (R Z6862 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z2320 109),(R Z7770 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩,⟨⟨Z330,(R (R (R (R Z5598 u29 29) u90 90) u93 93) u96 96),Z330,Z330⟩,⟨Z1591,(R Z7059 u16 16),Z1591,Z1591⟩,(R u49 Z2527 49),Z3710⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z5742 u29 29) u93 93),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u109 Z1925 109),(R Z7330 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2771,(R Z4242 u124 124)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7492,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2958,(R Z4861 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5187 u78 78) u124 124),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u23 Z1211 23),(R Z6923 u16 16),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u45 Z2336 45),Z7798,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩,⟨⟨Z359,(R (R Z5629 u90 90) u124 124),Z359,Z359⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7144 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2576 49),Z3764⟩,⟨⟨(R Z748 u16 16),(R Z5761 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1975,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1975,Z1975⟩,Z2795,(R (R Z4536 u29 29) u93 93)⟩,⟨⟨Z1099,(R (R Z6530 u64 64) u128 128),Z1099,Z1099⟩,⟨(R u43 Z2213 43),Z7598,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3037 107),(R (R (R Z5062 u29 29) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5126 u78 78) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z6767 u16 16),Z1125,Z1125⟩,⟨(R u107 Z2241 107),Z7652,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3176⟩,⟨⟨Z262,(R (R Z5266 u29 29) u93 93),Z262,Z262⟩,⟨Z1324,Z6973,Z1324,Z1324⟩,(R Z2457 u16 16),Z3578⟩,⟨⟨Z400,(R (R Z5670 u91 91) u96 96),Z400,Z400⟩,⟨(R u107 Z1818 107),Z7270,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2675 u124 124),Z3863⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5783 u96 96) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2038,Z7419,Z2038,Z2038⟩,Z2846,(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5151 u78 78) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,(R Z6823 u104 104),Z1141,Z1141⟩,⟨(R u45 Z2300 45),Z7678,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z294 u78 78),(R Z5310 u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96),(R Z7025 u104 104),(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96)⟩,(R u113 Z2510 113),Z3672⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5722 u29 29) u93 93) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1877,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1877,Z1877⟩,Z2749,(R Z4010 u96 96)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z5855,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2059,Z7469,Z2059,Z2059⟩,(R Z2888 u128 128),(R (R (R Z4849 u29 29) u93 93) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5170 u78 78),Z141,Z141⟩,⟨(R u23 Z1159 23),Z6874,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z2324 109),(R Z7782 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3357⟩,⟨⟨Z341,(R (R (R Z5603 u29 29) u90 90) u93 93),Z341,Z341⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),Z7073,(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,(R u49 Z2532 49),Z3718⟩,⟨⟨(R u109 Z657 109),(R (R Z5746 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1939,(R Z7338 u16 16),Z1939,Z1939⟩,Z2776,(R (R (R Z4472 u29 29) u91 91) u93 93)⟩,⟨⟨(R u84 Z1038 84),Z6304,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7531,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2978,(R Z4866 u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5192 u78 78),Z194,Z194⟩,⟨(R Z1227 u20 20),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2356 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨Z366,(R (R Z5644 u90 90) u124 124),Z366,Z366⟩,⟨Z1754,(R Z7175 u16 16),Z1754,Z1754⟩,(R u113 Z2604 113),Z3799⟩,⟨⟨Z756,(R (R Z5765 u96 96) u124 124),Z756,Z756⟩,⟨Z1987,(R (R Z7377 u16 16) u104 104),Z1987,Z1987⟩,Z2815,(R (R Z4550 u29 29) u93 93)⟩,⟨⟨Z1103,(R (R Z6600 u64 64) u128 128),Z1103,Z1103⟩,⟨(R u43 Z2222 43),Z7602,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3073 u64 64),(R Z5066 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21249 ok21249)
