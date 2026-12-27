import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 8265069165716397735952) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939107644646129676) (lf 9298276018015710412876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429613) (lf 7231970447087142141994) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79791760605869320014209028) (lf 3391869) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1360121175547920422) (lf 9298113859841822457880) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 9002984002601856041108) (lf 1071972719723921428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587504) (lf 127550328799294) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1225023082331250700) (lf 1134999473396146216) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 66524816023577) (lf 1117009263874179100) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305045) (lf 1062977069569114216) (lf 15101305045) (lf 15101305045)) (lf 1121530463204868280)) (node (node (lf 1843393) (lf 1135030264486920288) (lf 1843393) (lf 1843393)) (node (lf 112713432342661) (lf 9150539918246993887276) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 1044912086343876620) (lf 7047274535) (lf 7047274535)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 756688302966538264) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 9298239993616737894484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 103365904662576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1138699) (lf 864780748316999696) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 954855485616750620) (lf 35737416572945) (lf 35737416572945)) (node (lf 135254427451590) (lf 14161313828) (lf 135254427451590) (lf 135254427451590)) (node (lf 13724936101522781798484) (lf 129757942218856) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190509587) (lf 918841539252813888) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622825) (lf 9297933724652820332584) (lf 16711622825) (lf 16711622825)) (node (lf 15101296856) (lf 8560027915313891016712) (lf 15101296856) (lf 15101296856)) (lf 68727732084797)) (node (node (lf 10773348923200854310916) (lf 7379382255796850196496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503794375) (lf 9150485886046581620800) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 1098959680724140052) (lf 66528037642281) (lf 66528037642281)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 9150341748868272947224) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 116007603945480) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 8781713125362212110384) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217805837) (lf 1116976278525206552) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961228892078224) (lf 900825483422728220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272265) (lf 11811840048) (lf 15101272265) (lf 15101272265)) (lf 9298276040563618513108)) (node (node (lf 1677910023) (lf 1144019869408149568) (lf 1677910023) (lf 1677910023)) (node (lf 1581245) (lf 9371864816135868874792) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 101164197019656) (lf 1892547) (lf 1892547)) (lf 14093884496544365527102)) (node (node (lf 31338833174565) (lf 1116971880478375952) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 8265096213702441074752) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 101166076067876) (lf 136905372803241) (lf 136905372803241)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 9371810764144247308312) (lf 130303739076749) (lf 130303739076749)) (node (lf 942163) (lf 76971384635404) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 12348686392) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828891648401540) (lf 136350381572124) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443023509) (lf 1144024264971190300) (lf 16443023509) (lf 16443023509)) (node (lf 2056413) (lf 1062965523153518652) (lf 2056413) (lf 2056413)) (lf 2039929)) (node (node (lf 1946378259) (lf 1144027568137027662) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669808) (lf 7527136367765052981292) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 8781415867995595816972) (lf 7852564517) (lf 7852564517)) (lf 3178761)) (node (node (lf 57728186064937) (lf 7379562399781945344016) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 792724798043455526) (lf 16846266603) (lf 16846266603)) (lf 3408193)))) (node (node (node (node (lf 155655) (lf 3490125) (lf 155655) (lf 155655)) (node (lf 128104984289417) (lf 9150539902853831098384) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306960629957) (lf 9298113889528636407886) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623227781164) (lf 1062942977796210730) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288702993) (lf 9298167903037351002136) (lf 3288702993) (lf 3288702993)) (node (lf 729111) (lf 950352990869733412) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 1062957271447371844) (lf 1990771) (lf 1990771))) (node (node (lf 1187981) (lf 878307491996762156) (lf 1187981) (lf 1187981)) (node (lf 1581241) (lf 1117015860944044060) (lf 1581241) (lf 1581241)) (node (lf 16980353237) (lf 1071986467847127148) (lf 16980353237) (lf 16980353237)) (lf 8389615723)) (node (node (lf 303139) (lf 1117024657037197379) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 9150593961442522431532) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 8707908114877520871436) (lf 15638257863) (lf 15638257863)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 918817891967795224) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920488879339946054) (lf 9372081013107238862932) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007368016167084) (lf 11811668016) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476770955) (lf 1008895936393117712) (lf 11476770955) (lf 11476770955)) (node (lf 91882494649641645356941328) (lf 1134999473395925020) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8120901717) (lf 1098994318696153126) (lf 8120901717) (lf 8120901717)) (node (lf 16980549875) (lf 134156391448686) (lf 16980549875) (lf 16980549875))) (node (node (lf 46731190509573) (lf 954868685058244672) (lf 46731190509573) (lf 46731190509573)) (node (lf 1540266) (lf 7600923341861002149928) (lf 1540266) (lf 1540266)) (node (lf 876647) (lf 8560036922513145774088) (lf 876647) (lf 876647)) (lf 14020088513050675216444)) (node (node (lf 15369314469) (lf 9150269686876188377104) (lf 15369314469) (lf 15369314469)) (node (lf 8486430125394151096454) (lf 7822338327135587500096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 6494001601647080685604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 8264916047727113371672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 950367282642059272) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 134152230699056) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81000834017453136398098442) (lf 92369915805724) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 168228701880338) (lf 1008911876090232860) (lf 168228701880338) (lf 168228701880338)) (node (lf 14564270233) (lf 129756532932658) (lf 14564270233) (lf 14564270233)) (lf 8121147495)) (node (node (lf 31337759285257) (lf 1135017070347386952) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072765) (lf 8855392010868080934952) (lf 2072765) (lf 2072765)) (node (lf 1925283) (lf 882780299124572168) (lf 1925283) (lf 1925283)) (lf 17114808558)) (node (node (lf 26940786663433) (lf 7527028265980833103888) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 9371900858127027437632) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063144) (lf 8781496945983028166692) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326257))) (node (node (node (lf 40133315338247) (lf 3277173) (lf 40133315338247) (lf 40133315338247)) (node (lf 8707709974640019669132) (lf 7822338305145354944536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 1098994316951322636) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 8707746011679214305340) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892722823) (lf 138551552344092) (lf 13892722823) (lf 13892722823)) (node (lf 134152767963284) (lf 1080976068271767580) (lf 134152767963284) (lf 134152767963284)) (node (lf 137453719142602) (lf 14161510460) (lf 137453719142602) (lf 137453719142602)) (lf 13872496543863466164280)) (node (node (lf 33537051025421) (lf 1117009263874179107) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115490054320) (lf 8855301941074556616748) (lf 106115490054320) (lf 106115490054320)) (node (lf 15638241477) (lf 8781442889593360089100) (lf 15638241477) (lf 15638241477)) (lf 3326217)) (node (node (lf 101716168335525) (lf 8265006115321614434320) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634004080183119200394) (lf 9372062992111659581512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 828753596270444582) (lf 16040943819) (lf 16040943819)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 9298167898639304491024) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062970472097464516) (lf 9298276019115222040654) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639725) (lf 96761184403504) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703081) (lf 9372026936926361485336) (lf 7583703081) (lf 7583703081)) (node (lf 974871) (lf 950362886474530852) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 1062977062656868432) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1450129) (lf 1116987273641295907) (lf 1450129) (lf 1450129)) (node (lf 12953526441) (lf 1135039055815114780) (lf 12953526441) (lf 12953526441)) (node (lf 778319) (lf 15972810835) (lf 778319) (lf 778319)) (lf 16980599019)) (node (node (lf 1351843) (lf 1135043453861691459) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 9372026947921477763116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 134149814779916) (lf 16040911015) (lf 16040911015)) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 1080947480969052184) (lf 59927477723179) (lf 59927477723179)) (node (lf 130855776895174) (lf 9372063005305799114848) (lf 130855776895174) (lf 130855776895174)) (node (lf 9298240007367613317292) (lf 1044931877553176624) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 13624500363) (lf 13624500363)) (node (lf 106114751766673) (lf 918828887084204060) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288921) (lf 116010288300080) (lf 6510288921) (lf 6510288921)) (lf 16980582645)) (node (node (lf 117108257235091) (lf 1008913531800387648) (lf 117108257235091) (lf 117108257235091)) (node (lf 2048170) (lf 9150449844055423057960) (lf 2048170) (lf 2048170)) (node (lf 106994141370981130044981282) (lf 93467615510536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548161054703804)) (node (node (lf 1368103) (lf 774698303697944592) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9298077853035035983936) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 765702101975515172) (lf 132506789404873) (lf 132506789404873)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 7379562404179991855128) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843418129) (lf 1071972718918615048) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788374734) (lf 507954) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 112709673787525) (lf 112161125400604) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685090981) (lf 1144019866924613660) (lf 12685090981) (lf 12685090981)) (node (lf 1007709) (lf 1044951124375568440) (lf 1007709) (lf 1007709)) (lf 17114800375)) (node (node (lf 10330573028832560988168) (lf 954875284275494988) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523358271) (lf 9298167911833444024360) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 129751499767816) (lf 7315726437) (lf 7315726437)) (lf 3252619)) (node (node (lf 57727112241161) (lf 9297915697060171284496) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 9371954901322555981888) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052578913616040) (lf 1044925280483409956) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309875))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449485355) (lf 7822347312344609701912) (lf 7449485355) (lf 7449485355)) (node (lf 102762089264516544363790356) (lf 950356288330924052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 1071960072789819452) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113259362467974) (lf 774711505823563816) (lf 113259362467974) (lf 113259362467974)) (node (lf 1507494) (lf 954876376337989660) (lf 1507494) (lf 1507494)) (node (lf 8389402717) (lf 1044951125180874820) (lf 8389402717) (lf 8389402717)) (lf 136905641238745)) (node (node (lf 10478164998020038606868) (lf 1135023665269669972) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 9298059827641410191404) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 846753701128798220) (lf 15906676901) (lf 15906676901)) (lf 3293453)) (node (node (lf 97318121824393) (lf 9371810759746200797200) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 11140726822) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 9372026932528314974224) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 9150593983432754987092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 7231970450385677025328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416605737) (lf 864783491727163420) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023641) (lf 1044951123033391140) (lf 2023641) (lf 2023641)) (node (lf 66528306045013) (lf 15838576720) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11879456905) (lf 1144021519279570988) (lf 11879456905) (lf 11879456905)) (node (lf 12953526441) (lf 1144052852273938460) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 6125057697579801018376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089211)) (node (node (lf 10773096719422698307588) (lf 1144052852273938467) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5302198343) (lf 7600959383852160712768) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 96766955749396) (lf 1908841) (lf 1908841)) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 6346436649659320827928) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523155985) (lf 9372081028500401651824) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211023) (lf 8707908134668730171440) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 878307490654584856) (lf 24740957921293) (lf 24740957921293)) (node (lf 132504104607913) (lf 1080958476085461020) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101272277) (lf 96762593935408) (lf 15101272277) (lf 15101272277)) (lf 139104664461525)) (node (node (lf 14295441557) (lf 1116998271643877440) (lf 14295441557) (lf 14295441557)) (node (lf 68723839311901) (lf 7822338313941447966760) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 8560081958509419560968) (lf 1876163) (lf 1876163)) (lf 1139544861982818492)) (node (node (lf 15503515783) (lf 927820693310242832) (lf 15503515783) (lf 15503515783)) (node (lf 99135164195684672269221896) (lf 8855365002464456196160) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 8560081973902582349860) (lf 132506789388489) (lf 132506789388489)) (lf 3309867))) (node (node (node (lf 1122439) (lf 3342701) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 8265006119719660945432) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 950356287794053132) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 103366441533496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 116561319460892) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443187365) (lf 1008916274136809500) (lf 16443187365) (lf 16443187365)) (node (lf 1007643) (lf 116011093704764) (lf 1007643) (lf 1007643)) (lf 2023667)) (node (node (lf 12416393353) (lf 954876383787122766) (lf 12416393353) (lf 12416393353)) (node (lf 35738356228145) (lf 9298275998224501112872) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 8560027917512914272268) (lf 7852630117) (lf 7852630117)) (lf 3326211)) (node (node (lf 31338833158153) (lf 8855211853688846254096) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 9298276011418640646208) (lf 5302231115) (lf 5302231115)) (node (lf 7315742795) (lf 127554355527716) (lf 7315742795) (lf 7315742795)) (lf 3244349))) (node (node (node (lf 79790579942186610048679940) (lf 3506553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228210727) (lf 9371873814539030609944) (lf 4228210727) (lf 4228210727)) (node (lf 134704470204565) (lf 950367283447365652) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 127555966140476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 44533509398541) (lf 1008913530189774888) (lf 44533509398541) (lf 44533509398541)) (node (lf 2015398) (lf 1135020364117164060) (lf 2015398) (lf 2015398)) (node (lf 6241820701) (lf 14161576004) (lf 6241820701) (lf 6241820701)) (lf 1121531563521933496)) (node (node (lf 1581209) (lf 1144030864524427348) (lf 1581209) (lf 1581209)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 76971183161356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440913)) (node (node (lf 128104447402121) (lf 8265060158517142978576) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 9371900864724097204300) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 8781442906086034505770) (lf 68727060930661) (lf 68727060930661)) (lf 3375433))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 9150512881256066826256) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 9372062994310682837068) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 846770193803214890) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 1360147564766560298) (lf 9371900836136794882072) (lf 1360147564766560298) (lf 1360147564766560298)) (node (lf 9003002017000365523092) (lf 1098994317488193556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990128) (lf 130849266335806) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1225023082331250696) (lf 864785690750451747) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 66524279021593) (lf 1135023662652096540) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305037) (lf 1071984268823871592) (lf 15101305037) (lf 15101305037)) (lf 2056315)) (node (node (lf 15100747921) (lf 1144037461594194016) (lf 15100747921) (lf 15100747921)) (node (lf 125908377215173) (lf 9298113870836938735660) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1062926485121794060) (lf 7449927719) (lf 7449927719)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 33538393350187) (lf 774702701744455704) (lf 33538393350187) (lf 33538393350187)) (node (lf 12322848423588720623686) (lf 9372026969911710318676) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 130307497500845) (lf 882802288551772208) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1812045835) (lf 878307490117713936) (lf 1812045835) (lf 1812045835)) (node (lf 62126769446953) (lf 1008898681950502940) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 950360687585460262) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 130857453863016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15944596496389) (lf 927847087293972544) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622809) (lf 9371720700947792756776) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 8707601867903835865096) (lf 843877) (lf 843877)) (lf 68727329366077)) (node (node (lf 11611218085) (lf 7526956208386795044880) (lf 11611218085) (lf 11611218085)) (node (lf 13490512007) (lf 9298059838636526469184) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 9932767252) (lf 62129453998121) (lf 62129453998121)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 9371702677753190219800) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412305) (lf 950360685572194312) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192090831) (lf 9003074054247129382960) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 80999653353768227677749252) (lf 1116999920173121560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564863632) (lf 918839882200645660) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711950553) (lf 116011093688370) (lf 16711950553) (lf 16711950553)) (lf 2023543)) (node (node (lf 1253401) (lf 1144021520621748288) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 9298086847040151207976) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 8707709954294892953608) (lf 1892515) (lf 1892515)) (lf 14093884494345342271550)) (node (node (lf 22542605918217) (lf 1134986279256293392) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 8855392024062220468288) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 7231970443788607258660) (lf 132506789159081) (lf 132506789159081)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 7600959361861928157208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1745107) (lf 116007872626700) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 127555697705016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 136352529055772) (lf 1187979) (lf 1187979)) (node (lf 103366442385556) (lf 927853678659469340) (lf 103366442385556) (lf 103366442385556)) (node (lf 1728715) (lf 1071972722408276028) (lf 1728715) (lf 1728715)) (lf 66528440393785)) (node (node (lf 1946378251) (lf 1008922877850550356) (lf 1946378251) (lf 1946378251)) (node (lf 1441187618913452080) (lf 7600923344060025405484) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 93467883945996) (lf 6778560549) (lf 6778560549)) (lf 3211529)) (node (node (lf 57727649128457) (lf 7527136352371890192400) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 9371864833728054919240) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 792724799251415078) (lf 15906726091) (lf 15906726091)) (lf 3440961)))) (node (node (node (node (lf 155659) (lf 3539277) (lf 155659) (lf 155659)) (node (lf 128105521160329) (lf 9298113855443775946768) (lf 128105521160329) (lf 128105521160329)) (node (lf 121509793800333) (lf 9371900865823608832078) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 11409162282) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 110511187370117) (lf 3539325) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703085) (lf 9371954879332323426328) (lf 7583703085) (lf 7583703085)) (node (lf 679959) (lf 950356289404665892) (lf 679959) (lf 679959)) (node (lf 7852679219) (lf 13153992772) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879456909) (lf 918841537910636588) (lf 11879456909) (lf 11879456909)) (node (lf 1515689) (lf 1135030259721961500) (lf 1515689) (lf 1515689)) (node (lf 16980353229) (lf 1099008065611399276) (lf 16980353229) (lf 16980353229)) (lf 8523833459)) (node (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 125907840311429) (lf 9298167914032467279916) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257831) (lf 127552744914956) (lf 15638257831) (lf 15638257831)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 927825091356753944) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 8855504637150434525356) (lf 882802289357127728) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766697) (lf 1144006672784883740) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973385241) (lf 14161330214) (lf 5973385241) (lf 5973385241)) (lf 16443662549)) (node (node (lf 10182728842672787832836) (lf 954868679756505152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2048188) (lf 7822284270745919422504) (lf 2048188) (lf 2048188)) (node (lf 942183) (lf 91268592222216) (lf 942183) (lf 942183)) (lf 14020088513050138345532)) (node (node (lf 11611185285) (lf 9297843639466133225488) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 747687703466000420) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 9150359763266782461976) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388905489) (lf 74772361379848) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452495) (lf 101160438923314) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017453136196747268) (lf 105564055535644) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 168232929878050) (lf 1080969471201902620) (lf 168232929878050) (lf 168232929878050)) (node (lf 16711884953) (lf 1728562) (lf 16711884953) (lf 16711884953)) (lf 8523800691)) (node (node (lf 10330428896601853558792) (lf 1144024269602144328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091053) (lf 9150539916047970631720) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 1044909887320621064) (lf 1990851) (lf 1990851)) (lf 17114775790)) (node (node (lf 57727649128487) (lf 7822176171160722800656) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 8855446067257749012544) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 103365099356196) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162419))) (node (node (node (lf 13745036271621) (lf 3342709) (lf 13745036271621) (lf 13745036271621)) (node (lf 8707709976289488437388) (lf 9150503878454858579992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 14161117196) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 107764756545596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695889) (lf 139646432731164) (lf 1695889) (lf 1695889)) (node (lf 134153036398740) (lf 1117004865827602460) (lf 134153036398740) (lf 134153036398740)) (node (lf 1810525) (lf 12617244732) (lf 1810525) (lf 1810525)) (lf 13872496543863466033208)) (node (node (lf 33537050976269) (lf 1117009263874179139) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 9150449846254446313516) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 96766418878476) (lf 15638241445) (lf 15638241445)) (lf 3178765)) (node (node (lf 92919941079177) (lf 8855301925681393827856) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 9372081006510169096264) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 101166210285606) (lf 16040943787) (lf 16040943787)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 9371954874934276915216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 990904631520952460) (lf 9372062995410194464846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307900154029) (lf 11811569712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477585) (lf 9298275989428408090648) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038938879508502) (lf 116009483092004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 1071984262045827152) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940489) (lf 1116987273641484332) (lf 9731940489) (lf 9731940489)) (node (lf 12416524441) (lf 1144046255204073500) (lf 12416524441) (lf 12416524441)) (node (lf 1040479) (lf 16376291444) (lf 1040479) (lf 1040479)) (lf 2072827)) (node (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 9298276000423524368428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 6936714443421567451156) (lf 16577781927) (lf 16577781927)) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 1116976278524887064) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 9372081019704308629600) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1062946276331094064) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1144021517400522768) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 927836086473162780) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901705) (lf 950360688256548912) (lf 8120901705) (lf 8120901705)) (lf 136905641205973)) (node (node (lf 14295408787) (lf 1080969474624847936) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 9298023796645367906344) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 6936768480020026228744) (lf 1892581) (lf 1892581)) (lf 1139548161054572732)) (node (node (lf 10847144904496058220550) (lf 864770297587531792) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 9371864829330008408128) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 93469494558756) (lf 132506789404841) (lf 132506789404841)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 7527136356769936703512) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 1098994316682887176) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788341966) (lf 655410) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 112711552868493) (lf 112163272884252) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685090965) (lf 918844280247222300) (lf 12685090965) (lf 12685090965)) (node (lf 761883) (lf 1062965522885083192) (lf 761883) (lf 761883)) (lf 16712130791)) (node (node (lf 10330573028832560971784) (lf 1008918479804039244) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 9371954888128416448552) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 130851011411976) (lf 7852597349) (lf 7852597349)) (lf 3285391)) (node (node (lf 31339370061861) (lf 9371702673355143708688) (lf 31339370061861) (lf 31339370061861)) (node (lf 1044953874296258696) (lf 9150666030031676768320) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 1062939679261327396) (lf 1925227) (lf 1925227)) (lf 3326259))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228259879) (lf 8265069170114444247064) (lf 4228259879) (lf 4228259879)) (node (lf 102762974726248130400632852) (lf 116008409251860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 12617121852) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187857) (lf 864783498371137576) (lf 1187857) (lf 1187857)) (node (lf 2015416) (lf 1008919572671741980) (lf 2015416) (lf 2015416)) (node (lf 6510321693) (lf 1062965523690389572) (lf 6510321693) (lf 6510321693)) (lf 136905641238713)) (node (node (lf 10478164998020038606860) (lf 1135023662652096579) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 7822338316140471222316) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 8560136003903971360780) (lf 16443547845) (lf 16443547845)) (lf 3326221)) (node (node (lf 128104984289447) (lf 7527172381168909221904) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 8855392030659290234956) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 9298275985030361579536) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 9298167936022699835476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091597) (lf 846773492338098224) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7379454313395251101828) (lf 139651063988259) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416605713) (lf 900812289282998300) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728711) (lf 1062965521542905892) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 15972810832) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3422724115) (lf 900825489529700416) (lf 3422724115) (lf 3422724115)) (node (lf 12953526425) (lf 7084324435803647606824) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348696) (lf 6272631650169745866760) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2056435)) (node (node (lf 10773348923201055662114) (lf 1144052856904466556) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6912811079) (lf 7822320312737077985344) (lf 6912811079) (lf 6912811079)) (node (lf 66527500755017) (lf 828743700665794580) (lf 66527500755017) (lf 66527500755017)) (lf 3473693))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350157) (lf 7084306412609045069848) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412361) (lf 9372081032898448162936) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735147) (lf 8781695110963702595632) (lf 8523735147) (lf 8523735147))) (node (node (lf 42333143965709) (lf 927848735823216664) (lf 42333143965709) (lf 42333143965709)) (node (lf 132503030800529) (lf 1116987273641295900) (lf 132503030800529) (lf 132503030800529)) (node (lf 14564368585) (lf 116010288545840) (lf 14564368585) (lf 14564368585)) (lf 16980549861)) (node (node (lf 14295408773) (lf 1116999922857476160) (lf 14295408773) (lf 14295408773)) (node (lf 68723570745373) (lf 8265060171711282511912) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 8707655911099364409352) (lf 1876131) (lf 1876131)) (lf 2089087)) (node (node (lf 1035920284480454790) (lf 954842291477118992) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527523827993837576) (lf 9150512907644345892928) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899593) (lf 8781442902787499622436) (lf 136904835899593) (lf 136904835899593)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 8855301930079440338968) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901283135817486237712) (lf 950360685840629772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946257) (lf 101160438972472) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046280383705464964) (lf 123156241842204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12684927125) (lf 1080973869248479260) (lf 12684927125) (lf 12684927125)) (node (lf 104576584825608356753915930) (lf 950367286131720252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114783975)) (node (node (lf 14563877001) (lf 1008919579315667022) (lf 14563877001) (lf 14563877001)) (node (lf 35738222010417) (lf 9372062974519473537064) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 90169349013516) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 57728185999397) (lf 9150359758868735950864) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181279307) (lf 9372062987713613070400) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 129753378816036) (lf 7315742763) (lf 7315742763)) (lf 3277117))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449436199) (lf 8265096191712208519192) (lf 7449436199) (lf 7449436199)) (node (lf 9003002018649834406084) (lf 81369431146516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 129754989428796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44533509398537) (lf 1116985074618007587) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 1144027563506122780) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 134148203896912) (lf 8389369933) (lf 8389369933)) (lf 1121531563521802424)) (node (node (lf 1843353) (lf 1144030862041055299) (lf 1843353) (lf 1843353)) (node (lf 97926681115943859833552900) (lf 9150512896649229615148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 9395748876) (lf 1892455) (lf 1892455)) (lf 3457297)) (node (node (lf 101716705222821) (lf 8855355968876922372112) (lf 101716705222821) (lf 101716705222821)) (node (lf 100344827939109294114947140) (lf 9298167931624653324364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 96768432144426) (lf 68727060930637) (lf 68727060930637)) (lf 3408201))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 8265096187314162008080) (lf 101716705222793) (lf 101716705222793)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630956) (lf 103365502009386) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 8855446045267516456984) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 14161182740) (lf 729159) (lf 729159)) (node (lf 132507124957360) (lf 655422) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10035389090457605734408) (lf 864785697394393132) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1405189058732695592) (lf 1144030862041055260) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16980386013) (lf 1099005866588143720) (lf 16980386013) (lf 16980386013)) (lf 8523849851)) (node (node (lf 15101075609) (lf 1144037463741677664) (lf 15101075609) (lf 15101075609)) (node (lf 117111478853765) (lf 9371900847131911159852) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 1098955282677628940) (lf 16040927463) (lf 16040927463)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 864774695634042904) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879407095882) (lf 9298276022413756923988) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104127393965) (lf 96762392461360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2885787659) (lf 954842291477176336) (lf 2885787659) (lf 2885787659)) (node (lf 62125695639569) (lf 1080956277062172700) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288981) (lf 950362886608748582) (lf 6510288981) (lf 6510288981)) (node (lf 16712114419) (lf 134155988795496) (lf 16712114419) (lf 16712114419))) (node (node (lf 46731190542357) (lf 927848738507571264) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614182553) (lf 7379562412976084877352) (lf 136901614182553) (lf 136901614182553)) (node (lf 876645) (lf 90169080578056) (lf 876645) (lf 876645)) (lf 14020088513050675347548)) (node (node (lf 95119098552453) (lf 7600743184681767469072) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 9371846814931498893376) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 127553281785876) (lf 66527500509225) (lf 66527500509225)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 7084324427007554584600) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434513) (lf 950362884595482632) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735783) (lf 129754184122416) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81000833945388945089052676) (lf 1144003925751349272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564830864) (lf 927847081589604380) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272217) (lf 116011630624818) (lf 15101272217) (lf 15101272217)) (lf 8121147507)) (node (node (lf 31337759301653) (lf 1008916280780783688) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 9371873823335123632168) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 103363220307976) (lf 1990891) (lf 1990891)) (lf 140204511772910)) (node (node (lf 57727112241189) (lf 1143993478645252112) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 9150539929242110165056) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 846766895268331556) (lf 136904835670185) (lf 136904835670185)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 7822320290746845429784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728707) (lf 1062965519932293132) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 129754720993336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892722827) (lf 138549404860444) (lf 13892722827) (lf 13892722827)) (node (lf 134153036562596) (lf 954875276826345500) (lf 134153036562596) (lf 134153036562596)) (node (lf 2056403) (lf 1098994320172548156) (lf 2056403) (lf 2056403)) (lf 66528306077753)) (node (node (lf 15944730714125) (lf 1080980466318344227) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559217) (lf 7822284272944942678060) (lf 12953559217) (lf 12953559217)) (node (lf 15906709733) (lf 792710505600253964) (lf 15906709733) (lf 15906709733)) (lf 3227913)) (node (node (lf 57728185999369) (lf 7600923328666862616592) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 9150539933640156676168) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 8560081975002093977638) (lf 15906726059) (lf 15906726059)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 9371900831738748370960) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886822541) (lf 9150593980134220103758) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 129753781469226) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477609) (lf 9150666008041444212760) (lf 4362477609) (lf 4362477609)) (node (lf 974919) (lf 116009482993700) (lf 974919) (lf 974919)) (node (lf 1126035163149394130) (lf 129755526299716) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1187977) (lf 927848737165393964) (lf 1187977) (lf 1187977)) (node (lf 1515673) (lf 1144037459110920220) (lf 1515673) (lf 1515673)) (node (lf 1135030266232471756) (lf 15839420524) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114833147)) (node (node (lf 352291) (lf 1135043453861691427) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 9371954890327439704108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 129751768203276) (lf 16577847527) (lf 16577847527)) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 954846689523630104) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714443) (lf 9298240000213807661152) (lf 16040714443) (lf 16040714443)) (node (lf 9298240007368015970476) (lf 8560172052492199690288) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1400971) (lf 1080971122617221136) (lf 1400971) (lf 1400971)) (node (lf 97318390276241) (lf 864785690750451740) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510288969) (lf 1062965521945559082) (lf 6510288969) (lf 6510288969)) (lf 139104933028069)) (node (node (lf 10182981044251920580612) (lf 954870336271843392) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16778756266) (lf 8265006128515753967656) (lf 16778756266) (lf 16778756266)) (node (lf 942187) (lf 6494019600652427411464) (lf 942187) (lf 942187)) (lf 14020088509751603462204)) (node (node (lf 15369347237) (lf 9371630615761105649680) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 8855355995265201438784) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 8560036937906308562980) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 9297933715856727310360) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 1044951121154342920) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 103358254252082) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81000834017453136398098436) (lf 107215269134364) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1378164161560985618) (lf 1116998268757737500) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9150593986187708924056) (lf 950362887816708152) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8523800679)) (node (node (lf 10330573011789929414664) (lf 927853686511222860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559213) (lf 9371900844932887904296) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 9127460872) (lf 1990819) (lf 1990819)) (lf 140204511772910)) (node (node (lf 31338833174537) (lf 8855193839290336739344) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044953874296258756) (lf 9150593972437638709312) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150634525732254580904) (lf 90165322694692) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227955))) (node (node (node (lf 40133315338245) (lf 3252619) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288686631) (lf 9298077831044803428376) (lf 3288686631) (lf 3288686631)) (node (lf 64327135043605) (lf 950349691261059092) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1044938474622943292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1695883) (lf 139648916504604) (lf 1695883) (lf 1695883)) (node (lf 1098981675520786580) (lf 1135019264605519900) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510321749) (lf 127557509644350) (lf 6510321749) (lf 6510321749)) (lf 13872496543862660726840)) (node (node (lf 10478020865789331144716) (lf 1117009268907638868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 828739302619283468) (lf 16443613413) (lf 16443613413)) (lf 3195149)) (node (node (lf 128104447402149) (lf 9150449830861283524624) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921869) (lf 7822347340931912024140) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 103365233573926) (lf 16846250155) (lf 16846250155)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9150666003643397701648) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 9372081009808703979598) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091621) (lf 828759093828583472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583834161) (lf 9372062965723380514840) (lf 7583834161) (lf 7583834161)) (node (lf 1777875) (lf 950367284521107492) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 15570108496) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 97316510998665) (lf 1116999921515298860) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622825) (lf 1135043453861691420) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 630578719991365640) (lf 1843297) (lf 1843297)) (lf 17114816755)) (node (node (lf 1400995) (lf 1144050655733727352) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 9372062976718496792620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 6936741465019331723284) (lf 15503777959) (lf 15503777959)) (lf 3375389))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350181) (lf 1134990677302804504) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412365) (lf 9298276037806919712880) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 1071953475720052784) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15944059559947) (lf 107212584484888) (lf 15944059559947) (lf 15944059559947)) (node (lf 132503030833297) (lf 954857684640038940) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973286937) (lf 950362887279837232) (lf 5973286937) (lf 5973286937)) (lf 16712114405)) (node (node (lf 10268876933) (lf 1080969471201927232) (lf 10268876933) (lf 10268876933)) (node (lf 35738221912093) (lf 9371810772940340330536) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 7231916385199915925512) (lf 1925349) (lf 1925349)) (lf 1139548160517701820)) (node (node (lf 11342766215) (lf 900799095143366672) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874249) (lf 7822347334334842257472) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 792723698531827748) (lf 136904835915977) (lf 136904835915977)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 7600923333064909127704) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 14161084424) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696983758) (lf 15570108466) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112711552835717) (lf 113262784528412) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220153) (lf 927851479636181020) (lf 16443220153) (lf 16443220153)) (node (lf 1007691) (lf 1071972722139840568) (lf 1007691) (lf 1007691)) (lf 2040055)) (node (node (lf 10268876937) (lf 1117004870861127756) (lf 10268876937) (lf 10268876937)) (node (lf 35738356260921) (lf 9150666016837537234984) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 26940786647049) (lf 7084324422609508073488) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874296242312) (lf 9298239982621621616704) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976939) (lf 11006509092) (lf 7449976939) (lf 7449976939)) (lf 3277113))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449485351) (lf 9150512885654113337368) (lf 7449485351) (lf 7449485351)) (node (lf 134704738771141) (lf 950360686377500692) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 8707908141265799938108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 878307491728326696) (lf 26939175837705) (lf 26939175837705)) (node (lf 16510288038) (lf 1080977167783411740) (lf 16510288038) (lf 16510288038)) (node (lf 6241820749) (lf 1071972722945146948) (lf 6241820749) (lf 6241820749)) (lf 136904835801273)) (node (node (lf 10478164998020038557708) (lf 1135023667417153620) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 46734412161093) (lf 9150503889449974857772) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8781496932788888633356) (lf 16443547813) (lf 16443547813)) (lf 3375377)) (node (node (lf 101716168335497) (lf 7822320286348798918672) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132727140365) (lf 9150539935839179931724) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930667) (lf 130853024677926) (lf 68727060930667) (lf 68727060930667)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 1053936882281627786) (lf 9372062961325334003728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 8560136023695180660784) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7379454317793767399558) (lf 89619861569552) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62126769446957) (lf 918826688060915740) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023635) (lf 1071972720797663268) (lf 2023635) (lf 2023635)) (node (lf 13724936103172250681444) (lf 16375513168) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14094074003) (lf 900827140743299136) (lf 14094074003) (lf 14094074003)) (node (lf 16711688377) (lf 8264916056523206393896) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457348688) (lf 6493992579054663139336) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2056427)) (node (node (lf 88255274378863047984037892) (lf 684626310076760080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912860231) (lf 8265042170506912530496) (lf 6912860231) (lf 6912860231)) (node (lf 62129454227529) (lf 8707709960891962720276) (lf 62129454227529) (lf 62129454227529)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 59927477755949) (lf 7822176175558769311768) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843434569) (lf 950340894362599432) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 9003056039848619868208) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217707533) (lf 1008913529116033048) (lf 42334217707533) (lf 42334217707533)) (node (lf 132504104607889) (lf 1135001672419213340) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711885013) (lf 1062965522348212272) (lf 16711885013) (lf 16711885013)) (lf 16980549845)) (node (node (lf 954846693886673028) (lf 1135012670153392192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423172670715166748) (lf 8855355982071061905448) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1925351) (lf 96766150443016) (lf 1925351) (lf 1925351)) (lf 14093884496544902529118)) (node (node (lf 1384489) (lf 1008885487810871312) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 9298086860234290741312) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 96768029491236) (lf 128108474212521) (lf 128108474212521)) (lf 3457325))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 9150449835259330035736) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553901350691461298454544) (lf 950362884863918092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946225) (lf 12348538936) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891648401546) (lf 123158389325852) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443220133) (lf 1117002666804314140) (lf 16443220133) (lf 16443220133)) (node (lf 1810643) (lf 116011093852220) (lf 1810643) (lf 1810643)) (lf 2089207)) (node (node (lf 14564139161) (lf 1117005970372755534) (lf 14564139161) (lf 14564139161)) (node (lf 1441187619047702584) (lf 9372080988917983051816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 91268860657676) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 57727112224777) (lf 9297933711458680799248) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996939) (lf 9372081002112122585152) (lf 5167996939) (lf 5167996939)) (node (lf 7449960523) (lf 130852890460196) (lf 7449960523) (lf 7449960523)) (lf 3350935))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449600043) (lf 8855392002071987912728) (lf 7449600043) (lf 7449600043)) (node (lf 8117540287063797563540) (lf 1044951121959649300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507124990184) (lf 130854501072956) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1225005488064790536) (lf 1116985074618228776) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 35737953443865) (lf 1008922871206674460) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241755165) (lf 680016) (lf 6241755165) (lf 6241755165)) (lf 9187586568371679461560)) (node (node (lf 1581201) (lf 1144030866671910996) (lf 1581201) (lf 1581201)) (node (lf 117111747322053) (lf 9298086849239174463532) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 882782498147827724) (lf 7449944167) (lf 7449944167)) (lf 3490065)) (node (node (lf 97318121808009) (lf 9150503874056812068880) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344237589254090412032012) (lf 9371954907919625748556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 6936804527508742930474) (lf 68727060930605) (lf 68727060930605)) (lf 3424585))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 128105521225897) (lf 8855391997673941401616) (lf 128105521225897) (lf 128105521225897)) (node (lf 130305886871693) (lf 9150539936938691559502) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 93463857578026) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110512261111943) (lf 3473789) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477613) (lf 9150593950447406153752) (lf 4362477613) (lf 4362477613)) (node (lf 974937) (lf 950350791846445092) (lf 974937) (lf 974937)) (node (lf 132506990739632) (lf 15972810814) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 9731940489) (lf 864785690951942188) (lf 9731940489) (lf 9731940489)) (node (lf 11511308769138242289688) (lf 1080987063388209180) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14832804045) (lf 15570985064) (lf 14832804045) (lf 14832804045)) (lf 8389615731)) (node (node (lf 123158188458128) (lf 1117024657037197347) (lf 123158188458128) (lf 123158188458128)) (node (lf 125908377247941) (lf 8855446056262632734764) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 9395896332) (lf 16577798375) (lf 16577798375)) (lf 3293461))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 900803493189877784) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879407095878) (lf 9372062998708729348180) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 9298240007368016167116) (lf 1062946276330946608) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155211) (lf 954842291477438480) (lf 1155211) (lf 1155211)) (node (lf 62126769446929) (lf 1116985074618007580) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973385289) (lf 1062965521677123622) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 130857722298476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46730922074117) (lf 954868679756480547) (lf 46730922074117) (lf 46730922074117)) (node (lf 16845873323) (lf 7527136365566029725736) (lf 16845873323) (lf 16845873323)) (node (lf 942181) (lf 6494001586253917896712) (lf 942181) (lf 942181)) (lf 14020088513050675347516)) (node (node (lf 11342749829) (lf 7822104113566684741648) (lf 11342749829) (lf 11342749829)) (node (lf 13893165191) (lf 7600977398250670227520) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 130851816718356) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 7822194189957278826520) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750395977) (lf 116007604043784) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 130853695766576) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000834017446539126980612) (lf 1144021517937393688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827363070096) (lf 954868679756480540) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711885001) (lf 127557509644338) (lf 16711885001) (lf 16711885001)) (lf 8523817079)) (node (node (lf 31337759301641) (lf 1117002671837872200) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548461) (lf 8265096200508301541416) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 9127313416) (lf 1925315) (lf 1925315)) (lf 17114808566)) (node (node (lf 31339370061863) (lf 7084306408210998558736) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668906181) (lf 9298113881832055013440) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 8560136017098110894116) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309873))) (node (node (node (lf 13745036271623) (lf 3178869) (lf 13745036271623) (lf 13745036271623)) (node (lf 8707709976289488486540) (lf 9371846792941266337816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1990867) (lf 1071972719187050508) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 12616974396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187975) (lf 138546787147804) (lf 1187975) (lf 1187975)) (node (lf 134153036562580) (lf 1008918473160097820) (lf 134153036562580) (lf 134153036562580)) (node (lf 2056395) (lf 12617146428) (lf 2056395) (lf 2056395)) (lf 13872496543863466164312)) (node (node (lf 33537051025429) (lf 1080980466318344259) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526449) (lf 8265006130714777223212) (lf 12953526449) (lf 12953526449)) (node (lf 16443580645) (lf 8707655913298387664908) (lf 16443580645) (lf 16443580645)) (lf 3293449)) (node (node (lf 97318121824421) (lf 7822284257551779889168) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772246155) (lf 9371900862525073948744) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 96768163708966) (lf 16846282987) (lf 16846282987)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 9150593946049359642640) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629901) (lf 9298239990318203011150) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 130853293113386) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670225) (lf 9298239960631389061144) (lf 3288670225) (lf 3288670225)) (node (lf 581655) (lf 950360687451242532) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 134153572876356) (lf 2007157) (lf 2007157))) (node (node (lf 11879456905) (lf 1008913530458210348) (lf 11879456905) (lf 11879456905)) (node (lf 2039993) (lf 1117024657037197340) (lf 2039993) (lf 2039993)) (node (lf 794719) (lf 1099009165123027054) (lf 794719) (lf 794719)) (lf 16980599027)) (node (node (lf 417827) (lf 1135043456478969976) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 9298239971626505338924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 130851279847436) (lf 16040911047) (lf 16040911047)) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 1008889885857382424) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714439) (lf 9298276029010826690656) (lf 16040714439) (lf 16040714439)) (node (lf 9298226494919463764140) (lf 107763951239216) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1663115) (lf 1116999919636250640) (lf 1663115) (lf 1663115)) (node (lf 132503030833321) (lf 900814488306286620) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 14161362986) (lf 8120967257) (lf 8120967257)) (lf 139104933028053)) (node (node (lf 10268876947) (lf 1008911880586788928) (lf 10268876947) (lf 10268876947)) (node (lf 16778756266) (lf 8855301938875533361192) (lf 16778756266) (lf 16778756266)) (node (lf 876611) (lf 6936741458422261956616) (lf 876611) (lf 876611)) (lf 1139548161054703836)) (node (node (lf 8412490009117514285188) (lf 756683904920027152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 9150503900445091135552) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 91270471270436) (lf 136905372803303) (lf 136905372803303)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 9371720692151699734552) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395921) (lf 1062965519663857672) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080995317913796814) (lf 12616958002) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 112709673787531) (lf 109964249595932) (lf 112709673787531) (lf 112709673787531)) (node (lf 1378164161560985618) (lf 1135012667535654940) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 761931) (lf 950367285863284792) (lf 761931) (lf 761931)) (lf 16712130803)) (node (node (lf 10330573028832560988180) (lf 954875282128011340) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16980091053) (lf 8855446054063609479208) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162371)) (node (node (lf 57728185999399) (lf 9150341744470226436112) (lf 57728185999399) (lf 57728185999399)) (node (lf 972888033719779464) (lf 9298167925027583557696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9150666052579047833768) (lf 882795692287361060) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277107))) (node (node (node (lf 40134925950981) (lf 3375481) (lf 40134925950981) (lf 40134925950981)) (node (lf 4228259883) (lf 9371864807339775852568) (lf 4228259883) (lf 4228259883)) (node (lf 102762974726248130400632900) (lf 950350790772703252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 1062952873400860732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1695879) (lf 139651063988252) (lf 1695879) (lf 1695879)) (node (lf 16577405095) (lf 1144026463994478620) (lf 16577405095) (lf 16577405095)) (node (lf 6510321741) (lf 130856044576830) (lf 6510321741) (lf 6510321741)) (lf 13872496542763149099064)) (node (node (lf 10478164980977407000588) (lf 1135023662652096547) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 101164465455116) (lf 15906676933) (lf 15906676933)) (lf 3244301)) (node (node (lf 101716705222823) (lf 9298023783451228373008) (lf 101716705222823) (lf 101716705222823)) (node (lf 59928551710789) (lf 9371873843126332932172) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 1044926379995037734) (lf 15772246187) (lf 15772246187)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 10994736873683535806474) (lf 9298239956233342550032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097464460) (lf 8855446078252865290324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 101166881374256) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703057) (lf 9372080980121890029592) (lf 7583703057) (lf 7583703057)) (node (lf 1777863) (lf 116009483239460) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 1071986461069115472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11879456909) (lf 1144008874291871788) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 1144050653250650140) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738600517712) (lf 76974940848136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816747)) (node (node (lf 1351717) (lf 1144050657881211000) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9372080991117006307372) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 93468420816916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1143997876691763224) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 9372063014101892137072) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 11811815472) (lf 8523751535) (lf 8523751535))) (node (node (lf 15944059559941) (lf 864780748853870616) (lf 15944059559941) (lf 15944059559941)) (node (lf 106114751733905) (lf 1008900880973791260) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120901657) (lf 950367285326413872) (lf 8120901657) (lf 8120901657)) (lf 16712114389)) (node (node (lf 117108257235077) (lf 1080971125838446656) (lf 117108257235077) (lf 117108257235077)) (node (lf 68723839311917) (lf 9371846801737359360040) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 792708306576998408) (lf 1990885) (lf 1990885)) (lf 9335178535360133824700)) (node (node (lf 15503532199) (lf 918813493921284112) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527527676485877828) (lf 8265069192104676802624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 792723699739787300) (lf 128108608430249) (lf 128108608430249)) (lf 3260715))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 7822284261949826400280) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843385361) (lf 950340894631034892) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 8707709980683172020280) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 116559171977244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416491669) (lf 954873077803057180) (lf 12416491669) (lf 12416491669)) (node (lf 614427) (lf 1098994319904112696) (lf 614427) (lf 614427)) (lf 17114783987)) (node (node (lf 14563877013) (lf 1144026468625399884) (lf 14563877013) (lf 14563877013)) (node (lf 35738356260913) (lf 9298239969427482083368) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258149) (lf 666609716033650700) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 57727649128485) (lf 8264916043329066860560) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 9372026958916594040896) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 8707908128071660404772) (lf 8255283307) (lf 8255283307)) (lf 3178813))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600049) (lf 9298086838244058185752) (lf 7449600049) (lf 7449600049)) (node (lf 119311307415701) (lf 950362885400789012) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 8781695117560772362300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361882121) (lf 927848736896958504) (lf 44531361882121) (lf 44531361882121)) (node (lf 16510288038) (lf 1117005965339246620) (lf 16510288038) (lf 16510288038)) (node (lf 8389369941) (lf 1098994320709419076) (lf 8389369941) (lf 8389369941)) (lf 1121531563521933528)) (node (node (lf 1253521) (lf 1144030862041055267) (lf 1253521) (lf 1253521)) (node (lf 55531042054213) (lf 9298077842039919706156) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 103363488743436) (lf 15369543845) (lf 15369543845)) (lf 3408145)) (node (node (lf 128105521160359) (lf 8855337954478412857360) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 9298113888429124780108) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 792726998274670634) (lf 68726792478765) (lf 68726792478765)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 9372080975723843518480) (lf 1417261) (lf 1417261)) (node (lf 61028331806795) (lf 9150666041026793046100) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057627309) (lf 8781496952580097933360) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7379454317793767399556) (lf 107212047613968) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62125695672337) (lf 927833887449874460) (lf 62125695672337) (lf 62125695672337)) (node (lf 2023623) (lf 1098994318561935396) (lf 2023623) (lf 2023623)) (node (lf 13724918087124272316500) (lf 8781713156148537688168) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 918839888039215168) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 9150359772062875484200) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457315920) (lf 6936714436824497684488) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2072701)) (node (node (lf 10773348921001831055364) (lf 7084234350616960499728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 8855337980866691924032) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 103364025614356) (lf 66528037642313) (lf 66528037642313)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 8264898033328603856920) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523123217) (lf 950349690455752712) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523735119) (lf 127555160834096) (lf 8523735119) (lf 8523735119))) (node (node (lf 24740957888517) (lf 1116976278524944408) (lf 24740957888517) (lf 24740957888517)) (node (lf 864788446778294416) (lf 1144008871808172060) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14564368537) (lf 1098994319367241776) (lf 14564368537) (lf 14564368537)) (lf 16443547861)) (node (node (lf 1677910035) (lf 1135014321366990912) (lf 1677910035) (lf 1677910035)) (node (lf 1423205656064000028) (lf 9298077839840896450600) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1990887) (lf 828737103596027912) (lf 1990887) (lf 1990887)) (lf 14093884496544902398014)) (node (node (lf 26940786663461) (lf 1080943082922541072) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 9371873836529263165504) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 6936804524210208047140) (lf 136905372803273) (lf 136905372803273)) (lf 3359023))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 9298023787849274884120) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 950367282910494732) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 1062950674377605176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891447050372) (lf 131954482479132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443220117) (lf 1135017065582231580) (lf 16443220117) (lf 16443220117)) (node (lf 1810635) (lf 1044951124644003900) (lf 1810635) (lf 1810635)) (lf 2023655)) (node (node (lf 972878684850651272) (lf 1135020368882270286) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047702576) (lf 7379562415175108132908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 765688907835981836) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 31339370061833) (lf 9371720687753653223440) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214411) (lf 7822338331533634011208) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 93469628776486) (lf 16040960235) (lf 16040960235)) (lf 3375425))) (node (node (node (lf 79791760605869320014209030) (lf 3375485) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449600039) (lf 9150539907251877609496) (lf 7449600039) (lf 7449600039)) (node (lf 9003002018649834406036) (lf 1062965520469164052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 134153036005436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1225023080250834952) (lf 1116999921246863400) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 66524816023593) (lf 1080980466318344220) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369885) (lf 1728592) (lf 8389369885) (lf 8389369885)) (lf 1121531562716496056)) (node (node (lf 1843345) (lf 1117015865977405536) (lf 1843345) (lf 1843345)) (node (lf 125907840344261) (lf 9371873825534146887724) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 107761535320076) (lf 7047274567) (lf 7047274567)) (lf 3522833)) (node (node (lf 128104984289445) (lf 9371864802941729341456) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 9372026965513663807564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 101166478721066) (lf 62129722466349) (lf 62129722466349)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p31797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40441a08b1c9fe7117c0928ff2a02704ec0998026a0230ca4478832b015a17b2807c59f0779403624f82f2a017142439b5003817605ba800c3df09d12c7658e8f5316452c767c48b1f0d8e2c7458d84af20064002803d00705d1400e1a49002a013118c18684bf05da401e77b8480a0073d4c80150058d4e153a801cf89163e2c8c3638b1d163612bc7ff900196420d447e54fff8e260caa7e5c50f09e21c147e54fef89ee3fba7fec88310e13fee3ce883b11113fbe38286c708be12a434b8fee9f8b3f143734ff98dba3f627fbc4e106553fd622f8ff38d2e11ca7f8cf6306bd3fbe239881d1046220c41d887111222224373873d0cb21c927f6c5ad10e13fae3638f749ed7143c25784f11ed53fa622f837508dd3f9e43886ea9fcb3e3c4374827911e209c2494fe38dae1b6c2a74fe19f2a0d827eec8751fb93f7e26085209fbb20d428d47e98fd61fa27edc8951027218c4094fd98e1a1d1a7ebc07302a13f5635e85090e653f4e092814e9fa30f7c2184fcf895e13cc28d4fcd8bf6167c7504fcb8e7e3e4428d447f827211fa28bc4ad08a6145a7e4c46709d13f1e2c585ca9f8b12341de4fc3891e0532305c60b0e221cba7e0c4ad08aa14627dfc50908fd3ef62798f869f7718dc3384f3b88c63cea7dcc4f309623e1c0a78fb7906a3ed643a878c9f671b4c367854e9f63220c440872a9f5f0d243994fad89261e2444788269ec73d8c4464fab8c9210c238bc7170e2a153a7d4c7190e993e9e231850708fd3e96231847e9f470df423d4fa189e2143c3ef883110fe0d7c28e86690e553e7e231847a9e8b20ec41c409f8bbe19d47a2409d813a003c04f4f9d85260d7a76bc5850aca3b5a7cdc0dd017635da7ccc6a50d6a153a7b6c12508be3db2322c6a50d6a190632086450a9d3e062898f809ee312ac22f8f709f2f0d747cac83910761f9a7c9c4c70b7e1bfa7b9cf7310393e464188f8f911e22327c6c50b0c361cd27c5c3391ebd3e2636a830f05e53e1e258851a9f0b1cfc446888f0fbe0d727c1c6370e813e062788f5f1eea220424388831066146a7bfc29506bd3df61cf83d29ef73b243944f799106220240fc875103d3dde22f84a508e63b4c75a4f758a261c147af873f11023dce44188909ee311cc0a7881d11061e2a7b7c7190da21d1a7b6c473103e21d43cc81709ed71ca428d8ec99d9222027b4c68f0e513d9e36a86fa8f2f220c3cb4f65907220ec43c4f63911e1f7a7b0c6dd05e53d7e382872887cf0f9c2744f5d897a1bea0cec03b03393d6e283837d08f93d6605486309eaf16542c984a09eab17ac3264f538e323d4636e87469e9f152429e805b03753d3643c883b0f213d2e3c987a09e9315942e44f478ad23b742e64f458aca18aa002c189059200140d04f218216035a3e1c7c30f4503862c8864c81bb037400880e08f4b0cf479087a49e87177c1344f418b1607cc7874ee5892e126477247db90b61f6a79fc5850c993cf63c2885b0f4d3cee280847e9e731b5426385c50df93cde056821c9e6b0dac1fc837a8feb20bc3fa4f338f5a1e82798c40b09d13cbe2c3854e9e2f196478b4f2d8746009a795c0a501953ca625d84a09daf19d42e5486b809a3b5a3adc75b10d51be637c84990e01212e436884a9e4f177c314476d90fa1db22a2c5450c991d3e3a7800c9e4b062c1654f238ae218a2790c86d0fb13c7e33085a69e3b21b442a4f1b86da10341ca47cb86d6157c236837a8807102420184e88f2721ec3e5475f8ebe1e4a78cc4e7082d3c5e2ea857d1e2b18143ebc53110a221ec41f47398fae1f2a398c73109c21ce2789c36d07293c462c285c890d30dac1bd86a10fe6216c43447d790f61f5a787c05f03751f0e43e87c290b31d6c42c47ad90f61eb23d7c8510c0d1d463a887ae908b14c43ad88449e1b189c785c5e11e13178c27441b98a9e009c0dc854f0dbe0bda20dc1e703223c1c0d785330a6a106a783c00f002206ec29e821c9e0b179410e47cf82360b223a9c7530f9d3c0e166876a8f670db4027857707211e1e1b6804f0aee0e4a3abc12d0eae1e1a166c87b0f6500260c780090599106e0dd80170439105620d84df08293c061f184169dff13241e94efd8196215c3b8c82f0ee13bee3b78ef990da1fc277bc191009e15dc0d74ef590aa3bce43687a49de3157401b81a09ddf02b4318c5eb043918b631685350c613bb62c285c69dd715a42e34b57850a040a5aace7306aa3a125a4cb5716aa1a5c5a44ee98b22177c32a4ee78d8e1bb41b0887310ea1f8a772c74509ce10c22e8c8630ffd173e2e885330b9d3b8e14b828916d13b8623184b9094134860e581bf1a413b7e054824d01ad3b761e383c109413b6e2f5864e8bdb17b410e4ed9865e0f5638e871b0a9d0f461ea849707a13b5e1b684790ae60e522f4c5e90bce13a276ac4c902bd3b4e41985ad910620722d5c5ad0a4616aa768c4f908e205bc767c81f10ea1e62766c4f302de1464765c7971d93220c419481587b20ff23aec75d10293b1e18f813902bd3b1638c87489d87140c2904ec18e261cda329c3df08211946329853d0ca13afe36f854e9d7b17bc2744ebb8fde21f440c4eb9854e1144310c0bb0201184630886210a9d3ade18f815e9d6b143c25284ed0a353ace277844f07f93ac625885169d5f02ac2744ead83120672755c04501b1) (ReplayFast.packedGroup 6 0x11ea28dcfdd08e2146c380877e8f1b0e7c250477f897a118c35b81390df212041e58ed48a372d9c5af8701095a143c7ee8471097a118c8188b6d09fe146c41a88750ffa1adc09c86f91f4e12042cc8b6106e6057c2238065077d1c0618b8fdc88e33f74238877f072a131c761817f0f190e5626389090b7e3b0c18787010dfe127c1e683d30ae6010c1ca478d96d240c43c888f08eff3f7423884c716ca117c8188b6d09fe2d9c28784a50efe29140928f871066220c40e84730d1e0c3c7b3477f88e22d9c287903116da3f745b284a509fe131c28d878d11e23c741918b69107a1fac3bf811f02ee057c4ea8459208d3c765b384a516da13fc287851b1066220c40e845f1ace11ca3c6cfdd0f1a11c23f8cf1d0fe11e362df84c720d111c65b28fdd20622db427f88f116be11c424c84cb098629145b3812500ee143c7c3883510ea1e340a5888185f60bca238cb6516be3f748188b6d09fe23c44408fbd148a049423850358ff61e2c0a6848f077a115c81a44719d8611c41ba8b6088e301dc253845f08e2207444187fb0f16052c0a682fb091e0eec36a85990dfd3ef65b288811f7a2d7a842c889101320ec404503d904622227dec18313aa3b0c5b080dd089602ec6c3488196be2d9c44088f100ee049428784a708be3f748188b6d09fe3e1c4198835110621d440e878d08e6052c34782fb1ecd359e36a8d66911b15ac2e54881a07a29148188b6d0e0a2d9c7ee8b5f094e13fc287851b106a21d43fe8831111e2234440868f06463ef2839c6d505e53ef62878b5f11e205dc4ea845500ea3ef42cc904b8daa1bf27dec4a7077a0efc1cb848d07320dd439e8b6316c23d363198fd0910340c45b6870516ce23c47ee84a709fe143c28d883d0fd61dfc41988831102207422f872908e611bc392816b023e0dcc1ba85f316c20c8c7a689d508aa01d414781049e9b1054089815e9acf1a3c82548398a1e3e1c41c8835107621d443c878d20d91ffe2878fbc8f23275416382a51acd11ee2318077096e0c0c7a68491091a05443c7879110c620ec3ff887907761bbc1b9868f08f53fce25b84ff1fe541b625b830300ee16948394d6793aa2da45b68b610c5a03742fd80bb1acd401e287851a9fbb3d4c5b5903116da23c45b785130d8e3f745228303096e40645b29007097212ec5b38b5f20da3ef27fecffd0e51401e5b58b6f0d8e40c45b68fdd148a23c4181901916ca401c82cc5010a413d3623184b7060616947a686ed091e21dc43c886310761ffc3c883bb02960dcc08f847c9e9b12dc18180770b4a05447a686eca00f23c45b5903116da2dbc38285130d8e3f745228b671f7a20c4447888d0e7a18cc25b8303107220ec43c86ed0b422da482c8111030d3f765b58b6f0d8e40c45b6851309fe23c480384a3098a12fc2648b6716ca2d7c34b85a51fba1b9a803d00702f62d9a841c5730d81420636387050a2613fc22f84a90d2e1bac4378871111e220c415881d110211cc23787290e4a059c1b985f309b60f5c1f78b6120ff140c208500990e21b9a803cb6b16de40245b488f10b4212bc363903116da144c27f851b107220ec43c86ed0dce0bec34b8b6508c6401a804cb6f16d612bc363903116da1c1428984ff0a3620c44198839111e220c41d888d110221e439e863320120bec179849d200e1c9437385f320fb166433e50078d1e1a5c5b28139200d40268188b6d0e0a144c363873d0c6613fc37686eb0b321a3c34b8b6520120ccc39585f30cf941ee2298670a0f33d8c1b047118e221c3c2a7507790ea1ff283acfb702951e7e3f5879ea0e741540a850718a0a3f7a836c5a520d91f3643687cca0df1b1c836cf650dd941ae7da814a9f07144c7c150698daa0c5c37f50678d62419619186f8a0c703ac5b1447f897e11fa830c80d0ff1417e22f84709fbb3f74439505d817605ca82dc0bb089e361a82cc5990d09415e8178362a0ab124437650538f2e1f82828c5050a41413e3638b6ea09b20343ba500389fa400a7dfc4bd1f7d412e18b86faa0930644172504780ca02444ea82a502054116285850916c20dd45b2503985ca40e417350438fa21d56006882f0ea911fe35e847e8c630654318504180e2054281fc6c7207b3d4c5b7503b88be047c2395039809606ba81bc39f1f55208e41d88229f5f1fac3bf480d911e2032782c1951e09054e28287130d623eba0a5c1530912052a81ac17f13a940ce7c7885ca0630d247ff417189b213440b8502f829e40b67da87e29f7f118c7df4fa388c63e8a815c0bb087204027adc4631eb540a62d284b300ea0e6421f83bca04f012406b5025907a1fa41b15023907220ec3f38eee90c3218c43045af8da616bc37b43a989421bdc2df83a8a037142c3974b238a1e2c8a808c38308f50e2e1c580509f7f1abc7df4fe186a238a27e9c4ab1fa511fe231850908fd37861478de09f53142c39a4eef851a0d8a590c2ff16412c8e7f08fce96430a341b047c190c61f0258fc215065d23c6478834120212c76092817096370c347b04a3988c611fa478cb1b11e2406c5908a3916461b7438c8fa91dde0cc251ccf89163e2c740bd8a390602404419990218d8e407e38283511f0940763758ffd9ffa220280dc3492021406625b84ff08be049434b8473202f3fb43754f858a263e12804c139201140562628520963b)) (q (ReplayFast.packedGroup 6 0x1af425d8fa480af29145568b671da220d47da88330b5a20c4279850f00ca19145b584b701e6044c22f812520be11cc1b9869300ae195c15d8e4b028e1b8c41383ad16be3cd62e183d09c97291408981bd1fa604fc1858e1505521f143e682cf1c95015e5b58a4516ce3b4441985ad09e6049425b847320be00bc1b9845f106a20c42878065022606f45b4908720aa0bec0a386e3104e0e5c02b83ad16be01ec1e883cf0ec612643d181991e6a375282acfb5105a12dc82a8fd2a10f16642cf83d116bd397e72f817f210d423e82c8b64a11706d417b4fcf9f9e1b9a843ca450c8a2dac7e1814916da2ab4482890916ce3b4441985ad1fe62d9407380e32026368a82cc501097214827eec831101a12ec2e18f7d1eb60f4c5b18b61072e0f642114fc382260c2c7304fc1905a3f047e183730d1e120a7e7c48d076d3f0e2cf86ee9f8341dc416859f076e12343764f778c7210827b6c3d908413cd60f682f49da313cc84546458c8a397e0868d4c9b371bf41b98599076d19165228d9b16ce12c43224d9b9da23dda322cf77097a044c32285c1062a1b5435b86fc911f127c37f4645955a3ddc79a8a451f82422c418880d106620143228065097a044c5b48f6d028e0c5436a8d9b1cbe223c35785091f3e1bf42b4804d07213db65568f771e6a29147e0908b1062203432288351f6a3db40a74f8b8c6e1cf27b6c1131eee01945568fc1148a422c419880516d20bec4478b5f1f723ddc5568fc11ed9223e25e85c507a6223c24f8b6d0d5e1bf2322c065097a044c52289051212047c0a48f8b1f7e138435b83210902397c2e082bb0c8a084c5b78ec70f65397e5b68b6116d218b42fd8e5e9e6b2ab47bb8f351f8312f42798fc09e6b3ddc25e8f351f8341645b34f3580ca044c7bb8f3516be3ee47b6ca451eda422a7dcc39920c53cd61be8f349f1712f408f86b71f493dde7bb8aad148a2d9409284f90956044c7c58b611f72024c5af837520be208441285d10ebe3f0c1dc4f8b9f163ddc5568a4516ca049427c84ab0226422c41988350b5a41dc7da8473029a052c347848f05f63ce45af908707793dde5b280651eee2d847dccaad148a049427c84ab02263ee482f85ad106614640bf8b669f730dcc1ba8f3516bd3dde7bb8f8b96ce3e1e2618ec29eef2d945568a45024a12ac27c908b106616b482f811300ca0dcc79a8b5f075a3db6418880d0daa03ac5b184270c6618fc3a58b6e9e6b17141e84f1d8ad20e32783c7a90ee20332778c39f0799044e0898187155a11c47ee8ed1897a4162089c11316be2ab42388fdd097a3b4482c8b671dc710ec8314ed1948a044c5af88f1021a3b42766c507082a3b347cf4ed180ee3532690c03f008611f202ec05d094116ee1c38f9e87530e7c1e74113955a11c47ee84bd2062241448481130b7e0ea408c86850d0e177c2dd862f06fa3e8c1e686a30742153a2ddc56d0ade1bdc24f83cc875316fc25e846312120f4c7be849f07420e8c35b83a882272ab42388fdd097a41645b3903116da2da42dd8f67022634845b0862d1f0d16ee5b48aad20622db427f84711fba12f44788a4516ce3d9c3ff8d4d106620dc4028861111e16642dd8ed10ce638dc2fd81171a422d82768c1d503be375473081af1dee0b6402584809d9b1a3c2f987249d8f0f4c1e88f7d072e0df45b18b6107b210d431f84209a43141c1be8fa3082a104c2b683e10c51223e1e88f7d06e60df478e48838a1e3ee243ec4f91ed921a62af886890f7117c76848758a1e3b32439c4ed1eed21b62878fc0833b158c0ce486389fe3e2a42dc50f1f9d214e2ad8f34909f0724690484385263b8a3e7c18f0f9d21060ca8f06907f0624778483b897e3b1a28fc50f0a3d0b2e0c782ca859f063c16742c9831e0b2210bc18d042d0de61b5837886f70dac1bd419b8312066a0d0c1890341108e288842288e7117c239446f88be11ba28ec50f0a391cfe289873e8e83144c3a0473d8a261cf2214c5110851109e28884268843144421044258a2210920cfc189033d06660c481988efb20ec3be479d90761e723c1c86d0f051d964368764905321f441447ef90fa1fba3d1c87d0f4520be43e8852900f218c40347bd90c61ef23bdc8630ef520b643a88728eb3220c3ac48059106201226dc88f09b51efe44787be8fbb1f7442747f78fba1fda3b3c82f0ecd1f5642d87d48f0b216c3c2453190f614c23a7c87b0e9d14c641f85309057210c2984829908214c226dc82b09b51d6641684da892720a4249400d8eb20032846c5810367062c0d945178a1e145a845c4b10a33143c28c4fa38976141c7d147438a261d0a3bfc5090efd41a626590688f9700e43e54f37832a3cda79cc3151e713c3e0c98f0e9eb306547ac45ed832a17b21c6c36d07190e4e1b683928d1b119c346411d88d204720d7c191035d06ee0c981ba8907118c241447d88c611f2240c46309010fa61b883e8871f0db41c7439186da0e4210ec19504393d060c98f408837092c20d508989823b0a843c5990df1411e26385bf0df9404605981049f7b0e8425046458da21bdc32287449f6f11347c3c5fb1d313d9e22090629e3b2d845b185fb07b20fea758c4b10a1e05447db8eb0903b0f7c20b47fd898e16fc37b47eb9fca1baa3c8c5670d8214fc2e4477f88c61ae480847018d8e3fe45b7447b8b4a) (ReplayFast.packedGroup 6 0xfe5b28b6100ae27545228b5f00e6112c1ba8d151aae35f401f838e8227015c4ea8aad21422db46c183bb16c202ec06e878916de044c2808b651b0e112c5af83950ff22daa089cb6d2142360c556805707762d8406e89d5148a044c5af8073089642ba089cb610f122dbc65c8b6b00ae27540898905121213042e187f916ca118c0a2843916c60e7c3c683cd0db21b7c1c181478ff6153a0a2c4ff16c2015c4ea80bb0a26291425b86c70226170c18581471a2a31846c08d6d0dca361435f86ab029a05146ab886b201a0f320a6c4630226170c289805713aa2914249847d079a047c1cb8fad0299124e482890906e60f0c25086df0a9e124c5b187fb87ca190c2184493902a202c7d780fe828f015c4ea8a4500ca0f4c249839f028e2d8c21c8d6c89270f4c1e88397073e0dcc5b1843918c2205440384928ff3044c2e184c1148a1b1c38284ff21021a5c7f982fb1036207c7c788850e7a1c9480682f10c6617cc1e981f10d011e2602b89d5017629148558d8709be112c21c8b5f206e2d8a1ddc50319722dac5568a45211242ac5b790bb16ca12e45228aad16be015c4ea807321762d9436381130ff610fc5b183df06160eec3c48389027611f23c4c3df0e0a2ab427f882711223de439285f3082e03b406b43bb8d8e1c1425b868f1f4a3e7c08f83730f1205340a5848f0dca0eec43b87f88f131c143c488779f1e209e39e86331003403421847fb948a2ab45af805713aa01cc85d8b65096e044c4828909217e209c24787fb07720dcc23e8f9f06160bcc17886df036a42da3fdc6c70e0a13fc3fc87fb100217447c78f791f5e21dc39e87250dce18cc2f9859916ae1a02413ca45096e015c4ea8b5f00e62ab485d8b650d8e1c1427f882708fa3e7c08f813b05be05343c58f791d9a035c0548328904f118c3828513148a015c4ea8b5f00e624144848373070e0e2485e814d023e3e943558827072e0e642508b630dbe0f7c21886430a9d209e522805713aa2d7c03983b90ff2209c62590c180b2026285fc6c70e0a291402b89d500e612dc3478fa51f3e047c1b990bd02960534372848f077a1fe44008f8f1f5e1cf439f8277020542f63c4878f1f1e174439e83b90c660e5c1cc8fd116c542ee38284ff0d2e3fcc40f88850e520ccc85cc32b06521c7479b50ab99722dac855852109722d9285bc6bf0d56404c2a783e30c1a104285ac5d50aa216a430390b3905e2122858c813084942be5b08b5f0a42353425c8b6506ea422c745508f8e0a40d6363873c9b072db4850805713aa29145b48aad1b0642245af80731f0e2dac847859f096a04947f985ad206942b601f80989b072da44ea8b6108a2360a855c12519f60bec7b04d83955a2da45b689d516c2037431680bb0bf6360a854c03d0825429e29f86c0a14b047401350a3815a18c2850c057030d427e24786e502a142767f18744a13711b437350998d8e1cfa216c5e9085a0fa27bbc39709360e7c2748b6307ae3dda84bc3751da542561f18412a1271b1c7e550918732108a414c5a710522122845c043071d210e4ea82c3108638da831c29702053d9e1f084e89dc7029c06f405782fe015a65cc4c30a41015e02b8b6719722d8421a90629973015c5b38cb91dc62d7a65cc1131ece2d9c52280930b860f441b9837d16ca13b42588eb5106616b465c905e9da713b434b8eb51da611ba7b3cb6700ae3d9c5b45087a0be403e2d68833200d3f9e2138fdb0e813f7682f85ad106614627e9c4210cda1d763ae88649f870e648074fb98d8e3c26382873e9d8f05c43944eb18bf619ba72fc4b10a3d392e44287289b4315cc1c84d3f9fda11ba67ec639084d33ee255869709ee11cc7b885ad09223f9a65cc12515591f0e75687c3055131ee2ab8eac8f9313b434b875b8a323b4c23947018d7a3e7a322c4830f660bb223bc5f30e6111863aa882a80af05fc02b8e5f155a29143228b6b096e044c5b384f31da220c44198835101a16b483b8fb508c211dc0a6848f0e022d9423185090f911c0623986e5077a2d7c0498d4c8dc73d2c1674477948a19145b58b67155a3b4441a907700ae397c25b811f024a2d9428486bd1f4a120c25d837316be3ee41dc4461948a2ab476888351f6a41dc27980571cbe19145b584b702263ac40a5848f023e04945b2830b0d7a14242418d3f06e6024c1dc8b5e80af05fc02b43ad8c6e1d0a02bc0651cbe1c7c5568a450c8a2dac25b80f3022606f4482890916ce143c7688831106a203483b805716ca1424380865705763f0c17d81470d7a1b8c7e98b6f0d8e31ec5af8da108ee11841d68e8a88c3209c67e8461197233ec2af875a9b432d7c7cf83731f7233f641383b70dca33ea63dc4bb0b863b1a371ca45028e0524089883100ca12dc63d8fdd1b422d7c37190868f931c4c27480eb07ae108c5b1475b8d420aa43ad87c88e03015c5b28a45155a2d9c76888310a1e019472f864516d612dc0898b691c96051c7848b5f0e0233f4843cfb9104d3c2635e8b6716d61424231850f120a242425d877f0e0233f474e88270dca0e5c74a84a10b6e1b64388854f1e121cba7e9c6dd2116038c8094e4b9da220d47da882d10662014418880d09e612dc725814f091e124437586ed0d1e16642cf908716be0dcc25d8fa31efa2d845b183d907f619642104e4b8a1212dc08f8fc116be))) (q (q (ReplayFast.packedGroup 6 0x3de4763459b8a0e3e9c23e868f06e63f3a23bc4d507fd11c641690771f9d11861ec84da87bb01241c743db80920e6e2b9839280db0e647b640698996170419286fe80af015c23b8b5f16ce2d9427684a5007e01a408f806d16da0e6c5b583b716c2186c28583db08e616b443888330e9a146422a843b13aa2d8c329804d07262ab42b4857708e2023c15d821287b72d9408f83b70cda2d821dbc4ed094a111c1ba8fdc8737047c5af8b6509da12941cd868f0d5a11cc2d688330a3210ec2238b6316c2186c2858653009a0e4a1cdc03f155a11c42e083250df101b608f8b6509da12940368b6b0d2e0dde807847282430e4c2b7841680db00fc5b283231d6a20cc2d68b6509da047c25284730d1e1a5c5568b6b215e11c2034c05708ee2d7c5b38b65094a3ad44188835107a203483b8faf1ace275422a83770b362dac0348375208a2d8430d806d105a1d341b9904506ea2d8430d865316c60e640908419016603fc03283b310861b9c24c86c71fb22dba090c3d7084501b63478d5680d32d945b384a509da11dc5af80571d6a20cc2d6883520ee359c4ea845506ee166c5b58805120e240c82f846f0d321a4c36883bf076e01b4034839907362d8c3e48b61155a048405d8eb307ba0f6c23047c980ae186c285880a8da32d945b384a509da11dc5af80571d6a20cc2d6883520ee359c4ea845506ee166c5b5846f007e169437288f1063e1b445b08aad01ba02ec6b746d196ca2d9c25284ed00ae3ad441985ad06ee11bc336c68f0c36142c6ab459b807e166c336837306ea41145b0861b0ca62d8c1cc83bd00ca01d481d88f08cdb0efc7bb80750b8223c22cdc03f0b32419a1bbcb6708ee2d7c02b8d6713aa11545b28eb5107a3ebc41a882d10663de432b84ed094a241c4818b6d0da22dac34b90971da61f241bb866d00ca2ab481f86e70b362da40b580fe96d33dac39687070e121ebe29887ae8cdb2d9c5b284a508ee2d7c75a8835105a359c4ea845516da1b445b586971da640fc33686e69087057c01f482780ea16947e2474d807e0bec37785a5062623c2368cb6708ee2d7c02b8d6713aa2d9401f84cb061e146c2e08aad20760194368874d16dd1b4636886fe8e9b1c1401f84cb08aa3ad441e8faf106613b425280ff0e9a1a3c825474d9ef216b4239816b0e51146e28d803e8cdb0ecc6a6451b8a362ab202bcb6708ee2d7c5b4845316ca13b42528519106220cc41b8f8f0b5a218402b811f20be11cc1ba868f16c2210c5b590bf0b3e41146b389d519fa0f7c3a68b6f0d8e18dc39e866d0e0617cc397474d904e1c3484d849d0e9935f624f874c99fb2d9c5b2847716be2da42768453094a1464418880d19fa2d8a6b3c177007d210e5b28b6709da11dc5af8b6908a6129428c88330b5a015c08f8473007e055c6b34057807e2ab42388057011e2d9c23b8b5f16d2114c4214057955a11c45b3847716be2da42298b65007e42f4079903b16d6167c02b8b6101ba0dd405d8d811e3a35f202bc03f155a11c4827830b02be1254285805707be1c4c274509b8e1a13a202bc03f16ce2d9423b8b5f16d22ab4238904f094a114c2768519106a20b481d8b6b0616057c24c859f20ee20c47c78b630732015c1db90c116de1b1c84d8da2a18320c440684270c661d32827caad08e22d9c23b8b5f16d2114c5b284a509da146441e8faf007e413c032808f20c62752827d04f217f2d9c5b48b6d08ee2d7c2298b65094a13b428c8835105a2dac2cf8697207e1b9a827caad08e200fc81dc4cb064a057a67ec39919f911de23b8aad08e22d9c5b2903b023e413a843c5771e25413e2e1803f012a13b425283d106e6421a81dd065007d3dde833803e90eb204c41b447796ca2ab4238803f16ce2da425284ed200e20cc2d6831f100a1e5c04a903b217a116476a811f08e61a3c7bb8b61017621d40ba84d7066611dc1ff4f7796ce12945b484ed200e20cc2d6803f012a0c7c81d90bd1daa047c82f837308b220c4406850b1eed015e386904f00ad3dde01f80950992241448483cf07a20e842de87111eed42f601f817713a9419618f80951da940ee01f809516ce13b42528b6d200e20cc2d6903b16d61a5c239831f023e3b5281dc03f012a2d9c27684a5064a1714832903b1da942ee2cc86e6904f18cc4135065807e1a3c83250b78bbe18aa3fcc4bb0a12186c7ad837d0ff142c603280fca15f170437c50aba02e11ca850c0490721427e81e8724a10342c444a502788423f6c39e43218b820c8437c4fad896a1a3c2418373077e427c1dc4ecd891e05426c2c4e70831360e0db86df0b2d35b6021809882df206c4128f8f0f3e1cf426c816e862b0c5437f4d578e261cba625c5fb1895345638c8746989702ec6c640578e061c3402b8b6e948b1a3c81d4827852e19c20a2c7050e79044e24886ea80af18d439e403f80ae275452290a1022641c482c8b65028a2d8455680dd024a02ec01f414580ae42840898145104e29144ea907116be01cc30d8d4d18963186021803d0829312e02b90c096af139c20b8877882201241c948278a0a41c45af89d5089610fc5b08b630c36202e1ef84170822029c813414580ae2da44ea8145214241c408947f9882210541f18789808a035a249c3e10a9d0e564068f8f07290eee36c868c872b10840a6c4d50e7905165af84571085) (ReplayFast.packedGroup 6 0x1cc83151cf87b2456a748c36d06de150429c84bb1d21473635887309c13382471982231cdd472e4488f790e49427e25c85011f3d34a61b8854706de1504694507f86da0dc483f4e9386da0dbc2a0853909823a461e683cf012617223e4c36d097e1f226f2c697213d36b67488e310cba3a4a694c64d0861213e0fe81ae89a7134c6f2884f1b5a075469451c98e261cd28e3c36d06e2425a8e2c37106de3eaa6f2c4d31a7236e40e18de4a38707fc8d151c1899646fe232836f0daa12828dec24f0c55188614b8620a37724841ba892c829f0c040a751b985e206dc8dbc3d5065546d61a381a305c9427e27b909f08e53ac62288eb0a367140423e447988f20e4a43ec4ab10f9179e2c285e70a9d1cb614f91b28e4f1c9c268872ca36717f43374f1b809215bc78d51b196622cac34b8b329213162c0f3856b121146be5ed863f177546b60ca832ea18f02a486351ab8d1a153a8d4c3611ec61d0a8d3c28711e1469600980dea263011c89851a38ad6011c0d751a18d160b3a8cec56b2339467e3b680c6a33b080c02081ae9e7b04ac79e916ca33714f431546e382361a2c37151998f9a0b2a8cbc6e303410b2616487cd10a93d2e1648f4b034146562ea8606a327016c0dd519180b6463e2c581baa31b3bcc8b6518b895a2e6a8c4c30b05e5461e87280c2a30b06ec00d854ea30707c48c0c05b0b2206ea8bfc68b059545f602a81b2a2f70ed42d443958d8e0e528bcc57d0b5145de07980d8a2eb195c8ab51738c26153a8a2c30f0d6e45126abc4a51aad45c632b8650a2df1644787516d806606628b5c4cb0dfd031601a83791df603128b4c02d1d59459e2f2824f1e6d45962ae916122c73bd430350f98afa155c87c916180663ab2294c5230a52181a8afc7f70ed1457631f8740a2b70e6421d8422a2b300f4083911aa2af177c3135155897a14243578f9ea2a7191c1d28430a2a3141c1ef8617070e10428a7c3cb0ad2010c1c95145899604e47d3914509014536256843b0a31452e256851e9e2f154478b4395895a0e6421d863f0a3e0e544185149868e2d8a8a3c8750841121644a889710263d1421084850a31451636a86fd02be450e021856907960e428a0c5e50ae20954315513f84a6011c06f513d91be167c467513b90c220da89cc5090a163c4a693c56f0ae61cc268ccadb0b422a6a269c4d303ae072c0f18d1889a7134c0ee81c51a4d44de89b91391c41134e2698d1ca27336f41208d6aa26f44dc6e582371aed44de11a823b1ab53abe7578db31ac609047024eaf9d5e08bc1148d5a9d5f3abc6e54019801e006409e51358cea3d22899c041226315c40d7512f86320aac1b4475b894a1d6a896cfaf1079433e05d81049d5f35dc1158e049b53433c37644d383a236a20baceaf2206035a0b6c16d09a605d2895c4af200d1ae628486150d721cba894c7490e961b6c38b51278b863df2892c4ef0a31448e277844d0a314486077911f81da009a88ec0492237029c06c51198152036288bc04b009e11f288ac5410a8e193a889c5350c9d435686a8832a2230cec0b9510f832a0ca20a7c4b7029d443626a8420a21713841964fe58e0a1bac7f2873ca213003c06c40ff8176112c07f4f5b89763d6a883c4bb07a5441610e85eb0bca1a0a881c045009211f2880c0a701e143fe3248684a1fb1c8c1ff50fb9c6e03d46c350f98b5243de3ee87aaa1eb139c2084f3581263cd21bbc4ed06ed24164828378816f142c3128734801b02dc00650f38b5201ec3b3884ca1e300f406c50ef886a43b61ec8424a1d7187439a50e98982015a80bc697202d439e3639018a02f405c23750e59de61dba871c6030e55436e25790daa1c31d0c7f286eca1bf134480350dd9f22146286dc4a9096e29ea86cc5890b0e128286bca7f0962306286ac80507fd434e11482351bf543461ba905ea07b40f47af47eb8e0a1fac39f50cf9eca1462866c4b7105a3ed43768491029d432e19585ed06514326008821ca18f095c78250c5855609aa861c21b0a9d430622c851ca17f1be424f86b507a63e2e7c583cc9f1b1aec3984b57a0e2141430d8b571f1942f62d28d4ea15f0d047fb509b860601c40a550978a16186c2084883824a220a833c6970dd5003605d80b506f21fdc006504f808e035a7ddc2971f7541160568026a0831ac437c4067908a019c006503f868242e2791c5e51e45403e5b785209fdb18cc2184fdd89be14827ecc30320813f16054821c9f17010c7894f7786e213a278ec5750d813b1e18882b906d136067a28eb49acf01d40814d5789da146267ec5ef016208725b7c49905e52db636386ea96d715b45b4c5df0a9d2d9e20d832896cb20ac3fa837896c71c641954b619df60de25afc4d707fd2ab63828f8a93ab17ec5584909835e003c0dd4907834224163fb87aa920715bc1c8484388de202e7f686e68f9304e423e474d8ae60e3202bc5c307a500fe01f817b00ad023e7a2900680af015c01f847f011d146e05380d6811f015c01f813916da146c3a68b5f16ce12b42789007106a0c2c556883d1f5e41dc01f8057097e057c032808f13aa115407f80bb16c2141c3e4838708f91f265b384ad007e015c25f8463120a2424283847d06e60ee41cb839909422d8c1ef843109d216341ea474d8a3600fc04a883b00ad1b4624f83d28d5b0e7c218466d8f2e)) (q (ReplayFast.packedGroup 6 0xd7a96dc61f082d4b169628896a5b33bdc2bb906507253c7678e82e2a5af116428f52d593c2110c5cc52d1a5a2278422c8b9ea5a7115421d89e4a5a3115422989eaa59f3b2439552cd89da11ba965c29b054223c2964c29b066e0d8a963c06502bd4b167a2851ea5871cf43198684a583170c1e6515188c60f7c8a99150a57f0e2423e52bd87be454c32986170c1a3f2292fc6c123693f06257859f142e114c41a925f1f814aee73987231d31101e2038430a5731fbc42452b78d2e1b9a95ac3df0d594ace0398102a487454c7e45151a2a2490a952c3df22a60e7c3fd8fc90c2e0dfc3294fc98a9e0f547e44fab87be3eaa81bc5c31ded37be1ef90369ba3114c9524d4b9a9637440e18dee9d7f1b6475f47498b3e1d22405c80b08e54ac62208b98a55f0e94250520589de481268cc44d1a314ab643a8518a55718d456252a9824a11ca953cfa5090612ec3d946418c821d1a952c43b17714a8e2b78f12a5433e1494fd29306b911e60268478a53b4a5c1ae4a1788a6147a437c86f142e21e2291c52322f941ee2cf907a9b4311f46d08fa4a5373d4c5555299811e1f9a097c12f02394a5e2579296870b132409b8384a52f1f7c3f38a179f1e3d1450b5295863e0842949c7e10f2e05c2948d13b0ce14a3e35e8f3aa51b1a3c79d4d279a4e3c4a805c6bd201519162848644a5173d4c5705289866a4992943cf5317914a1609c8f5aa507187c940c2b504d549fe1cc8433077149f62b7856d1f3d49ee022813ca4f3068c156826a9ff713fc7fd5277893e1264912c5c3244949ae93587589ff70cec30192651ff61caa93acf53166949ce3478480a4e3167c2d28b2ea4df14f4314526d9f723dcc7fa46ab8d560eea935c3d7082d419e25490668ba31a5c2e850178966405a829c35f20a605ca934c0bb06ea21ea933cb0315be0dd45764a17a1be4262090c1210825219e1498295142d14c62988866a4cb13f406081728eaf1f3c08d8756a4c70a4c08152618aae068292fc11f21994976167852703411d5e3ab87d08ebb18e43ae525b86163d82919c2f9222f0c2c7875103a20603621fdc3fb24661c921c2c3851a42440c88b80509dcb0a345524d7d9dca192426f84e11afa10c28f7c5fb09fe02ec22881730f361e7c403888b23dd49668a4821d066101b6219806ca4af12bc5314ff589ee3fd292ac49b09d1494e1c3909ea28f1c0c7b54a6389e2401a4d2c4d5073210ec8a3475d8ce21d7421349a19342111422b8a629343268421e89a48227122408952518c0602f423b8842a49f2184443523b86e648ea2e8c4490ba149363248ec4a4930dd4924524b9f5e20922e8c4f506ea167c2e85219863e4862924c4a909ea11ba7dec6df1f79491e0d182e29f9f15bc1c645d189661742421c4fb066e438a35dc6bb0d52153a2f7c4a91085174623788210b5a17444388fce87d317bc1f45245854e0d8a40ac4391029490e1ea84e8a0f30a4c83c4401a10a1002920d23308013cee25c8f3aa47f12347b643a989820ea2796c36f1e5948f62258104a3f30cdc8fc523b823e46ca91cc2c31c8948de05e8d8c9f170e7c2608f8b23e148d63b687629dcb19247728520a4670dcc347909ea46308846e5522f8aca171a916c295050e2e1a5a7c28d052a2d3a915c6970e5148a64068428a44f167c2248670a44b024c1e952238a7215042e4520f8a66483a910c5410375487e29d85430b9142ae25490aaa43b093c3165087809e421a90dcd27071948660d182eca42f08d46ed52158322065413152138b3e3a52322c6bd0c89484624c82f4a18b068c86245e38bc615bc274871d0c4d3fd62548ff48bc715bc2f18626a41f14f4313520d8e463a82905c059012d481e38292068e731ce419e520984b618b206dc24d01b5481e8e58fb8a40b0f6421a863f090a1d0a901c63f21d9480621a912481b702a406d509d8c9242728ffce051bf608d46d950ff873e3ca269fc5a509ea0dd469f509da06e43fc27383e50b7242728fec60f0a9d47ee30180bd07fd346621a8bb887df3de42d684fb09521a5c23783ef1a3147e630187268c8b19147d24b6786120da41788b6705c50fbe1f787248c8b12ec32251f783220b8a4fbc44713ed41e61a890791f7147d614a86c70c6e0d448d451f388a218e48f9875d1d6147ce31c90eca3e313047be51ef8e5611de26884769dc31b7c1d28ee0a3db12dc18086eca3d732f468086611a1147a68f3843515a9479e219844715e534fe2548d3e9e933d242b2919aa3cb064c17a4e239c4a389c1f88e22a3c70f4c1e791e18ad23c4a8efc059007a026a68cc45f09ea1d62377c8d711b2009a040c6570b3e346203fc07f00020202374c6e9090e1bba8eec6c70c6a1d0c8decfdb21d934fe69f86ee9bcb12a46f2501789f60dd480b50d189ea43428c2c1932309459612291649fcb1b1c7f2505d89fa41727ecc4b71fb110b626f842ca37317948de512f869a44ba3adc4ed0eb5435e86d90d69da7129476944798ae611e289ac585226944fe054913e833b0c245b7418983120672429c03510a53fbe2898feea36712e48d9477f89761dfa7eac71306923f523a4c51708a620dc43086728daf06a48dc46418db61b5c38b86410e913ca62318f28a3b710ec1cc8420a3b313a4216c0af0859475e363901d1ebd475604a883aa3a71c4c28584e8a3a3) (q (ReplayFast.packedGroup 6 0x2e49be816d08aa047c8328be297df2bbc5ff8b411f122fbc6014bff95de2ecc602833917fe27fc0bb8a6f0ffe0bf48114bff9766301419c82a126ce3e246014bef97664e144ff830106162ffc5f180eb1cc210ec5f74bffa0622ecc42d938513fe0c0441e87e9180a0ce41b19277052a2ffa93bc30b24ee0bca9c2c515028603cc0c34fdd86c605fc14989fe80d713047ee86ac80cf01ac0335383912a1d029c0c399087e109a7f3c63f1fcd47ee1ec91faa39f4d146ab501f886a407c8e7537fa52e0d823f5c4a90d2e1b1c3f551db8cba199c6814cbf996a1c8c65f43bb8e1e0eea871c4ff0676438a0a6d14d0c7e20c44068f8f029a476a9bec4f301720a6c9b2537b824a417a9bcc28706c5490634b83769fb73f6c7b6488ba10a1caa3cfc79b0f3e201c445872b0e4e1354920537793761364421537586724d3a954c4f92551053e1808113029d392e40f84d91c954dce816814a8fdb0ce41b1437b816a1d3c3f6837aa5d71adc9755371807a02649b7c01701b14d762818412a15b17149ae4019803242b27d2d0131f494db628484e89b43142c3128da0a6d70d449ac53698112057a9b3c85b05fe40929b2d3190a394d8e26e84a0a58f0d8c08182fb258d444605c9110a40b0d4490253618efa1f9a9afc3df073e104c08383cea6bb131c1e9535b83260bc297fc55525fd36ae38c832c9a974d6c6d581d11a954d6e0cb81dd1a954d663638742a1c30d4431f86c721c14d5e283837d08214d5673e8e0526a709ec6f64feb89ee1a5c7f55075a0ea401a9a8c6d705c90c8635883209f2f3e5c3ff52ed832a0cc2956c9ed052e2f4a937c2931429499605780f0a37746ec48e520d9df6032a849c53324dd420694b835ea03f13bc9564edd8b0e436476e8393097a173a7d0ce591b9607046f64f8da41a3a927c1ce7f0dca39e27b2c6151f193d2e32186ac82bb05742504005800a1ed410b800300163d2a002cef30f9a0012799c02d22fa3ccc7564e898aba09148b04dcf9d12374c2ad8dce9d13158c2ae8e8896bf18fc840873c941b0ce427f80bb25e222243ce880916be05ca505c80d1f1e3db4504c48d0e79279e3638f64914b22944f383411f120c24178903106d20ca4195841b0e360b943608533207e44bc7874a0789fe0cec9764a058432009a4e5c44d0a3926ee19d9264934f1c147c1434f8c3a0d3a453c6c7075922968188f53141a0d4450589bb140a2294453901f269e269c4fa8a09062e272a4fac4af2125272e4dd8a0514163d4c50683511f021a3c45388a5269e269c7d08a0709e21b5426586fd0b8216fc4e589f5051a12b494cd29906bd023e243808ea69f0d449a3c70509e212c49a190071f9620c441986cd0d963e3c7bc87410e561ca431d869f8ab214c434f501fa68e282a4ddc17b1376269c7c48a0906023d4c50686c72062282c19c901ea69b0dfc1ea534b860247d2031c06303754d2623384a09f43281450583511f4226ea9a2d30110613e8619c8705268a3e829a3c33913754d167c78f82a6871b1c1808f84a68339ec6e5822d1c092d5e30d85050e6a1cc45ab84e725d14cfe282861d1b431c4c1a587348c2f185c2a74d219a4236825b2c36b16c9465e292852d232d4cf62c58f0ea67715a41c9533987e20ec41bc525d8f6a3bcc3e6925ca66f176c10b53358c3e105277acef503414cce1e58fd6a6630a8459f532f802e004404d532d84aa467204bc0170022025a995c65d23294ca632d9194825b046c09653278aae067a992d11d22b20f3a7ebc5690b993cb625a8fd6810b13247968027010a0f3a991c309212b0bc417985931e1d0e1604884c90a0e0df47ad8385079e04c479680cf212921a6236868b10d104ae08d812aa64335141d98e6aa3bb10dc8ee531f8c6a4c0298ec4ed09de13cc5724bfb89fa13fc5fd4da9895e36a286ac4fb07b210d42fd90d50a394c6e9819319a25a04028d3c28d234d14ae3d6879322fa14ac16753178aaa0ecc03f915f06f13d96257859f0a2e3d9437350058dca344a397c72f1c7e197c71b472f8cc6198474a46b98a121ae4802872ea62b15442c083b50cca16a2989c2052623056404b530fa0263cea986c0590132123e00880f08913122424783bc947312fc51c530b895e147a980c80d1f1e4c02984c4b706021baa946c11f251948fe7c7880d0c7e48fc39e530783ae4582982c16b15610d3e1a791cca60713bc227851ca0570f6421c8425209a40aa1d6c3510759474622b91d0a56711549595301884e1094246814ca35318fc1a8829323514bfe1d98378a5a303cc9688b9d08ae2f2a8f2c5e51e6d3c7678e82e69f5b047c0a48fac9acf1b5418b91e48d670a846b345bb8d6612f42dd52cd894a4b32868c4a721a1477e08391de8b3712cc2cd46d783221b5a0bac46302e9209e259882688e312cc23845f187c217c2447c497111d4b9e1ef8713235a4b9a97ec5911ea94b9e30d92e7257a1cdc2b99242a5f711548a552f98b6a4bde1d083cca5eb01cc6a652f380ea168c6a752f18e0a1caa977c63914f11a76298869ca5631c143a04dd1a56237445cf52b188a64ac2976c5fd0e554bae25e8fa6a5d315cc20852e78e3a190c92a52e58962298a92ac3df24aa3f4291fc435247d21be257886ea5c316e497052e3851e040a970c5b10a9d3dde2328f76a5bf08bc6fd52dd850e) (ReplayFast.packedGroup 6 0x5f44bf88c312761ffc19c88330f2e3de488a891509b21cac2f98415082202cc283816d024a25b288ad00902fe25fc173898b0882445431c8e9aa1230db41b8935c922b13cc1b68959122a0cd458e817312da02cc4b04ed1a01205dc461895505ce40240bf897f086a238c7688831101a43b43198ec50c7e265a804c021003603c258ec4f316393dbe264836d06de0f341e78095244536c6069862892c30db41b885070825257e4be8697133525767018df7046a36c2486c6971219256e7028e21044e39ea4acc0d326691f2628387c8924b10cc1ec9090921b1ca47bc900891ab0db400a83710042140c761908909720484208861f01ad22ee03a8d4c85cf49fc48682e712be1414442c7131eed0b9e48688f711760b9c492895d12b22354442882d1ede256a46ac2e7124a258419c88d492c325744ac84f7121a3d7c34b895a92bb0db4486909f0d1e258447b88bb05ce249435b88d512ba218c36384b72039258647b88bb05ce2494486830112b725744a6c4c3237d243647b88bb05ce24944ad84b1121a2584818895f14c620d4416894d12b23dbc7c4895c9edf0c043639066929b0b9c492890d12c240c44af88f71176256c2588a6310623e3c382894d12ba2d9e1a89098929b12f48df490d9ff223dc45d895b09620b9c492895f14c620cc7bc87971ede257418088d514de256438c8f770a0e25349bb9149121923de010801b0e0305dc078431b861a46d2173c2e712be0db4857819d0e020b9c4af8179068a2d9a173d1470a9614e438f831b05f623dc4ac86c124820d0417348f7a25a23dc45d512da15e1f2247bc31b0682451c4ae854700420c0c47b8329225e087218dd2cb106a20b418d8959256e1a3c0ce836d22594b2e46a914712ba060442d895aa56f451c4ae818112b612bc37586c724ff3d4c4b0431b91aa451c38f854b08d6490493f812511760d0418d8f1ca4ff451c93f895ca483451c4ae818112b612bc08f9240a4ff06044ad925b895e4902862c5010f910d361a690c4a3fb12fc9ce5147a3820d048a38b67802a009409e8b66a28f0db425e86b7225b42bc7cf510d89ca1282884c4dd21b141ae98c8518a0c318e45df50498c3247f281cc24b109d40b6253859f256d3d8601a80ca8def0b6437b4def814e4424880448f801e123a6c0c39906ea0f6493f90610845201e40383fc972f298c2438f089727412481c4b8f8c3e1a0a5c5c63514152e0e14a939096fb360444b4b77912a204c0364abd86c240b479646a9873210f431a910d20690eee35483ba949b40c41cb49dd8ca2391a350d2a926f61a762af869c862b130c36a85c106290e5e1cb803f0d4206045c543979f122e4c1cb8a4d06023d4c5cb89dd06160d4472e49dd96ee0ccc3508b8b02fe277455e8f8917260e5c526830111e24b2c038914706c62e0c3f1812520d52dde3508b8b02fe27747c48b93072e29341808f53172e1b1c8d48b7d01da432a5b8cec50e324e52350c397149a2af43ff883d0fd214547c48b93207e00fc0c3830101c6432c1998f9706c60d441468b9724b623c2298c5310d410e5e7c48179007e2e4c7b0839702f62e2c0bb89dd1d6a20c47c78459089e11542218b8f16ee2dc45be92b51bde18cc9b58b969ec305e401f830d1ec22e5c765c3511d09209e36c82f2872f05e41cb43bda70e4c0a1cbc03f17060ef41cb43bf81764c0c765816c872f05ec5c5817713ba2af41cb8b7102723d6c76a906516ee0194965844f260644b486743bd807e05ec5c5817713ba2e0c55e84f3072e2dc418f813925963d6c5bb844f01764d921cbc17713ba05ec5c592fb072e23c40bd8b8b02ee277441e8faf08aa20ec032817924c600fa1cbc17b171605dc4ee883520ee20b422a84ad097e118c03a83bd077e0e5c1b986d51726209c347939d827212021dec5990b4a41a45c94397877a0e5c250539b8a0640529ccc13925d54e5e05d84391b0d4e568518330a727200c1ff4a0d8bf6114450653919fe21d029c7c30114dd4e3636391a8a71718dc8474fef824a3fba85fc4c31fbe16fc7c98501217d4e2627c8b1c8d9f127c3678146a497049403990d12496433a9c3cecb20b93af675e8330a70b07e48c852ff814e3aaa826c02f25fd109e0398399087e040c8268426a2a3141c8a853098ace1b0429f85cca51b0a4c93bc63f2055408e2b286750c5118ae2ef86770c553f762b490a08367199437283b503ca16aa03ec58100aa4c5442387ad036500ae0a4802b00f93f1e08a80dc8a57046c2954017802e035a790c1f31f8d30160538f20909f01044274bfd8086240a4d1c9a3017a03044ce49a3934602e45144bef817a22925bccb79017202f45754be385b64a9a5bcc9fd018227025a0c21f01b912263f190771f6a122479649ff93fe40c460249ff93fe2bba537c12519f527fe4ff8be314dd27fe38f835313fe2fbc5fe49ff867205fc4ff9023060213fc19c87970b5a3de47f98bf9228e2d041858fdd1ed20bcc3f18b790d8620b405c9309251a05b28a3c301054201c41b187e3105a3ed47ec814b251a044a5f1c71f0dc20d4c0bd8be317f9408e3f0883310b62ff4811817b14dd408e1808fdc9ed30d1c0d1830b06560b945ffc7031ed12f8e6028bb318062bbc19c8bff10b62d04419879717de29bc0bb831f13fe2f8c5bc8347236a0cac347914697c7))))) (q (q (q (ReplayFast.packedGroup 6 0x181a5b5c76f1de649820c6c18d19951f4666b846d199d1ede2be81e10dca3c7a0c6c21509ca0634199832e8ea7119c2328b6a8a5f07ac8c942cb839632620c6c52f031a0b2c3a98ca305a209b4652475384da321a165c52f044a02940cb80330ea6046c1658c74831b14bc11280a5031a1edc63a8c8f0062046c3a947b7831a089405282cb0062046c3a9875504e232723aac591222d1d4e8cb925d042d0b2e11280a518ee31b416a8033190615840d082cb0f410636297818d18ea0b4463b418d832e14bc11280a50062046c3e7826f031a0b4466c418d84e2063466a45d398860b44622452f844a029417d8cef05961e8499c917f0062046c3e7818d831a1f443a987b7266e085c2e9852f04da1d540298cab08ce11940c985910376153c0d482e90ada326a8bfc225014a33bc16587a12672119c2328c7718da064416e917f0ea61edc99b821718fe174c136857118de16442a7517fa2fe320a165c2cd0f26085c29682ca99df09c41378ceea67300cc0e98198a66b329465482dd190d328e1368ca2a6371c8c622531981e6016404d5311859a4cda100c04104024c4298bd2b90b514c4e1f590868e731ce43e75307821a482a973c65705894b6602192a2a597155c0e285810b514afe1d5809c96d3161423384650aca2da2656c5df0c9d0486271846309ba04841c74c89995a326c1188c88995b090c1148cac9d771254274445b86f23aec22d52a987620fcc4e485c313e54a8611b823f19353dd619c8f74a50749645d9527f8a6614d43264be188aa11645f04fe9894e3fa2746d27f1afe3a2c1fb8e8c8857126c21584e8a4ff49fc74c83f31b1949fe1f883f91b0d49664ff8c029a93112c6a4524986c23d8c3a04f5597460dd45e34d979b2e34c40a48dfe9e8719347aa8f42a483139419751fb893a0bd28f9c5831e6514962928216a3d3140c2829156a38b00a407b807a9e5f1b6479751c3875e241212ec25d0585437627884af21ba423a7c8cf91211d46fe34b9248915b22b449b8297114522b614a829311594526017931697ff142c5ff5147852e47ca482c03b12090dde2528376917b13ec45e497f89fe25fa898c4ab26f5441e2ad9338a1d704649895023846e4c1a791c2551e4540762ef9022a01312ac9544f4b87ca3d2a5fdc4f317f534a6694814e885b138c2164fe584b2470a1f4c261226102c605883e88b77141c2dd4f77a38a053a6e0c293051200fa6d8cf0f0a7a3cda0dcd35b037100361b5800c97ff471c973480b8952202a36bc30b0dad285e02792d8934f14548f4499b81a64a0a4c0c4ad142d25f628290ea92c707e48c94953889e4c6a4a5c03d0a3524162b18905031125260248f1b081a441c48149458aba3ab248ac507257d243e6a081c31b8123e60d382e891ef15748b448bd887247ea44dce371b0e08fc74c48259b0e3a641228dd490230d444d347d385360cd41af429985324d9a3afd1b5043912061a09146884b3a5474c86591d350e562a385391b610b9e42287d30595053e818889b072a237447b88bd122a260417389630d2e04947f988250b5a1d7c438814f084a24c2211c34706550b9e44d83951302237448a88f7117a12dc173900902fa24c418083390902108c347901d22922612240c8bd0602237408f9149130a1b1c1a892a088470ce427f836d0902120c25d8507128a254c1cc843307b2108c40788110f2e3de44168fb526ee41b44878f6911f1226e010801b1135231e34b8fe4913705fc07848859022224c3544395884a0e52380c63f26011096010801b02fa03c21bbc12506ed0e764188f8f0d8e4ada1cac91505ce008400d8f53073a0e544a187011172143446687ff10623e3c31f9258872b3d4c48a839d0a1a0b9c2a38541072a266c477833910b620f43f488f7118e0c043f6835d084a12ec4a58655087609dc74d442591de216c286899b0672231c18088331ef213c45ff895707b210d42124395873a008400d839509761c041b6836f248214540c34395873a143448a839512be2522286c50911090e56173839512290e7648a889b073a152c3708539110a1b047a9897d125a24fc34b850c92fb245436382e712fa4b2c474497d922a257e1a889f491370e747bb8703122a22147a989431336257c8df88ee8a1b0b9c2a3854111350e762758f530a2a245437082e7002a151c2a580250042150429c801b20621b0428683eb073a49fc98c88e912fa1bba98cc6c72597216c4188f8f256f18fc1a88742a4ff0b9c48a8f5309d640c428a850d07d60e742a586e10a721b042a38541125a24fc4bec6971137195431f8ea8873b250c44d897d1336257c477927f073a05dc459527f928625f44cd88ef271e231a92cc6c7211e1d0c1a8893e884b20f43f48831101a0ce47cb87ed04ee1092920c10d079d46fe19c8f6aa2b718fc84751498e32151c0109258a28f0c2478e501d8d8e40744314feb86a23faa6d8d07f1b62424248acf8912293db621a84ef090e123428c88751ed9121627783d9090a282c39e8831090e1462896c29320551d6e0bc88cc8e0f4d1428e439d894a0ce4221851d10663de42d68831101a11bc3ad87290e4e00e426a87090e0e156c8ad8423073a2d925ffc36d0a0e3e7c5ff8f76a22b1c840b84ed1824a368a4bfc33925e124561b6837108ca402476891d31326238c27f817f02ee) (ReplayFast.packedGroup 6 0x118c6708ce319be476c2ea857d0aa2169c424882f0c0a181c9898cda832f126c24e81a8825b046c03c833f031a32bc24d849d032e04b40d4c21f08ca1582096c197023601e40e5833f031a32bc14288f104aa04b46708c7f23d6174a096c18d195e072c0cb88f104aa137408d8079067e0a1427291db025a0b6439b81a90a5633942e9c16b0b2f1a04552452b8dc2118c33f8b488353320463e8c7718e6320c0c7868b0e46240478b412d8396065c47881ad031a32bc12a86e1023601e4233846303521b040968c7d19061b9463a412d8dc2118c23386c1025a05ac5508aa90d2e30f466c8cd683531374272811b031a32bc0e5819711e2095439a4197823614ac2b081a3032e0e5c26e84e50e69065e185811b0a5606a4370807908ce118c38f86c1025a40140cb45618476094611f8ce0825b337c66686e519c9046e03c818d195e094416e82d1025a046c8f28197832e340208dc12d092a01e416e849d05a21bf40c68caf04a2072c19f84630936046c77b8b4b0ac211962b88465035e21042cb456198fe342c2368cf2823704b416882dd00f20cfc2958d0118fe34246648d0b19a6046c2a987b71886211a295c079031a32bc19f849b0597360c23241979a161b94669412d8166138c23184dd0be64ce411f85f3092a01e416e849d05a21bf40c68caf04a20ccc0e5833f0166138c26e8419025a065c1fc856119ea33c46628cf7199e17542be8551031e1a2c37289131051065e4788495093a1bf40cb846316e62dd43e882cb1a1e341467b865d0afa42d41d98c5303d609d499a42cb8dca1f62096c0b309ba138c20c8495093a1bf463e9197190631d43728b7480f3072c0c68caf059601e412882dd05a24674096823f11e207b48fd412d892a057c05987a508c631fc6278cf31992342c669803108da05240968a3d0f0207b42958ca68ac30fe432e8cf480f333a403c80b305961e94371919d043e080c02080b309ba0b2c27187a50832072c19f856102d6320463f8c790ab6181401a88551df20de41d59319021a272203cc0b305961e940e5833f00f202cc16587a50ba61b8e67c83f91a19174e11d80b309ba0b2c27187a50832072c19f856102d6320413a8c6f0b0707b499e4561953a068c558407999c2311463b8ce319b608fc07a80290ab60fe4302885510ae3be43b2877110a6031c0668007024a01e2165c18d195e074e12a91e483970cfc0c68caf093612740e986e30392072c165846504aa165c8ce8c5485971b8c0df8ca08397158437181c9037e071c19f82850166138c23184dd039631b41658c8f193a30fc64d914f083232542ad83f90c0a215477c87cb193e0b5413593051921072e37181c7067e072c13a8cd48397072c2b086e3067e0b6405984dd09c61e9420c84e506661cdc686818b0ba6320463c8c731906160c2ea836b0ab6181434587d68ba705ac2e982751a1d174e0c587230ab2239c57683f919ea33142c1865d0baa1a2c78a41cb8dc6072c0e481c703160cfc0c68caf0166174c39c8c77199a338467182d90baa160c3d28cc319ca336c345855908da0dac41587f510a51ce612882d1233a33422b0c6e3038e08ec11f8561254233841688cd28ac308ec10f86e3039206fc0e381bd031a32bc2318739194631b41658c8f187e445c16a8c8d193e453c2b285e50166138c26e8c950ac221a438f84130c5d1ce689985d28dc7074c65546058cba17541fc860683a706f499e81d28ac30fcc64b41d3837a063465781d3043e36c20e9c6050e721d4c018833f1882074c0eb8cd105aa331c2b086e31a09310e3c991a09883327413b8c928e7318143a991171882162c621816b0e71310e64881d719bd1ce66218c8d0e72324a621c1d7198e33b439cc3570e71310630281bd067e464c6208c4304ee3272621c1d504ee3142620cc9303aa311a302c605037a3c3a61ecd0116d31c8c68247a589c6118c26e933888cb065423384650bca15c42a746058ea606f419f818d195e118c2bd858b0f4a077c0f18cd11a060b641688cc71a0a337c0c7868b047605ac30282551dee2ad43ecc46d19e1181666f8d0509ca137439b8d010cba175439185590c0a239c3eb47a58b161d4c0de833f031a32bc27284dd0f4a314462681e10ba6310c199823b02d60b646208c53031e1a2c3ec8255189e1cdc39188e71e2d1f662318ef7156a11b462447a5837a06346578533008206bc2328469032a016c5024753831a32bc0ca846508d21e943a9858b18fa078c61e804100b641123a9c7a5037a14bc61e81e30ea51e960de8c6d03ae1d4e99e8c7c867f32140c68caf067e428c1a38ce8867f05ac92e818d195e065414290a301660d1c1358b69043e1d4c65582cb0f4a1c7c19f87d91de645b465042cb837e0b2a3d2d34524ba328c0c68caf2146087c14280b3068e09ac0ca8b690ea632ac65081bf03321e9426e849503321eac3ee935d07d6483c32b86471a0e148467f91e725954d763d48771052603329a2c18d195e065414290a324ba02cc1a3934504d51d4e2c887550ea60bb29a2c75305d54ce620b9086a4bb45fc16884e50655465e63f83f918f145fe24e82f2a22f08dc11d8c90a00b1c8c6894cef868e00fa66cc49505f6127437e81e1200a2a9a2b0d261034215846824ca3806600c46364c9988c6126c24a92a31f9e010c1e94c878aa2)) (q (ReplayFast.packedGroup 6 0x12bc31b8f91200d020e7c4903112e20c3458d84f305e605dc17886df114a3c3c1498ae510b620cc3cb8f79010630a419c8f69170a02e49be816d08aa047c8328be681070d44714908103e6020a572cc27157a30924b8d03109e62f145e384af200e20c47c78b1b061a2f2451e900d1e9a423a041c12f06660cd419c897112ea0e5c30f81a3055e084c13280830112281255ec35106721f9a14cc335053123662b585750df9235e19a92dc90df44dc8638cc8890305e41a6c343090228b41a68ac71f122c04534830109624d2c1a88aff252e21bc4fa835d16da2c0c199868f0a16186c760434d82fa235c46c90af06120d0481f82f106520cac991834d036a06dc1ea9351218e44042b9865294d33d4c58244818912120428a8f8920621ffc4188f8f030e03ac7a98a3d14cb1ffc41e87e910663de42798a651852309c19c83010fda0a1c1468b851ed22d32532c7ff10623e3c1a88e51031e254436389f5256e30224a8cc2512d6254251ecbc7178a2ed48ad8bc892a30ce49a3494f8c7e1104980448189e614542448a5720622a0419c818701d629c4240870506a218fc9c8874113ea3e04146889714fe1a3c51e8f451e7245345324489a07e44bc99144819ea62a0a1dcd11109b2281a1b2c0b902d90d0e1a18ba91ea62fe45348bf120623e245fb895f17e90d0e1a1830907710d0e0be88a515ca0d941a180dd16e602e41448d6a877305f48188951129e3e2417986d9090240fc19482191d560d368bf819d05e20cac7ab8f0f07aa4d442b6834c86f70a543f64123867249143f2877b0fc63ed4153807309123cb40a581050772167409f814102460dea534d03117ee2ce45f98181175205ec5348ae502fe22941538abd0a42130c2608bf517be0c042cf845709112af60c08ba902f629a48188bf715ca2af46838bf896732ce40bd8a6920622fdc572818117522af45fc8bed17be3f7c683c4e11ea12fb60bd8a6920622fdc572818117522af45fc8d7d17da03cc1d58073087e4c346a64b3982fe229255ecabd114a341c075863f17d92af6382833906a20a4c5a5939106be2fd431986370c7e1f7c5f98bed1f1e0c540358f0916722f7c24882fd1579342605c80fc9a0f341c0bf8bf09a0f2b94382817714d21ffc4188f8f1a0b0d443a04843917a4214421448980e612243f64d039a0634146e382471ab1341612182451ae5340e6c48dd7048239d21fdc6350e0a13ec2fd83d91416200c43f83fa982b18dc31c8c148857140c800406180c2126c274842b24c933d6223914a99e735146e581dd1cf133466bb8e7b04663812665d31d200d257625890748ffb25743fe822919951ff66688dc48c2b185430d91551f6601343fe890299e325241e84ced80aa16048794ce39a6608a46964cd9992a388496f8d6a992b3254702823b1ac533566fd8de704f238a2668c95d044636da665ce030442386a664d1ff199248c47104cc9a1a6088c6de4cc786de0dc4218814e998b17ac32a4cc3863a4102655d0c9035d328e387854e89eb13d47f44c9f8d061614343470f8a121c3c3538732868b0d148e44c9d803e469264bcc31162e309c1bb8a94992b08941118d769927139c8a98710991f15ac2b88686991b118c9b64c8196de3e9a63ec3df22a531e65b7815e846f088411b8d6298df31bc6de4c758bbe19d479f4c73a1b21732637cdfb045635aa636cd5b1b7a08946d94c55a1f63532628c0492675313618c8212989314cc8534c478ad61722622c071144d0a0e10a82829887194493f8f8a8a8b18e4815453f8a7e1512620cc41139a11344e44c4188b2113c59e4c3f8a0e12f47cf47af8ab21eba320c7190c811ce622885fb0e7130f641a882d106616b425692cd07661b9a5cbc83326052dd627b870506021b1c34b8ffd20cd1f9e1af87df0fce3e3c7a28b9696970a4c5a4c35112273fc47dc490189fe114405d85fb0e724172473c59f08ae19c2445c31f26d119b627f866c896b3b3c86843b9896a41dc7da8ecd077121de32c919490db156c01a837890d3196485a4853815a03c2423c67907a521062ab81dd1d5920fe02a81c300f520ae299919a905336346c386651b151f6608591008faf06548d547d18a0e40023e7c4bd09411ede283881c8f4b15ac0ff85ca8f0315ac0ff85c88ea707b48b7473989ae136444583fe8d1745646a24605a1ae436c25284ab150d174e2298fad1f81165e30f80d3082d15862e78e7885ef06dc17b452b9eae0be2232c4f310d90cfe0bd8c1885970f7c43b881c811f0d747c2808f0fcd072e2ae8ef50c0d06a62ae9163107d065e186815e831b12748c4412d81ea033203cc1cb00f2328c096818d03321e843c98c850f9e332a0c6c079194104b603c818d195e4a8408dc21f23c901e60c68caf0236065c0d1807923ca158203cc197034604b408d807903960cfc0c68caf059647940d442cb832e01e419f818d195e126c1658079067e0a1423291db23d511960cb81a3025a01e40e5833f08ca14ac142867f1571119603c8d06832f04b408d807903960cfc0c68caf032e23c412a81a908ca31f4680816b23b6165a232c33f039601e408d812d031a32bc0cb88f104aa06a423285970a5705ac6408c7f0a5615f42a8860521663c7a2cbc2850b2d14ae2318c8118fe31e42be90870f0e0fac1d590b488cb0a1433391ea8353) (ReplayFast.packedGroup 6 0x2e0a0e5c03b03951f4e25392688f7b188c8b94779866a0ce4526470b852a49ba36dc5f7004d1a7e1498177141d0d6673383591cb11a46149828d139d1886149828713b517de09a888a8a6334542988ec48aff140c40e455381d614c636d8eda891732547104429868e36aa211c03d265e036209ecf7b14c5008e0098023032204f41744173876a33b20b2c44d0cdd054638f933f1499019e0b981510912048c0338a7f02ca30643ff8831101a306404184891d8a061c075863321de301a0b9c1510912048c0338a7f02ca30644b48c2706a240c44a8416582ca309c6be8d151d8a05cc603416586a20594612817f267e41c44528b811b822f9405c87d300e614fa0b2c35112d225ac19c84ff0e0a05fc452829306be4e443ef87e10c7618f47c78f790e7e218c97886cb0d3d0546033812302a2059453d808310b620c4406842315063b14319864921de29c2211c35113ea40c4540416582ca2a0c38c8d7d0e8e3b145388173893205fc3198ec3114a44b41a1416586a20594540817f267e2294523833501721f4c3ef87e11f1e1e5c84c84d909a205ca0b2c33912f505467a990310246019c0a88489030e048c033815102ca306c61480830d8e48140758c0882cb0c0419c80eb2042299460e41519ea640c4180817f114a0a4c0a8834308460d4461487ed02ca1f82211c293096e0c041b087df0fc21f8c7c7882d02ca30a44b789731dce4d6484c8b6d0aa618ec31e870b0a6105967bc80bb09fa0a4c19c8b4b13762e147b48621169905460bf88a505260c0428188d508460d444bc8c29067213fc3f687e10fca1e5c7bc877b02a213fc26c870322220592211c17f114a0a4c18083610fbe3e3c2118c290d8e46a49ac8c090c6629f2211c30105260d843f2877b0fc23de4281833909fe2d2c4bc842302a31cac0a885f31816207495280b317ce01cc07e442389fe0ce426c87030c2e05962118b8482a31f943bd824917ce144427f83390fc23de428184b706021cac2f9815100ca01c45a6830b201a43a20a8c7e50ef61f8c7da87e102a2052c07e848b01660594935424980e610fc08140679ea6122452b806717821ffc4188f8f2062122451e80eb030d019e2448a57206212245e48bc502462f1c0bf88a5141a1de45cd8067068625dc05d870506760a244dd90e30c062244443908f0f7a09f4124406789822f245e28bc70e0a1b1c4958927125a24a428192a5176a28f431f8891112622543cb8f79105a204c3bd8067007e0d1c30f832b167213942088fbd2699019e27f84b7043e0cec88880b912ca1cac394816d09ae05840b185590bee1a440a4842900ce15fc3764779978a2f245e3817f114a01cc4b38a3d211e18cc53e834301fe1ddc3bc89bb105a3ed401f906d068e2cac59c830b100129f61ef8fd122a6127c919900c941b12240918bc5178e22947dc889112ce2e6c8448343137625de01f834712e33fdc7ef43138c7e10e41894967912a1dec4498fb5105a2f14496892900e603fc83683431656140c18582f30db21b7c3068965068e46d459c92e90d81259601f8dc11a11188617e807106c614fe9b080fc862746f48474123824605ec1898c1f09122f0c0918c1710b620c47c78b1b18460d447dc903118410c4e091817b062630642798489178a020c226851d107a3ebc09181771d722292189c12302f618844b288a5054e0c4c4a98082862718844b2812309120c4c5a382ff23ea2dca189c8a5054e0c4c7a98c1d0c6e0d447438e290a7e49fc161903124bd25960bb81228c43048c0bd848902462f04041844d095e448c41e8faf02ee18844524123a062048a2a2c2970a890dee21b90ec82471224091897106f62a046108c251ea64d2c614437b82461454302848901060fac4b88ccb10663de41bd8c1f0bf625fc7a98c2686f7048c244897106720dec53e896512ce3d4c9a78c2286f7020c28a860507d6332c419883d0fd23de42fd897f1ea62a0c180837a92e313cc4b841238912048c4bb8bf9184a307c53f8c1902fe229450682a7068642245f2807308ae040c3ba8d079f1e20425fcc489024625dc5fc8a81269630825fcc489024625dc19c870517f229f41a8934297f30ce49a58a7b12f705fc5a588a492ef295c5e28bc3178e2f043828637206a22543bd886102fe229414b91d11d622e6c84483429203115c442907717f1048e6838d2d114a3d4c5418c1d184630a44bb897b184e0c0415383390fda1f843cb8901068642245f38457024534b67a9817f1839343e1a392469a0f12249434c518b423f6424891ec97f312dc0398fc297ef17cc7d84bf58c6e19ba5f9d11904c92fc664f865497db18642dc868697bf003c9b749538176254a5d4c9f504ee423a59cc4e7065526ee7bc879713761364871434d993e1a0c59c83df069906760ce8ec296e73d4c60e4b498cbe387259cc6870822314420b472d940e493c3964ae59ef2281a3aec59f07320a5c3ae4a6989e6430230bc0b90536414a240c4e109ce104a1a6c3e10ca9020e1a6808302f22b1c7c48b0114d20d444fa90311605020e1a683430902020a306c60d0c2d020e27980831f1240c47a9897109e605dc4528293061a0bc457282f322fe2dbc7ab885b0d863c3c41888331f1e3de459c8459075a4df46148b8506723da259ccc2118460ce45a449719ea62f0c5e28bc71792))) (q (q (ReplayFast.packedGroup 6 0x2a1c2798a9306721c147c087e70e7e023a29fc353030e039c07180eb02221d5c81887ff107a1fa44198f7910623e3c7a982171f12019c305814f1f121f942f987ed18760ce429f47ed8be63e244bf8c110c7e4adc1a88e870d863ba417c453f932a30ec80987270a7e04743478b5b004e0c2c47c47e5993e1a0c32a85eb0e3a0cc23abcf89103a3e241a98f531862061c19c8a7e8c17182c7c48217024605dc38586b9897e050c2318139061a0bc40af8f570a5e464c0f88d991b7a384c01b87568c170d4c30581868d5f0a5431b89dc8c17085c7c481231faa3d4c30586af1f122a545498a8d052a2af2357cf89042e03ac08886af186e261c4c4937518691abe35782951fc11abe6098615852a18e44ee460b9f1230ac0758111052a303431c8f5313b90d3e357834e8b5f0f5475e854e869f12f42d785090c163efc30a87130d710c86190830f069d1eee1a88f7e8803180c0608ffb21c6135c20047af826e245239cc347149d19b619c866c8d9b48ec0b646cb897a1adc7d2469f86a225ba1ded303077e0ef434f8833023e13641b98f7924e61ca234fc0bb26060ef441984d7100a3aca34ec6d31f660f547b3451d886a1474877469b81761ce48f7435da53e3e141ae8491090e40ba34ac63f16ee457231ec63f1eda481231dc6d5061e1bf22eec46324fa3c3228ec8750a3914fe17e8eee82cb17ec0b245119e1618a2253c4a70866360210bc5dd02f6085a164c50325b50a0e0b480fc842f40c434e821706721de419a83330a223e24549898f13260494255835105260cac1948b391fee1c7414182c918024a3405d8c11248618ec5ac82fd00e214fc1b0463b8c3208643af82af0ae6388a164c65707d6187c96d84110166093412983731c22389c6da887b0aba0584164860885070cac3818351186a0a0c31b87c12705085e818821685cf112c92542178d3a14447c4869f042e2a4c092835105260d7c3f08797125605b41a380b301762ce47fb92db1801085e34e85111f1213e438282e7117e23041a8829327220d7c319863f0c7618f43ef87e114ea1efc7c787971ef229f478492f10e5229ac36186cb0ab241744dd82f9108a058c0d887bb042e0a02173c5110e0a1a740798f89024a21f4347869b0d2a22043f686cd068e0ca410d82190ebe23f447d83512722393431d863d05cd1b36092869d10fa1a5428887050cae3e2427c835127220d7c31d863d0fc21e5c2d68f7902da44c497880bb01720dac48887ae8d3f14447c4869f15260494366469f8a223e24382869f0fca2a3234fcf890d3a03cc385835310fa1a3c34f83470652388410d8219058a1d7e185875e8d3f14447c4869d01e61c2c1a982c31fc11a767c4869d0d3e0ce48188a1a8d3b1a740bd85dc8e7f0bec347828d050e29048da8a4a8d3b17747c4869d02fe26a234ec73f0d3e3e2428883510956049427c903114361c14239868f11020d7c9c887e10c6618fc3cb85ad1ef2280c0b6913125e229f434e48818d2218843cdc30b23691cfe2888f890d3e26a44458a148d9b221c61a46a18d862202288cf891ea6299435044618a221182350cf891ea61774350817b15291a867c48f530d3e287414984f9024a40c461d87ed10fa2d6c347830b236a40345b78b95017205b43cc879b103e1dec898810101fa0dcc1d88065079e2fa234fc17f0bb91a761fc89fc8a17142c92a45dd9506291c34f83391f120d4475a88330b5a20c47c784a50666144c27c845f206226344c8832b0d3a1c0c3ac873f0e82177436186cd0d960bcc350830d15250a0e1a89031186a0ca414a863705052a0e34f83391f1220724b2c96505c92a0619482f116de45fc10d8f57230920768188c2e8d3f40c45408f8906a61a7c5238eb5106616b425284f9030e0c3417982f10dbe3c3c4b3862110392a0634f8a471d6a20cc3cb8f8902ee03ac54084d90e0a2c745494a819d6a20c47c784a51f1213e41a892991cce4574143834716f51a7e7c48a81148e0d4c8188c2f030e0c3417986c30d3e0d447f88f089503291c7c48a7f82220d447148e67050e0d1c5c44a7b850e273a523cf891ea6291c532c33914c9291e8188f531f1230c41a98eb5107a3ebc41985ad0f2e129427c8a47143a061c1868a7b172a259c84a4a7b81720a6c0b68b6f14e3047c858815e948f3d4c7c48c3b02ee30c475a88331ef216b43cb84f908d62a5464b8125226244540b683730e5602cc2f983f9148d29968188c3a948f10546014a45826a06ac1714a3d8c3e0ad44cd89590d0216fc3c3434f8d620d3c1a48f651725259e1a38966941b0abc33f469d9d6a20c47c784f909b2059c3a0873f0c7618f4365869c93b70d447ce49cf9fe24ada4bdc293050e277a4bcc44b00ea433a25ac4b502d925de2df84c71de125ce059841492df0a4c3f3496b866a0ce41cb445b8c7e116a082c16b0209007693d8045003a0362249c7bd082a105c1bf849292d3139458f42cb8a060b2a1d2c05f03760e942c88fd092cf068c8da8965948a0b8a031c4a11eae018a4a8c1710e7921f627c887c92571de41b28a4c924f3e3c0a2487d90fa392c80447ed85fa01c49b987ec90e71b5418b82f28d3b3ad441985ad094a21cc34e905e91ab0d4c0c3488b824a221e14a83510fca4a4c1af4473a07a11ca431c63706a21c145c1481d86a24a623f2c63706a2) (ReplayFast.packedGroup 6 0x106414c460d861a04bc1a38b6f0eba0bc220cc08f05260b7e1a387388533023c4b58b4b072d02be0d3866d05be05dc47c883d1f5e20cc7bc8797066a087c1a98299015e0b0c18f8b1b206225ec5b786b9143e286450388450e06479419840af9ea602ba0dbc33526f102be14c831f025e23e441e8faf10663de43cb808f09e60cd410f897b26b640c417882f316de06dc0da86d90bee146c35c8a1f116626ec01389ff015e02b4306833109c21c0c1ea841924560e1c45246b9817229c40b642999ea623e441e87e9011e0a6419a821f13a625ec9be8363089e110c22a82fb13fe2d1459b82f107be45bc35642df9ea60b7a0bac0dd0a0e05d216fc66d034e1de40bb831f001a0a1c19a821f011e284c05c86b9183a40c41788b6f186617dc34b851b1aee35ac6c881f105be065a35cc46b0d711de60bb808f001a2d4c17f8287043e0d4c15f830d1c2d19b63bc81a71ea61e2c336478f8a0e048a336c17711f220cc04784f3095e277c818830d0cda42523c5c17711f220f47d787e910663de404784f3095e40c4097830d16de45fc178935b1eae017c78785f70cda25ec48c839712d6009c07680ad16fe0cc42218703258e48ac09c8b848cdb0c342d6879b1a1e259c347811f027219b4614477b8a0e28e23bcc1a7001a3d4c097830d171a260c4c28b6f05e60bc41a386df1e1e1d7602f83290bee2812394c2931c5118561a888d68aa71c1450341a7811e069c3638729001a03ac2a983350eba29cc1a88a7a8aa7154c006875d1491069e30a81a7053a1ca408880eb1ea6195c97789dc834f00342a98615066a1de404782990e52042407380e301d604440a78b71118a2a445218287220a388463782db034e42923bccb71151518562a98a4f16e2154e39486150aa61abe32b873b01d6044435746158aa6185439480eb0ebb23e44188f8f011e1b1c1a892b713ea40c453b4615811e154c363800d150a0d4439480eb14e64adc44c87e9164228fc3cd81a3068e40c4347899b15122fec7ba4553801a0d4c3ae86570c2a10a668a8ec50852154c0c346158eba195c39480eb0222185453c475da0621d723bbc28d131d1d763ae83391ea62a5a3aecf53068e1ca4006808f15222a5c54582b509fe216c19580eb10661c0c5fb87e48e53003446a435d8b3e27f2141ce8b07ba361a0c1c4f90506023a006d03102f605fc0c1872910ce41647c48067001a0d74199875c86bb0d4404786c706ba2a3c1d6c3ad1ec61eea394c1830e521de419990591f12019c27c808f001a1b1c3bb89ab024a0c04855868f0e721e6c14689d08eef0a4c006875d811e1ce61a88329065608543819099112a22643e087e905020d840d882fb05e11ca6006835120b23e24033835d0e5226aa1aec08f024a0c041ae4729801a0d4482c8f8900ce023c363829313b6273c3ef87e11f1e1e5c84c935902e21364319812520ba29dc53e8a6c8307003439c81830e511ce6006833920b2023c5a58feb11491ca619c808f20b23e247f58066801b0034394817f14051ca67a98a15125605ec006817f13591a8603281968d3311143ae4283824a0c0434c400d9ea600340bd877906720ccc50a84f9011e2a5c09283011fee2ce414986990d1e1e6c5ae909b00e21e2c3c787970b5a1dec48a828301fa0dcc80180b3082627fa34ccf71092242aa006c17b142a1a643508999152e30e4153800c8d4313e4047892b15221a6c4ff908914ce24ac047869709f21ca43f08871248a1a848164699942a1ce44cc8a97052600360478301024a13e4254905706c6124409f81410fc21f8c85587970b5a3ed482a869902da24540a583b300191ce627c808f09521a5c49587290fc221c43bb8a1b05260d8c17d82ff201a0bcc52186c30e721b9a50dc08f016602e405d8a4f13fe0d1c59c82c88e73040407e83b500ca43a453347298f2e3de439484d90e06444439c832a942b41647c4817b00cd280e7a98a1e93fb18d4338885d101a3e3c35449a986a235ea242c43509091c2e38592ac932b070c7994991819e3c0243bc55110ed263e9b3808e931b074498a49899646023a4c3c71906612106016884090db0fe4436497f8e361a324a5c107129525be7c390be92574e3c047491589f244c2488c02f220d23f62ab902291f7122456347af897e1eba47cc85b011d1e7e27d879e918314cc76e46cf8da61b3a45fc0651a9521a62be88689117140425c826b04ca02a488148878dbe051a440cf5b05be3e8a43dc7972221207628084b908c6207429586ab8e361aaa0a3c49f0db2051a295c5af0dbe14aa43ac301271921164bd89df0bfa391240ed35b05aa443a3f6c6bf0706427a39fc6bf24a50cfe31f8b77256d0b5616982d51e75085e098811c811f3e2439f8217011e145419f806689ab18fc1a8829313b6273c9c887df091a1354914475789723b0a39fd059011d1a4631f9380810b186c04293568c431b7c957460b888618fc383453f8c7e1472042c3e31eb60df40988084811f023c7c482170a7e12fc09c81770c160d1c18686b905e20b8c0af81eb0d21182e7c48177042e188435c453f8a7e182c0478f89042e020c0bb88a5260620f43f489db067240c4612460b811e3e240bb8a0f05263e2404782170d72306229fc08f1f12085c0bb853f184e287414986b88a7f2c6c047d0311f123d4c29f8a9506a2)) (q (ReplayFast.packedGroup 6 0x45647028e7b043e35dc13480a5266e1ed477c886d1cd6108e82c9086868b26644b587b91aee108c6a289f91cf60b1488583448f73381473d821f0166029413493370f661ee4735877107f23d824ccce7b043e092c1268dcb1aee26644eb89df1cd6450c7398e7907ee199457449df875600cc2ae890710d926661268d7712d60b1473d89df13ad0d160c28345133217ec4e18aa900ea2b7a4fcc9b7153a01d456949df830a02724b5c21f12d6093c12f825b1aee372c4ef910b1fbd277e70281bd13be39ac82c8fce93bf00cc05281890f521dc406583f31ce5262682c878b1ce525ae4b58989034626b46a28e051cf606f410f8dcb04d223dc3d082cd266e028406c800f00920ea43ec498992d639ec0de824b049a372c6bb8e890f561f744c489d79a8a39cc4eac3f7131d26261d5820903e239e46f68e730cca4b2a4b5ce7b12d626244ea850112d6372c0de824d1aee3a243d487f513ae351445989bf13b703dc73949d78412422c73c8e6b10da0ebc73949899cf625ac4c489d492d709643d98d771cd625ac1fc8ad293ab26b46a28e051cf606f410f8dcb04d223dc3d087a9059a1fd499b80a113a7036402489cf9cd6244473949ad83fa456413449898556092c1268dcb1aee40544c449ab84fe399a4c4c1bd1d121eac3ee855d131235144598999937e2b6c0398a30916739cc459898f81ee26da4c4c1bd040a08240f88e591cf237b42c08985159628c418085a6930b199473949839ce625ee1f88e6a92d707f40ff88d492bb1c14421492b9ce635dc3c5c3f707e61e2a48ccb4f165a0a445e54917893e018c6f64913944e01d4510490d8d6a3c4a47cc2751bd9235e9558ad091ab4c8473c48c5852e0a544d948b388a211244da48718c6e21c2458c1bd040e08140fd81ef1cf235146e58ded0aae45a487b92ca915709c470248a9933e294403a8a3a8d1703e407d868a90e32c4c31c8afa908b08ac6bb480fa30637b23f2cab715ce26f406e80bd1aed185e8438e6b07f2185c73d47c1959a1a5c47d479f8c5a1e7a3ddc3091cb11e7e3ac8e7a8f1739ec7e78e6a8ef313ec978468b8d1635da3bbc63713891d7631b8a368eb31ce455c8ae90c062c4239cc739149a17fc57647398bfa2752349ce591b963e840ec91831a89185e8a085711c0a455c30ac2711cf9183616e8be28a271b1c382890c8a17003427e84ff17610d7614f835c88430f6431a84370841120e52b869714b910862898759101e224450484208853087c161441f883e17f42ff8bb0883f2f543018bac8833003405c80c113c50fee301879e86f743c4109436b8c6a0dea1afc339138e01dc4f0433980e601c459242f78c6e18fc5dc42cf87be4d5a0dbc3671cb1063e31f8a0a83070e7c9928d8682c710dc1fd4147828e43fa0a0c4ff1ebd04fe05d8b26801b00340a040af8dbe0bda047c83d0fd24de2006c00d11f220f43f480af011e0c040db400d9ea623e441e87e9027e02bc0478301028600347c48353206225ac1cb81871f2e0d8c3bb892b204219b407180e702220434137829511e2019c48b8b91220a404c1858d9682833d4c09f80af011e0c040a1800d06a640c44b581870212038c08890cb0282058c8d3922d061644146b782251bfd058e6b58e1705a231bc6de8f05048a39120a0cb8d20420e5a09fd0310a1604fc0a0800d06a623e44188f8f011e13cc28780af028610a41a3832b030e1c0c08880eb021219440b1818306ae42647438c151871060e6b58cc113ba38dc0b48c1509b6107c60741638ca223e441e87e9011e02bc1808f9706c609dc73e4141811e142c057833902863e244958067001a0d4c1a38ff706560ca488781870e06086433680e71ed6404c347811d09060bac0278026827f3d4c09f83330a1600341a988f9106a20b44188f8f011e02bc0a181410d8e47b42cc832b030e1c0c15a92c28283142c20c8f89001a0d4c47c88330b5a20d404784f3015e0c040a1835f00ce061c0929055122a04344ae859906e60ecc1e88bea827f142c7c4800d06a623e441985ad0f2e023c27980af0602050c1a3835f1c9e019c0c78883024a060c3498b1d122a04fc0a0895d059e058c1b5802f2085106605781431f1224ac033800d0831142e7a9850b011e003405783010c1a30cc8fa8c2c8c1b0ce4057808f0602050c0068353068e39640c3830b169e0444710450b815e023c0a1800d1f123d4c28580671256060c619868f0f362d4414682de8a1700347a980af028610661a9835f88c60d1c19581870222443c7fb83290e3619b407580e701c6043408487e52026186412a811d0a560bac013847500a10cd62cc8a0c86373c0c99b42998d1e1a5c51c8122834f3bdc20a40af834e02bc14c8351066a023c18d82ff11f220f43f488311f1e27d484c8703011e1b1c30a92b720620d7c1cb8347235a05dc458860c866b40c447c883d0fd2276c149808f05be25aa18dc335011e23e441a882d095e2db434786c7107a1fa44188f8f06a2185495b8b2105262ea4818839706360d7e4e880eb16850cd61a88988853302bc0d3829902ee0a1c1a88335011e1b1c006891306be273c3ef87e11f1e1e5c9ac90990c66136426887032512185c4fc8a110a16280214cc0af034e003414c84188cdb03ac0a74419861a05dc1788b6f22fe275c45588a91eae18347874299a062) (q (ReplayFast.packedGroup 6 0x2a72029c0dd04b2087c0298e7293a745644e980470212446a4fec753120d274e0848d451cf638846e5823903aa23dc3d487f501ba099405489d2920f09b46f643eda276448a1e3c5df0d0909be702826f1ccd095e0ea86750b8639f4478825711550bbe1f8890483670fb42278be081b719648bc40539b9635144838e6b0092014c67981c303b23f741e383c11bda39648f182ef1e51014e024855d1a8a00b447b87a90f561d9c42c87dd01b627f429985690ae639e473f83b50cca26340d9807b1bda396402988b1037527f60248d4521423c4c1d584bb00f6014c02a8ded1e823df43ec40db81e6113c22c80db0fcb1f9430349079b9615746a2802d120e24424fdc2711cfa27e6136892b1bd9030e061844f0195206601487710ece2064061483f9aee35141d589f713b620fa4fbcdcb08bb08ac22e483f9aee1ccc6e5802901861dbc7798765108239e47a0883f1bd927ce05285db1b3e181c0188efc9347071496590f71d11122e7108d771ce6268c10f848b233a45044ebd0a30d09268e01a85551cf22666996898f8b0638124c4c3ab0ab608fc01a8e72930715c412d884e92f725ec10f8233109e381429a8f3692f721b43fa88570ab61aec99480a51cfa3814485c24b214500d601a80f907e62d8406646bb806a48341bc455f8756351407a896b1cf615c40c8803506e639cc1e883f3019a1dbc77c83790abe39fc2c18e050bca450412a862f0b62242c35d458384da160c6f6496b806a08fc1fc886d1df60332358c25b0e6635141b983ab1ce60f44062867b03fe157c9048f490d6239fa062c0f707e603121a2c035122e25ac3b78ef9068a39e42aa888d875e0de21a2c675265a0d123dacdcb0ac600d40d04615814a03e43da8e79111a18524b5c0f9122e0332495c1eb230122362c282031119206600391c48fcb176c70243ed87da11344fb47b5875e0fcc2aa80c48e67029422ed1671c090fd673980f707ee0fb64fd845313e50c662b790a0830b0ed41d88e791fba39aa051c0a302120612051c31915ce06146bb87e50146024c3998aa31cf60fb47108e7307e639ac8a18e7903ae372c77b825506510fb605181190309028e3f28d7706322b9c0c280f3125625ac0518ab70f6a122a051ce7307ee39ec7108d450052339c675821f0c3a2c2c05183ed04aa3814138826d1cfa3d4c7748dec87db38846a28dcb03aa2a8c2e18685041e3d4c77440a387ea0fb41fb86570756236c46e841d213a117458688190e0a1de43b6887f0186028c26d496b86322c1c4958e211aee2b9c73983f707e619ac3318e7b1cd639e473e856f22ae3fe463a492b9aee0c6457381851ce60fdc1f98e7b1cd624ac15a82bb0cf62a8c77b8cf292570c645738d771ce60fdc73d83f31cd615bc8dc8328922f0fdc1f98e7b17fa39aa459c67b1cf11f9618c8ae7030a2b6473980eb23cd1ed605691048d4b1a944bf47a3821235da3c5c1191a8916f61fb866915d10c660bf8185830a388418c878b13790d1630a8e0486330c643d189b7068a3f7c2808e7312561ccc1f98e7b25b239aa1a2c1851c420d142de8d76868b0d143d1c1851c421e2e3458e72863306147108d45063203746bb80f5136e26c42459137047e39ec2b885e50c5e41c44c44319830a388418c8d770f163f7c2708e730d1626dc197821904ae036473d804912f51e2e0c285bd1c41185e1498297159516f682c8e7307ba1a2c73589b7136a0dd445243199a8a061471080f5136e0c641a284c11fbe140473989d507e639ec735860f210e372c0ea89af21d2170c893849f07421a1468a8654868b26244db4319830a38846a280f5136e02cc4df88c505220d144d7878b1fbe14142808617063209ac10985bd23d11e2e0c28e2101ea22cc4df43459cfa3b143bb4185830a0d143f280dd1aee1ed43c587a303020afa3d1c3ab0cae06f42e181fd03e239e46e58ded00664b2c42487a3264d1e2e3da83450fca03746bb90591ce6422c3c58e6b15a60ebc73c8f410412467404e8a9d02b23e823dac34501ba35dc3f281851a8a245c2608e7313aa03dc73d86770cf639f403583d3093e1d2c3da49179a8a0d1406e8d770fca4164739878b131d1ed64dc863f13890d160c2834515ce26f43da8917125745646bb49178e6639ec33b824f0f7339f413ec27d1c091ed61578aa31a8a1ed44ed8d768f6b093412c8e0519e619e43cfc27d1cf91cce1fb8e7284fb09f47334345830a0abc10f865719d20d1439983ab09823f7c280879f0cee19ec12f825b25b239f473c83cd1aee372c87c81c5122d1e7e0c287331ce60d141598e7b0f6a09346bb83f7158601644298e671afa0d445774733868a0614157856d82f602721a2c185055e35141a28fdf1ce615b46bb89d501ee39ec4d7867b04b633ca2b6c24d22150d166a28185055e27e41a2825f20b224aa1a2c185055e35144fc8e7b068a35dc12c856d19e63f744c1456d855e35144fc89af1536112c739434593ae39ea0c2c185160e2b9c4de84511ce506161a2879f01ba1c7c28287130e6635dc52687350ada46e4702822b1b960b64170884f1cb2367c6a28149134606141614345868a093c8858fdf068a096c4b589991a8a27f43dc89de93fb35146e58cf3038615947908dec93bf26bc51080731535266604e87b9830a0b121a2c99922163f7c1a247b58756) (ReplayFast.packedGroup 6 0x212c73581f5128a169c72c80371f0611e46cf412d9cf6388473986691b9601fc6f680931c42027e1f581bf047215740cd82390aba1e843d5879310b2181c2968f251c9d01fe9c280099c42024c6a2809f001201fc10f8e73005e1c3a07ac275214639f2017c0fb07d610341f48e6b037a00bc1d880f51cf219ac8268555229233b43fa8ded109a07a42d58e591f0605241708d9e81eb00bc0de81ed1bda015403d87610ec61eb43f7852306f101fe004809f1a8a388404983eb1ce603ec07a8d77005203343b7877110961d943e3812d036639e40f183b50cd616ac15491c500fe0c0402a8e591bda07a48b741b3813e38844c78009013e04b40d2c255214504b67108e7d03a622aa07acd451ce6024c206826107d239ac1d880f507a22aba07ac1ed1bda09d40968e7c8013027c6a28e2101260fac73d81a51aee00a411f80f5019a1dbc3b987cd10961d9442c8e73082a19a42bb8529001206cc73c855103c645ea0d9cd77047e00a404983eb01ea03343b988590ede1d440d98e051ce619a42948ce903aa37b40e4917c83ab06442bb836d0bd616142a781ed1e5e018c7a386f112fd00267398e7b1c4239f4341932904ea21dc29385591bda39e473f858b03da0b6417085cb1cb2367c72783ab03be002401541b3847e176c2c18e790cce321a0d2ce7b013e38840d2821f12b63d6473e8cc703661b5c77b41b39cd6156c6a2809307d606cc73c81e301b74c8482692b901b506ce8d181ed11f1069673d8e211ce619a40d98ab90d061a1c04f81a51c4106ce7108d451ce603ec73d8669013e024c0698253137e38143418687013e27f471041a5a34607b46f6812d9eb2028e1368e04813f3514710809307d6372c01681d5013e028c6bb913701ea0334061d18d0edd028e7108dcb03aa0fac2068e731cd60ec44378904813f35147108dcb03aa00b404983eb1cf608e44a287a90ee2027c0968d76813f024c1f58e211cf6372c2ae82391a8a00b40ea89450f5621649958e7d1ce619a407d86070f86176c7028f5901a6399c1ac89bf135e09cc10086868127069404f80931306024c0d2809f036635dc6e5845d018639cc049809f01462ac4227810f1361030e73982570756372c0d2809f012606cc6bb80330e66028c674821f01861dbc779827b1cd6450c1e48e790aae45840de81c51bda3d5c787427b8ac60fcc35d4257834a027c04981b31aee028c5fe89171cd62b4c22983af11662ba20d9c25f1f8d024e04f81a51c42095c2b8804104f639e4739868b0cd606cc1e1848b035e024c4d889bf13ae3252245c257013e0694710825513f638121e1c1b31aee39cc13d8e7904ae027c3d989171cd60ebc5694345835e07ac47c427b84ae388404f81a5265a46748a18e05043e09847358d771ce6122c1d583450c29095e710809f034a33a46e58e73036635dc89b82571cd60db48a1856f25b22ff473c84bb07560f0c2ab866b11fa075c87c87ab1cfa1f742ef92cb0b5237b42bd81930a9e1b6425042579b9600cc34583f3019a1dbc77987b48367456404f418582b2061a04fc1a51a8a061404f857104b618ac73e81b31aee39cc66386a50d6239ac8438ef7097607fc0f383d31bda0e8413d85bd0bca38120d9c25b0333011c602409f830a06940518e7304ae066473c883f013d06666a28e7304ae35dc07b8185034a1ccc6e589f70331027e33d85651e4246e40d98ded1c0a09ec73e809f055a3b5a12bc185034a097c08580dc833300b48c38840830b35140d280a31c4206140cc8d771ce61a942af83d106da421c25d8f7d07a60e8432785bd04ae179464a464f834a15c40c882551c0a09c473e85df0c9e190432a455f8332069471086cf0abe1c3e8f28c948abf39cc71081a50d9e027c73e86631a8a06140cc8d770d4a157c55c90371cd51b3e6a28185033235dc73986a51c4206942b88191043e09542af8e051cd60db484382711cfa19d42c291570e1e1842352c7b31cd60fcc1d88ad28b7b15c40c88ca30c5d095e5588435156506660c281a504c2011c7714185830a35147398257226e35dc0798e211b96075401685bd10321ea40cc45bd8146111c21d80eb15c5095e71081a5218e09ba100c1f71bd906166a28e211b96075405181851aee44dc07a89b7135e08041d58e73103211343d489bf11fa170c73c4201814626dc4da84471ce506166e58e211a8a069405180dd043e0614739868b136e10d422689b9137e0e7c12b8cf0830b38846a28e730d1606144da41a5834a16f408c8e7b13a635dc73983f7034a16f435281fd153a010405189b708aa11644bd8ae91cd6016498390871dee08048a282b31cb22bac17f8ac28d4b16f40d2811913a639ec6bb8e7307ee372c1228ab10b7a06940518515136e116457482af0566399c5008ac3030e0d440ac8aef0d263b122decd451ce6274c6bb8e7b13aa04440d243918ed6029498841a593a635dc73d80a31c4208fc73983f70b7a23444698ab10d061a1c64f826704d617ac2b5854f034a450c1018e6b0ab600d44c4843b0b9a2b8c36786a4834b274c6bb8e7b1c4208fc73983f7156209ac2de86870ad61a0c50180f31a8a00a43a980cd1bda1dbc0e48ef9153a24440d285c3072239aa501ce2113a635dc73d8e730d160fdc4db485380be214a4e9c9d30216274c73d80a322b2014a500c9af089e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39cc11681c50002075c4788e6b056a44722acc4051e6115561b38fa08a5b36546c9822d1b3914a66fe8e57045a36fa293c88f2159117622e8e6887e70fcc73745238b02155c2d390f722c1122e23187ce88bb370c1168e0087e7380c1168dc48787056c25043599dca2b2a01dc8c500750d160c88fb31f321a32146c34505260a344d7434595320a3c4d9431b8dee1bfa177c56b1e21033636a830f1f2503267e884971d85000e0648003019909f6014807a84f701e462e427999ca336c2368c7684b308e473a41d7875e0bba0b9c55d22c623da0a4c0fb0f85024e0ca83d4807726fc1498aca806f08ac0eb4009801237b40d2827d006d002601d80370bbe002433b8591029100de01d800901260fac73d80371cf215440008d7704b205cc0de82791a8a460c6f681cf1cb239cc20a86650aee3bdc81c82d7043e27cc702427982e606f401d80371cf207448b78dec82e709640498009007639ec01b8e79000215441f581731a8a460c0fe80411bda160473984150cca15dc77b9039043e38142ed860710aa043c02c884b01360eac2d441738126002401d8e7b006e39e40008d770aa200a413c8ded1ce6199407b817284f3002401d827904b300dc73c803b0012372c12c8cf3038a203a12cc093001200ec73d80371cf200046bb8033048a0fac74487a10f521eb43b880cb019a001c73980f71a8a460c8468dec800300046e5819984b2066213cc1e722dd000602d8e050bb60fac11682331a8a460c6f681c5230637b402d8e05045a176c2a88e730cca181c42888550f5a3bcc4a28001211908ce2a883eb10821eac42c89850c0d00de73d803b0012024c33c8585006e37b40df8d7704f209ec3d283c3001200ec0de856b06b2381411980a501260fac014831b068909ee01b8ded04f2372c0e18d45001200ec34981bd0cf2043c06242798126002401d80371bda06fc6bb85850cf239ec13c8dcb0ad607fc3d283591c0a09ec1e1cd450796105213dc09307d60154014827b0ede0d121acc24b0bd632aa1a2c0a50466032a13dc3ab0eca471473942798126002401d80371bda06fc6bb85850cf239ec1f5824500663a243d4877103ae03347028edb0f6e39cc20a80f7229e35120dfc05b034b028470240c586ce0b12050c2791ccd016e2f581a48077002402d803b22ce4d5203fc57d1a8a0fac2068e731cd64c8432f8555262e413201dc07f1cf2002402d803b1306351412d81e707d23bdc6bb8e6b26421ccc2aa80c51ce500ee02d8e7d0012024c6e580a100fe39e40df8ded22ce38141158d77081a00ec7398e6b0fea197c1d7884d259500ee2ab83eb081a39cc735803b111906fe73e807f1cf215f46e585570142016c004809307d609ec702822b1aee10347398e6b0cbe00ec1d783790fea21342d481bf19e509f68b38008814302843dc424f83ae43948b040a180fe093c02d8dcb1cf2024c1f590c71e0a35dc050803316d6032a13dc00922ce016a127c05b1cfa0024127827c8403080406d412d8402042c054812d1cb108060248c04825b39cc73d8e6b12220ec43fb87890ed200ac6cf405b80b6087c85c40db9a8a036c735405b9cfa39ec004809307d601fc73c887710aa3be409682011a8a016c6f6935504e707f481c824b0aea15dc4788e7f1cd6073c3e58e5905ae367a02dc04103fa33a402d810f1e1e482c04d84c91ead08060968e7d01260fac43b88570ee2215477c884b209a39ac1008ded131a39ca100c00901260fac0f3841b1dee381412c8d77014a00a4065412d9cfa024c1f5887710ae1dc442a8ef30012372c4208d45025a38140eb8d77037e4d4a0ebc0331e5506fe0f880590fb24ad48ef412d81260fac43b88551de6372c4208d45001206fc6f681c51d1204b46bb41bf9b9621046a2800903e23d3c0d28d77006649820d2c24d1f8906263f88378825b045401e8ede80ff39f44d58ded006f3d04004ce21025a01fc01b8009034a27e4702412d806e21bc6e58e21031239e40eb8e73006e024c1f5812c8313372c03f8189043e428c66441899c42002403f81bf1bda028c03f8e73006e0024710809307d6431c6bb803301f203343b78ef3031106fe2c28962831333a49c28c751bda1c640df8189080639aa03fc0370012388473e807f043e21bc0208571068901fe7108e7d115639f403f82010d0a00dc7398e210cc6095455c4201806e00244cc8e2080ff39cc01b8e2101260fac6e5807f1cf2075c096c2011aee10348e18e6a80ff388473e807f11f100de0048e211cf604b473c86671ce61a1c01b8d7701f204344df40379c4200dc00482731cfa331c7108009006e01040c880a7020e016401388f9008207ac097920a84e724ac6f6826d1c0a095e1298f58825b00dc0c88009012615ac8ce8203025a099c12b85850bd610541b6914f2666153c35192eb097a3ecc16b86fa84af04b401b8009040615ac020809319d21a0c20a83cb1182172a096ce21006e00248ce82531c0a080c8c88906806f39ec710809307d6372c11c8e73025a39e401b8d77040303e40198f0711f900de71080371bda07561398e66806f372c710812d0d0e39ec73986690012024c6308239006e06cc1328ab8836716440cdc5eb02933d4c32640378012016c7108e7903ae39cc33482390aba024c1f58e7d265221a42be810710aa0eac1d7809b1de6) (ReplayFast.packedGroup 6 0x16c1558ded1cf606f40ff8209040e372c6a2855d014238140158d77048a428c8f98e7c8057015409640018012003473d805b0002388407a80011bda01f401580a304a6252a015c07d0056000402d820d020e061203ec02b000238846f6805b041e02d405140019cf600ac73c8ded0012003402d81bd000235dc03e81fd040a372c72c8245007e0abc15689851d121eac42c82450aa2148c2b181490dca02ec8b286090bae3daa03ecded005639e473d805b1a8a06f403e8e72800300ac73c8009001a39ec02d809f022a07f401e8edf1b963814116803f135a00049aa409f833239e46e58211130a027c0b08e05049a042c16141619a8a0024006822d0bb600fc4588233055a4474990409f8aa206f415d82af01ba0fac00082011cf900ae73d802b1c4203140158e2100b600240068e7b013e03d66bb823f037d02d612980f48057016c05a85c50b821b846f68009001a39ec0de81ff0412081c0158dcb1a8a39646bb82451d12015401f87a70f520ab43ea876702c200340a48b9f00e60c1a05ac009001a02d47108e7b034a35dc11f805b037f00fc0d1826a834b02d47108e7b00b6031404fcded013e028c0c5c1090349028e0518e20813f39ec6f68e21037a372c0c58d45013e45620c5c55d0472002400680d6816b37b40c58009001a39ec6738ceb00b606f40ff82091b96351402a802b1aee0914744803f0f520abc1568767016a058673980f7238a114c4f440b59d121e84122802d001a24d42b18bd3029213cc25780bb01ee02d428c81730e9e20c42ec85d702c2136a015c02b0cae042c0d38e05049a0b0a0d3c0a11bd900ae0598ded00b608246a28055050a00240068e7b021600ac2b1814900a613cc0df936525a2110c95a8bb88057029c08582091a8a081c0ff8009001a39ec0de82af007e146c3c4812d009200aa0d2c0a904a6413a05bc70d016d057647b90f7131900ae29483f308ba14b41d8891122be00aa0a4c9bf001a27aa02dc05b021f37b40ea8e2081af00b40a48e72818b19a473940c181f639ca05fc21f01ad01ee4f780751745016e02d80091cf637b46bb80bf018a05740d281a71b9601ec15888f11dee4734060810f0bfa105459f410f9aee002415888f10182105459e407b9cf6069c6e580f3001200345978b2d04e6087c1258e05014a043c6a28e73005201ec1fb919f0ec509ce01f91cd0bfa2cca0d3c009001a09140198e8911e21ea41588767165e2cb43c5807b81e6015403d84531ce506960ae80bf00b635dc6f68e7b001206940ae80c50dc202fc004800d00b635dc73d8dcb1d121e9c3ea82c506ce0c1472c415d817e0024006805b1aee39ec0ae82b5057a00fc12280c11b96069c593415d8cae031437080bf0012003402d8d771bda39ec1778dcb02ba1a9473c85810aa2169c424882f0fde09cc4e382b3063a1852139c551001202e405d82730fc90bbe32b86e100120034122852311e239e415985bf165a271c73984551649031605f8009001a016c6bb8ded1cf6031422d857b0b522cbc2aa8d4505de17264c28e788b530d9c1784555805203cc004800d165e2cb459885550ac21d8c3b687ef10da39ac77b821f049638140528589818e1134739457b9aee37b473d8009034b06944788ef7017203044e689c90bfa16a47d489d088b7031405f8009001a016c6bb8ded1cf6372c1228e8911e21ea43b3845b01e60ac459885550f16158602a827c8aab002400683ab24e2158222dc0bf00b635dc73d8dcb048a3a243d087ad0f521fd4062845b1a8a0b1473983f702f24c1c6308c411675116e6e5855d1bda01544ca908d0af639e42e48569139d031605f8009001a016c6bb8e7b018a372c22d82b5057a00fc77b80c1082a2c9a22dce7b00b635dc05f80c51b96057431582f082bb195c6bb8ded1cf600246a2802902ba39e42a8845b056623c477b80b9264233b222dc009001a276c4e3415d9aee0574739804f01ee39ac20a92a882bb0024006856b1ce606bc07b82b3138d031632b8009001a0914744855d11e21eac15a82b310b22cb459889c701762c9c8b286090e121c7c7b581870d1e1dec8d840bf9bda02fc0ae845b1a8a155408c80c508b6351430a81a5849606922aacded02ba116c6a2864f1f41116e0e68e59022203120aec0bf1bda05746a281190d1637b43528e79039e396418e818482bb073472c836702220c8c0c340bf817e05746f6868b08b6351408c868b0d6237b222dc19103a239e433c856b1eee44a205fc0bf02bb04446f6815d1a8a0b1422d82ef1cf2073c0db42ef8ad60bbc349445b8aaa0b120aecce9038607440e68dcb1cf239643c085890b0e0d9c0ae8186817f0024006805b1aee37b473d868b0d1a03cc15a82bd007e3bdc06080bf1cd610542ad8bab25062ebc3c586c7001213cc32b81d1039a39e46d486790762116c73e468d8d1637b43468d450d631a9473c81cf0c563962352c6790ad61a4e81c93548d1b002400681d1039a396473980f706ce27b44f889e9095e41bc42d468b9bda372c7d081c31a8a193e087862b86ce061230ac84f233a15d437c45bd897a131c3c345ab89c23c622d4c4e11b09160e0068a3080b7016c0eb810b049a0b022becb2f001a2a922b1cbcb001a2c1a0ebc1a51bd9016e0eb8ded00b6157e4d58e7c83af06649aa86791cf637b47028dcb1cf2)) (q (ReplayFast.packedGroup 6 0x1b0401141bf81aa0e2a0dbc6e1053106ce2cf8e3c835f0bdc83041a7801a0a8c15389ae834b0ccc431419b80e235320c9c5fb0ef10616222931e82e7217c3394161801a0d4c0a48b1309aa2bd20a3c383028d04b60bf899f017613fc3828333068e00fc20083fb0d99049e27d8342824312a434b84f708e5044e18092c90fc63ed441687e11ef216b425b869709ee33ec83380c702261c9c8fc846f024e1b2436287091e5a18045b24115958646fc560410fa2b62792085c07f14c103d623d89e081b7019c47d40c789ee48aa051c00d138a270c051899c8183003451a8b4b146d028e5ba88a4814327b45d0844b175d01fe34b887c80972c5c31f8af6805f00bc2d28c45136900be56e8077146500b627b86970952475a000c02f0002012c08882c4801311344f1400180963514004800d000200b4079807f1ce64b4407b83d11aee103488e407f9a8a00bc01680f3009600240068001040e39cc96880f71aee061c12f80a70f123b52016c02f00963514004800d0002459c70280a103e6079c73c8dcb005a01fc4f589e90586087c12f88411aee1ea439987710b110286017800122ce37b49aa8e731a8a01540de802f009600240068001014239e41da811113d627a4161844d043e097c6bb87330052031c91a827c814300042ef91671c0a0024006856503fe161463a8dcb00fe228c4508fe30e2e1d1a03fc009001a0ab40858845007d00be0178e2100963514004800d00fe37b48b78e7d014239e40f18661165d0286017807f267a37b203fc02f1c42012c6a28009001a0724597807f1cf219ac739407f80960024006802f1a8a38840e488f311ea00042b282751cfa177c2c291350a9e3ecc06d8c74805f38846a280c1037a38846a28009001a0004739807f1cf219ac090802f1ce6388403f8e790cd606f46a28009001a028c0f48dcb19920282051c07f1ce6388473c866b009600240068d45076a2e7c1e8837313d62f2c000852701ae03ac5dc8435175a10341be8c95024600fc769862517a900be000807f1ce6388473c866b009600240068d45076a2e7c1e8856f1bda083c13a8e7d005e00fc13682551c0901fe73981bd1c42002400680010aca043c0c9858b00fe17948f2821f1ea6038473e8cc70cc6153c15486890f8a4664727407f84de3882025c00101ea028c08a82bd0cee0ae433d82b31cfa39e409688f122ce012c7028dcb045601fc6bb412d8146000408a867b1cf235140f287ba822b028c07a800122ce38143cf80011ea60382051c115014603d48b7933d0d09045676380a39c4203d46a280a31cf2078c08a916f1cfa19840be80c1139904868f281d3043e02846e5411586220da2051c0f50b163c3c05180f480ff01fc06e40f5821e00048b381d6805f3884000821f214642dc664802f1929012e0f38f0f0b2a14f42b8825b035e00448b7805f009618a431782bd1fa203c2025c1e704b60c2478785930ae206bc02580111dee3d0402f80f5022a0af430d80f107a219140bc9153099a138c031411582220b02070c5df01c103d64848cc2802f005c22384351731016e02d88da81b71c543a340d797a6003458740c5979a003458440b5813a482c2638043079902862ab802d0f85027e1128d7080b7003449740538796010c2e58121118100f613d8cb4802f2e742198bb68003000400b803d0836014c0f6805b1ea61a1c97e405b807a00040298017083607a41b4803d0002014c0f68e791cf6005c20d867f1c42199c0d18009001a00fc6e0823f0f4627aa029c001007a005c8b7841b00a500f602d8dcb007a005c000809f036639ec71082390aba195c0508686813f00f4029c0531c41016e01e8e21000245bc029ce7d04ee399a01ecdcb002e0004029803d0b22016c15c819a80b739ec00b803d000216440f98e7900b6066a01ec00103e639e40de80171cf639f42ea8659007a027c15582b7018900f600081f31cf239ec73e86590baa07c46a281bd002e0024006805b179600f46bb824522ca43e401f83eb07560ab41fa403d849a042c01e405b837a002400682bb055e00f403e803e80a700048b78001002e372c73d80091cfa1754029805b016a39e432c80d701b635dc122916511e202ec15889cc81b709346d840d785660af447880c5807a01f205acf41000101f61228d7680a739f40008009001a014c03e863724e901f6004800d165e3d0433e405380023d04679867d02320b1200bc0171cf6014c0628e2080a7005c73d800100a607cc2e4405b9b96016c0004053800201f473d8017000219647a08e78802f00040298017016a079c0f48368816b005c0298e7b1c0a176c0008dcb045a027c0518c4d03ea0da2051c1f706d102860de8009001a07e406b8d44813f06f400481f105560adc15c8d4513b205cc1f58f9a80fb45bc73e405b836e07640ed805a80a700240068001002e014c0f381ed03d638844ad8d45007e099c3438e7301f604244f54053802e39ec70285db001200340008dcb045a00fc134826503e607c415782ad1cf235145e5823300a5016e73c91911a89005e000916f0f71003e007801680030004087402b843e0872000c0011bda39ec02d802b1cf2069c7028985037a0aac15b803d1aee0ae403e8dcb1216157a03ec24513462e1c4ec84551ce500f62a88f5901ba3b7c73e83eb009200f406d402b8002) (ReplayFast.packedGroup 6 0x158a0dbc02300fe0d042b1800d068e00fc2a9887f1f1e3e249c58bcc80ff3d4c1a0807f036e07e65ee800d163106de1a0807f02c20d0403f83331f1207b436383ad068201fc0db8f8903da12bc567834709e60e5c145817713de116405c906a836f0d0403f80231ea60d1c31b83970516061c08880eb13b901fe0fc807f1ea60a741a0887301ae27d40a18351036d0a760fc8341053201fc2588a6310623e3c0118f8901ae27d4847818701d60d4417b42998b06296a0fec69713cd07e67c4807f034a0d0403f829903f207f403f41f9959a0d1c0bb803f03f227b214cc1a506821c142788299225620c47c7863720690a665668a5d068e1ffc01f8ae5106501fe03f8f53162600341a08bd680ff3d4c199807f001a0d1c55f85fd053a0a647c48b1685330034278874915c2003414c8a37095e298c419883d1ef21fa439383630d2e0bfc58291d515550a6625783010545089634786970ef62c1203fcf5300fe0d04112407f868201fc0a1829880ff0d1c1a084f106662b445ed8a61007e1ffc2fe8833106a01fc10887971ef226ec83b8fb5179205c43938bb31102141c2e98ba485474094531422589e20ccc5eb8347007e0a6456885fd0ffe20cc3cb8f7913761cac5d984d902e24e2408f92eb010507f638284f106660d1c11241b78666035c5eb8a5b159612bc3828347007e07f409e8bad0d2e1e3c0db429995a229841a3803f03f209f60bb89f0844b089401f427b894a462a13ac195208904f6278813c84e7009c071818684df12f46cd8c3e84db008c1a38ab684bb2f3c0068b0a84ab4c0c7649303089e20cc4029250811f495c180808e817b495c419880509e2180c05e844f08ee0842129c9bb172d07e627f81f8846713fc92b887b106508962fe8211a59e495a106c2dd05b63202100c507070e1afc5b78f9e83fb495c4dd883283f329a441987971ef20ee20f2c00d19dd022e18681350116057a0e2c2c51c5d008e7a98022825b208426b8806822b01c44ef8075144d042e261896f0b7e05647be40a3838a34aa038c14300e2277a011cf890682028c085800d004605fc4f6410b869205fc1a083330146003401189f10216044e82c88a4821700344f78121024a05ec4cf40a38146008c0bf89c0814741641a0817b0666008c085871f02fe028c4d9410b80460d240bf89c280470d0401140c182aa3482011c17b004500be039923c80470304011802f06660d241a38bdb17b21c145d78acd14ba00fc05d90e311121e7482c816d024a036a011c0c1005e0ccc0858a5314c2289427e8349068e297c01f869b14b604b4011410b821603040178333068e00fc0898bb315a213ec34d81e517ad044e01780f3068e0374060803f02161c7c19981130c0602f43bc8d8d10fe22243168f8f1012208c84788bd0c660794562806b20b2045406d41e5a0b2008a089c02f06662b0c03f905901b5042e06080f3005e0ccc1a48347159e2ec401f80dd0176044c0ea810b0c5a107c6c6410b959e02ec07990591b0e036c2258dc102162e8c6b580650982449c15f4113959e00bc9cb8bb081830304089871f054e195c00681f88227030432b800d01e600bc1a4834715da1d6406e8a4d0c5a48da060c1e5001a030406b8af7069207b40069059069200bc57580f306660d1c06e8abb04020a6c5bc8603089635ac6c68add0cee01aa060c33303fa1c7c0608347001a2d2c4758abf0226416458241fd801a03cc0178349068e2c6457680dd149a02f44d441f981e600bc1a387390c5a48e20f2c349001a00bc1a381e515d62c5c0f6895d157507960fc834701e60ccc060830100e600bc06e800d07561074199930d1a82345c16a81e5094e07f20fcc00d066607e483884d515c107e6017833303f23f7c28081fd08720d1c100c1fd001a03cc06e8d8703ca02f455d8a23157e2dd41cb41fd801a2bb45758a2915de2dd41a141f9801a2b4c5708adf0e0a210c1a38aae805f140c80a802e83ef3d4c58b41f580ce2c020f6cb15001a2f62017c17f005d075657c800d177905865ea800d162105060338b0281c30a5c31c8426805f3e241a08349005d017e03984571a9900be7a98503211200bc0648ec320b2125402f927f05960d1c288402f829e00bc19980e115a22f745ed8a6100fe0502070c05f005e4224070870502c22b344f68bd317422eec22b86350e5a33ba0b0c14f211205840a0c14101b505863828333024213dc915887f1f1e423c0b08125068e296c0ea803e82c3235c56540e194be27bc5ec8bd5177a24045d1402fa112003402f802f01923b0c82c8495007649fc21582cb01c209741938cd482831cfc40e402fa112017c7618499001a0ccc0a081612312069c2e78347058e38fc69e802f13bd017e7618347093246245b782f90eaa017c15f918f0d09052e6b690a88283462404e412789ee049a085ca5f159e04944f784b502da2e8c3cc84c11f6a207c84d814b122a2ccc17d8373201a4b02011c6e109fe036c2548697021604842898141024a166444488b91012208c011846f14a60dcc1ba8a5109823bc452a88bd03d705fc4cf40238a061b8406d8697095213fc38f802d0242050417d812510fe22240118f8f104611bc1b992bd03d3456c52a41e586862fbc55a41db923e003446841d793c200344da41d5933e29845288a5513420d72011c53b0a9a))) (q (q (ReplayFast.packedGroup 6 0x187c06989590d0e327c90a82bd1fae0dfc3204051a0623d4c28a8489030e19b41398f8905820acc244808f221e038c073810d021203ac7fb832b09ca1c0c38d82c300ce404c08e8027035608dc02886bf08ea14aa161c7ff106616b4006891506e625641618bdb1fe62f72161c7ff106616b4418800d05863fcc5de923f17610b0e5dd923f175d09ce3368f8905820acc244808f0a2a443c07180e7021a044408480eb1fee2ce419584e50e060b0c809811d04e606ac13580510712178a161c7ff106616b4418808f001a019c1bb89150d1e0dcc3cd841323620b1c5ee82c317650b1e32887ff10623e3c00682f70e7a27746a9849103be220a161c00d17ae13cc2878651177e06bc6888ea91cfa0f6486a872102d2136a160c4890a2a061c8188f530912003452f8f8914ba298492b88311f1e456c0758a54857b023c93c42b9821a061a15bc66d11450ace04790b88173110c27980b905124d92158c33b24ae20d441688331ef212bc279850f0d2e496c39286e702ce0fbc43b42ad81de09d2155c68f023e08ca038c0f300e10aa621b8b8a818312fc06041af8cae06ba042d1c701090a8e04786d6853b0ad45c7429b811e2912143c08f243103a626392f8801f03a4007426f811e402a136c08f065109760478f6484ab008c5ab4253804625f211bc08f05d508ce04782ec844b023c1724211881a0c62106c08f23ed08061a38a8083df127434e41e98bd61f5a0f2c08f065d06de277853e810b1ebc04241b5811e25920d2c71d1d7900b60168f1c82e3023c1714141805a0b8a09ec4ef0a3904860e191f2811f0d24016408b894a12c4516407f8992022a016c02300fe00b412e407f80fe00b47a9834103f101fe0168347072e023c006835306663e240f6807f13860a6c1a8908080ff05dc03f408f80fe00b41998f89068e0d041cb8acf03da13cc186817716de27bc8958289106620f43cb8faf0d7101fe016807f001a0ccc51a83511f12023c180929c80ff00b401183331f12023c363834114be2b3c3ff883110663e3c3cb8347072e061c03f80eb02820754092863f12a1023e016834103d900b601680231ea6023c0f2802d011e3d4c011834117a100b6011808f06823e240168b09159204f40bb8023011e00b4517802d0046023c1a08ac906663e245848b7502e22bf2016c341011e06dc0118f89001a2f3409089e9034a00b45e081390172087c144830d05e631e417886df1296464c0f88d6a805b003401189e90e0a0ccc063802d11120bec3ce877d06660a245b786b8834b008c0c3412182ee0d04006808f00460ccc7c48bcd14b204845e08171836e01fe10f807f1ea60694071811102123c14198823709c20b44106860c827b26f41998b4a8243049409040dd89c6454a05ec8dd001a24c2047cf53066602f41a3808f025e037400688ef157e23b40bb89c504aa2bbc7c48b17044a3dac381830d06620bc45b780ad1b6206d436d40dd811e0d041a380bd1ea60ccc01f8ad102ee27c406e8bdb04a6495c1198bb3106613647bc8f6b018e1a3c3bd8bc881bb132c191803f04a62ecc9cc8bc91d6a20cc41e87971f5e00fc6e086b8811f0d1c05e8f53066603740068a37157e3e240478b1681bb0d041a380bd09e23d4c1998a611282250c01f8ad1027a2f6c3ff80dd10662f244dd84631766141c4408ba510722cd4355830b040202bc2d7413d9ea60d0405e8a61027a2f2435b84631ea60d0405e8ad109620d1c01f8943128201fc3ff8833106a26ec83b8bb322a24bac28388810b762efc169869d04de2e9209ecf53017a0d045308ad1068e00fc19980dd824a13c43ff88330f2e16b47bc89bb02e22ecc136872a817b0ccc05e8347027a003406e869f136104f60bb8347017a01fc7a9833309e204f42588a6310663de497885f3034b03ac0718111220a0cc438e8bf1053904f60068a2301bb0d440d240bd8e0a0ccc09e8f89068e0d0401f81e9097e04e40bb80dd159a26cc7b580bd0d1e3e9c56140dd827a0d041a3803f03d205dc09c84bf0e0a13c4199828724ae3dac4fa8211106220cc41e868f0c063e3c3cb8faf1f4e423c06e89e30832370413f8d6b0d7235740f782be850f04f41a08347007e3d4c7c481e902ee13c403f893b127227b41298baf110245445d08bbb235e115438341e980460d040c38f8906820d1c01f870509e20ccc0f48acd24ae084441885f30c060a1a0f4cf8906820d1c01f813d09e201fc19981e90ffe20c44198f7913764bc42f982879f1e01fc3368287211e18cc14ec1110d050a1e1a08f89027a01fc7a98939175e22048a88ba1177646bc21d930083d31c142788a5d116e22e492b82111062180c7c78a5322a207a2137c43b073209ba09ecf8906660a1c1a38341007e04f44528bc5017a020a09ec341068e00fc14e87050666129475a813d10661a3c3e086970f2e27b405c816d023e11b41868c7905d2252c50b8d7e853b1c14011833301b6181475a813d1066120c3e086970f2e04941b289ec850f3e241a38341007e05dc38284f100460ccc06d86051d6a04f441984830f821a5c3cb85ad1ef226ec9788baf04db17cc092891502da0dcc4b9423798de08dc63641a5850e1f9a03fc02300fe069412ec34104b9069603f8f53004606941a08bd103cb003458641b783ca09b20d2c34100fe06dc0118ac9034a) (ReplayFast.packedGroup 6 0x6d63328e1c8313344c67c846d190905e60e08d2482eb12c425b8b08829b363c0b58da682670b5c95341298952231a087c4c123c50416844861f0a060d3207fcfe31a2903f65778b130bf62c62074c2f101d2006c91040e984da086c10c86ab01d205c4112813b02661afc0dc40e9835a0802063c411218e104a05cc4bb06fa4d7a058c37d1f4603a43518492810b4a448034083811e0caa028cf53001305e4004800d128202e201fc62318c206fa004c05109e6031c26480fd001200fc07980830e261434284877f191a0f5c04280ff2606113c05d8833100a0ff41b9847d023e0efc19991ad021e02c419640ff80a2031c07e8009007e03cc04180850efe14340bc84f3001a247c305810f174d021638980850ff20d2c8d64083807e03cc07e8051018e1cec0bc800d0106007c0099285123e036482d403f801203f402880c702f2003407f850d0efe00fc0bb88a1069e27b4257810513ca043e44390fe820b480421a8104807f04a401f808481ff1cec0bc8051001a043c01fc1771141002607e8051018e13240bc84f3001a002407f87130a1a1dfc64683d7029a182c01f891f174e43fc1f28ebe829b14242799303089e02ec419880507fa0ffc1b985f308fa1cd408f8333077d03fe00480fd018e1cec0bc800d010624f44998a69029a20c487f8f8f0d862ab2004c0fd08c601440638179001a03fc389850902ea0fac0bb89eb001218dc8ec8e9a82eb0034264803f025305dc4f1403f8e26323439d800d1eb63e8c13983e107c63684170865105ee00fc10e8ddd1c1e08ac1108d8f1c8e045c0ba40ff81fa031c39d817900a2003408785430a922284499864d01d60b2c0d78e9a81fb40c439d8179001a020c4948eb5106616b4252873b00a213cc0418191061a06d2063c0fd02521cec06380ff01fa0624006817900a212fc041893d123e0b94199910e8313118c39d83df23a6020c0b3c19504d903f6063903102f2003439d8051010624f46b380fc829b13cc39d8179001a020c3058922818f1cec0bc800d018e03fa094c47f00a103fe0bc84f3001a03fc491891b08764534082c701106103fe39d80b8818f03ac45080b9a062020e0bc8083001a3e24087810500a204e405c8ba520ca3d6c59a8129250502e6006808302f23e240878bdd17b6495c418880d106a20b483b810501722efc0288139097e20f47d78455029a4a0c16d80ff018e2cd20a6c9430b3645442cf8bd68173014409c84bf02f200345ed84af09e6110c05c803f029a2e948328f5b166a0b74941414d97b6249434c938120524a0c5eb8633166a166c30f8334820b05e4006808317ba3e245ed80511792496c016c11f061a209c0164083821e020c0824129851e254a082c179001a13cc3058bbd020a0142041c083021e3e240288129029a0ba40bc8051250a495c4188f8f09e600343058ba912a62e9a0a6c129029a05e407680ef24ae20c47c78051097e00340978ba912a6059c01385f7058d059e3e48920829b05e4079800d05a6495c4188f8f107a3ebc02884bf02722ea43508102825301440bc84f3001a182c5dd812905d22e82094c179001a13cc3058bbb12760144232883d1f5e085c07780ed004e1ebc5d782db01fe2cc4063c0651075020e7c4810f02f20144279800d029a020c30581051779020e1d584f30a1e1c1413d86c724ae20c44198f8f1ef2423c0418ed324b61a5c063812902ce1c9415883ef0ab6062213dc17900a213cc006893b0c162eec097826d00fe0ab20a6cf89021e05e402884f3001a09ec8038831101a03f416a8105825e003449f82b3061a053413640fd89e605e4006827b200e20f47d78835105a20cc7bc88311f1e03cc2878705020a09f4363908f01063b4c92d80c70d2e0ac40b581670dce21541f78ef9209a2ea407e408381062ea44a9427d82f200340288bc505a20acc186826d025e0536077829b04e9041638284f3001a09ec803883d1f5e20cc7bc88311f1e24ec496891d0d2e1b1c92d80c71752115461e8104821f05e4028800d04fa043c0bc8051001a05340bb89ef056e279402882e982724194163c4bf08c6188416342b78e0a05e400680510c7e121494289e2829b00340bc82b700a2043c25f84631f1213cc0bb89ed03ae1b1c0a689e501de03b410b8621004e17dc163c30d1e1e0bc20fec11f24d9043e0bc8f8900a2003415b81fd04fa05e4287800d021e03ac4f689ef114a1a5c382885b24b63dac163883302ce0fbc4f1410f82f2014400682e9021e05dc4f7410f82f201440068b7d021d0ba6028817711490b1e0478179001a03ac4f688a51da60dcc7fb92bc821f05dc08789ec83fb00340bc8f8900a207f413e817900a200340bb89ed13d627bc097863721ba01fc16341fd824605e400682e905d607f407589ee85d703ac4f841fd824605e4279800d01d627b44f581fd03ad0ba60bc8051001a37446ab8831101a3e3c1748bdd02c207b45d186a917790ba613e82f7211e05dc4f642e589e60ef2171c07525c50b7605d8443051e41aa16dc28f12f10b565ee8ba30d222ef2169d2d325a90b464f68ba117b62eec8d78455239d0b2e226844112460e145d342c79142110416380ef13c90b1e22c84411ede447c4f2400988b20022161c19104490b065f9826a857b196471a417982f20142139c4630fa1043615a8f77011e)) (q (ReplayFast.packedGroup 6 0x37e10f80de84d709ac15943ad8c460aca1c5c619056506b60d682b284c7098c15942e7843e18a210cc21905650b7e1d683891f120acc16f80d685330e1c1738489071640c49cd82991f122f4a1dcc96705650a66565829902c2140c1c486c720320bec80743b79b420aca173c48905ce40c40b043ad801a185a173c48907160e1c0a48389024e0b9c1d6817b05310eb61698f8901ad0b9e1c3848902920e240118acb175a02ec7c480d70d8e05ec14c81251fe649b40b78ff71fbe09dc1738b9e872f43f48044395a6c614821c5caff001a2f0a069c0d305650526244838702fe05221c4cbd7001a2c4a1c3c4890ac50dde1a586fc86e3141439b436f8b16311a0d1c1a3061605c21b6ce6f1b8a08e470d42b18bd609d200ac015056102c600a80b086d300548db4367802a448207fc01501fd051e00a8146868b00541a24093802a024a1b2c0150b5d0d8e00a881c86bb00543de434f802a1b2a0f7c01503dd0d3600a8c92869700547d941e9802a07a21a4c0150c810d1e00a8f2e86830054824433b802a4c3a19ac01525c10c9e00a8fc8863b00549214311802a4542184c0150bcd0a8e00a82a2860f00543884305802a3e6217bc01520250bbe00a8fe285db005438b42eb802a0f52174c0151db10b6e00a861084eb00542a74027802a009a12cc2751b8e096470e427584ea08d41218e3884eb375c11e8db884cb088c68d421d84d24a0410e41bf8c6209a20d9c3ab0b9505e60df890f039a05e203ec07d1b96356c1238dda80fb06cc03e8e7a8367090c1208d8c83031874159414f801a238206cd215056502f613282b2804b14cc889402189c243d200dc275002b006c2868489002a008449f4015802a053c9268489004a02f40c080d900a20c9c3ad40d98cda00940dc4021801a23a200ac1b30912060417485470a8214e4313801501b2171c010891d127e24847e689368043003429c801501b206cc2a3862711be23a446985fb0041036600d82e91d2100860c082e90a8214e42e3913d1d41005629c81b30a8e189c244801b05b6431405e8015001a237c4748fb711a5005624482eb002a00840d980d90a72151c31382ee85b714e40d985470c4e122400d836d004206e401191b31d560bb417582db05df24fc49089371896233216dc181001a0c0446f91f516c623ba0dcc489030d06ce00d8757036606e424480bd0302006c3e482ed096e053c2a3836f0a72101c319805111d2298c4188f8f211e23bc7d5862901a6061a0dcc01b0a0e053c1b686528367258400d418189120c72012d0590037006c0c0800d0a960ba429c90310d82150418888e3004a171c89e8ea4804b0604818801b001a0ba418881b90a9614e4360814f06da005474983a921123e2c7b782db260e0824724401b830200340dc833511a60bbc0a781b9198e18cc19a8d7d0366060400682e9002a0094010801b11c6233c46988ef06121bba0d9c307030306048188489127d06060c081b905d205ec06d8697060906060dc82f7030206cc19ad07f0667187c159418183020bdc0d9c489124106060dc854b05d214e481886c10a8e15041ca907f212242240c08629245e247418e82db126e097c0d942f78a7240c41f5854705ee189c0dc854b05d21b040a7836d091224dc19985fb1d260ea47c588ad24460824721433385d224ec496891d0ba224da184d08f1ee646fa17bc2ef07d6152c174853920621b041b68e8f091246ea177c14f0372331c1f5836d0a720ea47c591590cea3a320dcc48906120bbc006903111d20cd419982f7061206e4257814f14c620c47c78319249a255a0dcc1b9198d0c661a88fb883730cd40a7864920620ba43198333001a0c2418c854b0a721b041b6831111de3a3c86e835103710cd61848333095e003417b8cc70c660c1c46988df052a05961f68164860f0034183433385ee0c2417490310a8e14e44c989550666189c7db898a86670c24174896d094a0bdc4aa90311326152c29c86c1029e0dc4159866d115e0a4c2278a63106220f47c78faf06661ab44a383b70d664acc08f88ff050e230a199c2e9029e18cc32489970e0a3412198c337065b023c73d42f789120c740a782f706de3eac184848920620bbc00688e9064f257c477431d85d2238c006893a863340c427684f112e90c4681882e9002a0094010801b11d2238c34b86ee8613122405e4307a06223a2182c48912750bde7a98d2885d319b417442ef80a22332176c8b9001a22d2175c89f001a228a174c489238225340c342e5848636f216ec08f04cf099c15942d185a2256c6fd82311c890b6e24488ac84d309a415942338d6a236411942d588860d4430584d1099e3f9c2468b5e85a70c0483c428f850a0a3c14d42d192b6088c11e8e0c84534d041148ddb046236ca114c22904863832165cbab001a2b9a163c00d15c50af6497805111950ade479800d11910ac60ca90c28387353c0e18df2855b1cbc7238ea30cd63a6a155c2ab1c6238e432d8e3a85570aac332865f1c810aae15e8e32853736b433186691d3d0a3e330866b1d2d09f645f8d4c84f7091c72242738e0a1212137c0ad19fa17b42744255890e249a058c0d30a0e02c200fd05904a9004e00f801301b2485210bc9c100a2283a100c71304dd076614b863702c9070627a82ab076d06fe6f58d2b03b236ba0dcc3f1240d) (q (ReplayFast.packedGroup 6 0x31c0798351007d06760ce802104d9067612980c7001a007c12e819d03d607d41698aea83eb00340fa831315b907d60398313094e07d20f5ca2d1452289c51981eb237d0676006819d05662c0a0cec25d04a6003400f8023067e0c645148a27033a28d219fc253001a0d4c00f802303da2bac0be819da436067218cc875018d0ace0118ffe84bb094c006801f15aa2bc45718a2b15ee1b1c180901720622be2129c02312e108761ab8e3683d7206c4068924818f007c006817f136e031c1a98cb902a613844e1870506a207ac0eb8695137200840f241eb819a031a0cec3750695044e27081e4818f05fc06341059f9e421c1ee838d0a6a0872063c00d06a6007c4db89c1113a1b1c06389c320e2075c12e833f13720d3412940c7801a05ec4ce83010566044a00fc365020a3e1c0bf801f091227b200fc17f06ca041400f819d1365007e082817f0046007c7c3850303d60d941bd83fb063211ac87382fb060612244e3826d08ee209c59c9083018d0fee0bf8365020a007c0ce89ee86f70d940828f5302fe12244f843659ea604147c3801f02fe00340f589c11386271418083510fd60c620f5c17b02fe12240f5800d020a26720f5c10502f607aa194cb99001a2b52164cce31a390a36657828d044608c465e428d996a089c670410581e60a3406a81051dbe008c19441059ea64164082428d8592008c59c411581e60a34006811486bf03cc247417d82fa2e8204cc3df0a06026219dcadf001a2e8a195c11901390c663ab88a4851b0d7c45442818502322c64d823d19210a061408235048632f2140cce1047232d2116cc89195e33841168c90842b329c6548723194907f627284e308362da466f41b19a8a35543918d50831b2ec42258ba2815f2ce4218407b97462ec47aa89ef166601ec6a4407185fe0bf451940218042414424a850504de0542010cf89004100fe006803f055e1ca201fc09d007e244c6a3403f813a01c46a3402182f6135401f800d01d628cc0118195015a06c417d82fd104e2a9c15183fb031a02bc7fb832b06ca0abc1a0826b0ace15cc010837a836300346be8b1701d627041498351042a0d843ef87bf1f1e0a0478481b10d860be201fc4d51afa03ac0068353007e26744e28301096e0d4418c8893113220b43f48b6d0d1e0d8423b828c807f13546be8023032a02b4077803f06761afc1b1403f89ae07f483c81fd0d2e03bc0068195146e33ec08f811d0346086c7fb8b3900362aac18e9153035600fc787823724b20e442b385731a7e3bc457041fd801a0bec18082ff146e28841a881fd084d135e0068b0505a628b226acd7d01d600341a9802303da2c644e1829306a205ec51a830106c21f7c7c78b670e060caa268c4d11c65133626a84d7099a347226bc239047a347a26acd3b1a4608d46a144d1848636da267cb2508962c9a266c2431a65124e0288a9889233d4c10f4473959a01445e6441b9a0213a21c8c49905f10ac62c282b0869710cc74542b386a21faa0a5c9e900a226ca029c56900a5026602c814b013109ce5688acf15862b241398ac48557195c2268441058e34642208ba6853b0e1c68c8bac826304c40134267801a28da0bec00d15b904362b882e681172b1414a8af4801303ac004810d0ca100260be817f021a087c045800d00122f4414e808f04ce39f406982a3029a0b8475487231d4e246412d8e46853b18d40758bb68117043410f808b01d621c2058c5710925022e086817f01162c34075821f0ca20a7457d408b821a087c0bf817d01162b240758651053a2b12045c267021a05f40c882ab02ee087c683883109e2145c9728a2714c644ac04580b114650aae0bf821f0d5e2b2214ec4411d35099e069817f076e04340be82671632087c31b829d1b1e0aac0478e7d048e08bc7538f231c1d0aae58c8acf0c6e363c14a8e4701e60fac12d824b00063a9c1c88e0e853b03ac328429b8ce644ec28f428f85560a3c333829a821b0ccc0864267801a01445e7410d81c6039c0c8841b009e009c24885070f0e15dc06982b501d6023c159838904ce0d2c08682b5053a327c662434ba08e11cc2f5834a8923124425ac4e701050e26170811c85bf023c66c42b385ae047214cd27d0779087e244821f1596002410f838720b20a6210fc38905be0d440a4800d1f122c3c4fa90311621068e0d182b2837f087c0df4493843e3c9a137c21f04dd005600a82b2816302c4159401380260aca01fc03f0565041608282b28923165c15942c185820aca074c0e90565123610f82b2821b0434159429d853a0aca242c21f212502de05b82b28907087c3c4447f843e1d62143c287056511f644582b286bb0d7415944778f360aca239ca3d056511be10f8f0485930b24159446597da0aca22ec21f1939003e10f800e88b7087c4154447843e413a215cf430565109e68782b286830d04159441b92b20aca20cc21f2039101e10f884e8803087c67e43fd93360aca129c25305650fee8da82b287ef087c8ce43f5843e468a1f9c21f21450fbe10f851a87db087c7ac43e5843e3bda1f1c21f0bd90b6e16d82b287af184c159426184c20aca12dc25b056506ae0d582b284bf097c15940d581aa0aca125c24b0565093612682b28437086c15942bf843e0afa1eac60f05650ad615a82b2855f0abc15943bf843e18b21dec21f0c5d) (ReplayFast.packedGroup 6 0x1446047921a8a1f023c7044263811e098a286c08f1fed14260478b5485d3023c1744507811e39aa27ac08f1c0113ce0478e1889d3023c39a44e5811e39c226dc08f1c3d135e0478e7689ab023c6ba44d1811e39f2267c08f1b9112f60478dc284d3023c13444b7811e347a05ec08f017912760478ce8892b023c7364493811e386a247c08f1a65120e0478e0288ff023c697447d811e39ca23cc08f1cf111de0478e5888df023c73342e584720cb201ec08f007908f611e82e4848f023c1238cd088db2e740288ac08003023c000446b811e3aba038c071159a0c0c5124071801a01c20b7ca99166a036c51d84f9201204940b7441b8be209d20a7c14f1271105e00680c71555101e047886e85eb12247a98023001a0bd21fdc48900450fe60478d4487e3023c71043ed811e37b21f0c08f1b9500e601c89bc877300cc63d438d801a2b62168c3ab08f1032684480c91f0e49fc7764237811e0b42114c08f045201f40548483046d0e1e047873087070fb4340427b811e08a203ec08f00f9091e13d8e0d048e358a13dc22f04f5042e047810a86f31144227838686df0e1c0288aca830f00240c3436d8bd603fa1b2ce1b1692387a173c4990da108fe2f282e6802f005c00689a6821708fc08542319bee08c470d41b586ca19a40da43659cda199c70d435b9bee08bc6b24359896212bc51943458ca23a6a1a1c4bb06ca0df42d892f6826f28940288a58826304dc098433b960200345e2423f867608fc11d832c8677363411e832f811e35da17ac0c7138904fe09f89c685df2ebc0068aea8543117c0b48420851b2cb40068aa2825b02ec27e87d321a20dd409642358322065405e41a5883e003423f414b83aa10f419d40f586da134411e82351ba5008e8188f5313e226cc07a88a5029627bc0118f8913d9008e011817b00f23fcc873881b05f63e3c13682f1201a423c59c8fed10a503d60a5817b00f212e428084631f1209b41b189ed015a069435f875f213e271c1c180f4850b01dc03c4279861a0892128c2ef0e8900e64e180391389090626789c6842b090463541fd89262cb20f0cdd91b5e074469241c7812a4a520c4c0a901bd0466472800d127901e6244899f001a267201ccf89001a257c4e04031811e00c201ac86713de0a5c5ea403189ca09e42318031210e138c26e828d082d00c6272838d011e00c417084890232062403c8035196e32fc0e383f9007231620e3cbb103170034576403587560e34047803105ae0b841518119031201e412885f309ba0a1401a81e103be071c0fe82150b1614bc98d8c52806b0a140c480790546122401882e1011e0e342728035164e106c01cc18b065d00d614283ab071a023c01882d705c200e41518119031201e4128800d06b6336c2ad834507f600d466e428587560e34047803105ae0b841518119031201e41288489050a0a360c59240850b0eac142800d06b6336c62e83f9266225aa142c5f317620a143718c5e850b0fc41fc8c6284a312246668cb3199e335c3918969195e062c62d83f917622cfc00682a112d506262728031011e0b8426e82790e6d01e608c82a3091200c417082d7011e118c24e82f500f232bc0e98ce11a1632f4669835b0312411c8d881e103be34048c88c4e8313046403c8caf03a632f401882d719a6023c670835b05c2342c24e82f5054612242318189236207841b78d00831300c416b849d05ea0a8c1708495267a1bf208cc08f09ca092c197403d807a3174632823d18b100f601e8251196900f611d8247197900e624d8495079a126c24a83f7079d00c61ac808f09ca09e401c81890aea023c0188407196a32f4146824706863162018c03903120b642ba808f071a0eac24482a3007a01e4657824b068632cc6388cb7196232f462c816b00620fe44368a9d15861fcc17e8785025501e60478968807b122466d8cb519c2066481c855b18ba32bc1fc886d0bb61fd442b860702324b9a01cc08f09ca0cbc1ac8079050a06242ba849b092a0d0c01e8c570072319499683cc8073317c01c83ab08ce126c24a823d0ab60f3463182b107e2319c1bc87f126550d6624d8495079d06260c483b906870e3489f41898312023c272827983a60cba01ec08f00790626047838d09ca118c26e873709120624006835908d609e45e38bb10dc60f8213cc46308361c8c13c834288d73194670816b18fd06261c6808f09ca137439b846303120d0c5818d0d08370fec1fc8cf70e46336a1fdcc5d0e4631a21f0cc5708da317a1accc8318d205ac672429185220d621dcc08f24810e3627184dd08220984209437b9ac235a41118d7486ef2c5c0288c3086e33284274435386a608ec33586611ce10d4e1a9865f1c3e09046dd43539c3609046db4011802211ba04fce03013e386a132c2c9046a099468e43358a7a14cc25e835284f708c46c640bf81e602fa085ce2104f635aa05ad0590986007c08585bf073e3df44b78977264a02d4102908725b209aa141c44b0505051e7a58463097643fc31086d9028e0cd4778436586fa3e8c84b877f0d4e0f8413a435789de272a127c43b258a4572115c22b049d0d4e161837685c710fc171434d888a418a1a5c1cf21190d1608492fe85630654158433f80460dc218cc53706890ace18583b884bb008c23e41f590e2087a0f5cfcf210e0f74135403f84a6))))) (q (q (q (ReplayFast.packedGroup 6 0xddc1a88101042e0a4c3f48faf06c20bec0c2814901710616244801d001a0a4c062814f08aa4acc9318a3300ca12fc098815e82931224025821d029e051a080c04b01d6087205ac0b9256a084a030c7430e82121c86f404b803a0034030841d009618cc76240a18cae069a030c48900c2031420e814f0142035c22083451d3600941b640a19ea600740068061014203141bb83510c7a084c08080b5256240c458a410189120074006814f09e213b458a8343067502d644b8f451f1e0074062800d06ee18f410981010886270405a8359200d02d624480c5003a4a1419d84a501690406244801d001a355c28c833b250a0d62050c0c5003a02e47a9843b095a0ddc1a880a081c312b421d80a1849e269428f4061803a00340308f5302922c5a030c17f0912035c20e801d001a27042228f53003a00343288b1706a23a0a00ec489003a27b40bf8472803b1224239848901e62b3405080d70e16092400e821d0c7215141098f5317b606143ba885d069a04047dd866f00ca02cc2cc85f300c202e4070817b14b901862818060803b1224124817b14ba0074844809981e602e404c92f4803b12245668213017605ec12480f30039092624480a101ae114422b82130483422405c40a1891205ec566801f042602ec07982530142007210ec48915ee00345dd40c589120312109c48905dd00762448a5d20b2361c5e2801d1da107f61ef86ad0171075e38984e8838b0a8c10941a78a62261a0cec4572425063e03a808082fb1224148808082c71a3c19f40b982c6003405c928a82df16b415940b98912058c00680b902f605fc51381d7031e2b7c7c482d302f902e62448163017205ba0c7c17b02c600340c7803f15b5063e2448163001a289c0a9934b02f9058e7c4848902fa3d4c0b1846d158240c40c7817b14a1063e2448b9b17461a5c5d287050d8e13e40928fef21ce37944058b9f060617cc2cc8b25055e1a1a0b1d05908d902e60c781770912075c0b184af001a02e456d92d710623e3c453418f801a289c9a5818e83270aec040418f801a02e456d416f9f1205f20b6c35105264dfa05cc16d001a3fe492680b915bd05b6006816315c20d444fa903115bd058e244838d173904fe10e8e848207122421440b9820602e409f800d2516003456c8a27073a4b9209fc30d04da05dc094c85305e1040e00680b920b2040c0bd8a268207003456b86e102860c047a98ae1033a04a431a8ada8173122419440b785fa020205ac489106202d406b800d1612053c5318eb5200e07b419d84ef06862baa05ac00d161212248918aeb0a3e3ad48038441067613ac05c8af6810340c424480b5001a3d4c555835101020a3455489f5034d02d624481fd01031224081816302860204006817f138e05b459480b7016a0ce404e81931a9902de2448163010200340c78b2b020605b459480b70e760904599817f003e04fc0a18b3123621b1c873816f05f618cc25a8800831f12240818081001a05b4594817f056e051c0c9848902fe058c0a182b7010200344e3810302da2ca40a3809d067235320b6c48901020034081801f164e05fc4e380b704822ccc0b68b2b0a0232e41898b3082db12240818081001a007c593817f138e10e41ec80b704822ccc09f870502c6063c09284ff0f2a200c40d839702d9040e24481c50982090405b857d01020034599817f138e4224593813f08a2040c0c18b2884831224040800d02fe41c40c98b25138e058c0e2801f20b22c9c595812d824a04b20e2c489010200340bf819302c6050c04e89c7067215f416282971a6d064e2448b25138e115c120801f165d058e2448081001a05ec51d4103891217ec38284ff001a0f6421b82a902c6200c43f8b2b07fe0a840c940b78912020400692748103040c0408a9d038a02dc55541c5838a288426280811d862a720e2c48904922a9c0408a9d003e0712124c0811f0e2a720e2c57d26962a62040d29b09122a64040814982f600fa040c489020614147ef8a9b010203cc1f58a990afa0a9c82c8aa10a220dd40e240818912040c2828fdf15361cec54c8515082e05242248153154e173c0408e94834f3e24553410389122a647a98aab02fe05ec01f83a5091213cc54e85030afa2a640d389af15562a7c222863502f628840c2877510ba092408181010cde19c454d8065016617cc2cc806189820f4c2d58060874b12242798a9d15322aa45558705091215f40d383a50c6e0d4492482fb24223b0a279c4890afa2a640d389af15562aa42fd845117ea12245548a991a0e2172247c493091e0ec4279446d891211b21b7c48906dd141e28383f9076211f2295c48915860144165436d9d8a0db44c342e59db609a211ec4070a5608f417283e0847b08f490b452b87e208f472245298df21bfc369830486cb08bc6fc408f811e0d920dac08f036908c6047823086f7023c1bd4235811e08d2164c08f0591099604782648503023c1404353811e0d4a04fc08f013d149e0478d26845b023c11641b1811e06c2057c08f015d0416047810483d7023c0f544cd811e133205ac08f0169148e04788d481eb023c07a4013811e004a1fec08f07f906fe04781be84b3023c12c40d9811e03621b4c08f06d10b0604782c0816f023c05b451d811e340a215c08f0855146e04787fc84d7023c1354517811e2ffa289c08f2575) (ReplayFast.packedGroup 6 0x43e041836304da1c7416280ed0d7e1d7a083d34b0039041626080b881b73f7c05c40978882253c4188e5e810f06f407982c51bc101ee574800d0579015e514800d048d010657d800d0521008604384fb0652085200dc1850036008402082f5056a041c135404182f60102025c4c1073e4c92020c041017203cc010801b030a007c025809721e209ac02b867900d5015e0c2801b003e008482c8041017213041cf83cd1f1615cc02b404b808202e407980210036061400f808d00950106010801b030a007c0bd804080970abc1604041875603cc9b8809d055e09aa010c1ab0172043c82c8041004235f400f807b098613141f981510096166406380eb05e9031e06d801d02e2031c096404b8096077a063c1270d2e1b1c0a7407b8a1a1482025c105021e01041f9864702a206ac3219059004206540c2801f056a0abc025807b03620c140634105821e01041f98151043206ac82c8021030a007c0f5874d020a0abc17a817b022a35340d8818c8357043c82c801b030a007c1cf84c10752478c423804904d5043e08780b9073e02ba087c0410a1a06ac82c8cb90042043c0bd80db003a0bd40c28d7d003e05c4363812d024e1a5c83e814e835706140eb412d841e0924096822c82e307dc10e812d0639053e2f7880b06ea091c0928214821f061400d8111021209aa020d05900360614134801f00820f74024839f021d02ce2ea81ca80970bd40c780b88083006c0c280bd04d202cc020804b0a0a414424b8117086219e40a740b381660ea405c801b030a02f4134801f056a0abc17a8bdf010201d40638cb909be454c0dd81ab0de64bfc0b841ab8cfa09f4321844b03b60c12063c0810e3e02e400e9309217902ce1d480b90036061405e8387008206c415a82af031e0bd2020c3a90036061413480b3017a007c02082b5055e01ea020cd7d03f202e400f800d018e2bb4933828280370734089824b00360c9c0e684df22a6138426e8191030a0b743438683191e190c0d5836706320e2424c81e880370c9c00f81cd0a02421c26f8185073e13041d486ad079a0164020867904060b74983812f00350c9e00f913f0226073218cc1910ad609d418c82a318e507360e681850cfa007c21686470c860c9a0a7ccb9003a0abc0408fdf02f6053c19590bd01710c9e0c881ad064d01c62448070830f12240c340178912005a09bc489026d069624481a4829712240a54035891200d208cc4890231045624481148573122415c418d891206320fcc48903f109ce244827280f7122403d408b8912022a14ec48905390aae24482aa80b7122402d42cb89120b2a0b0c48902c1075624481d4835f12240d741db8912076a19cc4890f810ca6244850a8077122401d43238912107a18ec48925050c0e244892285fb122446542ef891224ba15fc489057d0b1624482c485a712245d942c989122e9a15ec48917590ade2448baa8567122456242a189122ed2148c489177d0a362448a54850b12245db428189122f02132c489179d093e2448bc6849312245d842478912294a116c48914bd08a62448a58843b1224530421789122b2210ac4891585084e2448a24841f122456741f789122b420f6c48917a1077e0c28686839b3f7c65c84b50ad6454c15185cc834f0b2413284b7044211fa0c2c50d030a19d42908497015d06160c2867722ce044c29084970862139c0f241858d0a191c0c281670681061628686850bbe153429b801f085a0c72096c44b02590516269820f0101024e363869709ee021e38291cb0289015e82c801f0d0e015c2bc8f8b056a0abc2b640578086016487582248073144c74e40238912008c0068038804f021c0138057080e459c23540578546015a043c057010e009c08581ff0cfa0fcc1234087804e01f202bc05707ca009c043840100fa10242018371042a1272043c02708d5015e1f2802708d6009c2d5916707ca08f2013c40b081a009c02b8991010e0f9408b8092810f015c20682bb010e15dc2b483830179024e1f180bc810f103402b802705761a1c2d98093046d015e02483ee804f122420684050092102c75d8559093611a42318031050208b40c28195015208a415f802707b6021c02b41858ab20614018c46300621e1a0c2c40d022e0a020a7c0b900ea0a120a4c48905790406191801c81af1224568805117a1024604880b8818b0c1431d40b5839a077c6f1406187a202e2025c4df09ce13a200ec01d001a012c10e8061016a03146be803f162d0316244801d001a04044e080d7016a28cc030804b043a05240629089013302e422b8098829300740068148818b122400e800d01ae04044e0821308a23a1204ac095017102d60bd806189120314025821d003a003403080d7029e0d5c75a80b504260cec58a83df08c6474a0a7c489003a003403080d710623e3c81881ed102207da0a4c35103ed02d624484f1003a00340a7835713023ad453190c1042602e419d8359070a2702030c48900c20cec06281491d6a3e5405a41498096087400e800d06a2493458b40b5803a012c10e80eb042e0a4c1b08f5309120bec062806106761294025821d06ee02d4109851703da3f2c36182f2816b0314025821d01d6085c2278e8480c3031408082171ea60ddc0a4801d06a2012c10e8899107a018497d93030c6602d20a4c04b043a007407780ed1ea6)) (q (ReplayFast.packedGroup 6 0x2e203dc18d00f6064e7c4801c80f7019c03d800d03263d4c1698fef02f6015a0c9c6e100ce41640914067806a0634006801f1ea60b4c03380b90d22205c4098faf112a456c00e831505c60202033c00d003e3d4c169817b00ae033400e915b112216b47f980670fda0d8a0b7c16f005d02ee21c80bb1bde361a0c6d031005d062e19084908313195c0004185995a0b92055c0ab043d060e021852704023f5496c409f813e0d6c11d82231abd05c62718031082101561e880b902e2060c02a8d3683070ebc1da8d3482e30f4405c8e311a720ec4716416f864200720b1ceff0f0d058674a83b31d1505760ce801c82a30b1c164414f8566110410b4125853a110421b82b682070854227821680fb1114228807d001a0b2204cc6870921025e22a844b059501a6118850e805f3e24017403582fe008a017c069001a025c132817f004601a4006809704ca3d4c017821f003e092400d81d5087202ec19481f9006a0dcc04c8814806b01a47a981f9001a025c132802f043e006c0ea801f0492008c0818125087246cc08f9003006a1e52092c069001a025c1328f53005e087c00f8249003607541ec8023087207e400e86c7029d040e0118069001a025c1328f53005e087c00f82490036075421c83d9065207e400e86c7049e117c0bd822d024a040c0a7c4d916bd040e8018795022e118204cc803006b2034901402f9ea607e4034800d0cae040c01a8023012e099400e814f03aa02641248451017600bc05c84c1030500be31b88e710ca05ec3be802f04590266011817b21120264116414f801a49dc34c82410491040e034800d012e05fc132409780a201a604b806900ff05dc011406980d205ec04b406980fe02e41078b0b25f6115441e8faf00d21acc040406980fe02e458592fb106e218422a81030daa025c18b8f5303f245ac03485991f760582081c07f0172025c7a981f9041e0074081802302f62c2c97d811990623e3c5b381178e06020a081c177012d037e886808280ff025c0bd8b0b02ee008c7a981f9041e0464097807f05aa0d9c0ea4097812e28d40bf8023041e3d4c0fc8f89003a0c048fa86c7162246a400d81d4812f28d40dc80eb03aa2c2c06f820f0e76025c31e8b1115da002600483fc81bf3d4c0fc40cf835a09aa053c4c9017101f6228844515c5005e1d580170866034202ace2b076638c2008c0030ede1d940088ddf04e237d2008c1c90ac1003e008814f001e029c15f81f302de040a024c0f302050046067800f00920afc00880df00fa06f40f381fb00a9037e00780490205033e024800f019e009c08140cf80922d0202ac05508ed0126008800f019e009c15d83e501be01240c4827a81bf003c06782bb07ca004403e40cf801e045c00880df070e004419684910bfe17f40c5815104d20cb441286650cb614740678585037e039476d40df802201f4008832d092217f42ff80df0316054600090890eae1e1a06fc57301be013c35e9139030a0e6a06fc01104d212441f9832d104a196c067c4d5048a133a055c1f5001a06ba008c011014f044400740118022040c0074011814e003c013867b193202ac008908708d502ae33d815d08f20cbc23e83f9076a03dc05c802305ce12ec15d8062814f003c2068211014e02ac33d894881570efc0d58184814f084400783a3073e1f62007c1c7001e029c024840d042215bc78d84bb08ba037c0558151019e0e841e0818d191a064a0a8c3bf08b60c1c64640cf838e003c053840d1682084478d84bb244a25241fa8406814f029c067800082970aac165843701a30a140068af2819f029c00781c701a2053c2b2814b077e08fc20780cf01b5052e053800f02960edc22d414b82a6003c05381ab029e3f7c91740d1838e003c1f480a70922053c06885b70b0a02e40b8848e81a3053c053800f01a21304261922e81a3003c0538ec320a20efa067c48f034e146c0e583b1044212f2053c0a703a2071a053c00f038e029c2238406801f003c011828907e1003e19681c7039a06942488163036a16140a880d1019e075c2b4933b08163bac19681b502c616142fe8235069e1adc00781db02960a2c24941d7834a141c05c4151839a12440d280b9065a071c0a881d70f6619a424741a5839a069419641db860e406a0ebc32d092603d4113913f090506960009089098241440d241cd838e073401381d18a0e08f405c814f1e6a0fd20a8c0b9038e133407a8151076a3f7412c41cd838e08f489f823682a313341968151091d072e27a83b10905071e08d810a8317062c19141ab8a0a00020c9c3c70779063627085e1060e0a6208dc11b05bd06167ef800082e311f433184d082670b64099415d82ba11e41fc81d107d9057615a82af057e008c23c83f907da11f407b832f0332097c1f0815d0659004600892a280ab05bc0c9802308f20fe41f6847d01ee0154197834b0f621f744c6825f065905be1f6867909a209fc237416382c619a432d84da82c7124c32e84e482a303d411c83b10979053e1e88523017104b68f880b8824f096c20a40b7873e02e2011c02307f501e62cc859f038e02e201dc6e70be6058a011d03100463d4c0bd807920b2229400689c513861c1439d800d00460bd4248803b0eee049c1a880b72491049e25584f700460bd4248881102de2242011cf532062008a08ac5fd0661) (ReplayFast.packedGroup 6 0x15dc0c882eb0062000419980c50306066434340018062138406d84910062037438d8713054615dc038804f010202342de82a500021b04029805c80e31c4c248857703220bac018807b01ba1c6c27382a30612027405784310f22020401782a500a600e4037c459088a0342029c26104b6079c62a404f8e2612440c882eb0e3a0a8c02780530102007415285a108f238fc12d805d810200bc00e85a11f19014e270819103de0c6a027c19105b214a462440318e260a8c0278577023a0204017803100a60ccc0bb807503620b6417086b708ea35040cb807080a700c41518577009e04740c882eb00a6161c07592eb0d6e0b5c7ae40538546020424885a303220bac151808107d6353c72a807500de01dc0698d8b00061dbc3c1812b1b4a0b5c17081391cc60cd403840318aee013c08e803103220bac02982a300ba05de069818280a70a8c2bb804f023a0644175803100a601760bb809b097e1b7c02e405381a60a8c04084910b4616ac029825b02fa38fa0d0c76f0ed63bcc16685250341085e14b80d2829f1dc40654103855a124200dc1ad020610e400d820c801300240a7401180120042081c009020505f6004817c842b0024139408b8012022a0bac00902e903f600480fc8427002419c4037801200da108c0090eb904ae004812a841f002417e40cb8012032a001c0090005083600482b28403002451741fb80122c120fcc00911f507de004821283eb00240fb41ed80122c320f5c08f092a198427241e99ab6349407b8dd48393072403041e79ad603dc69e4055852e01520f0c105097204720efc58d0b1e12820e6c43f0399077604a81ca83b7029c25f811c83af0c7c04a81c483ab141406d41d1803612420b8c65702e1017e290805f0209073622a80d0839701ec05c40498cae01220e4c4570031070e02380be837f08240b841b98012085a09bc16d026d06d6004822a835f002419e41ad801208520b5c03302d63cf2064c0c9092101c6004807083570a3c0d3c6810921031e063849083070ccc2d540e781ce060c05c4173854e069c2d0817282df4d64958816e834f20b47da8c50803f007c24841938922031c0c9413182623ada0d2c3330921064e05b80e682ff0abc24840f380d602dc05c40e381724784071409b81e6026a078c0f301e105de07992be82e303cc162416181e606e2048c0f3057d008e048802281a7034c01141098212008a072c0e500450446088802281c318fc070414d82ce0d220a4c71d07cd03fe0b380fe828f13740b8413ba06208fa058d03101610436818810c826f27fc1694129a0620efa092d0310909048e818841881370eac04d411d87560e4a087c3ab071d03ae1d585ce81730f4c05c40e7879a02e2071c3cf017103761be80b881af0e0405c40cd878202e2064c5c30171031e2df80b8818b16c405c40c186fe02e205dc5b9017102be2da80b881470f1405c409d879602e2046c3c9017101ee1d080b880d7131c05c400d851a0034515405185a60034577404b84ce0872016c337001d00660b08d4c802707840e181dd01450026004800d005a004c181817f02f63e24136808320621c6c146801d0a1a214c10d802f05e20be41c882fb06161b7c537808104ea0a8423d87ed0171004e016801900960edc35e909f251e04ec1dd81531dc203ac00d81830402240c16d91f10586487c10380128097006401684b90a0203ac00d87570bba0d8c08781ad04b900667c48f53005a006400e801b043e42240758023003602e4064819c803300b40bd80eb00323d4c818801b043e008c02880b9098247c41d48fdf00d6108c88e910908550066016817b01d6006c00c811d011a0c2c162809d09820e7c02580d9206201ec36e8394811b006408e802d02f608348188f5300f703ac011801b043e014405c806b06ce49fc621808d1e21014600e800d0b3e031a00cc02d02f603ac1298018805b40c4004805101a200b4033c0eb004500b6006800900a203440338f891ea6035c00e802f06de18dc847889510c2224401682971d62239c29580b9059e4ad425d837d18ea3bc2033cf8900120144068924d003a019c017800d01ae052403d8891005a020c07680ef01d60c4427082f70372030425f819680f7423c31980eb037202bc186900c80cf00bc028800901a2493400680d70292051c1cf8067112201ec00e908f012718cc057407b9e961b5426385bf018a03743c64067819a00b62d6800d00a20a04017801d1fe63fd401682288013019c00481b9083a0c34094826c80133d4c03d80090922110431c841d068901ee7a9807b005e0024248863900ce107400683b7024a0d1203dcf89003a019c00682ef0012124431c841d1ea619440f680931a2201ec15b817701c6034c0738137029a0bdc7f7812281271944268406d8b8a02e2004cf5300a2019c006806d00120ada036c067001a07b431f8093017201b44098895206200bc8ad81928127063403380930176014425d84631f7a0034177811108ca0da205dc00d00a20a02049c0bb1f1218fc088801d09521a5c363915b0126224c2f9882d21761a1a05dc067001a035a033c06707d610740bf80bb004500ee36383990b3e12cc44290271fa620b4381803a82d3054c017407b8bf610dc1ec84fd0e0a108415481692725019e03d80671ea6087c20e800d035e19448448e9b087a))) (q (q (ReplayFast.packedGroup 6 0xc22b800b002205c404a81608017007c002800307d6011c0f480390016345c6a780f90aae19940f38d5102e2459c69881bd0369002e01c8003002200140e480470032062400f81e90016035c06080fb01ee079c414817107ae03fc0b080e503b6077201cc011008e00640c48003003e07a40058039000a0edc62a8e9502e200740b081410eaa01e2005c01f091a001400183eb08ae4bcc6c38e951a9a368c01983b900e605ac3d4800b029d00e6023801f000a00e2023c01f091a00140018001005a015201cc06b01e6072c0b74019803200440028003007202dc05c8031814e058200cc00308ae0014018804705a20062023c00308ae004400281610df23534192818e8063000c002815c8023011c281801f0afe00c41ef841300860eb40084031891a007c2bf80050a060f7c20980010092164402f800308ae05148b3864b04fa00c46a6807302f6013c0fb405f800a04b2018c48d003e140c1ef841300020014018842f020a02e2018c01f000a000c1f584571d0235e470380311b99012600f857f07ae03940249167130d012600f85030afe0eb406c835d05da119c800401f8092007c28180050006036c761819d00ed012600280710092069404c404980e203540018167042e38dc0378367025e0582023c01f00733d4c8b8402782c2000a002c039000605840238027000a140c06280eb01b5011e01c8003003e058201cc17b000a02bc0014027800a0c7c00280270a06082c10380db003e140c001845700be38dc15381f6804f000c0b0831f0009005603180b4801f000c22c8457048206e2002c0050006003c00a80b101e207f47e883a71e82009c0bf808102f2318404d402780063f940ff80910059005600281a5000a03740078015032200140a6856b05d6009c12b81e4804f042c0044015800a069405e8015044a159c41382b0802b0014056400f800a005400780ad003e0edc00183eb0162011c0138001005e073474c8dd51d3600e42ea82d10352368a023c01f0006073405884151fca0fac23e8e991baa3a6c74582430165005600280150ad6159c112401581e203a42c2823506da3314174400f800a023405d800f09c24bb400a836d198a079200ac4e10029003e002800f000a02ec046801502ce0baa00ac0050176023497680ad0162209c00a841a801f02ec04680f101d208d41b68cc50caa02f40a385e8800b001400780470091003e2c28549001d01262c2898702460ba2002c0050006115c1f58459088a0122023c003000a115c222845907d6011c024c241011d011e10d8585001f3d4c07240058006001414f800f1976012428d8069013e011c207810d029202fa024c005001e0274024889a813b1594095404981520014001800f038603d2007c0490005001600783b7013a0664126825f005e3a646ea8e0b1ca617d42fc8004813b00a4001400f8006003c014c2971c6d003e014802d22ce0fac6c38dd5001e382a014c3b7005e02740018415000205c40de813b1d32361c6a68dd508fa39842fc8029033e1e9c3ed8509035d00de32b803680130024248416f8cae0612056c0ad0921006e00d849082c705bc248414d98fa1242055c657015503ae32b80ea817702ec248413b8cae06fa043c657010d009e01384908267195c1bc412b8cae04ea012c657004904a60a68490807f00fc248408b8cae022a086c6570219049e32b8128824b060424840fd8cae03f2091c65724fd04763fd84908237195c90e410387aa1242078c679092103a633a849081cb195c32640dd8d061242069c67d0921030e1c58490816319ec24840af861a0582052d069003901de261801c807b080c104826a806f43640d940318b3a06d2015c2950371003e0198037014a0682001c1111ea6003c0158035000500ae03386508007003c7a9800300ce12440558e47015e3a6a007c0d300560026199809c8007000c38c800301a6003c088809d00620eb41eb80d904a1000e0078009000200c40fe80d30222027419983eb015600f46c78ddd02fa06f40014009806207f400780d3022202741998491075a0f5c06c848104820944055803d068a0a54004403d806207f400780d30222027419980ab1c8d00c600780d30222027419980671ea61942016c001024d003e088800f01a600ae013811b0829003e818802f01a61244145800f005a00ac01881fd066e01dc6b48e3b045e0d4c0e98df88057034c007802d024a32b405885df04c60394015402d81a60b741f981aa801f1244818802f0bfa003c16e889b007a0cb41f9826f066e030a007c491051640c40178565024604ec0fe826307ee003c016807706ca0dea061c503018503361f884790cd611f2062c6f51d85030e0dc845303fa002204ec09d082902be21e8453052a0a12056c3330d050276000826a8007030c001408f859607f4068408d818a1242041c685020501ee02b800d00960d448ee40778c720832038c24d04d9017631b81f480a702b402c80f0809f0d44025403183d6023c335866309ad0006000908700620a8c07440318002421c286813280471bf406684a08023078429040018106138401880db0062000406985ab04b605dc0e9857703220bac03d871b0e32139c1f580230612162c04e84310156391c6a980111b1d008e38c8001006215dc0c882eb00f603740118163030d008e01181868003) (ReplayFast.packedGroup 6 0x4c00f930b106e218401f80251d3600c4030808b01710186045809480633b1404d808b016d00962fb863300c6025405c8061107602dc0128030809b4c2c41b8861106a20b42578085002e1bb437485f30c661b0c363868f0e960e1c0384009a0620024017401380f202240094045809a04e404e4023864a132c0368095207602e4030849f093601140114051816e026201bcf5300a1000601b8000805700ac00040038002000c03d405d80ba000201dc03b0001027e0b9800080a3000c028409d8006043a04dc0ab0001026600180e6812f072400040938006038a048c1710001023e00191e08043000c010408d8002000c0a5408b833a0002044c133000100960128000810f000c10a408585360002041c08b000101f60b2800080f3000c165407780064c72039c1d9000101c600180fd000101be042800080d70844000406986d60002031d07b0001017e091800080b7204400040599302000202bc0010006046a02ad2270001014e8a38000809f3ac400040498002000c8ba40479f760002022c00310d5010e8b8800080831684000403f854e000201cc637000100ce2fd80008063000c789402d8006015a014c44d0001009e2288000803f1164000401b8b3e000200cc0030359005e338800080230a5c000400f8ce60002006d34b000100260018001024e0452002cf530002000c228800500ae06b402881070006000422b845108b20b2c082807d016e1b5406f40058002000c228845902f60b2a000c0090006000400d80048013000c7a9800103ea06b40068009041a18fc980883102f606e410a9201031612bc00e4009801a21cc00081d1001200347a9818d000607d400e86c7037206b467a88330b5a20c47c7820f237e3c2486e81f904fe09dc67f84bf1be238dc31080ef01da06ec0f881308013074405b811d001e00bc00680a7000206e47a981f50012007404990dc801f000c00680a7000206b40dc84ef1ea607d4107818b01ce00742cc80bb011a1b1c6d4827505f6209a006c003000207dc002800d00e606b40b081d1041a129c82c81f8801b0014000816103a208347a981f5020a003400e8cb919fe18fc74d81df198a044a006c003000206b4002816103aa00bc0e8820d1ea60c4c0fa4001800a00440b080030022001400b80970526003471b800102fe0202000c0030022001400b809700020b2c14980751c6e3534058914322b23a32006c0030022001400b8097001a003c45d8080801f0c7c0bf81c4801b003c0448011002e00047a981ed06a2003402d812f06cd003e040801905f60bfc0074019800600440028017012e00047a981ed06a20c3472d40178006006400880010596001400b843901a202dc08e805b003e02ec0468347269209d200fc003002200041658005002e10e40688019003e002400e80b71ea607b41a880b9012a020417f830d1cb9002600180b7018e002407986d5062e412c021848b1219007e00881610009006600880310009005e008800100273d4c76581ec8023000c0e8800505263d4c0088051008210e40bd8e37009605fc1af930703360202008c17b007d0006000801d061e0004007d0730039000600180051ea6000417d830105fe0204008805100964c0c41985ad0546003c0e081fb0272068a008c00300020bfc040800506a227d4017812502fe0a8c13580bd015245dc02281a28003001400088791e8a4c0c00c40018026001428a80170032113c9818833100a3de4008800102da1a3c7a9800502c2007c8fe81fa803f1a5c0c64017802e004a00cc0031ea604dc00240178d1e001428a827902c1004e25780050a2a1bac36180af05e50046002903124a200ba007c17f0192075a006c0030596034400b83990c7e3f6c0b1400b823e068a002c1090222002c002800f0252000c0d681f5036e019c106400b80fe000c00580051f12007425780671ea60034008815106a20382008c11919e900360018041203e0142005c003000a0444006800b1ea6014421a813f08f9002e39d800d083a001428a8f8902220ae408481c70016004413580dd00021954046806080230074092895f005d003600180051f120074257811100ce054400684ef200e20c441a8f8f105a3d4c02086c706a23c248f69359005e16643198125034d001601a8004801f030c067400b8436040c16e40059f123d4c0f6800500fe080400e830102ea044415c806701a243841a88e5d1a8e38a418581e3010100260358192800f083431f81f4800b00d40dc4003801e007c24680070012002c0bf802d034a001400180810022318402c809a802345bc009400f803e123400381a5082a0304004817f0102123400381a5003e00240168269001606540bf8005000645bc0098369029a014a005c007034a00140694007800a000c003800b02e2020a005c1bd000e003c00581fc801f003c0bd80a1000601bc00380ab1d35003e0de8007004e140c06d800b8006115c00f848d000a0fac04184251b0e3a5401691670b3a37540da8e0a800f000c0078029001e001474a801f1b0e002c246800307d600b40b89183040a37540de8df11cc200cc1dc87a10f521eb43b880cb000e0d2a007c00b0022007c002800308ae003c6c5866b1ad605c404a8026801f000c22b800b0022001407c8019019a38fc0138159012a385c007808122de073c1aa80868033)) (q (ReplayFast.packedGroup 4 0x3d4c00480050b32000400d800b000500360048f53009600b401f806b009e40cc02d40099f1240c4004400b820a0142004c01d001200347a980708013001400e804101020c0401f830b1cca385c02b826c800b001401f8009206200bc7c4801d0602004c04f800f0102217c00590cc80270074019800d006d0026818802d000a00fc0178033001e21747c78f5300b6012a000c03f0026007c00480810002005400e8041009900563708161020200fc00480010122385a000c009010200042cc816105fe0292000c1610012020417f801d09960bec009801f007e00540aa86d5046633fc1e18001012238c2000c001014500560b0800901020bfc00e84cb05f6004c00f803f02be04d409c8081002e01d4049849f0936024400a4017812234da004c1610026007c004803f002e128c26580a7097e056c0ab851f003a006c03b8835010a01bc15182870d1e11c41b9855b0062025a00bc161004a00740118325007a057c022809702c2009400e83250046004c02c883710c220f43f4801f007e166400b8509007e0d8470a81f304fe37a201ec161004a00741928155084d00960b08013003e002401f84af261620f441b8faf10c200942cc8085002e17cc0308065202200f2030c5f7054620ec0478dcf006338dc6ea8d4d03e604846f8402582c2) (q (ReplayFast.packedGroup 3 0x1cec0dc808700ce000c01c801100e601f412a885c800f000c0a1800702c206e401484b1224a20c4406800300ce01a4106400780161cec0048007041a003c00e800307b20034828803b0209003e0018009041a00d4029816880130024005873b00ba3a6a004c6330016003c00e800d0026225443080350006004402380550011004e3638633022e1cf2007c0030e76017c0a9802f009200cc74c400d80061b1c370802f0066008482c82128017000c0138034801316640054003831a0064000803500fe01e401692e5000620c2002cf5303e9000e7c7805b006d0006000817b001a00bc000800302a60072001c00d005e) (ReplayFast.packedGroup 2 0x2001c01a4001800200247a9800700ce044404d8043000638d2000c02b1ea6001c00081ed0222001471240038006020a000c0010119000e09e8002801300a4001400586a20012000c0050002019a003c001000b001481880070e7607dc02e817b005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31797 : (runProg 6 (evenMask 217) (s31797,get4 s31797 0) p31797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h64 h78 h79 h87 h90 h91 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u95 := (R u93 (R u91 (R u79 Z1610 79) 91) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u79 Z557 79) 91) 107)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u80 := (R (R (R u79 (R (R Z773 u75 75) u77 77) 79) u95 95) u111 111)
  have u71 := (R (R (R u79 (R (R Z776 u75 75) u77 77) 79) u95 95) u111 111)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s31797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z4884,Z1029,Z1029⟩,⟨Z1968,Z5835,Z1968,Z1968⟩,⟨Z2752,Z7598,Z2752,Z2752⟩⟩,⟨⟨Z167,Z3874,Z167,Z167⟩,⟨(R u23 (R Z1169 u7 7) 23),Z5045,(R u23 (R Z1169 u7 7) 23),(R u23 (R Z1169 u7 7) 23)⟩,⟨Z2205,Z6222,Z2205,Z2205⟩,⟨(R Z2889 u104 104),(R (R Z7803 u95 95) u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z4307,(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,⟨Z1432,(R Z5180 u78 78),Z1432,Z1432⟩,⟨(R u109 Z2356 109),Z6674,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4704,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1770,Z5496,Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R Z7022 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1096,(R Z4905 u78 78),Z1096,Z1096⟩,⟨Z2017,Z5858,Z2017,Z2017⟩,⟨Z2778,(R (R Z7659 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z194,Z4010,Z194,Z194⟩,⟨Z1218,(R Z5082 u78 78),Z1218,Z1218⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R Z6346 u64 64) u128 128),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨(R Z2971 u26 26),(R (R Z7845 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z466,Z4560,Z466,Z466⟩,⟨(R u90 Z1454 90),Z5325,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R (R (R Z2482 u104 104) u111 111) u128 128),Z6788,(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩,Z3165⟩,⟨⟨(R Z908 u26 26),Z4742,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1818 107),Z5758,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,(R Z7281 u104 104),Z2646,Z2646⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,Z4949,Z1112,Z1112⟩,⟨Z2057,(R Z5986 u89 89),Z2057,Z2057⟩,⟨Z2815,Z7682,Z2815,Z2815⟩⟩,⟨⟨Z267,Z4111,Z267,Z267⟩,⟨(R Z1250 u87 87),(R Z5148 u78 78),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2273 107),(R (R Z6489 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2993⟩,⟨⟨(R u43 Z521 43),Z4586,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5396,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2513 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z991,(R Z4765 u78 78),Z991,Z991⟩,⟨Z1866,Z5774,Z1866,Z1866⟩,⟨Z2672,(R (R Z7452 u64 64) u128 128),Z2672,Z2672⟩,Z3540⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1140,Z5020,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6077 u104 104),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R (R (R Z7758 u64 64) u104 104) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R Z299 u78 78),(R Z4178 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1353 90),(R Z5164 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3052⟩,⟨⟨(R u45 Z625 45),Z4672,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5465,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6968,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3351⟩,⟨⟨Z1007,Z4859,Z1007,Z1007⟩,⟨(R u109 Z1924 109),Z5792,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R Z7504 u95 95),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1034,Z4891,Z1034,Z1034⟩,⟨Z1986,Z5841,Z1986,Z1986⟩,⟨Z2760,(R Z7619 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z181,Z3878,Z181,Z181⟩,⟨(R u23 Z1204 23),Z5049,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2214 43),Z6298,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,(R Z7819 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u71 Z381 71) 80),Z4332,(R u80 (R u71 Z381 71) 80),(R u80 (R u71 Z381 71) 80)⟩,⟨(R u91 (R u90 Z1440 90) 91),(R Z5184 u78 78),(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u109 Z2361 109),Z6690,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4711,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,Z5500,Z1775,Z1775⟩,⟨(R u113 Z2604 113),Z7027,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,(R Z4913 u78 78),Z1100,Z1100⟩,⟨(R Z2022 u7 7),Z5862,(R Z2022 u7 7),(R Z2022 u7 7)⟩,⟨Z2782,(R (R (R Z7666 u64 64) u95 95) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1227,(R Z5086 u78 78),Z1227,Z1227⟩,⟨(R u43 Z2245 43),Z6394,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2979 90),(R (R Z7852 u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z477,Z4566,Z477,Z477⟩,⟨(R (R u93 (R (R Z1513 u77 77) u89 89) 93) u95 95),Z5375,(R (R u93 (R (R Z1513 u77 77) u89 89) 93) u95 95),(R (R u93 (R (R Z1513 u77 77) u89 89) 93) u95 95)⟩,⟨(R u49 Z2495 49),Z6801,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u90 Z924 90),Z4748,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1833,Z5762,Z1833,Z1833⟩,⟨Z2651,Z7399,Z2651,Z2651⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z4961,Z1119,Z1119⟩,⟨Z2061,Z6002,Z2061,Z2061⟩,⟨Z2821,(R (R Z7687 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z271,(R Z4126 u78 78),Z271,Z271⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5152 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2277 107),(R Z6518 u89 89),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3007 43)⟩,⟨⟨Z579,Z4616,Z579,Z579⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5404,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u113 Z2517 113),(R Z6863 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨Z995,Z4791,Z995,Z995⟩,⟨Z1878,Z5778,Z1878,Z1878⟩,⟨Z2676,Z7458,Z2676,Z2676⟩,Z3551⟩⟩,⟨⟨⟨Z148,Z3847,Z148,Z148⟩,⟨Z1146,Z5030,Z1146,Z1146⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6094,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7778,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z333 71),(R Z4184 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 (R Z1357 u89 89) 90),(R Z5168 u78 78),(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z6598 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3074 u64 64)⟩,⟨⟨Z679,Z4681,Z679,Z679⟩,⟨(R (R Z1673 u95 95) u128 128),Z5469,(R (R Z1673 u95 95) u128 128),(R (R Z1673 u95 95) u128 128)⟩,⟨(R u113 Z2551 113),Z6979,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3359⟩,⟨⟨Z1017,Z4863,Z1017,Z1017⟩,⟨Z1939,Z5815,Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R Z7525 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,Z4896,Z1039,Z1039⟩,⟨(R Z1990 u104 104),Z5850,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2769,(R (R Z7635 u89 89) u95 95),Z2769,Z2769⟩⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,⟨(R u23 Z1208 23),Z5053,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2224 43),Z6314,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,(R Z7833 u104 104),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),Z4357,(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,⟨(R u91 Z1444 91),(R Z5188 u78 78),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6705 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4723,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,Z5505,Z1780,Z1780⟩,⟨(R u113 Z2614 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,(R Z4917 u78 78),Z1104,Z1104⟩,⟨(R (R Z2043 u104 104) u111 111),Z5867,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨Z2786,(R Z7673 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1241,(R Z5094 u78 78),Z1241,Z1241⟩,⟨(R u43 Z2249 43),(R Z6450 u89 89),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u90 Z2985 90)⟩,⟨⟨Z489,Z4572,Z489,Z489⟩,⟨(R (R u93 (R (R Z1518 u77 77) u89 89) 93) u95 95),Z5379,(R (R u93 (R (R Z1518 u77 77) u89 89) 93) u95 95),(R (R u93 (R (R Z1518 u77 77) u89 89) 93) u95 95)⟩,⟨(R u49 Z2505 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3206 u128 128)⟩,⟨⟨Z936,(R Z4753 u78 78),Z936,Z936⟩,⟨Z1850,Z5766,Z1850,Z1850⟩,⟨Z2660,(R Z7417 u104 104),Z2660,Z2660⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨Z1126,Z5012,Z1126,Z1126⟩,⟨Z2065,Z6018,Z2065,Z2065⟩,⟨(R Z2837 u87 87),(R (R (R (R Z7711 u64 64) u89 89) u95 95) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z286,(R Z4158 u78 78),Z286,Z286⟩,⟨(R u90 Z1344 90),(R Z5156 u78 78),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 Z2300 45),Z6550,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z590 u16 16),Z4628,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1581 23),Z5410,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2523 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3322⟩,⟨⟨Z999,Z4797,Z999,Z999⟩,⟨(R Z1886 u104 104),Z5782,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2680,(R Z7474 u104 104),Z2680,Z2680⟩,Z3560⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,⟨(R u23 Z1152 23),Z5036,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2177,Z6186,Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R Z7784 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u71 Z349 71) u87 87),Z4254,(R (R u71 Z349 71) u87 87),(R (R u71 Z349 71) u87 87)⟩,⟨(R (R u91 (R (R Z1407 u75 75) u89 89) 91) u95 95),(R Z5172 u78 78),(R (R u91 (R (R Z1407 u75 75) u89 89) 91) u95 95),(R (R u91 (R (R Z1407 u75 75) u89 89) 91) u95 95)⟩,⟨(R u45 Z2332 45),Z6634,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3092⟩,⟨⟨(R Z694 u16 16),Z4686,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5479,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7003 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3378⟩,⟨⟨Z1021,Z4867,Z1021,Z1021⟩,⟨Z1955,Z5823,Z1955,Z1955⟩,⟨Z2731,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2731,Z2731⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z4900,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1994,Z5854,Z1994,Z1994⟩,⟨Z2773,Z7653,Z2773,Z2773⟩⟩,⟨⟨Z189,Z3886,Z189,Z189⟩,⟨Z1212,(R Z5078 u78 78),Z1212,Z1212⟩,⟨(R u107 Z2229 107),Z6330,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2960,(R (R (R Z7839 u64 64) u104 104) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u80 Z396 80),Z4368,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u90 Z1450 90),(R Z5192 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R Z2457 u16 16),Z6779,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z904 u26 26),Z4729,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u43 Z1789 43),Z5754,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R (R Z7237 u64 64) u128 128),Z2628,Z2628⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z4937,Z1108,Z1108⟩,⟨Z2053,Z5871,Z2053,Z2053⟩,⟨(R u23 Z2797 23),Z7678,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z261,Z4084,Z261,Z261⟩,⟨Z1245,(R Z5098 u78 78),Z1245,Z1245⟩,⟨(R u107 Z2269 107),(R Z6469 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2989⟩,⟨⟨(R u90 Z501 90),Z4578,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1535,Z5391,Z1535,Z1535⟩,⟨(R u113 Z2509 113),Z6824,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u91 Z982 91),(R Z4761 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1859,Z5770,Z1859,Z1859⟩,⟨Z2666,Z7429,Z2666,Z2666⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3817,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1133,Z5016,Z1133,Z1133⟩,⟨Z2069,Z6054,Z2069,Z2069⟩,⟨Z2841,(R (R Z7740 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z295 u78 78),(R Z4168 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1348 90),(R Z5160 u78 78),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2311 45),(R Z6570 u95 95),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u80 Z608 80),Z4652,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1630,Z5415,Z1630,Z1630⟩,⟨(R u49 Z2527 49),Z6941,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3327⟩,⟨⟨Z1003,Z4809,Z1003,Z1003⟩,⟨(R u45 Z1892 45),Z5786,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2687 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3601⟩⟩,⟨⟨⟨Z162,Z3863,Z162,Z162⟩,⟨(R u23 Z1159 23),Z5041,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2201,Z6206,Z2201,Z2201⟩,⟨Z2873,(R (R Z7790 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z369,Z4296,Z369,Z369⟩,⟨(R (R u91 (R (R Z1412 u75 75) u89 89) 91) u95 95),(R Z5176 u78 78),(R (R u91 (R (R Z1412 u75 75) u89 89) 91) u95 95),(R (R u91 (R (R Z1412 u75 75) u89 89) 91) u95 95)⟩,⟨(R u45 Z2336 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 (R u79 Z809 79) 80),Z4690,(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,⟨Z1754,Z5487,Z1754,Z1754⟩,⟨Z2574,(R (R Z7010 u95 95) u104 104),Z2574,Z2574⟩,Z3394⟩,⟨⟨Z1025,Z4878,Z1025,Z1025⟩,⟨Z1962,Z5827,Z1962,Z1962⟩,⟨Z2745,Z7575,Z2745,Z2745⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,Z4886,Z1031,Z1031⟩,⟨Z1975,Z5836,Z1975,Z1975⟩,⟨Z2754,(R Z7599 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R u23 (R Z1172 u7 7) 23),Z5046,(R u23 (R Z1172 u7 7) 23),(R u23 (R Z1172 u7 7) 23)⟩,⟨Z2206,Z6226,Z2206,Z2206⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7805 u95 95) u104 104),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z4329,(R (R Z378 u7 7) u16 16),(R (R Z378 u7 7) u16 16)⟩,⟨Z1433,(R Z5181 u78 78),Z1433,Z1433⟩,⟨(R u109 Z2357 109),Z6678,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3105⟩,⟨⟨(R u80 Z821 80),Z4706,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1771,Z5497,Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R Z7023 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1097,(R Z4906 u78 78),Z1097,Z1097⟩,⟨(R Z2018 u7 7),Z5859,(R Z2018 u7 7),(R Z2018 u7 7)⟩,⟨Z2779,(R Z7660 u95 95),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z199 1),Z4012,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1219,(R Z5083 u78 78),Z1219,Z1219⟩,⟨Z2242,Z6362,Z2242,Z2242⟩,⟨Z2975,(R (R Z7847 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z470,Z4562,Z470,Z470⟩,⟨(R u90 Z1455 90),Z5326,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2490 49),Z6789,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3176⟩,⟨⟨(R u90 Z920 90),Z4743,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u107 Z1819 107),Z5759,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,Z4951,Z1113,Z1113⟩,⟨Z2058,Z5990,Z2058,Z2058⟩,⟨Z2816,Z7683,Z2816,Z2816⟩⟩,⟨⟨Z268,Z4112,Z268,Z268⟩,⟨(R Z1251 u87 87),(R Z5149 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2274 107),(R Z6498 u89 89),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2999⟩,⟨⟨Z565,Z4588,Z565,Z565⟩,⟨(R u93 Z1547 93),Z5401,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2514 113),Z6852,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z992,(R Z4766 u78 78),Z992,Z992⟩,⟨Z1867,Z5775,Z1867,Z1867⟩,⟨Z2673,Z7454,Z2673,Z2673⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,Z5022,Z1142,Z1142⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6078 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R (R Z7762 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R Z4180 u78 78),(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨(R u90 (R Z1354 u89 89) 90),(R Z5165 u78 78),(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u109 Z2322 109),Z6590,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3056⟩,⟨⟨(R u45 Z627 45),Z4676,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5466,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3352⟩,⟨⟨Z1008,Z4860,Z1008,Z1008⟩,⟨(R u109 Z1925 109),Z5795,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R Z7506 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3679,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1035,Z4892,Z1035,Z1035⟩,⟨Z1987,Z5842,Z1987,Z1987⟩,⟨Z2762,(R (R (R Z7622 u64 64) u104 104) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z182,Z3879,Z182,Z182⟩,⟨(R u23 Z1205 23),Z5050,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2218 43),Z6302,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u71 Z382 71),Z4340,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 (R u90 Z1441 90) 91),(R Z5185 u78 78),(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u109 Z2363 109),Z6694,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4712,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1776,Z5501,Z1776,Z1776⟩,⟨(R u113 Z2605 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R Z4914 u78 78),Z1101,Z1101⟩,⟨(R u71 Z2035 71),Z5863,(R u71 Z2035 71),(R u71 Z2035 71)⟩,⟨Z2783,(R Z7667 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1238,(R Z5087 u78 78),Z1238,Z1238⟩,⟨(R u43 Z2246 43),(R (R Z6398 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z480 u26 26),Z4567,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R u93 (R (R Z1515 u77 77) u89 89) 93) u95 95),Z5376,(R (R u93 (R (R Z1515 u77 77) u89 89) 93) u95 95),(R (R u93 (R (R Z1515 u77 77) u89 89) 93) u95 95)⟩,⟨(R u49 Z2496 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u90 Z926 90),Z4749,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1837,Z5763,Z1837,Z1837⟩,⟨Z2653,(R Z7405 u104 104),Z2653,Z2653⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,Z4963,Z1122,Z1122⟩,⟨Z2062,(R Z6005 u104 104),Z2062,Z2062⟩,⟨Z2830,(R (R Z7691 u89 89) u104 104),Z2830,Z2830⟩⟩,⟨⟨Z272,(R Z4150 u78 78),Z272,Z272⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5153 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2278 107),(R (R (R Z6530 u64 64) u89 89) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z586 u16 16),Z4620,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1554 93),Z5405,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2518 113),(R Z6869 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R (R Z3262 u95 95) u111 111) u128 128)⟩,⟨⟨Z996,Z4793,Z996,Z996⟩,⟨Z1879,Z5779,Z1879,Z1879⟩,⟨Z2677,(R (R Z7460 u64 64) u128 128),Z2677,Z2677⟩,Z3553⟩⟩,⟨⟨⟨Z152,Z3849,Z152,Z152⟩,⟨Z1147,Z5033,Z1147,Z1147⟩,⟨Z2155,(R (R Z6098 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2859,(R (R Z7781 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R Z4185 u78 78),(R u79 (R u71 Z335 71) 79),(R u79 (R u71 Z335 71) 79)⟩,⟨(R u90 (R Z1358 u89 89) 90),(R Z5169 u78 78),(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨Z2329,(R (R Z6599 u64 64) u128 128),Z2329,Z2329⟩,(R Z3075 u64 64)⟩,⟨⟨Z688,Z4683,Z688,Z688⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5470,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3372⟩,⟨⟨Z1018,Z4864,Z1018,Z1018⟩,⟨Z1943,Z5816,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z4897,Z1041,Z1041⟩,⟨(R Z1991 u104 104),Z5851,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2770,(R (R (R Z7642 u64 64) u89 89) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z186,Z3883,Z186,Z186⟩,⟨(R u23 Z1209 23),Z5054,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u43 Z2225 43),(R Z6318 u95 95),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,(R Z7834 u104 104),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z390 80),Z4359,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u91 Z1447 91),(R Z5189 u78 78),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6710 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4724,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,Z5506,Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z7193,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z4918 u78 78),Z1105,Z1105⟩,⟨Z2050,Z5868,Z2050,Z2050⟩,⟨Z2787,(R Z7674 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z247,Z4048,Z247,Z247⟩,⟨Z1242,(R Z5095 u78 78),Z1242,Z1242⟩,⟨(R u43 Z2250 43),Z6454,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2986⟩,⟨⟨(R u90 Z495 90),Z4574,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1519,Z5380,Z1519,Z1519⟩,⟨(R u113 Z2506 113),Z6820,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z960 u27 27),(R Z4758 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1853,Z5767,Z1853,Z1853⟩,⟨Z2661,(R (R Z7422 u64 64) u128 128),Z2661,Z2661⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z1127,Z5013,Z1127,Z1127⟩,⟨Z2066,Z6022,Z2066,Z2066⟩,⟨(R Z2838 u87 87),(R (R (R (R Z7722 u64 64) u89 89) u104 104) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z289,(R Z4160 u78 78),Z289,Z289⟩,⟨(R u90 Z1345 90),(R Z5157 u78 78),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2301 45),Z6554,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z591 u16 16),Z4632,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1625,Z5411,Z1625,Z1625⟩,⟨(R u49 Z2524 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3324⟩,⟨⟨Z1000,Z4798,Z1000,Z1000⟩,⟨(R Z1888 u104 104),Z5783,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2681,(R Z7475 u104 104),Z2681,Z2681⟩,Z3561⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,⟨(R u23 Z1153 23),Z5037,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2178,(R Z6190 u89 89),Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (R (R Z7786 u64 64) u104 104) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z353,Z4274,Z353,Z353⟩,⟨(R (R u91 (R (R Z1409 u75 75) u89 89) 91) u95 95),(R Z5173 u78 78),(R (R u91 (R (R Z1409 u75 75) u89 89) 91) u95 95),(R (R u91 (R (R Z1409 u75 75) u89 89) 91) u95 95)⟩,⟨(R u45 Z2333 45),Z6638,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3093⟩,⟨⟨(R Z695 u16 16),Z4687,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1731,Z5482,Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z7004,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3380⟩,⟨⟨Z1022,Z4868,Z1022,Z1022⟩,⟨Z1956,Z5824,Z1956,Z1956⟩,⟨Z2734,(R (R Z7560 u64 64) u128 128),Z2734,Z2734⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z4901,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1995 u104 104),Z5855,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2774,(R Z7654 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z190,Z3970,Z190,Z190⟩,⟨Z1215,(R Z5079 u78 78),Z1215,Z1215⟩,⟨(R u107 Z2232 107),Z6334,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,(R (R (R Z7841 u64 64) u104 104) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u1 Z414 1),Z4554,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1451 90),Z5317,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6780,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z905 u26 26),Z4732,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u43 Z1792 43),Z5755,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2636,(R Z7251 u104 104),Z2636,Z2636⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1109,Z4942,Z1109,Z1109⟩,⟨Z2054,Z5872,Z2054,Z2054⟩,⟨(R u23 Z2802 23),Z7679,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z262,Z4096,Z262,Z262⟩,⟨Z1246,(R Z5099 u78 78),Z1246,Z1246⟩,⟨(R u107 Z2270 107),(R Z6470 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u90 Z505 90),Z4580,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1539,Z5392,Z1539,Z1539⟩,⟨(R u113 Z2510 113),Z6825,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3211⟩,⟨⟨(R Z985 u87 87),(R Z4762 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1861,Z5771,Z1861,Z1861⟩,⟨Z2668,Z7431,Z2668,Z2668⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,Z5017,Z1134,Z1134⟩,⟨Z2072,Z6062,Z2072,Z2072⟩,⟨Z2843,(R (R Z7742 u95 95) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z296,(R Z4170 u78 78),Z296,Z296⟩,⟨(R u90 Z1350 90),(R Z5161 u78 78),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2312 45),Z6574,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 Z609 80),Z4656,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1636,Z5416,Z1636,Z1636⟩,⟨(R u49 Z2528 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩,⟨⟨Z1004,Z4810,Z1004,Z1004⟩,⟨(R u45 Z1898 45),Z5787,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3602⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨(R u23 Z1161 23),Z5042,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2202,(R Z6209 u104 104),Z2202,Z2202⟩,⟨Z2879,(R (R Z7793 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z372,Z4301,Z372,Z372⟩,⟨Z1413,(R Z5177 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R Z6665 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u80 (R u79 Z810 79) 80),Z4691,(R u80 (R u79 Z810 79) 80),(R u80 (R u79 Z810 79) 80)⟩,⟨Z1756,Z5491,Z1756,Z1756⟩,⟨Z2575,(R (R (R Z7015 u64 64) u95 95) u128 128),Z2575,Z2575⟩,Z3395⟩,⟨⟨Z1026,Z4879,Z1026,Z1026⟩,⟨Z1964,Z5830,Z1964,Z1964⟩,⟨Z2748,(R (R Z7577 u64 64) u128 128),Z2748,Z2748⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z4889,Z1032,Z1032⟩,⟨Z1976,Z5837,Z1976,Z1976⟩,⟨Z2756,(R (R Z7604 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z176,Z3876,Z176,Z176⟩,⟨Z1201,Z5047,Z1201,Z1201⟩,⟨(R u43 Z2212 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R (R (R Z7807 u64 64) u95 95) u104 104) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z379 u16 16),Z4330,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1435 u26 26) u27 27),(R Z5182 u78 78),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u109 Z2358 109),Z6682,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u80 Z822 80),Z4708,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1772,Z5498,Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z7025 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z4911 u78 78),Z1098,Z1098⟩,⟨(R Z2020 u7 7),Z5860,(R Z2020 u7 7),(R Z2020 u7 7)⟩,⟨Z2780,(R (R Z7661 u95 95) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z200 1),Z4025,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1220,(R Z5084 u78 78),Z1220,Z1220⟩,⟨(R u43 Z2243 43),Z6366,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2976 90),(R (R Z7848 u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z472,Z4564,Z472,Z472⟩,⟨Z1459,Z5373,Z1459,Z1459⟩,⟨(R u49 Z2491 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3179 u64 64)⟩,⟨⟨Z921,Z4744,Z921,Z921⟩,⟨(R u107 Z1827 107),Z5760,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R (R Z7286 u64 64) u128 128),Z2648,Z2648⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z4956,Z1114,Z1114⟩,⟨Z2059,Z5994,Z2059,Z2059⟩,⟨Z2818,(R (R Z7684 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z269,Z4118,Z269,Z269⟩,⟨(R Z1252 u87 87),(R Z5150 u78 78),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2275 107),(R Z6506 u89 89),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u43 Z3002 43)⟩,⟨⟨Z568,Z4604,Z568,Z568⟩,⟨(R u93 Z1549 93),Z5402,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2515 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z993,(R Z4767 u78 78),Z993,Z993⟩,⟨Z1873,Z5776,Z1873,Z1873⟩,⟨Z2674,(R Z7455 u104 104),Z2674,Z2674⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨Z1143,Z5023,Z1143,Z1143⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6086,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R Z7765 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z330 71),(R Z4182 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R Z1355 u89 89) 90),(R Z5166 u78 78),(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u109 Z2323 109),Z6594,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3067⟩,⟨⟨Z676,Z4677,Z676,Z676⟩,⟨(R u80 Z1665 80),Z5467,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2549 113),(R Z6976 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3353⟩,⟨⟨Z1009,Z4861,Z1009,Z1009⟩,⟨(R u109 Z1930 109),Z5804,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z7507,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,Z4893,Z1037,Z1037⟩,⟨Z1988,Z5844,Z1988,Z1988⟩,⟨Z2763,(R (R Z7629 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z183,Z3880,Z183,Z183⟩,⟨(R u23 Z1206 23),Z5051,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2222 43),(R Z6306 u89 89),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2942 u89 89),(R (R Z7829 u64 64) u128 128),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u80 (R u71 Z384 71) 80),Z4344,(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,⟨(R u91 (R u90 Z1442 90) 91),(R Z5186 u78 78),(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R Z2381 u78 78),(R (R Z6698 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4721,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,Z5502,Z1778,Z1778⟩,⟨(R u113 Z2612 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R Z4915 u78 78),Z1102,Z1102⟩,⟨(R u71 Z2038 71),Z5864,(R u71 Z2038 71),(R u71 Z2038 71)⟩,⟨Z2784,Z7668,Z2784,Z2784⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4036,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1239,(R Z5092 u78 78),Z1239,Z1239⟩,⟨(R u43 Z2247 43),Z6434,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2983⟩,⟨⟨(R Z483 u26 26),Z4568,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u95 95),Z5377,(R (R u93 (R Z1516 u77 77) 93) u95 95),(R (R u93 (R Z1516 u77 77) 93) u95 95)⟩,⟨(R u49 Z2499 49),Z6806,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u90 Z927 90),Z4750,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1841,Z5764,Z1841,Z1841⟩,⟨Z2654,Z7406,Z2654,Z2654⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z4964,Z1124,Z1124⟩,⟨Z2063,Z6010,Z2063,Z2063⟩,⟨(R Z2835 u87 87),(R (R Z7697 u89 89) u95 95),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z273,(R Z4152 u78 78),Z273,Z273⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5154 u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2294,Z6534,Z2294,Z2294⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z587 u16 16),Z4624,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1556 90),Z5407,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2519 113),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨Z997,Z4795,Z997,Z997⟩,⟨(R Z1884 u104 104),Z5780,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2678,(R (R Z7462 u95 95) u104 104),Z2678,Z2678⟩,Z3557⟩⟩,⟨⟨⟨Z154,Z3854,Z154,Z154⟩,⟨(R u23 Z1149 23),Z5034,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2175,Z6174,Z2175,Z2175⟩,⟨(R Z2861 u64 64),(R Z7782 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R Z4186 u78 78),(R u79 (R u71 Z341 71) 79),(R u79 (R u71 Z341 71) 79)⟩,⟨(R u90 Z1359 90),(R Z5170 u78 78),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2330 45),(R Z6610 u95 95),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z692 u16 16),Z4684,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5471,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6995 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3373⟩,⟨⟨Z1019,Z4865,Z1019,Z1019⟩,⟨Z1947,Z5817,Z1947,Z1947⟩,⟨(R u113 Z2725 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z4898,Z1042,Z1042⟩,⟨(R Z1992 u104 104),Z5852,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2771,(R Z7646 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z187,Z3884,Z187,Z187⟩,⟨(R u23 Z1210 23),Z5055,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2226 107),Z6322,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z391,Z4360,Z391,Z391⟩,⟨(R u91 Z1448 91),(R Z5190 u78 78),(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨Z2435,(R Z6725 u104 104),Z2435,Z2435⟩,(R u109 Z3143 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4726,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,Z5507,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z7218,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R Z4919 u78 78),Z1106,Z1106⟩,⟨Z2051,Z5869,Z2051,Z2051⟩,⟨Z2795,(R Z7675 u104 104),Z2795,Z2795⟩⟩,⟨⟨Z249,(R Z4052 u78 78),Z249,Z249⟩,⟨Z1243,(R Z5096 u78 78),Z1243,Z1243⟩,⟨(R u43 Z2251 43),Z6458,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u90 Z499 90),Z4575,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1533,Z5381,Z1533,Z1533⟩,⟨(R u113 Z2507 113),Z6822,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u91 Z970 91),(R Z4759 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1856,Z5768,Z1856,Z1856⟩,⟨Z2662,(R Z7426 u95 95),Z2662,Z2662⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z5014,Z1128,Z1128⟩,⟨Z2067,(R (R Z6026 u64 64) u128 128),Z2067,Z2067⟩,⟨(R Z2839 u87 87),(R (R (R Z7726 u64 64) u89 89) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z292,(R Z4164 u78 78),Z292,Z292⟩,⟨(R u90 Z1346 90),(R Z5158 u78 78),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u45 Z2309 45),Z6558,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 (R u91 Z3035 91) 107)⟩,⟨⟨(R u80 Z602 80),Z4640,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1626,Z5412,Z1626,Z1626⟩,⟨(R u49 Z2525 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3325⟩,⟨⟨Z1001,Z4803,Z1001,Z1001⟩,⟨(R Z1889 u104 104),Z5784,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u49 Z2682 49),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3585⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,⟨(R u23 Z1155 23),Z5039,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2195,Z6194,Z2195,Z2195⟩,⟨Z2867,Z7787,Z2867,Z2867⟩⟩,⟨⟨Z365,Z4276,Z365,Z365⟩,⟨(R u91 (R (R Z1410 u75 75) u89 89) 91),(R Z5174 u78 78),(R u91 (R (R Z1410 u75 75) u89 89) 91),(R u91 (R (R Z1410 u75 75) u89 89) 91)⟩,⟨(R u45 Z2334 45),Z6642,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3098⟩,⟨⟨(R Z697 u16 16),Z4688,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1742,Z5485,Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z7006,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3392⟩,⟨⟨Z1023,Z4870,Z1023,Z1023⟩,⟨Z1958,Z5825,Z1958,Z1958⟩,⟨Z2736,(R (R Z7565 u64 64) u128 128),Z2736,Z2736⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1091 u87 87),Z4902,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨Z2775,Z7655,Z2775,Z2775⟩⟩,⟨⟨Z192,(R Z3978 u78 78),Z192,Z192⟩,⟨Z1216,(R Z5080 u78 78),Z1216,Z1216⟩,⟨(R u107 Z2233 107),Z6338,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2968 u26 26),(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4556,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u90 Z1452 90),Z5322,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6781,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z906,(R Z4733 u78 78),Z906,Z906⟩,⟨(R u43 Z1801 43),Z5756,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2640,Z7261,Z2640,Z2640⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1110,Z4946,Z1110,Z1110⟩,⟨Z2055,Z5962,Z2055,Z2055⟩,⟨(R u23 Z2805 23),Z7680,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z263,Z4104,Z263,Z263⟩,⟨Z1247,(R Z5100 u78 78),Z1247,Z1247⟩,⟨(R u107 Z2271 107),Z6478,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R Z507 u78 78),Z4582,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1540 u26 26) u29 29),Z5393,(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R u113 Z2511 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z989,(R Z4763 u78 78),Z989,Z989⟩,⟨Z1862,Z5772,Z1862,Z1862⟩,⟨Z2670,(R (R Z7433 u64 64) u128 128),Z2670,Z2670⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,Z5018,Z1136,Z1136⟩,⟨Z2074,Z6066,Z2074,Z2074⟩,⟨Z2844,(R (R (R Z7747 u64 64) u95 95) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z297 u78 78),(R Z4172 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1351 90),(R Z5162 u78 78),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2314 109),(R Z6578 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u80 Z610 80),Z4664,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5417,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩,⟨⟨Z1005,Z4811,Z1005,Z1005⟩,⟨(R u45 Z1899 45),Z5788,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2693 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3613⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨(R u23 Z1163 23),Z5043,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2203,Z6214,Z2203,Z2203⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7795 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z4303,(R (R Z374 u7 7) u16 16),(R (R Z374 u7 7) u16 16)⟩,⟨Z1430,(R Z5178 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2338 45),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3102⟩,⟨⟨(R u80 (R u79 Z811 79) 80),Z4692,(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1768,Z5492,Z1768,Z1768⟩,⟨(R u49 Z2576 49),(R Z7016 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3397⟩,⟨⟨Z1027,Z4880,Z1027,Z1027⟩,⟨Z1965,Z5831,Z1965,Z1965⟩,⟨Z2749,Z7588,Z2749,Z2749⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1033,Z4890,Z1033,Z1033⟩,⟨Z1979,Z5840,Z1979,Z1979⟩,⟨Z2757,(R (R Z7606 u95 95) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z177,Z3877,Z177,Z177⟩,⟨(R u23 Z1203 23),Z5048,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2213 43),Z6294,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R Z7816 u64 64) u95 95) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z380 71),Z4331,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R Z1438 u27 27),(R Z5183 u78 78),(R Z1438 u27 27),(R Z1438 u27 27)⟩,⟨(R u109 Z2360 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u80 (R Z829 u78 78) 80),Z4709,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1774,Z5499,Z1774,Z1774⟩,⟨(R u113 Z2603 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,(R Z4912 u78 78),Z1099,Z1099⟩,⟨(R Z2021 u7 7),Z5861,(R Z2021 u7 7),(R Z2021 u7 7)⟩,⟨Z2781,(R Z7663 u95 95),Z2781,Z2781⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4027,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1221,(R Z5085 u78 78),Z1221,Z1221⟩,⟨(R u43 Z2244 43),Z6386,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,(R (R Z7850 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z474,Z4565,Z474,Z474⟩,⟨(R u93 Z1501 93),Z5374,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u49 Z2492 49),Z6794,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u90 Z923 90),Z4745,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1828 107),Z5761,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,(R (R Z7291 u64 64) u128 128),Z2650,Z2650⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z4960,Z1115,Z1115⟩,⟨Z2060,(R Z5998 u95 95),Z2060,Z2060⟩,⟨Z2819,(R (R Z7686 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z270,Z4120,Z270,Z270⟩,⟨Z1253,(R Z5151 u78 78),Z1253,Z1253⟩,⟨(R u107 Z2276 107),(R Z6514 u89 89),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z573,Z4612,Z573,Z573⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5403,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z6862 u64 64) u95 95) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨Z994,Z4789,Z994,Z994⟩,⟨Z1877,Z5777,Z1877,Z1877⟩,⟨Z2675,Z7456,Z2675,Z2675⟩,Z3550⟩⟩,⟨⟨⟨Z146,Z3842,Z146,Z146⟩,⟨Z1145,Z5028,Z1145,Z1145⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6090,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R (R (R Z7775 u64 64) u95 95) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R Z4183 u78 78),(R u79 (R u71 Z331 71) 79),(R u79 (R u71 Z331 71) 79)⟩,⟨(R u90 (R Z1356 u89 89) 90),(R Z5167 u78 78),(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u109 Z2325 109),(R (R Z6597 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z677,Z4679,Z677,Z677⟩,⟨(R u80 Z1668 80),Z5468,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2550 113),Z6978,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3357⟩,⟨⟨Z1016,Z4862,Z1016,Z1016⟩,⟨(R u109 Z1936 109),Z5806,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z4895,Z1038,Z1038⟩,⟨Z1989,Z5848,Z1989,Z1989⟩,⟨Z2764,(R (R Z7631 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,⟨(R u23 Z1207 23),Z5052,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2223 43),Z6310,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R (R Z7832 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u71 Z385 71),Z4352,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 (R u90 Z1443 90) 91),(R Z5187 u78 78),(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6702,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4722,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,Z5504,Z1779,Z1779⟩,⟨(R u113 Z2613 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z4916 u78 78),Z1103,Z1103⟩,⟨(R u71 Z2041 71),Z5866,(R u71 Z2041 71),(R u71 Z2041 71)⟩,⟨Z2785,(R (R Z7672 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4040,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1240,(R Z5093 u78 78),Z1240,Z1240⟩,⟨(R u43 Z2248 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2984⟩,⟨⟨(R u90 Z488 90),Z4570,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 (R (R Z1517 u77 77) u89 89) 93),Z5378,(R u93 (R (R Z1517 u77 77) u89 89) 93),(R u93 (R (R Z1517 u77 77) u89 89) 93)⟩,⟨(R u49 Z2500 49),Z6809,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3205 u128 128)⟩,⟨⟨Z932,(R Z4752 u78 78),Z932,Z932⟩,⟨Z1849,Z5765,Z1849,Z1849⟩,⟨Z2659,(R (R Z7410 u64 64) u128 128),Z2659,Z2659⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z4965,Z1125,Z1125⟩,⟨Z2064,Z6014,Z2064,Z2064⟩,⟨(R Z2836 u87 87),(R (R (R Z7704 u64 64) u89 89) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z277,(R Z4156 u78 78),Z277,Z277⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5155 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 Z2299 45),Z6542,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z588 u16 16),Z4626,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1563 90),Z5408,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2521 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3317⟩,⟨⟨Z998,Z4796,Z998,Z998⟩,⟨(R Z1885 u104 104),Z5781,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2679,(R Z7468 u104 104),Z2679,Z2679⟩,Z3559⟩⟩,⟨⟨⟨Z157,Z3858,Z157,Z157⟩,⟨(R u23 Z1150 23),Z5035,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2176,Z6178,Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R Z7783 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R Z4188 u78 78),(R u79 (R u71 Z344 71) 79),(R u79 (R u71 Z344 71) 79)⟩,⟨(R u91 Z1395 91),(R Z5171 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2331 45),(R Z6618 u95 95),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z693 u16 16),Z4685,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5472,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3375⟩,⟨⟨Z1020,Z4866,Z1020,Z1020⟩,⟨Z1949,Z5822,Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R Z7552 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1067 u29 29),Z4899,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1993 u104 104),Z5853,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2772,(R (R Z7651 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,⟨(R u23 Z1211 23),Z5056,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2228 107),(R Z6326 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R Z7837 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z393 80),Z4366,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u91 Z1449 91),(R Z5191 u78 78),(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R Z2456 u64 64),(R (R Z6730 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3145 109)⟩,⟨⟨Z883,Z4728,Z883,Z883⟩,⟨Z1784,Z5508,Z1784,Z1784⟩,⟨Z2626,(R (R Z7226 u64 64) u128 128),Z2626,Z2626⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R Z4920 u78 78),Z1107,Z1107⟩,⟨Z2052,Z5870,Z2052,Z2052⟩,⟨(R u23 Z2796 23),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z258,Z4082,Z258,Z258⟩,⟨Z1244,(R Z5097 u78 78),Z1244,Z1244⟩,⟨(R u43 Z2252 43),Z6466,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u90 Z2988 90)⟩,⟨⟨Z500,Z4576,Z500,Z500⟩,⟨Z1534,Z5389,Z1534,Z1534⟩,⟨(R u113 Z2508 113),(R Z6823 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3209⟩,⟨⟨(R u91 Z971 91),(R Z4760 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1858,Z5769,Z1858,Z1858⟩,⟨Z2664,(R Z7428 u104 104),Z2664,Z2664⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,Z5015,Z1131,Z1131⟩,⟨Z2068,Z6034,Z2068,Z2068⟩,⟨Z2840,Z7737,Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),(R Z4166 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1347 90),(R Z5159 u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2310 45),Z6562,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 Z604 80),Z4648,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1627,Z5413,Z1627,Z1627⟩,⟨(R u49 Z2526 49),(R Z6911 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3326⟩,⟨⟨Z1002,Z4808,Z1002,Z1002⟩,⟨Z1890,Z5785,Z1890,Z1890⟩,⟨(R u49 Z2686 49),Z7479,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3598⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨(R u23 Z1157 23),Z5040,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2196,Z6198,Z2196,Z2196⟩,⟨Z2870,Z7788,Z2870,Z2870⟩⟩,⟨⟨Z366,Z4288,Z366,Z366⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u95 95),(R Z5175 u78 78),(R (R u91 (R Z1411 u75 75) 91) u95 95),(R (R u91 (R Z1411 u75 75) 91) u95 95)⟩,⟨(R u45 Z2335 45),Z6646,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u80 (R u79 Z808 79) 80),Z4689,(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,⟨Z1745,Z5486,Z1745,Z1745⟩,⟨(R u113 Z2558 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3393⟩,⟨⟨Z1024,Z4872,Z1024,Z1024⟩,⟨Z1959,Z5826,Z1959,Z1959⟩,⟨Z2743,(R Z7572 u104 104),Z2743,Z2743⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z4903,Z1095,Z1095⟩,⟨Z1999,Z5857,Z1999,Z1999⟩,⟨Z2776,Z7657,Z2776,Z2776⟩⟩,⟨⟨Z193,(R Z3980 u78 78),Z193,Z193⟩,⟨Z1217,(R Z5081 u78 78),Z1217,Z1217⟩,⟨(R u107 Z2238 107),Z6342,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2970 u26 26),Z7843,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z459,Z4558,Z459,Z459⟩,⟨(R u90 Z1453 90),Z5324,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6784,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3158⟩,⟨⟨(R Z907 u26 26),Z4741,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1815 107),Z5757,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,(R (R Z7264 u64 64) u128 128),Z2645,Z2645⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,Z4947,Z1111,Z1111⟩,⟨Z2056,Z5970,Z2056,Z2056⟩,⟨(R u23 Z2807 23),(R (R Z7681 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z264,Z4109,Z264,Z264⟩,⟨(R Z1248 u87 87),(R Z5101 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2272 107),Z6486,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u43 Z516 43),Z4584,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1544 u26 26) u29 29),Z5395,(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u113 Z2512 113),(R Z6842 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z990,(R Z4764 u78 78),Z990,Z990⟩,⟨Z1863,Z5773,Z1863,Z1863⟩,⟨Z2671,Z7444,Z2671,Z2671⟩,Z3536⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1137,Z5019,Z1137,Z1137⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6074,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z7755 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z298 u78 78),(R Z4176 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1352 90),(R Z5163 u78 78),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R Z615 u75 75),Z4668,(R Z615 u75 75),(R Z615 u75 75)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5464,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6965 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3339⟩,⟨⟨Z1006,Z4812,Z1006,Z1006⟩,⟨(R u109 Z1918 109),Z5790,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3614⟩⟩,⟨⟨⟨Z166,Z3873,Z166,Z166⟩,⟨(R u23 Z1166 23),Z5044,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2204,Z6218,Z2204,Z2204⟩,⟨(R Z2888 u128 128),(R (R Z7796 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),Z4304,(R (R Z375 u7 7) u16 16),(R (R Z375 u7 7) u16 16)⟩,⟨Z1431,(R Z5179 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2339 45),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u80 (R u79 Z812 79) 80),Z4700,(R u80 (R u79 Z812 79) 80),(R u80 (R u79 Z812 79) 80)⟩,⟨Z1769,Z5493,Z1769,Z1769⟩,⟨(R u49 Z2578 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3399⟩,⟨⟨Z1028,Z4882,Z1028,Z1028⟩,⟨Z1967,Z5834,Z1967,Z1967⟩,⟨Z2750,(R (R Z7596 u64 64) u128 128),Z2750,Z2750⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31797 ok31797)
