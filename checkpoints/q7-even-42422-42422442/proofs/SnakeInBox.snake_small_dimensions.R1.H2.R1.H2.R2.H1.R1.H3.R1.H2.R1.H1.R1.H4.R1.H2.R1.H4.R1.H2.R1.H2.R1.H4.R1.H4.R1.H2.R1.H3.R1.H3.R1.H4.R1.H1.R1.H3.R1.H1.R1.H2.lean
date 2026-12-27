import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s34483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 123155906297886) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 1099000915631702052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 9445579720543152078862) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 3490133) (lf 110510650499207) (lf 110510650499207)) (node (lf 91276186993368266130636814) (lf 138550948364346) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 1044951124644003900) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 9002812838871671652388) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 1597480) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702859460787) (lf 139646433361960) (lf 134702859460787) (lf 134702859460787)) (node (lf 941365585509941392) (lf 6936723444023752441864) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547861) (lf 7010609518202224869418) (lf 16443547861) (lf 16443547861))) (node (node (lf 972861642219094152) (lf 139651063988336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124077) (lf 116008409006092) (lf 4094124077) (lf 4094124077)) (node (lf 680011) (lf 846767993437601804) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747998) (lf 7674701321951836094524) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1335435) (lf 3522863) (lf 1335435) (lf 1335435)) (node (lf 129205167038635) (lf 17046683688) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503794375) (lf 1071972720931880998) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 6936768486617095995412) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 123159127523406) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 950373883738456132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574767) (lf 9002947946860493013028) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82814444134824463330082835) (lf 13826023502) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512784544503578646) (lf 138546787516462) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134705007206549) (lf 7010555456314998652936) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 9445831937515448074282) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459926) (lf 123154966773776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 130856044576780) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1071953475719790604) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 8560172060188781084734) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350157) (lf 13422362670) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485861384) (lf 1153037514493132842) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 9002947938064399990804) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 92487031319406406334308386) (lf 819741997224280094) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1712209) (lf 1153055659991761012) (lf 1712209) (lf 1712209)) (node (lf 70926084202577) (lf 9002803832771928522790) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136283283) (lf 13087146024) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482905) (lf 1008918474234003532) (lf 1482905) (lf 1482905)) (node (lf 1827033) (lf 8781496930589865377800) (lf 1827033) (lf 1827033)) (node (lf 8389615675) (lf 8560145030894435418160) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351843) (lf 86871619387416) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 950356288330924052) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353229) (lf 1098992666072973324) (lf 16980353229) (lf 16980353229)) (lf 3162371))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994343) (lf 138550545711156) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443769540) (lf 950362887414054962) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 6494019616045590200356) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1144001175227334686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192777) (lf 6493920521460625080328) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 8781587019075087368230) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 954873085252239432) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648923) (lf 950350789967396872) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 9445804897225986129928) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 9445804919216218685488) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682161262724) (lf 900803493189976088) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8657559613) (lf 950352990869733412) (lf 8657559613) (lf 8657559613)) (node (lf 1153045214564942040) (lf 7674611224670521081870) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244301)))) (node (node (node (node (lf 155659) (lf 3162407) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 11543085096) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 950356289538883622) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 9445804900524521013262) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189365801) (lf 116561655005256) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249052440094493458444) (lf 1099000917242314812) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980418765) (lf 7674692301558441803812) (lf 16980418765) (lf 16980418765))) (node (node (lf 97316511015049) (lf 1597486) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685058197) (lf 9372080991117006307372) (lf 12685058197) (lf 12685058197)) (node (lf 696403) (lf 8781397851398063046664) (lf 696403) (lf 696403)) (node (lf 139104664330421) (lf 8781496949281563050026) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579283) (lf 8264825971336519286800) (lf 10671579283) (lf 10671579283)) (node (lf 4094074925) (lf 116009885581324) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 792726996127137804) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 7674728343549600366652) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 102266124582956) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503777927) (lf 1004399485335765034) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 9002803822876323872788) (lf 15638241445) (lf 15638241445))) (node (node (lf 909820593553129611) (lf 3342703) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 62125695639569) (lf 123159530176596) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858300559) (lf 1044951125986181200) (lf 114912858300559) (lf 114912858300559)) (node (lf 110620845065368920025317422) (lf 9445777891021384646692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 7822338320538517733428) (lf 12282388631) (lf 12282388631)) (node (lf 9003002018649834406036) (lf 8781442887394336833544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023657) (lf 8560090987698906873904) (lf 2023657) (lf 2023657))) (node (node (lf 253977) (lf 8264852992934283558928) (lf 253977) (lf 253977)) (node (lf 8523341883) (lf 950349690858405902) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 855787287454646284) (lf 1810525) (lf 1810525)) (node (lf 70927023743073) (lf 9445831948510564352062) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 15033172014) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035271) (lf 1004406082808283184) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 9445804903823055896596) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044590043142) (lf 3391869) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 100617462112403) (lf 86868935163934) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523155985) (lf 792708304429219848) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084153393) (lf 9445534697741017825318) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117110136283269) (lf 112163272884270) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638710399019) (lf 1135020364117442638) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 7674701293364533772296) (lf 1728711) (lf 1728711)) (node (lf 16980599019) (lf 7674728336952530599984) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 1004406080929234964) (lf 105015911309471) (lf 105015911309471)) (node (lf 1040479) (lf 1153052355081388044) (lf 1040479) (lf 1040479)) (lf 3252619))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (node (lf 61027123601455) (lf 112162400469046) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443769480) (lf 950373882530496562) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 9445498667844487168036) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 13087473688) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299827) (lf 123151745138728) (lf 64325524299827) (lf 64325524299827)) (node (lf 101553901283135817486237712) (lf 6493992579054663139336) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727329169461) (lf 9003056034351061729318) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546503) (lf 1135019269370642508) (lf 10671546503) (lf 10671546503)) (node (lf 105015911211163) (lf 1004399483054063624) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 1044913185854963724) (lf 15101272277) (lf 15101272277)) (node (lf 16980599029) (lf 8560136024794692288562) (lf 16980599029) (lf 16980599029))) (node (node (lf 88859811120685952419553314) (lf 83570400280600) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 499761) (lf 950357388916310052) (lf 499761) (lf 499761)) (node (lf 876645) (lf 6936768483318561112078) (lf 876645) (lf 876645)) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 12482723880) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 950362886608748582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 6936714443421567451156) (lf 1597603) (lf 1597603))) (node (node (lf 900803497552822404) (lf 3473761) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189333009) (lf 139651399532616) (lf 26941189333009) (lf 26941189333009)) (node (lf 14027432133) (lf 1004410481794383934) (lf 14027432133) (lf 14027432133)) (node (lf 138554170441932) (lf 9445579732637779984420) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 96766755192968) (lf 13087719478) (lf 96766755192968) (lf 96766755192968)) (node (lf 16443154581) (lf 102262098051118) (lf 16443154581) (lf 16443154581)) (node (lf 1990867) (lf 7010528434717234380808) (lf 1990867) (lf 1990867)) (node (lf 2023667) (lf 8560172049193664806954) (lf 2023667) (lf 2023667))) (node (node (lf 12550627467) (lf 9664053264) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665325) (lf 116010422517772) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810587) (lf 1044928579017981964) (lf 1810587) (lf 1810587)) (node (lf 141304358953151) (lf 8781587031169715273788) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 950363986388828202) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 9002812830075578630164) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879678096) (lf 15033303136) (lf 11879678096) (lf 11879678096)) (node (lf 113813078204559) (lf 1071984268823871592) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654017663206) (lf 6936741474914936373286) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801122323) (lf 1597552) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282290327) (lf 1144016568390123578) (lf 12282290327) (lf 12282290327)) (node (lf 974937) (lf 7674647250169005228040) (lf 974937) (lf 974937)) (node (lf 2007257) (lf 7231970450385677025328) (lf 2007257) (lf 2007257))) (node (node (lf 204817) (lf 1008885487811018768) (lf 204817) (lf 204817)) (node (lf 4228243487) (lf 1004406080526581774) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 1071960072789655564) (lf 6241820749) (lf 6241820749)) (node (lf 8658067569) (lf 8781695128555888640080) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 2617319431) (lf 2617319431)) (node (lf 11879686309) (lf 100067638165556) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035269) (lf 1044951123838697520) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 6567788577942053109796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431687) (lf 3506557) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602810945683) (lf 9371765731446508404766) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192783) (lf 1152996279987568648) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323209264) (lf 8560136018197622521894) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7822230218758660702340) (lf 138551552344110) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576115755) (lf 1135030259722092640) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 7674728314962298044424) (lf 2023647) (lf 2023647)) (node (lf 17114816699) (lf 9445615768031868780592) (lf 17114816699) (lf 17114816699))) (node (node (lf 88255274378863047984037892) (lf 112160387203096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015844192414) (lf 950373880517230612) (lf 105015844192414) (lf 105015844192414)) (node (lf 2089183) (lf 6272631653468280750094) (lf 2089183) (lf 2089183)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810471) (lf 138550679928886) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893214411) (lf 1099000916571226162) (lf 13893214411) (lf 13893214411)) (node (lf 1958123) (lf 7674638258362913259556) (lf 1958123) (lf 1958123))) (node (node (lf 3288473615) (lf 918841536568459288) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 109958679560232) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573321) (lf 7674584199774221926408) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724936101521842143284) (lf 6936768498711723900970) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 950373879711924232) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 765702099425329164) (lf 15101272265) (lf 15101272265)) (node (lf 17249050813) (lf 9002866889763781591090) (lf 17249050813) (lf 17249050813))) (node (node (lf 126456052375714) (lf 10603577374) (lf 126456052375714) (lf 126456052375714)) (node (lf 1441222253663977520) (lf 950363985986175012) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 942187) (lf 8560081961807954444302) (lf 942187) (lf 942187)) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 14227767336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172895966150788) (lf 950367284655325222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9445471637450629873684) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3162467) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688721) (lf 13691125836) (lf 62125695688721) (lf 62125695688721)) (node (lf 1695823) (lf 1071979319612260414) (lf 1695823) (lf 1695823)) (node (lf 1135035764260307116) (lf 8560172045895129923620) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 936845489248256136) (lf 13423370312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1499191) (lf 1008922871206674478) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 8781415865796572561416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 9445669807928862441514) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014032031895) (lf 109960827043856) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916332548268) (lf 122608297689100) (lf 103916332548268) (lf 103916332548268)) (node (lf 1826971) (lf 855780690384781324) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 9445777904215524180028) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 139649520484396) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 1044951123436044330) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 9002857866071852417044) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3228021) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 17046683760) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 1099009165123027054) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 7010555472807673069606) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981059645083369476) (lf 17047249022) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 927851481917931592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 7010609499510527197192) (lf 581655) (lf 581655)) (node (lf 1908953) (lf 9002857881465015205936) (lf 1908953) (lf 1908953))) (node (node (lf 303139) (lf 9298167898639304491024) (lf 303139) (lf 303139)) (node (lf 34638576148511) (lf 1153044109683851278) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 1044942872669356044) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002337) (lf 9445831958406169002064) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 113261777895476) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 1098994319367241776) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 8560036937906308562980) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927820697673220230) (lf 3408255) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6863008549520194945170) (lf 918821192918990878) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418185) (lf 6936615357632695353352) (lf 62127843418185) (lf 62127843418185)) (node (lf 1990771) (lf 8560145025396877279270) (lf 1990771) (lf 1990771))) (node (node (lf 3691175955) (lf 1144021519950659638) (lf 3691175955) (lf 3691175955)) (node (lf 105016045559979) (lf 116007603634184) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 9445669789237164769288) (lf 2023575) (lf 2023575)) (node (lf 2072701) (lf 9445669811227397324848) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 10201464856) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650796011678) (lf 1153037513016737812) (lf 139650796011678) (lf 139650796011678)) (node (lf 106390194929471084095537232) (lf 6936723447322287325198) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293449))) (node (node (node (lf 79791760605869319544422404) (lf 3342673) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34637770711055) (lf 113262180548666) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197963) (lf 1004407183125233724) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 9445525689442251440164) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175837705) (lf 1135014318682636312) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058227) (lf 116555749425192) (lf 12685058227) (lf 12685058227)) (node (lf 114912724066449) (lf 9445471630853560107016) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576213) (lf 9002803834970951778346) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893321) (lf 1135030264486920288) (lf 10268893321) (lf 10268893321)) (node (lf 9224218816401005428890) (lf 1071972718918615048) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 936838887815544844) (lf 14564270233) (lf 14564270233)) (node (lf 16980353213) (lf 9445777898717966041138) (lf 16980353213) (lf 16980353213))) (node (node (lf 26940786663461) (lf 109961766567966) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 1044951123033391140) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 7010609502809062080526) (lf 1990885) (lf 1990885)) (lf 3244321))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 10604118046) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 1153037514090479652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 8781505941087655018510) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122169870) (lf 139650460008506) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 1071972722408276028) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980467917) (lf 9445534696641506197540) (lf 16980467917) (lf 16980467917))) (node (node (lf 3288473609) (lf 11544059948) (lf 3288473609) (lf 3288473609)) (node (lf 134702322573477) (lf 810742494416715820) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229322190992) (lf 7010510420318724866056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443547829) (lf 7231970447087142141994) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 1144052856904466556) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 116009482878988) (lf 8389107771) (lf 8389107771)) (node (lf 1007691) (lf 1044926379994693644) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634616894) (lf 8781505966376422457404) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597579) (lf 3178801) (lf 1597579) (lf 1597579)) (node (lf 129204227498123) (lf 11543101484) (lf 129204227498123) (lf 129204227498123)) (node (lf 13490512007) (lf 1098994318696153126) (lf 13490512007) (lf 13490512007)) (node (lf 1908965) (lf 7010555462912068419604) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 13825343566) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929432590) (lf 1044951125180874820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 9445669804630327558180) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 139646433361966) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704470204565) (lf 7231916385199915925512) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023669) (lf 6936777509209513541680) (lf 2023669) (lf 2023669))) (node (node (lf 999903581552459918) (lf 9664593936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341815) (lf 134154579509260) (lf 4228341815) (lf 4228341815)) (node (lf 1663131) (lf 1098975073886666764) (lf 1663131) (lf 1663131)) (node (lf 2105473) (lf 8560226103384309628990) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 13690830894) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614661) (lf 950357389721616432) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 9445669795834234535956) (lf 15638257863) (lf 15638257863))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 92487031301390908245950482) (lf 837756396002197534) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 639585914816921608) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084202545) (lf 9445525690541763067942) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 99516071190661) (lf 139651063988264) (lf 99516071190661) (lf 99516071190661)) (node (lf 12215287960) (lf 1144026463994773580) (lf 12215287960) (lf 12215287960)) (node (lf 1777863) (lf 9002857859474782650376) (lf 1777863) (lf 1777863)) (node (lf 8523833403) (lf 8781505959779352690736) (lf 8523833403) (lf 8523833403))) (node (node (lf 1368227) (lf 10200875032) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 1004399483859370004) (lf 69823216672815) (lf 69823216672815)) (node (lf 1135030266232471756) (lf 1153035862406725644) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 139650057355316) (lf 26941189316623) (lf 26941189316623)) (node (lf 7969930299079227113608) (lf 1004406082942500914) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960348811304) (lf 6936741473815424745508) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9346855575561) (lf 10939924496) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 98959536537640) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 7674512142180183867400) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 9002947947960004640806) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 1135017070347386952) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393267) (lf 1004393985495842824) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288969) (lf 9445831918823750402056) (lf 6510288969) (lf 6510288969)) (node (lf 14020102025499227422780) (lf 9445831940813982957616) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8412526040113556504708) (lf 774702701878804504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516145) (lf 1004396186398179364) (lf 516145) (lf 516145)) (node (lf 1153045214564942032) (lf 8560054940210190172174) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 376872) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 1004399485067329574) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 6125057704176870785044) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 3375457) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719405) (lf 123158724870216) (lf 3288719405) (lf 3288719405)) (node (lf 12249052440094493409292) (lf 1153037515701092412) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980418733) (lf 8560136017098110894116) (lf 16980418733) (lf 16980418733))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443220149) (lf 837769590141796398) (lf 16443220149) (lf 16443220149)) (node (lf 679955) (lf 9445480638052814864392) (lf 679955) (lf 679955)) (node (lf 9298262528114529304756) (lf 9445579735936314867754) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671579275) (lf 86871082516496) (lf 10671579275) (lf 10671579275)) (node (lf 8389107765) (lf 122606955347980) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 846770192460890124) (lf 1810643) (lf 1810643)) (node (lf 141304358985967) (lf 8560172059089269456956) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1089541) (lf 3162419) (lf 1089541) (lf 1089541)) (node (lf 8633913990596238000266) (lf 109962706092076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8486430125394151096454) (lf 950357389318963242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007269) (lf 9445525680646158417940) (lf 2007269) (lf 2007269))) (node (node (lf 42334217674763) (lf 3375473) (lf 42334217674763) (lf 42334217674763)) (node (lf 7583703057) (lf 14227996756) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 1071972723750453328) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 9445804912619148918820) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (node (lf 16577388723) (lf 1008905280094470196) (lf 16577388723) (lf 16577388723)) (node (lf 9002984002601856041108) (lf 9002803816279254106120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248985321) (lf 9002812845468741419056) (lf 17248985321) (lf 17248985321))) (node (node (lf 6509813785) (lf 79172353720336) (lf 6509813785) (lf 6509813785)) (node (lf 4228309039) (lf 950352989393338382) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 882808885621522444) (lf 6510321749) (lf 6510321749)) (node (lf 8658083953) (lf 8781587035567761784900) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 882795696851320965) (lf 3375425) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11611234469) (lf 917550) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 1004407182319927344) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 9445831925420820168724) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 133602945179827) (lf 1134993975837835294) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412361) (lf 846751500762972168) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 7010609516003201613862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 10939662382) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064487979) (lf 1144027563506401358) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 8560145008904202862600) (lf 2023635) (lf 2023635)) (node (lf 16980598971) (lf 8560172052492199690288) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551866551) (lf 950363984912433172) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 1153055653616320524) (lf 778271) (lf 778271)) (lf 3260675))) (node (node (node (lf 40134925950983) (lf 3375437) (lf 40134925950983) (lf 40134925950983)) (node (lf 61026184060943) (lf 113261912113206) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443753096) (lf 1044951123972915250) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542600) (lf 6936768495413189017636) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973577) (lf 107212584632344) (lf 1140973577) (lf 1140973577)) (node (lf 29140480991253) (lf 7516569640) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858317001) (lf 6567779555349635563528) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724936101522781798452) (lf 9445777892120896274470) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282224791) (lf 1144026468625399884) (lf 12282224791) (lf 12282224791)) (node (lf 138001528610987) (lf 950362884595482632) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1152999578522468364) (lf 14564368585) (lf 14564368585)) (node (lf 16980598973) (lf 8781496953679609561138) (lf 16980598973) (lf 16980598973))) (node (node (lf 88859811084653856798556166) (lf 7822320290746845429784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8657543217) (lf 1004400584444756004) (lf 8657543217) (lf 8657543217)) (node (lf 942181) (lf 7010555459613533536270) (lf 942181) (lf 942181)) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 13422362664) (lf 32438747504683) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 1004406082137194534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 7674584206371291693076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609030) (lf 3490145) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 62125695688745) (lf 113263388508236) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832771277) (lf 950373883335802942) (lf 14832771277) (lf 14832771277)) (node (lf 138554170441900) (lf 8560145024297365651492) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 114358941237384) (lf 12483584058) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702859460757) (lf 1144016568389681198) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728659) (lf 7231889363602151653384) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 9445615764733333897258) (lf 2089207) (lf 2089207))) (node (node (lf 837756402512576650) (lf 98965710602256) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021045) (lf 116011093688332) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827027) (lf 1071950177184858124) (lf 1827027) (lf 1827027)) (node (lf 141304358887615) (lf 9445669817824467091516) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350187) (lf 123156845821996) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259970569) (lf 1004407181917274154) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 9445534687845413175316) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270329483274) (lf 3482023) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879678096) (lf 138553498501216) (lf 11879678096) (lf 11879678096)) (node (lf 131405532717199) (lf 1099005866588143720) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407344877774) (lf 8560054953404329705510) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801155093) (lf 16912769148) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577388711) (lf 7600977402648716738632) (lf 16577388711) (lf 16577388711)) (node (lf 729111) (lf 8560090965708674318344) (lf 729111) (lf 729111)) (node (lf 17248887001) (lf 7674692308155511570480) (lf 17248887001) (lf 17248887001))) (node (node (lf 794649) (lf 79172353769488) (lf 794649) (lf 794649)) (node (lf 8523341871) (lf 950363984509779982) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 1153024867290284044) (lf 8389369941) (lf 8389369941)) (node (lf 8658067553) (lf 9003056057440805912656) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (node (lf 114912455598217) (lf 1044957720908464176) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 6936723459416915230756) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3539325) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213631667) (lf 837756399626174494) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412305) (lf 6051171642093026263048) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323012656) (lf 8781496947082539794470) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 954862087049461892) (lf 139651063988270) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550665754) (lf 1144037459111051360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 8560226073697495678984) (lf 1826967) (lf 1826967)) (node (lf 16846315707) (lf 8560226095687728234544) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274414891845003001860) (lf 113259898847256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044470) (lf 1044951121959649300) (lf 139650796044470) (lf 139650796044470)) (node (lf 1826975) (lf 6493992582353198022670) (lf 1826975) (lf 1826975)) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34637770743823) (lf 139650191573046) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772262603) (lf 1153037515030003762) (lf 15772262603) (lf 15772262603)) (node (lf 2056427) (lf 8560081973902582349860) (lf 2056427) (lf 2056427))) (node (node (lf 5435957263) (lf 954870333587488792) (lf 5435957263) (lf 5435957263)) (node (lf 64325524299813) (lf 112157702848552) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858284177) (lf 8560027915313891016712) (lf 114912858284177) (lf 114912858284177)) (node (lf 16980549875) (lf 7010555475006696325162) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677893641) (lf 123156241973344) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029098) (lf 1004417075240370184) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843417) (lf 792723697592205324) (lf 1843417) (lf 1843417)) (node (lf 141304224522429) (lf 9445588747533616136242) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 126455045701766) (lf 98966650126366) (lf 126455045701766) (lf 126455045701766)) (node (lf 565315) (lf 1004407181514620964) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 9002803819577788989454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 1335431) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 15033172008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 950373881725190182) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 6936723450620822208532) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3228003) (lf 2885787659) (lf 2885787659)) (node (lf 3288703017) (lf 138552156323916) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806735) (lf 1098994320306765886) (lf 61028331806735) (lf 61028331806735)) (node (lf 138553767592108) (lf 9445615761434799013924) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 114361021636744) (lf 13691543628) (lf 114361021636744) (lf 114361021636744)) (node (lf 34638307680295) (lf 123152819290158) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 9445498652451324379144) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 9003056036550084984874) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014032031887) (lf 112159850332176) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551150198964) (lf 116011630624780) (lf 138551150198964) (lf 138551150198964)) (node (lf 1728715) (lf 882802288551657484) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 9445804925813288452156) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 12080021550) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754491495030974873608) (lf 1071972721200316458) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274535) (lf 9445579723841686962196) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863553039) (lf 3277173) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 139654889193596) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297806) (lf 1153052360651571310) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084202601) (lf 7674638259462424887334) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10182981059645284720644) (lf 4496670760) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12282405017) (lf 1135017065582559304) (lf 12282405017) (lf 12282405017)) (node (lf 974871) (lf 7231970428395444469768) (lf 974871) (lf 974871)) (node (lf 1153056760913527000) (lf 9445579739234849751088) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 319523) (lf 9371954874934276915216) (lf 319523) (lf 319523)) (node (lf 69823216705591) (lf 950349691261059092) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980386013) (lf 1153029265336860684) (lf 16980386013) (lf 16980386013)) (node (lf 17249067233) (lf 9445804950002544263272) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994347) (lf 116560312827956) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107668971721) (lf 1099000916437008432) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960349040712) (lf 8781397866791225835556) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 927828394321764490) (lf 3441023) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8929061901273753084066) (lf 1008893185466564638) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62128917192781) (lf 7674485120582419595272) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679219) (lf 9445588740936546369574) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691241495) (lf 918841538850160698) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559963) (lf 950340894362599432) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002143725928598) (lf 8781695088973470040072) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926889558077) (lf 8781695110963702595632) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 810742502000967812) (lf 138548666662936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1144019321196298398) (lf 1153044110086504468) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 141302345441489) (lf 7010510423617259749390) (lf 141302345441489) (lf 141302345441489)) (lf 3326217))) (node (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61027123585063) (lf 116560715481146) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772246155) (lf 950367286131720252) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 6936777502612443775012) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170917) (lf 123152819290152) (lf 12148170917) (lf 12148170917)) (node (lf 123709085556881) (lf 6272640657369000624136) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549861) (lf 9445525692740786323498) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876937) (lf 1144037463741677664) (lf 10268876937) (lf 10268876937)) (node (lf 9224227823600260169882) (lf 1098994316682887176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777817) (lf 1044925280483049484) (lf 1777817) (lf 1777817)) (node (lf 9445872513900345000124) (lf 9445804920315730313266) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 22542605918217) (lf 112160789856286) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 1044957720103157796) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 7674692289463813898254) (lf 1876163) (lf 1876163)) (lf 3277089))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 138549069316126) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 1153044111160246308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 7674728318260832927758) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 91277957943850287122137102) (lf 112163608428616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249052440094493458500) (lf 1071979319478042684) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980467885) (lf 7010609514903689986084) (lf 16980467885) (lf 16980467885))) (node (node (lf 5435957257) (lf 13087637548) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573461) (lf 918828889500385324) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229322158224) (lf 7674593206973476683784) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443416757) (lf 7674692304856976687146) (lf 16443416757) (lf 16443416757))) (node (node (lf 3959676955) (lf 83572547584016) (lf 3959676955) (lf 3959676955)) (node (lf 68723570860085) (lf 122606552645644) (lf 68723570860085) (lf 68723570860085)) (node (lf 614427) (lf 1098969576328445964) (lf 614427) (lf 614427)) (node (lf 115457138711704186097745982) (lf 9002866895261339729980) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 98967589650476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503843527) (lf 1153037514224697382) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 7674638249566820237332) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3162479) (lf 11476885643) (lf 11476885643)) (node (lf 3288670225) (lf 138552290541646) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644899552838074382) (lf 1153037516237963332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438094895) (lf 8781695104366632828964) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (node (lf 12819292339) (lf 1144052852273938478) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406084) (lf 7674638242969750470664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001705) (lf 7010564485504485965872) (lf 17249001705) (lf 17249001705))) (node (node (lf 999903581552427150) (lf 138548129792016) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 140751649374220) (lf 4228341807) (lf 4228341807)) (node (lf 2056347) (lf 1153018270220419084) (lf 2056347) (lf 2056347)) (node (lf 70927023841393) (lf 9445669818923978719294) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074183301) (lf 3244349) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 13825065006) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 1004400585250062384) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 9003056024455457079316) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 92487031319405306755432466) (lf 927828389891784734) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412365) (lf 747672307484426248) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 6936777503711955402790) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235077) (lf 94568939110444) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 1008919573745631310) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 9445579717244617195528) (lf 2023641) (lf 2023641)) (node (lf 17114833147) (lf 9002866888664269963312) (lf 17114833147) (lf 17114833147))) (node (node (lf 1400995) (lf 94568200896536) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 950357387842568212) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 1099005860212703244) (lf 794719) (lf 794719)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3408201) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 102266795671606) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 1004407182454145074) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960214593576) (lf 7674611236765148987428) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1140973581) (lf 13087408144) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834789) (lf 100059182383144) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843385361) (lf 6125057697579801018376) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 9445669805729839185958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 1008918477656555596) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 950352988990685192) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 792711602964119564) (lf 6510288921) (lf 6510288921)) (node (lf 14020102025498824769596) (lf 7010609522600271380530) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 30239724216359) (lf 774702706307989528) (lf 30239724216359) (lf 30239724216359)) (node (lf 8657559601) (lf 950356289404665892) (lf 8657559601) (lf 8657559601)) (node (lf 1153045214564909264) (lf 8781415869095107444750) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929636) (lf 12080021544) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 117111478853765) (lf 950357389050527782) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 6493992585651732906004) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 3408225) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695688749) (lf 13422690376) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432139) (lf 1153044112770859068) (lf 14027432139) (lf 14027432139)) (node (lf 15369609389) (lf 8781496945983028166692) (lf 15369609389) (lf 15369609389))) (node (node (lf 114910844559503) (lf 13087703092) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148056213) (lf 1135007169977434158) (lf 12148056213) (lf 12148056213)) (node (lf 1745107) (lf 6494019600652427411464) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 9445588743135569625130) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 9664004112) (lf 12550660251) (lf 12550660251)) (node (lf 8389107757) (lf 116010288283660) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 855777391849848844) (lf 1810635) (lf 1810635)) (node (lf 141304358985919) (lf 9445615774628938547260) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 872488965) (lf 3195187) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 112161729380396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646665) (lf 950362886877184042) (lf 1646665) (lf 1646665)) (node (lf 1876165) (lf 6936777493816350752788) (lf 1876165) (lf 1876165))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91882494582086001678942224) (lf 138552693194836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 1153037517043269712) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452495) (lf 9445831934216913190948) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292327) (lf 9371783759039157452854) (lf 12819292327) (lf 12819292327)) (node (lf 9003002017000365523092) (lf 9445525674049088651272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105589) (lf 9445534703238575964208) (lf 2105589) (lf 2105589))) (node (node (lf 253969) (lf 7600833256674315042832) (lf 253969) (lf 253969)) (node (lf 4228309023) (lf 1004399483456716814) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 936852081955274764) (lf 6510321741) (lf 6510321741)) (node (lf 8658083937) (lf 9003056050843736145988) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 12684992683) (lf 16912449582) (lf 12684992683) (lf 12684992683)) (node (lf 128106595147913) (lf 950367285326413872) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 6272640672762163413028) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 3441021) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816485367955) (lf 1144001175226794014) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843434569) (lf 936823494652559368) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926083956785) (lf 7231970444888118886438) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 954846693886673028) (lf 13087146030) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064487963) (lf 9371954912317672259668) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 8781505937789120135176) (lf 1728663) (lf 1728663)) (node (lf 17114816755) (lf 8781532981377116962864) (lf 17114816755) (lf 17114816755))) (node (node (lf 88253503491431971867082756) (lf 102264782405656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866527) (lf 1004407180440879124) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843423) (lf 6493920524759159963662) (lf 1843423) (lf 1843423)) (lf 3293443))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770743847) (lf 123157516910646) (lf 34637770743847) (lf 34637770743847)) (node (lf 1663051) (lf 1071972721737187378) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7010555471708161441828) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 878301993096364056) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412517) (lf 139646432821288) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573325) (lf 6936714436824497684488) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724904574675183108148) (lf 9445804913718660546598) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159239) (lf 1008922875703066708) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 1004407179635572744) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 936830091722391564) (lf 1777877) (lf 1777877)) (node (lf 17249050869) (lf 9002857882564526833714) (lf 17249050869) (lf 17249050869))) (node (node (lf 88859811120682653817520134) (lf 10603528222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1056829) (lf 950362886474530852) (lf 1056829) (lf 1056829)) (node (lf 827459) (lf 7231916388498450808846) (lf 827459) (lf 827459)) (lf 3490067)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 13690830888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 950363986120392742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8560027921910960783380) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609028) (lf 3514795) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288719377) (lf 116561923440716) (lf 3288719377) (lf 3288719377)) (node (lf 14832738501) (lf 1044951124778221630) (lf 14832738501) (lf 14832738501)) (node (lf 128658162942124) (lf 9002866882067200196644) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 936845489248256136) (lf 13087752250) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322458773) (lf 1008919572671741998) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 7674611221371986198536) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 8560226092389193351210) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 100065222246416) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 122608163454988) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827019) (lf 1153014971685486604) (lf 1827019) (lf 1827019)) (node (lf 140204578824383) (lf 8781695117560772362300) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 11543642156) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 950367284923760682) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 7674692292762348781588) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270128132100) (lf 3506545) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450128) (lf 139653010145376) (lf 1450128) (lf 1450128)) (node (lf 131405532684431) (lf 1153049062116687976) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654017663182) (lf 9445498668943998795814) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10182836929063844724740) (lf 16913031292) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642841255) (lf 8265060189303468556360) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 9002812823478508863496) (lf 680007) (lf 680007)) (node (lf 2105577) (lf 8560136023695180660784) (lf 2105577) (lf 2105577))) (node (node (lf 794641) (lf 1134986279256440848) (lf 794641) (lf 794641)) (node (lf 8523341855) (lf 1004407180038225934) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 1153025966801928204) (lf 8389369933) (lf 8389369933)) (node (lf 8657969249) (lf 9445777915210640457808) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 109963242962996) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906181) (lf 1071972721602969648) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454227529) (lf 7010510435711887654948) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113810124955787) (lf 3359103) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945163411) (lf 9371783745845017919518) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843434513) (lf 6124958618387998687240) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 9002857875967457067046) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954862087250813060) (lf 918841538581725238) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124558541550600218) (lf 9372081019704308629600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 8781587002582412951560) (lf 2023623) (lf 2023623)) (node (lf 16846250171) (lf 8781587024572645507120) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414894044026257412) (lf 116558433779736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1144019321196298398) (lf 1071972719723921428) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843297) (lf 6936714440123032567822) (lf 1843297) (lf 1843297)) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3490127) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61027123585067) (lf 109963645616186) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758980235) (lf 1153044112099770418) (lf 13758980235) (lf 13758980235)) (node (lf 1925323) (lf 8781442902787499622436) (lf 1925323) (lf 1925323))) (node (node (lf 44533509398543) (lf 1008913529116033048) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325524299797) (lf 113257214492712) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085573265) (lf 8781388844198808289288) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662549) (lf 7231916403891613597738) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573011789929414664) (lf 123158389456992) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029082) (lf 1044951121154342920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 846766893925957644) (lf 15101272217) (lf 15101272217)) (node (lf 16980549853) (lf 9002947954557074407474) (lf 16980549853) (lf 16980549853))) (node (node (lf 1035927981061849222) (lf 100066161770526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 950367284521107492) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9445525677347623534606) (lf 1892581) (lf 1892581)) (lf 3293461)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 917544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 1044951123167608870) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 7674593213570546450452) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672361) (lf 139651667968076) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929465414) (lf 1099000917376532542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 13691805772) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 1135030259721961518) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 6567833598545164107784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 9445777894319919530026) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 113259361976336) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 116012436029452) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056403) (lf 936845484885409804) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 9445831947411052724284) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350181) (lf 12214255662) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527523827993837576) (lf 1071979318270083114) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 9445588731040941719572) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863536651) (lf 3309941) (lf 43433863536651) (lf 43433863536651)) (node (lf 32439284424723) (lf 86864505929758) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125265038) (lf 1153052361456877678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913489) (lf 8560081975002093977638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190675) (lf 107214866432040) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499317) (lf 8265069198701746569292) (lf 1499317) (lf 1499317)) (node (lf 103367511432038938879508502) (lf 7674692286165279014920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056315) (lf 7231979457584931782704) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 1134986279256981520) (lf 352291) (lf 352291)) (node (lf 69823216705583) (lf 950350790772703252) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 1044949469739221004) (lf 14832804045) (lf 14832804045)) (node (lf 17249050849) (lf 9445831971600308535400) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 123157382692916) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311039013001) (lf 1153037514895786032) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040680) (lf 9002758795676143108132) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 927828394321764486) (lf 3473791) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929043885775664726162) (lf 9298167906335885885470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 8559928836122088685576) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 9445615762534310641702) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893331) (lf 1008913531397734458) (lf 10268893331) (lf 10268893331)) (node (lf 138001528627387) (lf 950349690455752712) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 9003056017858387312648) (lf 6510288981) (lf 6510288981)) (node (lf 14020102025499227619420) (lf 9003056039848619868208) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1026919682631049378) (lf 139648178307096) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228358193) (lf 950350791846445092) (lf 4228358193) (lf 4228358193)) (node (lf 9445746397716005191888) (lf 8560036925811680657422) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178765))) (node (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026049777679) (lf 123157785346106) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634004080183119200394) (lf 950373883201585212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 7010564478907416199204) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473613) (lf 10940039198) (lf 3288473613) (lf 3288473613)) (node (lf 12148170901) (lf 1135030259721961512) (lf 12148170901) (lf 12148170901)) (node (lf 123709085524113) (lf 6494001586253917896712) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549845) (lf 6936777505910978658346) (lf 16980549845) (lf 16980549845))) (node (node (lf 14563877013) (lf 138549404860528) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 1153037512211431432) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1153011673150554124) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 9445831941913494585394) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 113260301500446) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 1071972720797663268) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 8560136005003482988558) (lf 1876131) (lf 1876131)) (lf 3178789))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 139648580960286) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840344261) (lf 950352991003951142) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 8560226076996030562318) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 113263120072776) (lf 1450033) (lf 1450033)) (node (lf 12248998395249496195084) (lf 1098994320172548156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15772262573) (lf 7231970443788607258660) (lf 15772262573) (lf 15772262573))) (node (node (lf 44533509398537) (lf 1335342) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058213) (lf 1144008871808729132) (lf 12685058213) (lf 12685058213)) (node (lf 1008921229187940496) (lf 8560036922513145774088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664461525) (lf 8560136020396645777450) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959644179) (lf 5829855753602429288464) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860077) (lf 116009617113100) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608356753915930) (lf 1153012772662198284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711701987074490430) (lf 9445588753031174275132) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 100067101294636) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893165191) (lf 950356289807319082) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 8560081965106489327636) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 7583703081) (lf 139651802185806) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967755) (lf 1153044113307729988) (lf 131405666967755) (lf 131405666967755)) (node (lf 110621361578709332567834670) (lf 9003056033251550101540) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 12282388647) (lf 6863008549512073887796) (lf 12282388647) (lf 12282388647)) (node (lf 8117540287063797563540) (lf 8560081958509419560968) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105591) (lf 7674647272159237783600) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140077751713934) (lf 139647641436176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 950340894765252622) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956932425629850) (lf 1153019369732063244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8658083965) (lf 9445804926912800079934) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 13221666949) (lf 13221666949)) (node (lf 11879686315) (lf 14227767342) (lf 11879686315) (lf 11879686315)) (node (lf 110514274869385) (lf 950362887279837232) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 9445777882225291624468) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590043146) (lf 3375485) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 102816619602099) (lf 1008893184392413214) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434573) (lf 765686706262343688) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084153425) (lf 8560090982201348735014) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117110136316053) (lf 107214597963822) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638710399027) (lf 9371954909019137376334) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 7231979435594699227144) (lf 1777815) (lf 1777815)) (node (lf 16980599027) (lf 9445588746434104508464) (lf 16980599027) (lf 16980599027))) (node (node (lf 1466531) (lf 10200924184) (lf 1466531) (lf 1466531)) (node (lf 69823216607263) (lf 950362885400789012) (lf 69823216607263) (lf 69823216607263)) (node (lf 778319) (lf 1153049056546455564) (lf 778319) (lf 778319)) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637904994319) (lf 109963377180726) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262138234951729288) (lf 950367285460631602) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 8560054952304818077732) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175854093) (lf 10939990040) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661834773) (lf 113254932529192) (lf 33538661834773) (lf 33538661834773)) (node (lf 62128917192721) (lf 6272631650169745866760) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8781695105466144456742) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 112163273179212) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 950356287525617672) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 846754799297871884) (lf 5973286937) (lf 5973286937)) (node (lf 17249050875) (lf 7674692309255023198258) (lf 17249050875) (lf 17249050875))) (node (node (lf 88858040197222780681601030) (lf 837753097467314200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1056831) (lf 1004399484933111844) (lf 1056831) (lf 1056831)) (node (lf 843877) (lf 6567833601843698991118) (lf 843877) (lf 843877)) (lf 3326221)))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 89464347790445215167578120) (lf 12214255656) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 125908377247941) (lf 1004400584578973734) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 6567779561946705330196) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 3440993) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719401) (lf 138551887888456) (lf 3288719401) (lf 3288719401)) (node (lf 13758980293) (lf 950367286265937982) (lf 13758980293) (lf 13758980293)) (node (lf 16980222125) (lf 9002857874867945439268) (lf 16980222125) (lf 16980222125))) (node (node (lf 114910844559497) (lf 12215148598) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443154597) (lf 1144014369366392878) (lf 16443154597) (lf 16443154597)) (node (lf 1728707) (lf 6936741458422261956616) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 7674728333653995716650) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 94567664025616) (lf 12550627475) (lf 12550627475)) (node (lf 11658900734477227950124) (lf 122607358050316) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2056413) (lf 936842186350477324) (lf 2056413) (lf 2056413)) (node (lf 141304358953199) (lf 8560226102284798001212) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 113261241024556) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1004406082405629994) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876133) (lf 7674647256766074994708) (lf 1876133) (lf 1876133))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450156) (lf 139652204838996) (lf 1450156) (lf 1450156)) (node (lf 131405666967695) (lf 1153044114113036368) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 6494019617145101828134) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 1335408) (lf 1220629) (lf 1220629)) (node (lf 12819292311) (lf 9371954898024021098554) (lf 12819292311) (lf 12819292311)) (node (lf 729159) (lf 6936777487219280986120) (lf 729159) (lf 729159)) (node (lf 2007273) (lf 7010609521500759752752) (lf 2007273) (lf 2007273))) (node (node (lf 794655) (lf 8264916043329066860560) (lf 794655) (lf 794655)) (node (lf 8523341879) (lf 950362884998135822) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 1044938474622779404) (lf 8389402717) (lf 8389402717)) (node (lf 70926889525345) (lf 9445804930211334963268) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 17046683694) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013061) (lf 950373882396278832) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 6494001601647080685604) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3473789) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213615283) (lf 6863008537417445982238) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523123217) (lf 1044909887320064008) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323209296) (lf 7674692302657953431590) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 954862087250813074) (lf 138549404860462) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 67624059232307) (lf 1144030862041284692) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827015) (lf 9445588724443871952904) (lf 1827015) (lf 1827015)) (node (lf 17114816747) (lf 9002893910262034235440) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274414894044227608610) (lf 109961363914776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140200551833759) (lf 950367283447365652) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 6125057700878335901710) (lf 1827023) (lf 1827023)) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 40134926016521) (lf 40134926016521)) (node (lf 25841409253391) (lf 12214730806) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 1098994319501459506) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 7231916400593078714404) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 878304192119652376) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 954873077803057192) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 7010501413119470108680) (lf 114912858316945) (lf 114912858316945)) (node (lf 112434676543674628493180980) (lf 9445831935316424818726) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6715326495144419672198) (lf 116561319690324) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001260109995) (lf 950367282642059272) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 747687700647411724) (lf 14564368537) (lf 14564368537)) (node (lf 17249050845) (lf 9445579740334361378866) (lf 17249050845) (lf 17249050845))) (node (node (lf 100066766635142) (lf 94568603549726) (lf 100066766635142) (lf 100066766635142)) (node (lf 1056817) (lf 1004406082002976804) (lf 1056817) (lf 1056817)) (node (lf 876647) (lf 7674638246268285353998) (lf 876647) (lf 876647)) (lf 3178773)))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 1138823) (lf 1138823)) (node (lf 90068884532267570048622626) (lf 13825065000) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 1004407181648838694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 9002749779680795328532) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 123158993305676) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989769924) (lf 1044957721847988286) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 138554170245292) (lf 9445588739837034741796) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 114361021636750) (lf 13423108168) (lf 114361021636750) (lf 114361021636750)) (node (lf 9002857884217955877012) (lf 1135020364117164078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 8560054936911655288840) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023607) (lf 8781587021274110623786) (lf 2023607) (lf 2023607))) (node (node (lf 4228112399) (lf 102264245534736) (lf 4228112399) (lf 4228112399)) (node (lf 139100905971885) (lf 116011227922444) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056415) (lf 846773490995822604) (lf 2056415) (lf 2056415)) (node (lf 140204310388927) (lf 9003056046445689634876) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 138550008840236) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877828) (lf 950373881993625642) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 8560136008302017871892) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270329483268) (lf 3539313) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879678096) (lf 16912449648) (lf 11879678096) (lf 11879678096)) (node (lf 8781650092566125297862) (lf 1153049062921994344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017630414) (lf 6936768496512700645414) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10182981044251920580612) (lf 17046986878) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 918844282663174216) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 9445534681248343408648) (lf 974919) (lf 974919)) (node (lf 2105561) (lf 8781496952580097933360) (lf 2105561) (lf 2105561))) (node (node (lf 1297089471254298640) (lf 1008885488885170192) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 34638576148527) (lf 1071979316391034894) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 936856480001851404) (lf 15101305045) (lf 15101305045)) (node (lf 17249067261) (lf 9445804936808404729936) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 846773498580123812) (lf 112162266251316) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119310502109321) (lf 1071979318672736304) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227497) (lf 7674593222366639472676) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 711647915559436422) (lf 3383707) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133603213598867) (lf 900806794409476126) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 6493893499862860808200) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577380161131920359472) (lf 9445579733737291612198) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 3691192343) (lf 3691192343)) (node (lf 105016045559987) (lf 1144052852273938544) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 9002947931467330224136) (lf 1630359) (lf 1630359)) (node (lf 9372081034555501134010) (lf 9002947953457562779696) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 99517413499013) (lf 123155503644696) (lf 99517413499013) (lf 99517413499013)) (node (lf 139650796044446) (lf 1098994317488193556) (lf 139650796044446) (lf 139650796044446)) (node (lf 8657838161) (lf 8560027918612425900046) (lf 8657838161) (lf 8657838161)) (lf 3227913))) (node (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 112162668904506) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772278987) (lf 950363987596787772) (lf 15772278987) (lf 15772278987)) (node (lf 1925291) (lf 9002803831672416895012) (lf 1925291) (lf 1925291))) (node (node (lf 1140957193) (lf 107212585173016) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 1144027563506122792) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 9002749773083725561864) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662517) (lf 8560081977201117233194) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893333) (lf 1135030262339436640) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 1044957718224109576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777865) (lf 882795691481792524) (lf 1777865) (lf 1777865)) (node (lf 16980549821) (lf 9445669812326908952626) (lf 16980549821) (lf 16980549821))) (node (node (lf 1035927981061849222) (lf 102265185058846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 950373881590972452) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 6936777490517815869454) (lf 1925349) (lf 1925349)) (lf 3424537)))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 16912449576) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 1044957720237375526) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 9445498659048394145812) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 3228009) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 116562057658446) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 1153044112905076798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 8781587017975575740452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422724115) (lf 13825761358) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 1144037459110920238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 6936768480020026228744) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 9445804915917683802154) (lf 17114783927) (lf 17114783927))) (node (node (lf 999886538786652302) (lf 116557896908816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138551150149804) (lf 127557509644300) (lf 138551150149804) (lf 138551150149804)) (node (lf 1728667) (lf 1044931877552914444) (lf 1728667) (lf 1728667)) (node (lf 9445881518900173848766) (lf 7674728344649111994430) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 12482723886) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 1098994318964588586) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 8560226080294565445652) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863536647) (lf 3252619) (lf 43433863536647) (lf 43433863536647)) (node (lf 92484965266054652776169490) (lf 810734797835321374) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 1153055659186454644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 8781442903887011250214) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 123156241842216) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499289) (lf 927853680941187148) (lf 1499289) (lf 1499289)) (node (lf 1777875) (lf 8560136001704948105224) (lf 1777875) (lf 1777875)) (node (lf 8523849851) (lf 7674701315354766327856) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 1143993478645940240) (lf 417827) (lf 417827)) (node (lf 69823216705567) (lf 950352989795991572) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353237) (lf 1071971067906097164) (lf 16980353237) (lf 16980353237)) (node (lf 141304291885280) (lf 9445831974898843418734) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 12080513076) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035209) (lf 1153044111965552688) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 9445480653445977653284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061900174174208146) (lf 1134993975838375966) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843418129) (lf 9445372551661757775880) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662515) (lf 8560226090190170095654) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 1144021520219095098) (lf 10671562903) (lf 10671562903)) (node (lf 103916399648939) (lf 1004392885984198664) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 9445777875628221857800) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619388) (lf 9445777897618454413360) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1026915284114751620) (lf 8264852997332330070040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 516157) (lf 1004393987374891044) (lf 516157) (lf 516157)) (node (lf 1013431976714764496) (lf 6936741461720796839950) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195149))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 61027123585039) (lf 12483166266) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679437) (lf 1004417078730031164) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 7674647265562168016932) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957261) (lf 13087522846) (lf 5435957261) (lf 5435957261)) (node (lf 16443154611) (lf 138546787516456) (lf 16443154611) (lf 16443154611)) (node (lf 1008921229322191048) (lf 6567788562548890320904) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549813) (lf 9445534699940041080874) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877001) (lf 138551552344176) (lf 14563877001) (lf 14563877001)) (node (lf 4094124085) (lf 1153044109281198088) (lf 4094124085) (lf 4094124085)) (node (lf 1007709) (lf 792724797103849484) (lf 1007709) (lf 1007709)) (node (lf 70927023726655) (lf 7231979464182001549372) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 26940786663433) (lf 116558836432926) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 1098994318561935396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 8781496933888400261134) (lf 1925351) (lf 1925351)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p34483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x408e17f8d5705c60bf467188bb032d2afe211802891771b6430385f90f8633c40dc861f0072075440188a71176200445f87e10dd61d64348869308fe091c6668d150657026c05a41e78eb635620e7c3f30a2e10020cbcd250f8633c40cb81f91a0a0c9c0e382071aa619140f841979a4a079c8118327038e065c0f78345064e071c3e18cf10032017c16e8cdb05f234f419587fd1186204c8228d1504ba02748364197868a0c9c0e38b7116e6180416b86e10dbe0b3c0fb8d57001a0194031805f0ab6336c0e78d1506be0d941b690611a92069c1338197157d073e3e18cf10c3e06e412e8231013a085440b88bf1002073c17b8ce302fa052a811c1e7064e071c7f5860103e13fae0e3832705c200640f74fc58cde3f120f3cd25038e34140f382631fd609941308cdb1aaa3524050867d06ca08b20f3cd250f8633c40dc81e711861ff48378ae320b60742571c7c3204633c2195c7c319e20df411e8ae31aae071c36f906705fe1f0c67881b916e22dcc3159069039a074469486210c363f0c6a88d5306560fd40238523088a105a834c7c319e2416e01a8ccc95c706e430f82f3039d079e6828d25038e1f0c67881b91026079c57182e305fa0be417f8ce31a7a355c11e906920e6345483883491a9241e43ad8d5920f6355431e866f20b541ee3c983d2a0f31f0c67881b90072073440188a71176187c83a82190be21baa839c7c319e206e46928d3d047a00e40e68801117e1f8466687c319e2349469e823d007241ac7f88cdaa0d7026407380aca0d31f0c67881b91a4a08f4682834520e2411468a41e7902620240e387c319e206e418c9069064a079c2f7863d1a9200140298d5519b641bc10c8d150cfa0284116835f20d541be3e18cf1047e3332571cd051a4a071c3e18cf115c60b6483987c319e20d140dc906f20e3204c4048217042a17bc00281eaa08b0d948224ae3902634940e387c319e206e40088027023a04ac0938ce300722b8c83882db0bf21b8c36f8d570c3e0bdc0e98803114e1fcc3e18cf105ee00e45b88b730272145428b90779aa2411c20c507581363332838c7c319e241c4839c23d046238da838c3450f8633c40dc821720dd2b8e3e18cf1102620246828d25037217bc0f5800515c60d14836906f9a2a0d941af906b1a9141b60dc823104292b8e3e18cf1024e338c0e382db0dbe355c17b8ae2a0d70f7469e50698f8633c40dc8319064e34140fc81e8a047187c30d90231aad419e17f832902520b72832c56b0ab507d603281f4a0c7193c2ad4fdb808e3f6a830c2e303861f0c6788d3d1a520b941798d311aae0c9c36f8fc2913f22fc44f505f8ce21a4a82ec191031e00a282dc1bd1012204c0f5800504311f7e46287dea0b317043bd50578c0e1ac23e0c7c1001541560c78374a07b18fc81e47c58f8a002a829c6df1aad41463178692a09f067406b504d87e6187428b8402a0971fc445f87e0a09315ac2945047892a123c2d3504587ba3522415c8c3105522f637781390f9e22f2821c82f117e205a3e1d0331a7a1f0c1f48d24a08303f4056503f87ea106281ec7930d6140ee31f866aa0730fcc20186ef206f217c81ac8a7117540ce183862f038209540ee503180be07ca817c7df118a2092816c1ef03e2005c2ff822ca05718cc0e0830f03b940960e090249a9b07046a6502991862022813c1c10c5e092c0ee50258c5e0772811c72f1aa520360e080490c6a07823e4c7c910191fee45387faa0430fdc03084b50c9210aa71bce371a29407e348901d8ce6406e33a85a6a03319c435848239012230c4115017813608d410a47c384a21f0a80ac80b102b231440a5013801a003c0f985ff0451404608f82be9087401c421500fa00e1f72806c3f5009218d420a500b87ea012431a8416a01315b429547cf8f9e1fd2803c8c31025401633b8694a007202c416c8c51059001e0df8007009a0b0c18c81f4a00322243f24fff8fc2217645f885c9ffb1b7c16f47c383823fe46a88ffb001e00ac0228ce30c5e077417182fb061e0c1c6988d571a7a06fc08f86db0a2e04e43f787c310560b141a2834b044a34527fdc1c10c5e077a7fcc1c1009218d40ef4ff7917e20027fac681014e08aa71bc35f1a79226e3e4889b0be53856050867d0451353616c82db002217e40f1469b8b6e15a42ef46978d2e17dc34d40dd837a014c13781ea81b7036c00b80dc9a5333c469e82f119c534866908e1505ea3a2a690c2f305ee38da68cc0510c7607aa688cd111a32348413a8d289a33097c12d8d4c9a23343468c82691a213fce05385a69fe3028433b822c9fdf192c7f6c6710d713fae6828d2504b234527f4c5cd0ae213f42ef4fe7840207e46794fd38b9e3f4a222c455088a156a7f2c67d0d652e5e5cb8b990ab53f8e2e883d917e53f861bc8fdf8eaa1d4c3094fdd9fa2069c235c18b00511196235854308c93f6e1fa85230c62106233cc67b0cf2169a7ecc88d0ccb232c43e46638cca179c3314fd7831602a243ac8cb11191f463e888749fab173c20f847109d612e27e9c41f09791ade3a8879c8d6b19f411643738d6e17fc35a437186e616941b846a98c7219bc3544fd182ca06240d34fcf8d061a243094fcd94fa0e045194fcb8d0a1a2c3094fc9831a06827e3c3a305760c827e2c1bd04ea0d2410b4fc3824e0b727e0c1b903a1) (ReplayFast.packedGroup 6 0xc8a870c8dd103f22cc40f50df8a1a42fa86ec87f109938563a883cb031a436c70a8376828305240a08028a1b7174c0b5818d034d436623885a6a1af0c9c18b4761870a1d8286ac58f0b220dd283dc5d320f541861e59060a1a7020c03f8028a1a306141908353106a20fe465883ea19f14241fe8518a19b1cfc83e483391ae20ca865c7190e3a184a294c56f0a51215642b8854a1932374439c8b310e5431e38485bf0ef543162e983cd1f91430e3dc90c18b76178285fc1470a5142f62b184e10bb142ee0698fd4a17314442d350b78c8a19aa85ac62903b942ce2df852886bf14341af50b18b7213ec2ef50af85e63a0a41bc8c1106d1fde46087f6a15b1c5438886129193232c4648762a157235c8555071a0e22352855c84b07e122e645f88b8a1531d3c3a68612a14f14443a686e4a013143480450a584ee3cda851c5d10ea20f343d050a181a612e284fc50d0b7a14a284ec50d0a51426e2028524a13313bc2388496a12f188c34950958a1a1492449c8951125424e3388e36812b049c16c40938126003404a50918b761dea847c63f211b188c33547038dee1c0c309508b858e0dc2844c2bb1ec9421e1638374a10b062c065819e9077215c41d506f871641ba841c8d711a942062e4870f075e1e0a83fc18d0ba63f241ba816502d60b7283ec5c90e1e0f143c150798e1e0ebc83c50738b9a41ca466c41f08d121fe46588c890fb21fc3b088c11199219643e88cb10c941ee1e4816b1f9141e62e4873f0f4e41bc3c190779192232c46c50738ae641ca83ac63f0f3121d643a88c88df71bcc37d8612a0e716ec3de85e0a0e3235c425506f8f4e41b639f8760a0d3057c7e4447b832211ec2d3469b8b9a1a6a0e8c03d03a1419e2de84050a4d202603b87d39012230c3e950638cfa1ac2830c75120a71c7c3cd50238c2e19720fac1c30c9e07d20f6c1c320460ccc2ad864f03d9408e0e181f120371c548314feb90561ff271bc6230d29354607280ae9a0b192c3584ce3814a169a5b9c62b0ef52b8e2bb855a917719dc11348478cde09dc04e8218908b1914818481380ba156a400c8a7108d0d9e1b3819b07a11fd631f86b08fcb0274137821886bf16dc29441ed80ca07ca0f3c0a10451065e0f383252046079c1938d05064a35240f682c7068a065c0e38ae306be0d8c1b08d1504da204c3e18cf103722dc45b98253199a00d43fa8215102e206445f888910021f940e881fd1aa6188c15b80e1016211fc1cf86950ef2406a409c1e7064a35240f682c7045e0e7c3b883e71ab1106680387fc83cf1f0c67884191606355c30f81ed068a071c0dc884503ce0d841b683671a7a34546a49053046e22ec83481d50ffa230c409907504292c0e0e382ff0dbe0b7245dc27304da22ec66d805f1a09211620c81ed032e071c3e18cf103721b8c1b1836f05ba34f468a82e305fa0bfc11b8ce31aae00e430f81d5100222fc3f08ccd0fea41820f3c41903da065c0e387c319e22dc45b981e708fe411c6a88ccd0c4200f43fa8b0310892186444886096071f0c6788239048638da422c345038e1f0c67881b9016a1f843ee88bf1186200440981d505c6414c16e8d3d0c020d7c1ab8d151a92085413681f11a091fd604b809b1a2a091c375c6770451079e20c81ed068a065c3e18cf103722c0c1178253048e34f41bb8d15199a00d404d8feb043619b42f485f10cde35543758d530fea200445f884503ce0e3c829c1c70f8633c417182f320a60b720f3c7590d2217d431586b11aae1e4c0f350618f8633c401a9067032d1bae3e18cf1006a065c31182b50d2203843ac872f015a355c3f082f3117e22e43754feb8f8633c401a8197103222243f290669a5340a43fe4b03855e065a3fac7c319e2186c0dc81d503a2418482247f18bf2181c34a441983da1f0c67887f1083234f41af8d15047233323f8c7c319e2049c671803903da0b5c166812b023a009c008834503722dc45b98b031a7a34a47f58d570c561fd43ac874b071e211445f88010fe2075409c86210a2a41da3fac7c319e200e40dc870b0e5e14546a981390c361fd40ea888910093fae3e18cf1007206e430f81d51006229c3f9813502e20d0a581c7c319e2049c67181ed059a00640cb81c706be0d5c68a8d4911762c0c17b8feb1aad41160fe8d049fd7094c3bb839e9607094c58148bb84da07bc68241ed832e1f0c67881ed038e411416d86df1aae0b640938ce305ee3fac45d504583da065c82282530731411619290239a920f7c69e4feb83da08bc20c83991a7910663e1841919e107b63e18cf105f234f40f68419848633320f6d0230f8633c40dc82ff1aae187c17182fd19c600e40ea8803114e1fcc40088bf0fc2071c5b88b73199a3fac68281ed03fa354c19e82e10022009c08e81290272145428b8d510832189c20b84450c82184a20cc5f7208a11fc20c41ed85fa338c81187c319e206e417f8d570c3e0b8c01c81d5100222fc3f08197038e07b4836822d003e0cf4170506d999a345404d906683db333417e8ce320461f0c67881b905fe355c30f82e30072075440188a70fe6200445f87e10ffa230c4048197208a11fc0f69067815a416e07082b483db18242fb87c319e200e40e381b9000a002404d81391a2a145428b867d1aa2355420c863d002207b418c82e0a08b02d404d86771a29)) (q (ReplayFast.packedGroup 6 0x16ac2ae84d707fa451a8c4c62d082d461e02f81f6a30b1edc3a291838e261e628c0c2d30dc945fe3879140a2fb18d481f517b90e622428bcc4c5205945de20f8502a2eb19c434a51738aaa12fa8b8c3cf034145be43988dd0f0d1f2e2e481570e1e1f2c46f8780a2db12748648780a2d7160c3ae51698b6604cc374851ca2cf1c7c1e787a0811b01540465165879a45828b1c019029545863a8879a8a7b236c0ab853ca2bf44342d3515d8d421e12165c71b05961b928adc5830f0123162b488c4a2b30dbc2d35157831a069a432c01f02950b26432851882cf059c16446798cfa08a2259c679096611f28aac41f0971454e886877aa2a311d424b48c38086104a239c4730b4d05b60b688c2a29f15cc858514d8ae61ef42ee4fd99fb214628a5d0c90939452625190c90f09451e28d8665111a17628a2c49d0d9e1f463e888b4a287059401451418e7e1e0a89fc1a5227b067c0c683d285930b24096513b88e212da89cc41d094544de35184a2a26b059409651338c9607da1a7c34f0b0d1fbe7f582c28f831f043f750e3809218d40f150398e8a1e62816c46f0939405e2c18762a027011c20a501188e212e27f3c6a107861e1a7f1c48d0b4d3f7634f849c9a33201480080b680b7015402d84b891af00fc02185269197016c2ad440f881e4252462c5b70bb9230e0b380288a4b143429248c18c3a40e2003c1c3000d22fe2e98fdc91771c3c87148a98ba63f8a0e8c62103a1229e0e188ba914b071481648a3838a22ea3f2c1bb0fc922660ff8fe6912b06fc808488984063462443c1bd202d22160e29012858706fc16142c1837e0b02162c1bf05890afe0df82be83d706ec0f541e9837607a210cc1bd043108560de8214843706f410d4217837a085a10ec1bd04390ffe1f983fe88030fcc200440387e6100a0eac1b903a9127e2e3849e8a3b142428e45198a1214622ecc5c50bb11e0e2e487828f0b17243c247818b921e023c4c5c90f1112962e384a48947171c251449d8b8e1272250c5c70941074e0dc81d2839b06e40e647cb912a1f2a090c895024121a644a88688f8f22fc3e347d7917e1f5a3e2c8c50f89216e462885a8fff23143ff453d918214f2408c8c1102121b6465886c8b0f235c2c3483d91ae20f240ec8d71039212642488a8910721244514879909221e2431c84910c51fae44487ea8fb322243ec47f3914e1fca2f9c8c30be51f0646187c08fdb230c45247e991861fa22f9c8990be5161e44385868a7b220c29e47cb910a14f2090c7ed0241002e3e5800a8f8f1f1c00550bd8b8a42f2898c2ff0dbe04a419482dca0cf15ac2de9066a227057c0d047878b921e1a874c5bf21d141d62e89074a163173485850ab8af242aa04ac1c70129430e2e890c2a09b00ec8264847837a211a0f3c1c503cd40c60e190309fe307147f84ffd838e3ff2678c64b1fc91ade2e886b68d6b071435a41e38382078a0f0c1c103c110461fa8410882f0fd420b46e58a221b92096c513025907760e081dc83bf07040ef41db8382076a0fbc1c303ed08960e282248bc717342f145df8b9a177a2eec5cd0bb907ce0e181f283e3070c0f841ef838607ba296c50d0a59149e28685268a571434295447d87f211f2209c3f5082510561fa84148973173c25c45e58b9a1792215c3f7085508b60e2822c844f0714113422b838a08aa114c1c5045112ee2e784ba896f173c25b44bd8b9e12f225fc5cf097d1e862e887a08f3317443cc479d8ba21e723e1c7c319e134c60cb8d3085bf071c16f42e1838e0b8216ec1c705b90b660e382d885b7071c16d4fc3838e3f0a0d2c5d30349067e2e9819e8343174c0d0479b8ba21e6a3cfc5d10f3d439e2b89112a1b70f2486d50a78e8a439a38cc719214d21160e188449feb07147fa4fd18ba63f42897c15d030117862e685730bc1069e2e981a6a25b10842ad443987fa10e2895d07b068544a620f84f308d1449e00c8150a24b421401441a38ba6068a891c4f908c543a6286870721d141d638e9074a24305ac2ad511f8b9e107c2ad50858ba64212226c44d0ab5447628b8c58a227173488950f98daa219e87c8866a237220446851198c5219aa88bc1e51dad445606580cf0051444e2dc84f70bbd41a62e69068a16b070485a511183ca3ada887d07107e144363a487470c25442e4608866a157057c044818091ab235414790aaa2130c241cc510791ae172446a8782a1831734860482f917e20ba882c7430b920eec3878782a207144c2ad5101867e0f4a684c5cd1a1142862e9841f09e6428275fc6a303ca3afa384c56f0e11414e2e983cf20a5146e284851aa1ff174c684c5bb1a111496292906708161a5287ec5cd0bc143ee20e843ea1f3230445750b38ada42ca42bc3fd086d1f3600588890f991c263848856a1ef188c30945298a1a16fc29450618ba2418287ac5570301220644a8880a1e71734684c5750bc133d66ad8cf503fa3422437c8d710dd43c63a583930dfe1dea877c63f0d5d1bae0e286eaa1c70f0c87150eda10622aa859c50d2165426e29985310645419e286909a9167143483348b1916622c2875c74b079a439a874c40b0a49439e2e887b70e261e6a824c50d0b7e1c248244e158e3e385485150e5879a174483450b38dfa42ca85fc5d320d13f262e98fc890af14342df90be9043215c41050e383ca) (q (ReplayFast.packedGroup 6 0x4acc1a79261256a305c1338c0aa56b09e41318c4aa567173452485d3256306bc4f850878b32165c84352af8ba2174c956c33d07b14aae5f78c4903f2304a954c64525194a9e02c81f2a54b07c40f7864500b22dda951c05903dd4a8602c929f8c8a07ca580c5cf0ba249a47f78b01253e2f7c1038c1ea53f08040fc8bfa96032f9c62981fd18152bde2e785d116022bb42e785d116021a8c57b4b018d421a7c5734af58b9e17445808aeb0d4a2bd294ec0e501594a6e071804f00e54a1621684fea50734a4937434f869e2ede5db826925092ede9418c4a869f2edc64c826718ad0d361a6834ea53328040da898aa52f06b40d789a0a52b312c1f48c78a5270ed41d783a9159d4a4656683ad161d4a3e6c480aca51b07cc00e8612a517400405652898ba627b42e69287835e286a932c05124c94a1613f827b175a30f4605528384d609945da8c3d182d4a0632581f296ab1ed43d587b116a949fe2e885d307660ec41d28ad4a4fb028493c527b8b9e174c93cc05501bd49de3378218a4eb1afc31c865ea4e717442e687bea4e30cb41ec526f80a609f4932525d8ba2174c92e83d8a4db2af41e28aeca4d70ee458952698c7e173c2e88feca4cf1f240f552658c7a07aa92ed25d07ad0efe2e885d3077d498e3438612a4b30cec92c52618b9e174433e864b0d7143be2e785d10cfa43ba92fc0a10d6949762cc8597058e0de292dc34124b3173492d92591435496e2e989eca4b306ac4e152578c9640c292ac035039930f62e785d3063d14ee2e785d304b6099c61e8bb7063f028402f80de863b0c7c29d831ca4a715dc2bd8090a4a300dc1ff8fff015d493e118924d805e3f02925c06500be12e2924c677048e079a8ecc63923b1205604d8814a3b3186c8ec9244a48f19c432584af0d65491601a8fc0a487114c80648158cde097c1568815043148fe029923ea4830ab481780b0a47f18ec411c263055a208c0f5523d8136096410c523b8aea42c291cc6a50f092cfe3518b3989a2128259bcb39166e132c59f4b3389b62cca59ac4c7099a2cd2599c4d109c22cca59cc4c509ae2ce291bc6710d2148d625b84bf2467042c28352318ada16fc37e9094a2bf17048af522f88b2189c0218416a45b188c315873aa457158c26585d8a453158c913c5af0bb146a63a191a8a44b017c8f4522389a21a7c91087810a6214dc2ec917b0939488646e88df10e6224c24e852f0bb145be34f8fdd0e1e45ba90fc56f010605140c0521d8ac613840aa521b8086189c22c8414a43319dc317824b0d29485e4588890a42b16fc2e0903ea3fb10bc59b4cfd99fa081c100820b19c933f68fe820903fa33f28fed1fd19d13b1e73c82431b4934ce6998e8b1b5e08fc79a4d339a66367c11e8d7a9a67090c1208e7299ff34cc10481fd19fd34ce76381fb1a65484e01f8090a42305ec0a74e659cca3a2411c8dac9ccb08ec11b8d789b1f3c146c782431cc9483e007801f0299483600680190299482e0fe82011cd5482600d801d21953fee0208ffaa40f36cc11c8f0aa40b3a246d6823f1e65480e2df87070c5a4252900c2ed1c9547fe33e8226a3f707948fd51fd8406393a8fdc2891c9d47e600f8152a30f192c8c351f78b6e15a487e479d8f3a1e7c38e90a8a3eb16b42ec51f38b5a136c2ec51f18b5a135c2ec51ef808a012429351ed8c06182435951eb8bee1aca8f4c1f70e3a192c3d051e78b0612728f1d09523c642728f2d09d212a049c8f1c047029547862c7859106ed477e80d81f6917f3f448ee81a7117e168c21384b8a3bb155c0b484b923b711e401448b38ad622ca8a5c67508f91e26352841d08de452c3c45115a39e4454235d1cf034a068c0b4846aa3b3197c8ebc883100d47560c681a2a3a7151c2ab8466a3a3109c06884b8a39f06240b281a0a39b0ba41905135831244d28e5c7d9114147260c485a6a38f12bc28151c588de12828e1c5a10f39450e0b491429fbb1364237841d1fb9178e2dc85e2a3833fc412b51bf8ae213f42f245e389f6178a8dec7410ec546ee23e85a69cc31d3c3d04d899fee1f826b8cd712376398477882431b1146ee118823f047a362a730c2370472365a6b8cd711cd635cc11d8e609ae346ec6b882411cc546ee11a82331ae9048e091816ea24f003489343c78c66078a1dfd1bb077e0f1c1de8ace877f2b041df8b0aa3770edc1dd83c515850f063508fa6876f0f041db83c315a9116e023903e8893116c224855aa237190c320855aa15f16ac28e506da0da446c8578f6ea2370ba41768e90a0db3ab48dd8f9c82ab05542ec4c8981a6067a1edc5d30ba20f6a638c3fd0a35318e88d906c9803027412e821497d72fac6448bef05da318a5f5cc0118e20bcc5f54c0185d20b9460051bb85ca3df2883c2210c2520ee41d88e0902b20544124155a20e222a0a7c1550022053a8dcd17b094546de3508786a36b028401451b389723f922f9c5f310b1414633b9050a3631d0c1de8782a35f010c81f51ad87f2169a3b0c6e90ec146ae31f90a8a3530ef48ae51a78c56469633886128ec31d043b051a38ea20dd28d0cfff07fd467e0ea8863100d46767a885171c55466e35686ab0c254666316841481ab062c06a819ea32f02e40cf51958856156a8c9c7410b0d46463a887a0a31f107c25b516ba2d612128c6c7110dc9462e20e902ca28f) (ReplayFast.packedGroup 6 0x1ac425b4c138d6212fa607c6a51299302e351869f12a52f8e6ad8ee703f63a9244cccfd17c6226472c82051a0d2fee7328d8e97e747b48c1436986d2169a5f3c3f507ee02242bc846297c733f46938e7303f63af25e1c7b517852f7e2bd850f07ee1c5c0b1855a979b091c34a4bc3925a184a5ccc4cd21f6219c36b4b85819a11e425c4b77a46e1a44339879896db15742ec4b6389be1b4a293c5b70a4d148e29184168ecb1e9c840475f8ebe15fc3b24b5f8aea430a5a4c0a10cf12546248900c929f003400780de9113253c4a886129047077c00681f28fdf014c41141bb837622222cccfeb0589106620c8bdf17f6080c5af441988322d8c0fe8b76883307ec1048c1e857f1fbc20c4135826a0afc1574135970a0b8c2e685d316da2e645a482fb061a0c3c5e68c491786311462d83810066047c36d82c510621f3c2cc8134979b2e1414d928897332e3c1f48b94970b0afc2e685d313de06bc5194b6d8ba217345c28b9916da312c1f38c5f17731dc43df4b6d860e0afc5b64b99860e17442e983e3047e0a6c11a8bf324b22ee45f14b85860e17442e98b8f170a0f8c14d8231173249645c58bb986b20f525dbc32d176b19140f84bad8db60b125b6cbad16922ed45f3823516da2f8a5dac23f04722db46144bad971e2e1411e8231172a2e2c5b6c67706b2089a5b4cb49171e2e5411e8b8496932d245f3824117dd2d5e1038b51847e282229dc0350a752d2611f824318912c963148b178082077a589c8050fb201ca586c07716031f644024acd8bfe1a52563c30f0ef5205611a8814958b145c51848a98c3e2b12421cb570f5a2d423f7c7ef16ee08145fd47ef840e2c023adc03320d516660d98589835228022a8c035013214ee94781d488332f9c5b4820918a50f5e32281f6877f10640ea43b78c8a0d1e02c81f6857f0afc1c8925b045e0b8c183830905f20c2c1a392b2869f2c3c4f843478ba617441eb834706320d3c5f98c9d179a319430f80390db6047c3f781d4868f174c2e883d7069e2fcc64e8bcd18ca187c01c86db023e07543fe882b0586079460b8acb03de229464c805f186609dc5da42bfa4b617442e988430aa20afc1a381f103de14ec322805907b2302a1a3c8a905f60afc2a8884324b617442e983d90b32165c1ba8347182e08041328259192e32648778c32868f17442e98261076e0efc6098c0f068e2cb229dc269159614ea15fc5511152210c15f925b158e0b8c2cc85970b12150417d830f061a427456683750eb6305c64e8bcd18ca07fc10086db023e2db464b922f192200ec28b861d11792b362e885d307b12b1e2e885d303e207bc322805905f60f642cc859706ea1d6c60545518aa222a442182870b32165c17d832d06ea0d3c94a4551915215442a982fb0672092c92e48a9867a496c4218287158e4aac2e885d3115207e41ec83dd182d22a692d8843158e0a1c95583dd11512b1e56381f103de191402c8acd17f62c061058b5e959b081c10292a4958f0cb4843834f17e6081c1028c9725422db2562c03503a9210e92d85990b2e17442e98843067a0f646258caf069e0dd417d8b0118ae2edc56648438b9e17441b9925b0b32165c957884304a2091c19e873506ee0d3c5f98c9703fa08245d692a316d9210e58692af057e08bc17185990b2e153c2a885530b121504562877b048e0bfc1bb834f18f22e5c6198c65013619bc1a5821b10860e3a562cb0d057e173c2e88ac5158e2c94590869f162d2b1e2e785d1158e2d5c3528b48958f173c2e885cd0d461a843da8b46958b4abc15f8c9f069e421c56283b1158d2c362e885d3255a16642cb8c99069e091c1bb4acb8c9607c2562c5d10ba62c9456583c516190f8622f8110857f0afc1f085d1057e1d642e687bf16264abc1ee8c9e857f2b1415f8bb118924abc19e8bb89fdf017c0f74bb9a4b616642cb8c791fde1d6c1ba8377043e0bec61e927b17713fbe130825b182630f46174c0b96da082c64b4bad8b32165c1bb834f182d0f865d692af158a496c1f08caf187a0284605927b16d2080c39a8c52995f312c2cc859706ee0d3e93f834e87c32b149578c4b07c2317a5dccbb903f207fc5af4bb996c608145ef4bad958a0afc9578bad07ba2ed2562c2bf158a173c2e883730eb217343df8b13197a2ee435286a115452ee62e785d1154e1a8c55c4b138ba217343d387b10f662d4a563c5cf0ba2174c65e8a070d4a27f2562c7590b9e17442e685d30f7e0ad45898bb91fde04345638ac5159213446574b138ba22c4a7f7c5cd161f06bc52442bf857e4abc58787590ba217343df8c9f16271ec43d38b22857f4abc58782bf0b9e17441238c3304ee0dcc64c4b0fa55e2c3c1d985d10ba60ec493f83ab210e2b42587d2af0ba2174c1a79087159b4a441da83af15810d3e2e885d3069e2c4c1da8ac2869f17442e983a707522b3215fd2af0b32165c1a7837724c20afc5878c4a857f4abc1a792610b32165c1bb82bf161f0cf43adc5d10ba60efc566926b161d0afe957875924b631e415f8c1703f22fcc187875a857f4abc1a78c3318f21d6492d822f1fde32644238817105e0afc3adcc9d0eb649cc64f46a989361aa215fc2e3061e2fcc18882ff040e08145e68c65254a047c1a58319057d3fbe2e785d11fdd4986930826704ba30ca930cc4b04e630a21a7d2af0172)))) (q (q (ReplayFast.packedGroup 6 0x1ad2893c05d00c2156c0be856d224d4df616c82db003218040fb537b8ae61eec87e46818d0208a28e2c6690cce42a25a7c7b5169d103e380856d081d2b5626391c495a32b545684b998f622e62259c5a3096542be2ae90aea3031c6c8c052cb891e4b2a638c55f18e1421e0c49086a59f1a04967521d8f5248723c4c4c30f1147760b291dca0ff4cf483f4c5f8f52317a5ccc5b5173145ce8b9879ea6f3199c39d53778dfa419a4dfc7ad0f6a26fa9bac41b09494dce32586b2a6e3196467e536fa592095a9b6c73f0ec54dae289851105b94da63c385371ab54d9e39f8784a6cb109425c52b588e24ad29b1c56d213d2e162798b84a6c311d405451ad8a1e46b29afc23b1df54d76277935b88e212ea9acc8750ec54d5e3f9885ea1b3173c86c5355855201bc693535388e213ac8c750b98c263f7c85c4d539aa63a740fd8edea6974d2c46c5351884a156a95fc5ad257d4d3e009802502954d3684e852d0ad640329a5c83f06a927a6316903e93cb01140a94523808e148a4f1c9e313d20a2c4f24b0b875a2c2a9a4c3a7076a2a0a0c7c13d031d4d1e1d683b514e5012e2bc814500950d361a68320893f044408d80b90982127a56ac3b515a94d160d78a8aa687485c36a534194ba0e24519533f83fe499299ec1c7038a0dc299dc4f902354ce68978028a66f18b43159094a66b133420e80c10d461f42808c4ef20214cce2ff8692a26f107489b451d8b661472985c4f9080a125a409c0611025146e985851aa2d716d48b5421d84ee087292ecaad151e0ff454d418f831e49728c4d189092d4cc627d869a96170ec4585532f88da327a996c61b03a94cae55582a714314ca616285eb03a94c9e31081d491af0ec41d68a3c890b1214976875c8097103446b91ef00954c961478a1ca317130c8c55323835e2aca990c1a913a14c7e0d4931d835e275a98dc4ed0bbd4c6627e869aa62f15d42ef47d18daa1f4425153158956156a989c5b50ec6160c24253119162233a987ca0b261b0a944c8530b87f61192984c37f07e14c1e6d28d2d01c637d2982c72122594c0e38f83cb23214c0614d83f0a5ff43741f852fd883e13cc91f52fb8b6a0e343b152f9a1c20a0a97bc7c90fc14bd615086d290af136442b447d8d0211f2979c8ad0dad0ca6194855a86bf15a41af4abf87ee2afa978c62d0c461182977c7df0fa94bb61fd86e718ad202627a869a8a3b04cc28e41bb837601444044ae9a5da2c6c1538ae8a5db0a3c14b8afaa5d7131c06091c48b0f11bc43785870a6a40b2597c3a7076a2cba974c11b095e0442973c1f7084a192c25f52c58bea4b1223cc4790b4d304e30183f70c120fe460952e5848e1a5a5edcc0517b60bac63a517d809245f2971c67704594b863168410a5bf0c3496ec04503c14b6e02281daa5b3049c16f52d78e421c6c7e552d58bfa182c34a52d383de07c4031901aa5a305b42ad52cf814e08b257acaf51979122e0e081c504ad121e243857d091533d667a88cea59b049c17e82dc895312a42d352cb8c5a19d434852c98c5e0782963c6770d214b162ff869082eb01c40ba52c380aa022a960c2510d2d17e638f879e8b9717e43038690830b172c0c252bf88de131435292bda4421e1a95dc4c523e94ae610f8376a56f18cc0f052b5884e12fa959c5cf083e32ba8bbc46722ee1192957c62d08b52e1620f8b849fb3135c1fe8fd90bb14ab625d84bf083e141a7f9c5d10ea23fcc1bb529384260d52292c56b0a492cb646b818090a322c442849e3852e0a844f14ad5875a0e9c5964ad1a5262b4456a52a987e243743af52a58d4647143e886d2a533137c35191c50fa22d8a8e2c6a32389035e006800f01ad4a562b884f111994a461fb850f0ab54a364729289836a24b293fc8ff035e24b2897c56f027e44ba93dc92924d706bc47e5261a52e4a6292ec2cd0259496e29f854d030104b60ae812ca4b30584033524f9e623ce428b8e20a1eb150c87a4ad1874e2b4291fc46908c6189c81f492391b220fc1a949119246249401444379222243c01442c98fa21b5203ec2c9086d01ee03d800100f948f634f91938f0e43248e24185830a464a876d0ed0da5488e2799154a3cf15c427885dea3b706940d185470b22177a8dec3a9074629ca8b8c69f098e1b4a8b4c4f50bbe150c2a384b90b46067a638c5b118e12b461d183a915a1277e0d88989836626824c3c987035a06bc4c4498793be06d44c3514d83864a32877c1c3255143a6100923ea1871ea49114bcd8b6a46f2259c58d09652bde33b8bcc95eb2bdc57a4b37846a48f2599cb33166d2cd62688b349fcf1c3c7f3508782ca067a285c205249d0486285812098f3174463c4b6d8b562db2291c6310a451d9639f8764a0cb01040ed4ee782d645c2732c56122d107460dc81d0914f091c45346e38dc2181c30086b30dc61e82293c5690a4d396e2dd914c9b1f15ac8744d5b8d3e479c3c24d07897a12ec21391da99fb42f4270889119eb22c436b4caf8a1a419264fc4cb083a127264ec5a70967028c2594c97831a174c3a585c10b4d32460c6819e98f3143c1fb857b18cb1c4c2ad4c5f8e86488a5ccc383237921f60388b988a3b1ba443e851c98af15a42db9094982f0fe430483f70c0613d460b4be397c633d410182091cb5314e2b98c4b8b7243f2619c4f917cd307e1168256982f) (ReplayFast.packedGroup 6 0x51ce2dc90f2a8e313d489e43c7a3de0f1aa37c5b926f546be31891ae80fb157c1fe84c3083a01f28e4c513239151b638b855aa8d7117c28343058dbe0c12a34c157117541663a390590fe14e0e018938282df0074013816f252146ae389935723561e6aa33c58f26f52c1e5838a370f6228d2a32ceb71bd209bc7784e1b8b3a460a6a6c2bb070a3b1416d80951a9a1b7c70d8e5305ee3b52583cb0728ca2d7c51987b5146951968398a3328c706cc4e25461865a2b2a584c04708252c1e58387a7146e41cca304b07a8c241cc58487b1160d518651987ad1471517e0be81770ab51c760f88acb0e3a40e20c9c023004e064c8d6508987464222868c2bb21a151760d8898ea397013c21980772396198a8fec48123f9516e1ab82f905b55166228866aa8af2c6c3d987ad1642461459154558fae01caa29c56f2129073e01d81cea8a3015c0bc808aa89f047c5d6544d80864662a25c5550e755126303870a917b145c01d811f0db60bbc45e5447a00202c2949c3812525511677385a522cd510e8a1855a893f1074237849ea883107426784a2a2931a948a4543f8e861e129f8d3f116d920864108876a2b748ac352888b10de420c8ad8c9ea87b14348599231008e411c8cc543b8e2645828acc0b903450db61b69158a3871c4c8b25173a38645ca9b1c70526c550e60a0909ca86f16fc2d350df8e0a437aa1ad11b0cd54f2e0af90852796434aa19c7ad07664afaa18c5f50c7e1c2c39d542f8aee447a9fcc5ad098a4fe2985c5a30b224c2aa16c5a30b2213e420484968c6712bc1b943158c660c529c1c619270550ae0c68751079a0dda9efc0f701591f9631e866f04e24f7a06ed029200e03742f787e4a8533c1c768826f1bf9381e78b826f1dc138167028e570406354a702c1c90412354a66dce0719b610cc7024f0f9e1e10cc68a54278c461a42a12c5730bc9508e7cd8f0b04e23b5aa10c2930d460a12a0fcff50cee338c115541da01e0862a0dc51105bd50660af819e959f0bd41f84ac381460362560cb0b15862b3c1d28ac095870e8c1d58ac2a82f3ffc05a40eb81d60394664541582c2232a585c3a716154cce2fa9332a827335c07b8d64a823058c0af83d08953066c25446418c82446c222940f8ada105a571c66b0e2e2b8aa06c18b033d502e31f86711785467e01e919f07fd4ae6014905d2571502603f808902f24652810c57b0e26057c2e987bb21e6162c2c785910ab6460c810819ea80f184c7ef86f7059e4632a02c17b007e042496141eda5a60cc40f6540382be3242a00c69f09aa1cfc5b188ab27ff21bc841902d0a6e1e0298dc5b926354ff601f8152a1db1a84876487590ea47d2491c2bb124644129fdd2d3222d457639f915ca7f31a94237922124714fde2d28ee688e711cc30953f580ca07ca9f9c1e5109620cc18e53f1a716222a9f7c38b07e14fb68389104858f0b1c1bd53eb90fe4f629f4c73f0f4a1e029c6d38d0e3e495c19c53578e261e7a2ccc5e90be216640ea53298f260dca378c61d0de14a0e3138416a27b15d42f25037845e1a52378c517039e40dc3784f6d8a2e073c81b86ec9697126c3608b4a9d03151c1988e389cf7205c7fb882f26512d2e5a287ad1695093e127830703b938e60fa81f700c6156a718c1f903a74a0c0e94e2da27a0f623f7c63d03f21fba70bc017001e023a708c24b1649383e7078f6d1c5a0bcc1728e309c1f383c7088e8f05de39ea708c2e705ea3a02707ce0f1c220ba470b4e2d9eda38b41768e389edb0bdc17882eb1ed902ae7988e8703f23b32005c2f70a2e06e430e83f327d6075405593e9001502ae055935702714fae28b880327d31fcc09c53e78db60b0a9f2c61f05ee00e40e953b580624ed403b53e3813a211c06287eb10314f8630d81d2a7bf07ac0028218a7bb05ac9c693db8b4a069a9ecc7a726d94f5e27e85710bb94f563d28b62a7a70a1c1f844a5894a4f468649238a79f0f148b753cd852e4a929e5c10b0312067a8b4c4f522d145460b080cf033d012e04485790b7a101445984f90096118c09f9151157d48f6263923ca6af4d5c20148c18a2e1b6c4604c9d8e8a32743cc53c983f6081476153c7a78e4f2470c82e71d054f2617882e51c654f1e7488e3b05d63dba9e2cd4508663e329e1c42108cd0c161828fc2a78315dc2b98506a77f11dc25f53bd8032007c06c53bb85b202540948180a7731a7c9c553b78b5616b454a53b5960207429d9d2d303e2191415f53b1814208b235bc3cd031a458435b85591692069a9d7c1e51db54eb6468889316d94eae020862903c14ea60508224a74f144c2868152a5bb4b747af86bd1eb14b7636286bf1f692cb62b7814516590c5618a92dca74b013c01680e300ed489600780d8a3d306343a890a316920dda0b4d1e9244a05a40d350df8ade437a9d1c67f04554e869b58c72a71721bc841938aa73f0794142539d802e07ca9cdc03301594e6618792b6a72f081c922539580a6098c0f5539380b20242594c51705ee2ca29c8c7450b761ee43bd43238e1e0c8a3e0c67f044d04de3e0813682ab1c3c3d68154824b04940a5538f8a1a144438551b7876646da9c3c15f227a4e1a9c6c71f0f414e2e25184a10a6e456a8b4c0d322d216342c884b92713155c0cf538782be06929c2c7510f314e0e21983fea703027410a537f86ca)) (q (ReplayFast.packedGroup 6 0x79449e46b9924203043ab86090c061ae438987bb0d664e1235cc01d0c06008c00a80df1242182435c83d91c0624e2357c38b1249005600a8185122a25e45f944d38f4a51f200ac0151242134c357875711de1a7c60748ef921241cc49a89310f4e1cfc263829727fe23b6455917091d70434a124757802a24b2357c92d0ae642c448e44d3802a134c357897b229e25aa357c015030a3f644ae946f12b5134e0c284d31fb22452269c47f002a18242fd897b20e61a4200ac4d3002a1d5c7ec87571242182430189810d5e302c4a9860d0c2217ec2ea86090c062f0c2e9801d20f625640fb81b311f615ec0af9291128607943938eec8eaf06144af8c79036623ba00ac185002a24522bfc5591d01005600a84d30afe24843d684c50b5a11bc47588ed0e1e4af434f8757129923b63ab907b128d23ae1d08757098a16b48ea90bf11d602e42b285d911164e2c34f894c8eaf13142d686a518661cfc29892bf22b60e841e191d501724e2c9f8888b0eae4aec2bb8565296242fc4764531898a16b429885370bb245ec816457f830a24844ad896720f625547ec894912d61a941e1870f0f5a15fc3c388dd11be21cc44985d90a5e159425188f10172500a4b3c92109a2259a2bfc5d50b5215fc2d791ad12d1325e0448466986716b4237922127fe1e0444585310bb1260e2d6846f0e7e430a00ac1b5002a239247acbc31261005600a8185122923a61d78d5a804f196487d401589a624841fc850f192e3f644c1907b0baa0c841fc850f192e00540138023003a24d447a8939086e24241d7870f0e7e456c0aa89190aca30cc4744fd98e2647b485149838f5a1ecc4c14eaf87ea0fe427d85b9092d380e35283c31c0525e6011801d01b2500a144c1e505123aba4b4c97912d24fe44c147838f561e0a5f9d4b911d12f9e0d488e892e341dc9ec496f874a4a4a4b1c3cf27b925861e7895782d6069247cc3cf20a605ac9ed48f78aba3f6247ac4d112610c86190892c8eaf0fd44b0923112c50c862d788f6830b0c840c29073126906165f9818511d1064e00a80270046007421b4185864223d447f8921030a06b448e923b11c9061623785b5032614240c288c7173224c20c9c3830eb217341a286090c1a255c47c87bb0eae25bc2db819292df16d44b8947f12dd23e600a80270046007447c891092af1e8c3d8896f11f316dc8794321864224b247ac32117e623d447c8930924b1ba483c48f587520e8ca59871318f223d4a5788ec91f32fcc474832111f224b2486c2a707e123e663c9073121a174c5ef8015004e008c00e88f9086d24363d587b1130523e6839893511f24414470885511b221fc1c18b99123a48ec47282ab07e123e663c893891e70a9c97f43218642134a3c1c3a9297d134e0d788fe86432fcca6094c317e6248426988e90e82174c2bd815f25220c8444590830f06441449c43218b5e48ac19085d516da130448c8be725190c862d7922b0ba62f7c2d7838307ea00540138023003a24e44928437123241e4373948720ce2434190891c89a7530c2e98bf311e6260c47c8bdf12ae441446f889309a623de2d594bc89a72484915896311ee130426984d117ce26f247bcb6d297923cea618bf312420fd491894c511f623cc3a183a911ee2db44459083247223aa47bc92109a223daa62c9210ba62f7c00a80270046007421b83f5246200540138023003a24441d185d50aba16ac94689390e86055426084cb17ce2462a61c7ad12722fcca60cc7911d152e60d888e497e72fcca5c54bf8e861a7c3c254b9835252fc49a9073297152ce4bd895902d652caa5fc015004e008c00e88ff127252e42b994b1086e1d9446c81b110fe23948588931173224723c1c70d0e2e25641d48782a97b0fd400a8027004600744889231126952ee1e790a697e752e43dd937b0b1e2fcaa5cc1b3125952ce38b94b2a95f15cca5751ad8e9646b2a5bc56107161472a5ad06122ca05ba63cc15f18f146b62e9818d23590c46293831118ad521e2b79486a96717342b99290a9631c5ca57c5d302d64a42a56c76d0d2152ae042811aa95319dc0f34b31874e2cc2a53c5bf212952962dc85dca947407484b53ad8c2e10cc0e747618b5e4eb43b054a1a7321ceaa4fca4114860ff4523522582a600349124e1780aa385c06c549d8dd242baa4dcced03fe394aa4cce3b02e63512a31c0d306e546e6915841d23714c2651c93090766288a984ca351c2a2c1c519946320f6288c51482972352238442a81b3138a0cec9848a24a8c7518c513949902be240c4828b0714460f4c35081a5222a02e4069921f145e28c426893f0a9332c1c5118fe70d42237443981b3138a500c05c80d3145e134425184a10a5e160c2be8154a92f1a7c9ff5495a21e46a2a49c4d10d3e4fc2a48c33f28c514ce1e192be86430aec88288df1126236c41b83bb0e1e4aec2998320a91f067c2d190a0a91b2374439918a90a32144369548b8dfa1deaa44c3731ec138568398a36895712ac1b942c7a1b6063498187511c2a2d24163839ea90f051c29554858e1e50caa41c6a11f5d5206382835ea6d3420c437869f09aa4da25b1c8dd11622d8aa3fc4c70e7e4f6434f93ff118d51f639f85b509be11bc34f940127fe03f44358488a8f70aa450454799456439c8398696a8ef057ca3ac3d303411e2638783c30f11) (q (ReplayFast.packedGroup 6 0x8bc01c86631872186c17b81d5100a40045c4809901590f968db822f0072198c61c861b05ee07543e78c3518620f9460382b50cc630e40e98043100e220c2868c270c5a105c216845316521b2c61b43e583a6010c02c808f08a630dc1f2850f0a26074c02181c300b200a404b91b7045e198c61c861b03aa201480080b1171130c60e980430a1a11fc4f44b298c3607f431d865e8f9f46dc11780390cc630e430d82f703aa201443088030fe6074c28b8c308cc7074c8db822f0a1a48bc61a803d0c42198c5948bbf0e5e30fc28b82f703aa201443087cf1863073c216809302e204ea594c66303a614349178c350c4200f48db822f0a2605ec01f815101260b8c216845f03aa30dc402886107fe12045c4466383a614349178c350c4200f48db822f039203845c48b0d177e198c616825705e2042408781d5175630dc40280990902511a331c1d3161a2efc286922f186a188401e8663186e043c22f810b211a309c5d591e90c8a18fc61f8c0718760bdc718466383a62c345df8b890a1a48bc61a859b0b16130424084970cc62a54185919c961b1434289817b007e0532412c517209a073c26b8aa88cc7074c286922f186a1cbc5948c3e87cb03fc5c441d387ca30dc5b28825175603bc027802f03a610b43318b0d2535198e331853f0a920f940e984630c4e46dc5b285110a1a07ec603864521de07cc0068687207d074e8db83e5186e2d944128bab01de013c331822f03a630d421893b503f64afa0e9c6630e5e30fc30f882517562d94017850d0c4e4a0c85b866b008e301c31f8bbf03f630ec17b81d2904b0f9461b866316ca00bc4228c0703f6014494d88050fb22094070807300ee05cc2168431177e30d4023841287cb0f9461391a307ca309c15a8b651756198c01791b7045e03845c48099186207ec6038645176a0c9c6158c412532075430a862128b230d294cc2ed0e5e30fa620c099251d30c65b2802f236e08bc947929a904b0f9415a8c268cc730e4331929916c9198e5b2802f07ca309c30d8209253620143ec88071106198c61b92a50cc630dc03b804f23462eaa331c43500ee013c0288bab180e40c492b863718761af432f43e596ca00bc8db822f040a4a6c3fe88070ffe40a4441882507ca30dc083866318761b1495d82ad180e09a46188bb71872186c21a92748cc72d941f28c37005e081494d8807110631043318c38a34b06cc03d4c4196ca0f9461b8107005e081494d88050fb2143431f91a50386004c603805100ee10b4218928318690f965b28c41254a30e41f2863f085a42321f2cb6518824a941f24c4196ca00bc102929b100a1f64143918917562e2407c807700a2301c9c9924707cb30e45b28c3b07ca31029c9cc27236e08bc5c4924718761afc8ec533f80ee001405643e5805e081494d87fd20524aec1f28c07176e30c295fcc07257b191484652bb84ca4cfa331c2050d9610d433152a58a1a10b42198c3509224b8294dd1b7045e3f0430f861b187e1cbc61c529981ee2e22949c63f23494a462c5853f021e177a045c50f0a26070c02c80290b3e166c04581090151487619692a2a36f0abc8db51ed868a305a8f4c30b2301476e0c088faa36f309c8db823f171146de6138a09040e07e41028c39180e2d941db832d07c630c2620c73518814696288850f0c4646928d6c6710d65468e08682b4a33b145c61f5189809e03b403b51818eee4602209c59b0a1a162c8c484128fd7203c3f580c4a30318ac9c7515d8bea17dc35850cf8abe433a258c5cf0a9212c42d3515b8b3612da580c02f039a2c0403c50fb8bd2086a80ac42d233126d63378271042d26ce2dc85bb246d26c64d987b10f6a26d42dd89b086d719bc1389265202a08621b4c36b06d1432601680fb00ed430e861829505562c6a861c9b1052e26da828c9df13ae06d44c24ffd831a468a7f9d19b23093f663d294008de300ec3784f6d84ee4f8a005c03900153a061e691e89caf00cc09c48c185de23024bcc29912f1380e016929a9243041449048f1846623c26edc4f9295522f630e88bc80fb16c403e4d5b847e4e5a63cc7ab236d23de2d688f6880718842014c4b8496414260bc2ef289d304e3389096981f0c94a2d41cf8c3a073a605c04127252f9e609801497bf305c00a44b38b3612ca23ec0412731029e053847c8d03029c340440f8b7a103a2e3d0310bfe079a2c3c5c70b0d25ee26392a492f302ec94c496b83223fca201c03d08051e063c090c9288125a636a921716d9259e1ed8e3892bf057c90f91148ea71d4c8c0495d80b24a024adc045061a076a4acc7930c650c06180836102563ff24aac2eb05de3ab24a9d19d1ec525362808c4b0a0925264a4894d1ce2080474e494d83fa07e47a949499dbe3aec1038e56928f18747b649438bee512249ec1c5001e008c050846a9273003c11549358e1e4872492c54d0b4d021e2bc80870301248608180f71b39179e7e085e7272924563f487dc91ff28340f28a50885710b421548fba63e27040d98a0091e3097c337834b042d23be3d883b322b91d5e27d91da8d730fd41fb84610216119a0c9c6a507661e1a00ed0a30ab2431200ac01511fe1d5c00e85cd17be2f9a00ec01d03251abe34f87ab0f0d007600e8908830b16cc357401d803a180c0fb8023002a037c1d681851242030435c83d11bb6) (ReplayFast.packedGroup 6 0x320463b8baf07ca30420ecc67d038a1444287864b0c2607648ff43e5823e0c6c100882520064f9a1dfc5110a1e18fc314861285ff2f2c3ad8bb2858708fc1208bec800f001c11a821105860be414382fb10910b0e00382f904220a1c2f6800705fe0b0c35383bf046a2c1c04d85110a260beca3d8bed18064e6c1ee87dd17e2401c192895905c22ea41a28c0085ff001c1df81c725260bfc11a803501360b8c1f2932d03aa187c659484984ae28d2353c00705f21a9a413c03500662eea40dc50d0a9214fc40d47cd8c36185c5ff46a7800e071c1df82350136166c288850f0b161a9c5e881010ce24a4c5e986cb0f9a11fc24b862d0c2618dc3258bbd04b208041569241104e000493347cd800e071c1df86a725262f4411a82110a1a152429f87cd09022f3c40dc9e925c2010c23447cd97a2071c9498bd30d960a1c2f68b048d4f001c0e383bf046a026c17192930d4e32a417d803317ee0f9499646a7800e0efc08081c7252600cc11a809b05c602b43f08ff70d4e320499682fb17d91a9e04d8033020208d405687e11fee0f7435387cd038e4a4c1718c9505f62fe40e681f928c23072353c211050e17b617d8256800f0efc00382350136084414385110a1e2f142f686a718d204049cd9001105219c440d825703b2070430992930c9631ac60686cb04b20804156481b92064a4c63587cd8d9628d2353c007178a0efc2f68033046a026c07e939b0fc221747fb8bc504220b8c35387cd09f211fc2488c67209a31bc8478c6b0c3207541878be88f9b084414387cd18d64a4c0e0825725a91f367fb82e30f9a4cb45f447cd8ce2144428781c10c5e184c3258c0d04b2080450546a78ce20a1c288850f131e238c12b81d92526184c4c68c6b0c96080460645ed806608d404d83e50d4d0efe2f683e9000e08d404d82e300661f3417d82ff05f2320c5f68c87049e187c1df47cd846a026c6368c61049e205c7fb86a785c60c1c1858be90bd631ba2f6c007046a026c1718bc517aa093c17d82ff102e2eec5eb8ff7115117ae30f81d485870bec5dd42c1865a3fba003c3e9046a026c17182c1068a0d44003803505862f1c5e5830b17ae187c0ea87fd2052401c1278bd528c22ef40fc8259166e17bc0f4831907a61e4c1f78bd88587001c01a8235013606f4171811f0d4e093c40b88191fee20bc0e681d5040e07e42f585ed0c3e0b0c3e68319009a2124185881a909330441eb8c80903732cc1eb8c228d4f001c40d8035046a026c1718849006a08d404d820703f2307439786a71845206e003803505820d4411a809b05c6206c63b830b0d4e326a40dc00728c2206a424c3e524a9206e01a823501360b8c641830b19721a9e30f81d507cb0f9440245f18a22143c8d345998c7a07a2003c235013616642f886a70cde093c40b8819200208d404d81bd05c61434183830f178e321c019811f000e31ec8be847f016212440808c7c800f1b6c41783f30c3a1f3444d8637000d1a9e1608351060e31dca308c828be316641608351068a08d404d8bf1065a0f4c2f8825f04ba2ff48c38ba88be32edc5fc877d065a17c45658bfc8be319bc12786bf0c72206c42486a68b330b0411a809b0b322f745f68bbb061600cc5ff833d111217c45fe488980660d445f88345046a026c4f58259046a2cdc33685ef15de22745868bf92526188c31f8511207a25144a58c03072e1ec44444b0d84020f4c3c98c030d92408a577c033046a026c3ef90408f9f08045fc459985820d441a28307178e0cf41838c11006608d404d85990be327ac127459984b231dc0e08c832526320410083d30f262bac3648c8a858308d404d85f105821664183830f178e30446438259182e410c10a459997ba2fb45dd8259061608545ff8817105e305a160c23501360b8c0e480350b32047c16045f18be208d404d82e3058200cc08f85990f9e2fb440b830b105e305c5ff47cf98022ea492b824f17f916662cc8e7b04350b0611a809b05c62f1c5dd830b006a2f5c30f81d50ffa401c160824f17a917c62f88307178d17c611a809b00661f3c08f8033046a026c17182c50be2086c4f5c3e5103122f61838b6a8583401c415821b042a30042f8825905820b1418c811f174e461c5de47cf90620f968009040849f097c93b41d383a62f84127804107ca0c1c964424f83a62f841f28307049e095485a424f83a62f841f282551872074c5f083e5060e152429f90e308ce47a496d8c3f177e2d940e98be107ca0c1c8718c350866093c613820b0a1a145c57743e5849e309c1f48c2c870f10b4805424f83a62f8412881d317c240ac61f824f03a6256c5f0424f83a62f842cf859d0a1a2efc7fc8c350a2e0f9461c8629216a093c17d8c2d18560de445e8a7b070e28c21f2cbbf03a62f847fc8c350a2e0f942a6853f0302152429f83e50ca6119c5b28c35086614340b989ea87cb074c5f08ffb03a609445f041d387ca2efc58681d28cc71434289814c87cb46dc0e483e5187e198c2cf854d0f9e067c0e9859b0a1e144c15a9291015223ec93d90d2904b18ec9ca47cf839246dc0e983e5187e1f3c8f482b504ad1f3e0848663a3d2095a1f2c0390cc630e430d81d3236e08bc286858b0a7e0bdc0ea8805200221841f280e10f9e042c5c48c370bbe209405b8c3508fe2eae02189e88f9f2eac1f280e1236e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4439e83e7296e279a42dc3a10b4a151c0d0885a91131e7c442d1871dad216e3a88ac0907b1d4453248318b4a444a416c751161520963ca878b1f0d203e13782771da5196e75b827d1e6d17c69bd88fa8b8f09f41388df727623bf22ccc7510e8a0bfc1cd874d0b4a163c540859905b629c41d182bb1eca1e347b785f1140a196c2e347cd907a212a32dc3ef0366175c0da8f2313b63d9c4d2810d283117c63a2858f035e171e9bd8ab28b33163c9fb937b0e8a4c8c50243eb9a3e080c79a43e58412394a1eeca05035a269217fc37f15010b0e1c18a5284d3144ca0d41e9875e443c8bf41d999ea2e620dfcbbb03f62ef2003c2c30b8e0bfc00381d3037e196c2f841bf837e0fa463b41bf837e076413483dd190507660df854b0b3a1e840ec83e503d20c642cf854d1fde069c93641e9867a2b920ecc1d907ba30420ecc7cd05c60f9417f882703b20fac0e687fd205206fc130880f0b3207a431d8cb0901f0f941d78aec8f9b1cd42e3465b8a22144c1b2832505c1171e16183ef07d2322a161c3e503b2001c16181d28b3309942cc43eb85fe06fc5fe83eb17f21afc1f28a1c8a1f1e9c55c43eb85fe07641f2800703a60b0c1f58bec8587093450441d985fe209c1f281bf000e074c117823f05862eec5fe850f03b2171c5fa41d983b219145ee850d245e2d7407c92bb00a2202c407882d0fb201dc216928305f2003c1858be9044a47b45ff45c78c4619dc5fe850d0d261dc43bb8c0317fe1b0c3e6450f800e074c17f8677037e08fc5fe822f07ca0714288850f0a92152c5fc86bf0cb6184c32885c7175209ac575465b847e0bfc00381d3037e0f94117865b17ea2ff45fc86bf177614343158bff0f9b145c57c465b8cee2ff40e2859b0a22143c2a4854b0c5a184c32885c7097e2ea413585c7175214344428ae713d2126c2488bf685ff06fc1f282ff060e001c0e9865b0496282232dc5490a9608bc1208ff9178e320c640862f0cb631ec01986bf03be194402085c716d62ebc07c91ca8d4f40bc15642ff85fe001c0e98c4b060e16742c58ac685ff001c0e9921908fe312c32d86451c220f940df850d0ee21db43538c1116d62f1c6418c8701f200b495d80511016203c42d87d9209a0bfa353c00703a6092c1f2824114110f960df800703a615242a583e5106207fc44486a70cb6092c3288b07164a2df45ad872d0f9a2dea353c83103fe07e400381d30a1a209c5dd86a716ba48bc4548bed05f20c2c1268be9104a2ffa454c8310d4e07e41f5c73507d6300a44dc72f0ef52226120822f106207fc0fc800703a61434424882717761a9c5ae82c305f20c2c5f48bff245e2096311867717ea209446087590d2521267fd88bc90630f94418884904820c1c6084861a00203f405b484990620f945de800703a614341258ff9160e30646128c4b0eda2b14611483187ca001c0e9859d0a1a162c5ee823f040e081460e8b61245e306433b8623106211fca1386950e6a1cbc126877a90630b8c5ee8bbd006618840ea880510c241343978c2287cb001c0e983e50c8a07660e285110a1e0762412c47f0cee093471b43e587ca1f3c19e92a28f9f1f3c103820516e91f3e5ae820b17f10f9600381d307ca196e0e285110a1e19dc317861287cb0f9400381d30a1a191432d820b061e0c1c6598c810482092c7fc8a310a2e328a32dc3e5000e074c32d88bd04820c3c5bd824b0f9b14347fc8a310a2e2dba32dc5f5000e1f140e945ed913e196a1f2c00703a60f942f685f50c8a2f4c1058b5b0f8b01043adc24b03bd17b600381d307ca0714288850f254e2d6c1058bd30c5219dc30943e5838a14442878bbb040e2f4c32281d98cee43da0dfc1bf03b22eec1f281f9040a2ef44ae8b5a87cb06fc41381d9177608fc1f28ba705c60734402900120d50f960ec800703a62d2492f839107d22f1a0ecc1bf104e001c0e981c505c607645a4925f045e0e44949925707d230445f686a707c631dc1f28365062e0fbc645876d0bd91a9e0fc87ce8be31cb418b45ed8c6e07342f6847f258917b640290010ffa40a405a80b7000a0a540f543e5800e074c0e28b49037e497c1c89293014219f4288850f0a9214fc30985f10d1a18b47f28317095e4dfc9788c93192a323c36591fc83b30fa40ec43bf840220920ecc1bf104e001c0e981d9077e0f941268bec87cb08bc17181f9039a2014800906b049a2eba1dfc1d9037e001c0e9824d038a304432585f1062e0e1e19381f083b306fc413800703a607641c383bf18210e1e17182f906160efc6118c0d17ba08fc30f81d50ffa20ac1c343bf8c964e7433c41d9837e209c00381d3038a07640fc8201077d07660e281d916a20efe9498bf883b30b8c31d81d905f20c2c1df8b5717510efe3e6863b272a202c3ff882d1ab62fa45ff8387982e0d148ff41d997da2ebc11f81cd1a524e520dfc00703a619f40e283bf05f60c3c18381d928c20fa46308c87178e320460881bf023e00cc100863b070e2ebc04c826300a64e54405893b0f890e1e01981c50cfa0efc640850f0a1a144c0508b4924be075c1a28029182e013402a8831117a21843ec80f9275a0bfe03b838718f50766183830f05f6001c0e981c50cfa0efc171859f0b3a0dd492f81d907ca0bfc1ee8c1485ff09041ee8bb3192a0bfc10092f710490f966308c87178e) (ReplayFast.packedGroup 6 0x144c03c8237082607342168469045e094c4228b93170e053402881fb170205cc1788b00846f04245ac810d01c2004c0238b8102e6198c11b881a8cc704245ac8047170205cc009810d173a03842048237173e10d410489e0846f49240e9802f108a4a4c5c38ba100a207ec13880730fa649920e6c10916b200bc08680e1082610b4234884524922e1c0e9805103f601dc3ea87ff0cc62e040b993e5174647a45c98237138901e60848b59005e04340b88181008e104c2168469108a2e1c02881fb00f21f543ff82af0a1a144c11781cd05c6054a058c4830ab614342898ad70162011c331834102a502c608481bf030202c20dfc2511ff102c62c5810d2492074c04d847f0bbe04240708827037e211423480b115b22eec4548bd295b3209c04d8b0d15b222a611c88a912c92b6656c8bf6961b32a40b989d713b213844e749658c3608247e040b1904e026c5ae8b5b16ea08e405887e11fee4cb417182f105ee2dac8c08b7a837f209c2c5810d2492074c04d847f0bbe042407081bf16ba2d8411c80b10fc21f747fb900712da2de44b28b750c3607f47e04965a52618fc49488e7235a06ac06988fc837f162c086924903a6177c08480e112ca06fc20984690c7e46b406988fa837f209c92481d3013611fc009840925262c340288b27104e026c5e88bbb037e2f4c11c843501624bbc8644b2782e6275c4ec89cf015e13843f08e0528a92c365de8c1b183a2b660b98435139d259623f913b12ca2c3456c8c21177a05cc58e4b0d84722eec0b989d713b213444e94ad980a2209c04d80b10fc21f743eb900712da2ff45ea81fb02e601ca56bc4830ab6162c08685df02122b64009802b008e06045868b190a1a45f4084810d01c249240e9809b103621149498965015a2c843f087dd1fee1f5c8038ad702e62de44b68b6095af14348be8b5b17762b5c5de4b2193ae136c4ec4b1d93b2271c35189d2963308bc1574b0d8ab6162c241810d02122b6402381810bbe2c2e54b81b313a12b66286923f08252b5e02881fb00ee3f04216861508212b3602881fb00ed25b63378271043125965b88bf719560dac60d45ff801a40fa261c5f5159906ee10182710375120e084810d0ab6130c5b88ca11616166c2c5849708c6120c5428433195204240868b710b36162c24b8463211e32ac4228c1b2492074c1b58bf704a244642ff8e3686d7026c0fd823906d5120e084810d0ab6130c5b88ca11616162c23185df0a1a25942418a8b2492074c286843307fa32a44b688452526306c65582711631120e2418109021a2dc41438ad708661ed467e4ad795ae06bc4fc4ad7821a167c0d080d30f6a32b49948cab150e1a8c520496595560ff454644c38ab62c2c086859b0b16125c08484630bbe2b5c58e8b6f086a328c4b284d7098613645a28973161925960848b6f086a328c086859b0b16125c4b28ad8963b0434084859b0b16125c2408431085e2dd458e8ad9968206bc59980d315b12c76086859b0b16125c4b2c4e1166a259459e8b0da52612da585c10d0b36162c24b810908c6177c5ce8b59173610c456bca8515162ccc26d80d3035e2b5a582c5d10b9e0dca577c6f30dc92bb63478baa837700b40dd49eba34627aa168c2d10dc927ae31f91ad056a034c4f54ae792962c6c572c7b1163927ae958873513d52b1e2de90d8958b16ec8f34ac18ada156a3cbc63f0ce21ac43cb879524d2189c562819d1582035c04f85a7208e485491b4ac58c4e11142ad856d082e4b8406b819b208d2b0602e904e93d7509452449e99b8603dc6ac49e78c7e46b24acc57708c5252e3d987b5164121963d788649277478c0a743519f0e0d447b748c1801a458a1a8c3511e1522a66c480b090eb05ec088486589b621d45e643e587ca3402418d3370d211d3e00788648e03057c8a891248c4b15b431287010e751906320866a8c4b189c312909482c31d140b08a6102c21d3c51d4825835a264a3a7d4670e8a1d441cd816105862224454893b104a23043a785a514ba25140af88310f1a067c9d88fef284520c6460816128ce29744188945835e27ca49dc8c10b1e1e8c87987b30f62058459548c182c227240b09467117b06cc52e48a9874a0eac59348898b1e4dec2d28ee710b70cfc47d483da036259a2f8c2570b3335c458341618b320e2c3a2875107361d342c7937b02c217c447d883d067e0b6c8448a6d035e27d241ec8fb0ea220b619f83d08be31d4418dc9f7035e29f20b0c58f26f616641c587450ea20e6c2d2859d0ba23b9c0b08a6514fa1ecc0d989cd222615ec3c68a1125a6445c51f41618ea21d342d28ee705b60c6c2cc838b0e8a0e6c0b087b3036606d441285f12112444c4e545f18b4a3b9c3a787510b3a17443c68f6f057628f44e589950af6057c84292d3045a508a0b0c7510e9a169477382db0b1e4dec2cc838b0e8a0e6c3a78a6d21120aec3ca8f6b1492171c76281ef1fde0d0c0b0819e87cb0f9476843e7a1a6060218dc5a50b1e0c6c1f38ee70be11cf609989d687cf0cfc18dc3a106360e943a28751073616641c5874d05b6422451e431b8b320e2c41e885b0e7a20b43a8874d05b60e843a2839b0b4a163c0d081a3239e15640af91e30e5a22a418d83e7111122a61f38f6e905b20b43a889f68e7b20b43a889f7107a0e842d281a102be1d4453d83ab0b32)) (q (ReplayFast.packedGroup 6 0x12ca6a6c3451a9923a63d588e887730ee486842c787920b1a64ec5d119393d163d893cc9e4b1e9ca3f44a98b9e12a275cc6232815248e1dd89229cdb1744a5a46a984ee1aa2702c0691c0922ce01693de8a3b158428e431391660c4c8334e23832211d485c4cdf81ce337a185d11f0d650c26184830b06bd0b2634f82c91fb931b63528c6c8e43173c390935087cf12b42ad430782be42141f342f99e5e3ae4185830705f20c240f28f451cda3c947118c171fd64f9260ac3f707f230525aac3ab0f4e2d528a2d2ed046d44261d49194937343ac88449b38f7a47da320c7bb0e2615cc91689b2888b11143204625a4620fd485986fd0b7e15b428685d10e26429c8c287450f6e189439d877b0ce241d44dc8aef0c264d3c0bb8445211d26e61ab8094919326e43d889b68b071b3c8a288ad0b06232289cc56d0e0a50e2884d109227126f63da87b3137911ce286840f0b7a3f7c23951a78c92156a8cec3af22dd45b638b856d0a1a45b28cac6a5291a48e28c0c6a50a6250ca80fc50d266e407a8a4c6fd0b7e14342e9818d0e9645243bd8395203a14928b6c1ed067144e63db87450e26174c286856d0b7e1bf4859923124061dec39d9013061211140af9138a2c712e400a51498ba606343a5943ca27305848298342a21342cc37e85c10f6e1d1434791090ef5307e3438c1ea253407434951259966177a87bc3090961433e1ec837aa14b3e3c74481fd1d9d42660699402a0e341c40c94c1987661eac14b8c18a12b0a5ca4a50579fce238442a829707660fc282ac74b0e220b3c577504f8b824262599c4d50d3e4da45994c1998320fc2821c4c1227141062ad901b27e940be9f6890ca0470e8c4865017852e443a808d4711353022439a89a8a007443c4774b5591aa1d92421cb5510853ff67218e490d8a38aa421c8430f661e9c5a94f0d8d1a498a77ec84d07e13bde38e8ed69deb04248ea4edb8452003c0ef4d959b2a428a763c2611e7539ee81c8685219538c66f490a51de1196e32d8de89bef45946cac3cd0ab2455a6acc3cd031a0dea5eacbd524c134a600c815d2329181e300860699fb07947614abd852e0a9c55e4cf5a152460a588c3a307562c4265cc59f033d32ce2c8819e9963468c0cf4cada6221b4a655c3ab050532a62bb873a8c0f181c3594ca3855e3bea650c0d326b9326e0699010992f196436a4027899a009a56ec7370ab52b6e56e8ada992b13eca524adf8d46327a56ec7b50f662b7a56dcadd0f622b6a649d07311f5323e14b84db0da9320e26d86d298df1a8c636c0bb288131ae2dd85de90a321441f84067819e019a634c3cd23a9319e36988ab115a21bc43f9017094131060fc8e88987f1a843694c3b8c0a182c3594c398e2630de9168b768a671c3c2994c35a55a140a618c5a10b460dd2617c4bf185b16342d0877a985702e456a4c298d7a3cd23e6c3a306fe0aec3e683f0984f022499d4c23836627523e6c7cd06a52dae3878b6a9843163c2d08496983b02243354c1b8f523f9a60cd0711fcd0a6e145829a969f1eb45a74c15897e0052606c4d12715301e38987a096731a7c59c46b78d6e50aa561c089135121ae88787848f97029c1b443c58e7e1c3c0ad83c520fa236446d887f106e1d748e687628b0345b42c087ca890b1a7c39f85b508de4ffc43588c70909009e2b38071004d12c62ba882680c301842a485a709622b0a5ffcd7104ae282217fc38b05fd0b0e1618a6097fb351474882091f312fde55a87a715652fd60b5834297e306cc4734be18b220de25eecf631d5a08146b14bd79c1a0bd473b4bd582fe50225e9cbbb17d20bbc5ff4bd19fde4a8c0884bcf9e1209ac6ef4bcb8e960de2054c58d0b2202a25dfcef71b3e08ec79a4bbd9e62366c11d8ef4976708d41208f0684c3098478582411b29098611a82331b65096e1308edb04b63ad2130c25904c23c325d4c3f707f212dc00a4ba7949228040608aa0859b0b3482a4b9f8a86512a5cac6f90c252e3e0d589ec8b6316c486746f98b7e1d1c37c877a8e9f1d3c763823d048235f23a7cdb31d2208fc79d452d8e9e007c00785bf23c614b42b5919897172e2c6248b8f047630a25c5cb95185e09045c54b95846a08cc5ca4b9d84c63ac25c4c50d286d0b56307871b05aa00a25bdc9d513fe06ac55442d585aa1b925bcc013004a054a5bac019001a054a144c71d05110f1e2b783c6890f13641fe848696df08949d480a5033d2dae3a18213077a4d2c8d843c78b7e438c1e394a68a5b16fc2964231846208fc6ca4b659cf23bec11c8da48feb19c43fa4b61801e47e25aecd7d1cf208d47344b5b807e052a092c74f024a46ea5abc5b9262d2d4605d8ad4967b287450f87a514412cd63009056966722ac3694b2b8e261e6a593d1130b2243ca586c71302c21e6a580c5a10f2a12fa56cc0bb22912b5e2b985de93c34a1c4f649a98af244a24c3d3bd244925ae39f876520ee4bea454c5a30b2213bc06984970086044a0aac3af02a9209e0af81808fa71d441bd429b85420a6c575475fa4c21d7c47d41cd930e06c40e6475f8aaa151464b422784521a0411381910b4d198e113896b045114060da898e89070a3c1f8441398ae404c1af42378f621d7a0e6c987036606a44d441bf879a3ff2058c4af0a0101e62ad8483016201e40df8b8280f304245ac810d0a1a) (q (ReplayFast.packedGroup 6 0x227c3eb927500ee46247cd80511c02491c76b52b3885a351407c803707f63e4c2328481016e1f843ee885d200e0ffc2f48c0124323c2a600c09b166e086476b825d180148ce6d98f3b01f200dc748874f040a07449da8805000a4a2a912c2510c6635141fd842d1f26119486090b50c3a4b0437f8f9c889318cc2248f9912ca4c4440244498c6611542ea8c8b191a188c57b8f0b244a02b43f08ff7249a07ec76b86450afe1ca4224522581c2038c2818e01095e21149a450c181f612049284c01908a38023f5c099077e014c3f54b479e16026c12743b79d22188401b81d10b2a07540fc8f991dae0edc193872f20d92c6e04d803702022c6c41687dd1f32401c44e824f1f3522866d980371e7611542ea8e910e9e2284402900120d6380458d92331f252c6e0809005016d22860e8859503f24cdc7cc489d8c7e446240ac0052191079e10580f9102a3c2c33b84330c3249d444e88a10ffe1f642ca93a51d22380412581e6905b10bc41648c3821e141a416c4810c324942319c09b0132430478544558c66300422a8db30c662a5c5a3810f1f2612047c6921b1f32230c3169369011220b455886bd1f3648dc8a488fa88ab115479d863315d111564618633168e20b422a84f3021a38045508a49163603048e18a0088ab18cc54b8db31f2612047c6862d11862ac42638aa108aa45d491244559a8a322c646825114363a445fe81fb08aa07b476b5005890251347c648c3918618cc5458a97168e2ac426c8f93021e30065748f3a918718cc4614b318c5a188c95948c3949235145458c8b191a286c03889d7067e15ec9fd8a6c8c672d1c8df8632910b19dc13046339b6618cc9a58f3b168e221427a810b1c0247dc4618f8d293e30049ae48859f262cc454c86cb0d8a3e644428f9a8c672d1c8df86331b653006a4f826304d63b5c6788f9a910b188c3388e5b0d2118ce9a5882d0c661a5c3ac85bb0e961dec70a862b200a3b1a319cd45005a4d2c79d8b4701c220b41a2822f26e64e04785809b015a1f748038c01049e221c7008f9b110a418431953819a8a00b45a380e1045e4d2c79d91f72702092c9708e911f1a0814a4f81d1100a40040568005276a0ff414b8aaaa7032a64521829314294dce9a5811b168d4d2e5a3934b021e50929a5cb47237e20b49a58db3168e08bc6a2882d068a00b49c584f5021a380404c92f90fba401c1238f0b2702211c10d826f1f3619b49b98ed6a71744f45988a8513a201c450a536989022eac7c6535d84ba3c2a9a8c0e51c012c265848db2a6971a5c3ac85bb0e961dec6d98e150c562bdc78582391ab63a429a4cf9b06d63b5a99ccd451d222ff40fd93378c4642dc76b532383fa3e62988d00127bd2cc64628b311f254c360d68a02a5f3026407180aca5ef495c76b52f1851e4c32598c481166143069248e00996712bc7f24b0981ee3512475c9c70426271246ac33f20a100ee36d803a905b20b446a8b47237e47dc584916919662d1c8df91f711d62c2654c8a8d15560ff47c691b111862c24a4c89d891d72d1c4758f3b186f0a5c1538a0a91d730dc47592f1033d30de2a390c1186d4bc62c8937aa37b46f454183af14c94bb611782b6a5ab06c44ee52b1a56228fc1d18a3ca57f4afc1d283b315054afe51f83a9149d4ace9e28f98a5630e941d58a64968f4ac44d18a4b052a2d1a958c2b51e76490692082ab1321490614c9240a54b06c44cd529b938e06c44c8524185262632659c3731f362d4e948869f0d422912597c15f196523564168a7d156229241d28f8714362cbc1e78ab511aa46a25a3c2b51e7519fe33f93b096372c6c1b98f9b168b2d143509240968b2d1c3518b1e96372d145a983731f361a9458d4c93820236ca597ca6d1492286c0f28ed715963fbc4528f9b1c0209dc785482d965e20b464952919572293c3518aa6910b096412e825f11094a0e33b92cf1a13338c116482d965e34244168a7d14020e9c94d482d965e20b48534b2f965e4a445979283140e27dc1d4929a965f4a0c597857b18712cbe94192a5165e4a6a956c33f14d14a9661b934925373e1c19f83d4a53306b44cd5291986e2802941d283186e23ea943c1ad130930de3898573186d4a0e47d927723ee46fc94389fb13fe4a0c4fc52878352276c4ee89d913a250944a384f513a54a0e1fe8b31a5c23e32570c5b526d92b4e56983b516612b4e57083a915a549de936898b03622702936c1ad03522612934c9a70d422642933d00f049d49964cf92638e7e147292ac1ff1cbd490634f8b14a47f41ec47d52258d2a19d48c752038cb23d7a08cc4fd0231355e3e18d5705da34c27a2cfdf1e8947f646d88371175160626685670e1e1602242c4c70909160634f841d0b01464e83d839a89930a4c9cf40bb8d4a132405d9192a3f34f4456a51ed82da4aca8f3c6bf1d5522167cd88851c01478e79682eb1cf147360a1808697cf00540698be6a397347c0718de8a377487c99c4c0d8d3e30328dbc81f10711abe1d786ae95d70a5457551b191862c242584cb3996643ca63cc29718f21a8497c4f45a20e0dda792c4c71e8930ce2628c32928f16d4792403b8076251a491c7431245341e5d48d06a1a30bfc1614feb821a471a354c6bd0d5115fe2a6857e9ab31d446ac4965805e2592577c71115dd356e128902a8b2b186c6ad44b38b2a) (ReplayFast.packedGroup 6 0x11542ea80331186114c7c693731f3211746d980350c6608bc1238f0b01ba3e6c19b8e01108e2064800929c8067079c1b5862f0082077c1b585ed03ce18dc216935d1f1a45f428a8db31e763e4c64980410c5e092c9b782e325be0bec71d8f6f0066047c809904b027118de6d985ed1f2618dc7cc836b03ce40348028f8d085e2a122f6c1e706d6010431781df0cbe10b40f3836b24863e346d986371f32186479d84550baa08bc12585ec8cbf079c1b580410c5e077c0f3836b1b6618dc7cc80411e7611542ea824b1e1613fc283849901c2042c700825d0fd63b5c605834126dd18de1b58f3b03ce3844592921b1e1608bc7c68db30c6e3e4c9ae842d163518de1b581e71b66486c7c6803708aa1754a35845f01c22e521b5cf3b03ce11546458c8d1d220dac7c98db30e9e00d43308f8d07ea486c3168bab289a010c7cc856b085a111c30d86cb0b2a081c8ec8805100e3e6c80088830ce241ac99f8b290cbe380404b8ed70c6e070c8c386130e364b42330ce91006a324c0f38481016e1f847fb83b68c7306cc4e9436b9d223cec0f384550baa36cc3a7803506d610b422f8f990c3649d21b5c1e7289a22847c641e79a8a079c1b582511b6618e47c9889f244a4eb231cc1e706d636cc317825122ea3e6c6a292c12432130c34a8f0b0ce611247cc8639085a1f5433080e10376208c76b47d5a2fa431c871466183ce0dac317825122ea11542ea86392582130c2248f9b22ee151481c8b0924d2268a31cc1e706d618bc12892c1098611247cc86950cea48647858db322ea3e6c6a284550baa322c646900d09fe141c9e280e1021a06ec25f8ed70a86155471c84c5867a4092224c759223242d40ef8ff9085a0b8c37f80451f1a3e743788e3a86d7079c6a28e9108923e4c6d98633098a3e641b5842d102e3e3431090c0898b35142248f931b6603ec0f386331d2220b426b8f8d0c5a2b321b5c623216e2bdc76b8f0b06d62052224cd451d2200bc0f38db3098a10b440b8f8d0c4211241178239159a1fc4785862b0c4649247ce8f9917fa38049d287d50fb61ffc44193e127ca0b8c8368e3b0cc23f0c193863b1dad13160f38db30c663514748802f08aa1754283933901c20434700804f098a3e6426b82391e162bdc5988a1289af00bc9478964898b11542ea8507021a380427f849901c236cc3198623216e2bdc76b8f0b04de08e406289150159079e6a284551e76135c6d981e71f26227c9598f9908ca082c1fa917d0ad623342348421234a18e444284c4a34b227c21680f9005a115480987e10fae4692959cd451b66079c79d939d022a4e7c95994a904c14ace0f38f931e764e7c6a284d71b66227c95993ad9ff23e329cfcd4509ae36cc0f38f93113e3cec07c802d0c5e0704117824b20264acc78587dd1f1a026c80383f522fa093c7cd863f246e1be47e5539d9f263cec07c84551336136c4d1489fa01a3e3424084311509079e6a28f3b1b6603e401684d703ce10b49ce8f99041648647858ec7013602b43f087d7113e01ec30c861702e63e347ce8fdb1c754e7621684c11b663cec22a865308a248647c68f0b1d8e026c05687e10fba21748038c01049e19b42f48f9b080218fc5b6889111621b3c4d184f30d6548ce0d78a0283cf351479d8db301f200b426b862f201a3e345ca8f99278a186444f87e1202645d47cd86bf03cd404e117824b015a026c7854b959b663cec90c8f0b1d8e026c05687dd200e093c40ad08f1f3518e631781c1172a1a62262ca2d098a28ba26bcf3b1a8a3a44102939d01c2135c21686391f2636cc3a78815100a16549228b8f9f32187c3978f9c8c7310b40708f3b1d2208140178db30e9e48cc7c684511f32186c2ca889f100a1f8431c44d79a8a2e3c7c98f3b1d220814509820508aa135c50a4b8fa73a03846a28f3b1d2208140178db30e9e2e3c7cc8595100a40043ec80ad000a01cc03b93c502e618b48098e3a971f11542ea939d0e9e36cc6a28f3b1d22081401784ff171e49140e8861f1f1a3e749708a0904ae19dc37e9426971f038422a880520021f6497c80ad1c0200140698b8f00e54e766a28f3b1d2208146d980f913194e5e54284e115314e56228900ca72708bc0ef538b84b23b5a9c0c7d700e9485e90b91f29f0f0cb47c343338666156a9b9c45f11854da612e825925ef4bdc700533f815a137405a4815805a40043ec88150159462601692f925de462240bce911b663514016862d07ea10b4566881701f63e4c22484510c363e62566ce9104722bdc78548179b6618cc748802d015a1f843ee8ff70fae401c4b28f99102e38044228acd1dad205e57b8f0b1d2236cc9d2884703f63e6c76b863f038651848d590188c731f6499f45ed9e16026c9b48e010216471c7cd86bf0c72093c2f68816a6d3026c01b906b0fc21f743e49007077e093c76b895d1f354d7679d8db31f264d2490c8ec6a69312040808037269202dc2f486190fba3e648038e1118023c2a9a5c62f04a22c5a93ac595040e20144039001110641ac93a8e011f36042c8e35349806e040499bc4812343468405b47e581d220b219bcc8b191a015419b81fd1dae40c40f7833120350cde3378c8b191a07443fe9029200e1f9410c8ed704ea40c47f78f87066e406a06ecfeb12ba380476b81fd01ba1ff40e85311806e505c1ff489f8416)))) (q (q (ReplayFast.packedGroup 6 0x322c6469249114e38041a286eb0d0236cc00b8097014a00d406292a72546193c18c84bf023a3e4c07486bd105a126c0578f8d0fc21f9c8238a17105e21e41b781cb09d23dbc44a842d03d638ea08ec10f056103167cc803308fe35145fe80e3027210d49e284911f25014e05a8e91240e00cc02c8e91065602d408e8ed71f3611fc9248e0100a609f46d98633006a039405787e10fba1f243f4926f018a07ec24c849b1a8a3e4c087845f0e72253208ec623216e4d4c00a92070c8a070c3118677114e425c8a68bb50df61d4a05ace91006611fc08e8f990c3602d478581b91dae07f46d9821984c6362492241b99f3619bc02c803308fe36cc31982630fba401c42382191c0209d47c38fee826300cc23f89650262201205ace91023a3e6430d832b1f3601649248e01016a3b5c0fe926f10161ffc9228db2816b3a447cc861b006611fc6458c8d0dd636cc00b800f003e025c01a80b50fc23fdc7e0932d17fa0b8c0f981ef0c9a0c9c1989041278e05fc0a5411d9d223e6c02c803308fe0474785866f0372508c6d98633283a098a0dccf9b006611fc4228e01108e2064098d0010559047602c8e911f3600cc23f92491c020d449508ed700a609f46d98633006a02d43f087dd0fd204747c684911f26126c07480c4823b21747fb81b907e6188420187c703aa145408e813105c64ff471d435180663a4419580590cee425c2e081c50c4632346a28a0903f64ce476b9353114e191400a8e230dd50cae7cd8059006611fc11782471b663c2c319866f04c61f843ee8ff7200e086442394231c0221147cc896500e63512156cdb304c700d4195408da09a1b6c2f9407382120ad202cc07306d6010431793931e7602347c983b71f321b2c1b5826300e600cc23f8db3020218e47859369013602cc3ee9001200e20a444382ad04023b5c02c913328c20c9c1a843b786d6098c0468f9300e63cec592822f211e36cc216845926923e321b5c74f1d223cec1db8f99011a3e4c019847f06d50ede748874f1e7600cc0398263077e3b5c0fc808d1f2611fc1db8f0b1b6600d408080b70fc21f747fb90071f8217a459b43b784c602347c980731e7600cc23f8db3006a040405b87e11fee1f241db8e01077e3b5c0fc85e6877f18fc95343b7838a322c646805524be21143fa8ed70ea207e40e88f8d07ea010c82e904684c701cc131822f1ff61d3a131c08d1f263cec7cd803308fe098c7858db30202026c1db824e84c702347cd82631f263cec362824b14690ede2f7881884c702347c98f3b006611fc74884551d2202347c98f3b1f361b141db8e0101ea098c3f78ed6876f02347c98f3b1f361b14019847f108a3b5c0fc82651b6600d408086a7016d023603983b70c5e01049c983b700e601040198db309223e3401b8f3b08fe18dc7cd845d1f32186432f8f0b013602d498887e1085a1f244ae8ed7077e380408584af011a51cc282465f80e60edc31cc62f0f8918de1db862f00e601040198db309223e3401b8f3b08fe18dc3ad8f0a8c6f026c93380b4876f00cc3a78db309223e3401b80731e7611fc1db8861100917be80080b28bdb039c874445d88be227222acf9906d736cc08080351a32165219bc42d011d098e950807283d705ec9094139805a02649d280dda5de02ba039cf3b01ba01cc1178261018719dc3178eda80e703746a28f3b006611fc0398f93020e36cc01680b70fc21f743eb9007018604e47cc820b086a43248c4805125ed04e601980dd1e7635140398db3005a11fc7c98107016e1f843e487dd200e030c09c8f0b180217bc1318ed700a207fc12c81ea84c718fc3389257211e079e7ea86b2827300cc06e8f3b1a8a01cc6d9802d08fe3e4c08380b70fba401c06187e904962d246258e01022a04e43ac804f01323b5c70a81ff04c626bc8c484cb0189030e6d98f3b1f362d1c7cd8f3b1a8a3e4c083824b2952380408a935b093626b2039c03308fe12447c68db3006203e405b87e10fba1f2442e87d7200e4e0c7cc80c31dae01440ff92bb1f3601cc7858c0104b217bc0f540c39b6612447c681c108fe1914846842d09d60ffc00a85e90c3a30047ce8f0b0cee1c0c81340738fd203e4016863f19663804027809902723b5c0ff826300e606a406141398c7e18a46788fd50cd503766a28f3b006611fc748802f040a36cc3a780f9016e1f847fb8595171e4932019c1e700664d2c01981e71b6618cc22a8e9101ba3e4c09c836b066e3e6422e82391e16492470080e90fca3e3431691751f363f4c24d899d011218e222ec36b01ba3e4c22a8a2d09b628d219bc0dd1f2604e42168e910066079c6d986330c46486c57b8f8d1e1608e419b436b81ba3e4c09c842d1d22079c0198db3006a18cc22a8c8b191a08bc123933f1e161f843ee8ff70fda0cdc7c6921b0086115c7cc861b248a07f476b895d1f361aa470081092062514480d43378c421204988413983ce36cc22a9005272d037674881e7006636cc14384550baa130408788c30a06112c06e86970272268c4c782391e16492457b862b1b1e267c5b6889111621b4c34e8c2e827300cc7488db3027208e4785924926a104e606e81e708aa175401988c308a63e3422e844b26e63e6408785031b6618cc09c8feb26a104e634b8f9b027212fc9df858d0b422dcc34a4139a4920cdc78540dd83ce) (ReplayFast.packedGroup 6 0x228636386c11f29074634186891f9e42b40e88650913f26fc4db48958de641623eac0550f9308043f245f39d6e3bc41388f368b333ccc6208ece876f0edc75b920b1e6913a62f982570b31014e27480531d6d16662cc85f38be60ad415787e5021a04243ea8ba90bae1f2405b845d127e221e3458e7a8f931f243608ab0910b1bec8a945f38be61f96a2b87e5230a220e3da87ab163d1aa63548dd890c30f94430810f214a1b043e54879937a2322430ced31f2a07f4746477f8efe2ed23f5c64b20c503160628e3080b301647358d1f04123cd21a8c351230d1dfe322929f00ca1faa13fc27f0efd20be83d822c905b494ca5048298e3e1c7224cc5d704e5024e04984989047169c1b480a50d690fae0da8ab084bb10b4283405780ae232a100c25d28c9023e394873928a2113404741ff87d608040ff8d3e825b04b486944e980a613a473548179786250213cc2791b011dfe3bf8b22820b04146654815833a23ea405c049272a45f4806856b2941201e87a819f11f51ffe5a187ad1681105620a87b10f6a2aca3f8ca1b0f6a28723f7c15f034d1f7e1a088fa8f97175c55847c58f961f1205bc7df016d1fb61a090508fd7018c57147e592962b923efc7b10f6a2bf23edc7130cbd19ee31f83730d62457433d915520751c6e38d8d3c8fab3b3c78282711f211f2e3d887b512ed1f267698e8d03f635023e2c97d0f6625ca3adc471249507362e981cc8e373a240fd8ece84df1c6c7c584351a7509b6136826e8e3710bc2188d3e8d5337f40fe8dd484f335d40fe8dae84e73e3c74482091a7909b61398dd904da377a139c27904e63ac2137cdf91d9609bc78046a79f2a3c1c13b8dfc8cc307c40f785f5001a077a32ecdb11b0209c46c5463b9d1a375413f8e84844322940f781f104424e142fa92088c6f18ec30d865d23ae49121f2c63707c9197e3cc93850f8118de31b81fd040633b231ecd0f1a8209dc66c46379d1634fc0fd8ed08c671434560427b8c6609ec769826d1e1118ce7808f8304e23b2a2fcce1b0ba217e43cf85458a8a4b4a13dc27b04ea3ac22f9c5f31da63ac413b8dd88be717cc40782711bfd17ce784827d1bbd17a650f85e9149917be3d68ab88bd3079453845e78366276a059c6ab23362f0c05944e983f6347a24cd1cb1b2d117650d87ad1441115652487ad149d11269928a4a882b2adc3d98ab088070bec37243ff802e003c04840a7814e1f2c68443d7a61e0a54147898c877f26943d389a6877306a450242639786098a1dbc3b703f2080474543b79ca6081c768436ba5e22bac4d54291a186252c3da80b705220daa1b7c60128610dae4de89b686a3418492f432b8ba6510a158d143034d0ab6050819d01bd097612e8ddf04b2376212ec25d1739041e08380f91b59098e4c087ad12e902de57d87b315fd02ce4bf87b312e9000e0598003016d08160ad83b883d7001c5c940938126332c0738cd8812703b407c8d66811f023c049857b2829079e10581ff1da107462a1873a8263321c63d8517178d03165e7825f04ba37fa05acf0704be3e5202cc05919da082c7454059840e081469f4053a93608140fc8d00806710b420a403180b2014c33880b5269609443178d450d2603147cc80310406077c76b800d250100c602c8053016a094431786710d2603147cc934b1a8a00cc23f8db30c6600b40188ed700a204c42488f9301f610d405792ef00ed04c6019847f00b2014c05a82512696351431786710d2603147cc8db30c663e349e2861901ee4942062c63f089102d6029803308fe3a4405a81311a8a257476b81fd1f32423c216845f08b23e4c7c680c5007a18841ff8f0b10c61f9c6d981398472098a098ce910ce201a40fd8bfd26723b5c31f884503cd02d67488053006611fc05a8d4502623e4c0628f0b1b6600d411c82630fc23fdc7e081d10c363e347cc8459211d031602980590066322c646824724921bac0628e011b66025c2e0849501d2304c7c6882d1f3104c60298059006611fc6458c8d0922124c7c68db3018a3c2c11c82631b120742062c671048e228c113874b0ea2457434940b59d22014c019847f00d202d476b805102723e4c0628f0b1b6608e413181310fc23e643eb86230c7e43240dcc42d0cd5031602980590066322c64681c5048e492437586811c0236cc01180a5018a188c31f915f182504e60348e91006611fc2488f8d1b66188409c8f0b0472098c6c4924c827300cc6d9849300a619c402c8c8b191a091c92486eb1146089c70080a50e96528c06240b580d2014c019864b235a11c405a924b03e502d6029864b235a00cc92384eb1b66380495e80c4809b043c15a403180d2192c0f98ff9009a3e349e293830062218c3ed80b500ed023639c904080a702347cc805900a64d2c128803308fe3fe46d98f8d278a18cc30c9251016b0384158408d80b2014c31782511f3600cc23f90b503be3fe40228f8d1c760fcc05a8f0b037a19bc09c8ed70c7a356c17d8f9d1ede1874046413980a60164128862f03be003485a833d07ad04769c087e0816b014c02c82510c5e077c0078033189608942e0874b1ab61dea029c0591d2202d40298e012492481a029ce9100a63e6408e8ed703fa3e6c02c803308fe49bc40587df1b6618cc01a8d50823b3a4405a920700a63e6405a8e9106563e6c02c803308fe)) (q (ReplayFast.packedGroup 6 0x107c7ea911f0c1a1d3408491ab12b21cbc197904706ce1c6203cc08f211e19c402994270c7e1acc20f8c9b0c464cec60e88fa80a7014c15a8053055e0944053810901f6042408680b902020abc345868f04a21c4c3a285d1011e19c431f908f0f9227ac3598577083e01e40b7801325fa4854a45416f87ea023c31f868b0202429c1d087130ce21a7437d84e9065e0ae43f8871b0bae2ac453681e5099246dc18e40a782de029c02982af04a2091c3f881df88aa42920b7c08f0ce218fc84786c10d65029e02982af04a2043c04780a701f70f943f840a78ce21ae2029c0a70202023c853822700a612cc8e3816f0e2608bc24580d703be0dac13180fb00aa09ea07dc0fb03ce26aa06bc7130ce218fc84792930d6615dc25a911f0f2e25640ce80d728a1014e0478101044e1c4c05380530bea18bc315922d0be230b42a193c12365014e0478101044e029c8ba848b00a607fc05581df134507fe0808713011e19c428193c10d5a07fc39d86ff0cd5014e0478101044e45d424586710c7e423c02980f50df630b48aa86b280a7023c080822722ea122c31f80a70ce251ac04982790402092c02987f084f3242440b40a78202023c1138279014e05be5a491750c5e17c2053c0a7011e0404113827902de077c389822f056e015413d83ef04c50ade053811a82df12cc85387130e8a174433886230c7e423c84986b30aee122c06980cd2526046c60e808502de4dbc92f882326fe39b4416416f867a0f440b7940684f3045c053c101011e19c43898227014e12bc08586b309fe17d431f85770d52079c38893c30dfa2ffc81f925f22ca253a113c7450ba219c42e0868f0ef61bfc8128226814f023c0808713014e45d4317922d0be215ec35b40a7811e04041f090a70e261d142e88671045e1a2c24585ed04f21acc27f82b70eea1bfc38880a70cd62ffa13cc08f02020f8411785ed0d16122c35684a709e60444405944d2462122c345822f0202429c3a285d1011e19c41258823076e09e43ba81ff17861c642bd83ff26fd202e0808745011e19c42f882010082292c0f08bc305f62bba2f6cc11175e311c5c98c810d9217b21f0c3e1211d11562eb8ab10d8e50a4405410588aa03fc082482d8eea13a240bc9b1110920560d288fa844f17c42e0868f160e17cc11346b7a3fe1adc47d480b8f6a29223eac11724c11f26338863f211e1acc25a89588d831b0491147958ba21e5441147118aee202c23e93c28d7318fc35984f3211d1aa63898ca88b3304a416c44559b5a03dc69e427995e62be457892e107fa16620e8cf8f1a7a10cc7c4410183a20404047884308ba09e43fa81e700aa1ae213cc45d0fea0eda0e8c1d108b9077e13c86cd0d8e3cd20e8c1d102020edc0f3862f0082077c125820108a913a688686e51f950ade00a84ff215a32a213ccf330d923e3a0ffc1ff0e761bcc40b86fa8203074408082b502121174157825107c904060e888a7020211741f2810f214a175c157824715621b1ca1488828203117415b84e904a204020e8c7f5011d040635480e504f102ae055810103a1098e1318d968cd70edc0f38639808207822cccdab1d9a3a1c31b8f8a85233e046d484811efd03d61fb83f922c502ae07a8d66811f023c06180ab011e0a447f8875123050a4660a82910156023c33b81c50b3202dc1db80530e26460c8e2938502c208b41a083fe8b33461405541d19bd203a479941078cee041c45140ab815607442cc808e81eb365c07a8dac8b3311741db863903cd07464218599011e091c055889503a2218422e41d1838a492460a92191ab6074232ec8a1156116660478247056d13a644f89bf0f5626ea061c24b0185098e1db8eb71cd618dc79a40ab811e02ac1318c4b0b82312c12586230cee409c0ef90f11271098e0559219011d040608080e71bf502ae38884e91086098c347921b011e091c311845d015619742cc845f09fe042c3358643097e1b062c685a111351666360859909021ffa388c4e91086098c347808f048e51ac360889f0e22166422e47118ffe137626e8ab084c713a4311808f160e098c333845d055e4aac2f987110af605e488d471187fe1baa361cc8518fe2d2c5d8465d9b2e36040fc8d748be72fb4623823f1725098e4218677038a1a5444a82631f9d13a6148805308b90a460478247055d041e3a5822681f70a4407d8f33020e34f207dc0fb0202347a148cd97020e332a132c65d0d8507fe38888172159023e274862f0382230c13281ff00821f2442187d50e26460c5bb858f0b420a449d5808f02162ea424b91c5245e437c04842918e2609ee020882c811f386c2e88041011d07fe13288c309d218bc3e4884303fe386c389918316ee09ec14888430ba21ce40b08341267619ac40a911a84f70994461827a8523079c05b427b8fca0a442f94265918613a4132827b0f921f5435cc0410c5e07040ef92c924a61a141a094a12586024435c90ac84f709948c288c303ce11720ffc27b0fc9079e0ff81e71d6d09968c282650d1e13a4461862f25be1cbc859917d11962d3c55887ab1699232e1f7924e84cb2c1c46182650fc923263d587b51569230e27488a784a20aba361cf370d763cd20f5c1eb188d197636186c91f29079e0ff81e71a0109962f9865d046a3ac41328f088d83229c36086cd1e6d229e79986c31f21) (q (ReplayFast.packedGroup 6 0xe6c13185b90ae61e8c2e6837d031a4c6c1ff806182be12c488994030e4e261c1ae80610c6512ce3ac919284df04643ac826b07360df44d1930d0f4609ba135c7bb04d6269c25984c5835a281a259c9a721ee4b5224fc2a10556263a135c7a3023209ac1a0927688bb26740d689fc84d709ac1be90f707ff0ffc1d9929a87ff0f5c801929a84cf06c44ec42638f7604643ac87a306fa098c13c839b07c20fbc1ff8a63140e2a740d489dd067e4d1c22e8a4e846f21fc133823688bb0a5c1f892a910961ba44378aaf25d6202455343ff88ba127c4e8833f07fd127e0d489fa88bb2b84463908311de1d9451e8ae1118e420c477845d067e271a22ecae1118e420c477845c87df45a483d83ef153a2a9c9488a73149e131c14b83ab10a10fbe1b58a691832290a1f0cab914be2a6439f83e1140606a44ec833f14de061483e81e9155623741438809263221cc551849f15190f8639f916920f62a8c5378a4b030a1e245559319151909e613c83e107de281c0d484a7868227721f7c37d0e7e129c4fd83b50352274419d8a6907de41f2253c37d15c2231c84188ef0eca0cf451e445d835227c21f0c2790eb20f8454e845508ba12661c8869688bb0df45418367a37a2e64469885506cd11568b48aa7098e41ec5418a4f25222e6414b8cac87c30df413c836b07c20ffe5348765075e0fbe4708855121a28521f0d16915260df483d8a77257e290c80b878286d745a45708947118e420c4778a4484f309e41a089d884f3080455c873f15320df4139c27314de09d63b283af11c2215422483f084e745a4551846f157215cc2e6907b0e2e05ac95f8a4b0d4a48e48ca88dd151a21cc7f484fd0b1644942ad80b926e9098e3dd81190f4609cc13a836b04f2098c503427986fa09e44c2899b15c2231c84187650676265213cc37d067a0edc5708278876f231c8418765035a27d21b5c37d21ee27744e88ae1118e420c3b2827b867a272a13ac7bb03be09d413987bb02321e8c39f833d04fe0e440d8898f1336265413d92fa84ff06c44cb899b132a2e6413dc87f056d09d6139826b934609ac4ec90f7261909ce3dd81190eb21e8c1be839b04e609d413d832f06d621fc13f823686d7063442688d90666277488983a106cf2434510433391de1d9483d8a3c865f2a744cd907b055607a4534427b86fa1e8c08c87bb0eb20e6c1398275254a0cbc11b887f04f50cbe1be87a302321eec3ac839b04e609d4952827f04f70adc83d827a856f23643b281de84f706c44ca427584ea0adc160823711a2233c44088b104f6281c4f9898b13fe251c15584df0dd227f436b85b10ca64a544fc423795c208dc53186e9155d0b0654e89d114ae2a540c292ac856f09d413c827f11b209ec50389c10e7e4204148c33f13e909ee13d927684ff21fc1338ae109be269a13dc5b5067e06b44c989a7078a2652133c87f228a099a13cd29913f509d60b8927684e704643ac839b0f761e8c1be8ab9134606b4501826fa0f629bc1eb81e884d706c44d1426790da21fc989426591b221fc57041198f7a0462131c1ad134d089e502907b044d04663dd8abb156e04641be833f044f29c460c8a4c82331ef410587a306fa2adc3dd81a9140a04643dd8abb0f46088683d8a7120ae293208ccab7157606a4502837d15021d0c1d481b1134a45a48a78aa515361a7c3c184c708de4ffc46e884b10e60fc47ee84a1050e2a3c05c811884171ef44ed420593b208060d48a0283ff10742e4870f0a7a1d920f3c9211a4a03fc66441df8362269a0e8c1b1134904062da907881af406c81840b7876a27c205ac557097902ce66e8cd503fa334a018c0530061024e08d926080f3092c7fc405380f202d403980b70126014c03c80b5108a495c15a80b3021a035c22e409380a602d41288092816b014c03c80b502023fbc19f85f1247e3fc2080d0310c9a017c94f827a816b02d405bc05300f2495c42182c10bf102d6029807924ae02cc02f929f016e014c03c92570166017c94f8101058211743f28d11016a3bc479782751e6d02d610580b482df09bc0e84101849652a2047c6711a0901e603c82b5011d03ee198833281af09cc24c865c816f016422e40a78e1e1d0c1024093898a198203cc0a700a6023c03c9357055e1f94059824704a2035c05b832d176e4a8c35382090c7901e604780a7182a014c421845d055e1f9412382510d1e1a1403c86a701ae082431e92a7021e4a8c3278093097a0cb419383310ffe1b0c1b8916d034a2bb4569829080f32ed4193807881af3a346ea82771cc5023e05380530fca031404785f90fb60cb411040b3905240e2047c0a70fca03140618677182a014c0e1884308ba023c3228623176a43bc886832715dd023e132805925460cb431d808f1bd2081c6fe40798386191431180790d29029e029864b0ce21ac4565871f28c222243cd409391421aec7c8408f811e3cdc13f8f2e811f09ac1338f8280f342b437d84e880a701e402982b5014d014e03c82b5011e423c3388053284e18fc311807910f21f1408080930d6612bc05984710c1a035c8d540938156117c049407980f2029c02980b7055e091c12883e5021e04240ef40a78202014c38980b7076e079c625827b00aa080457340798202014c38987c50ba2023c33886230c7e509c847929309f215dc03c91ad0166) (ReplayFast.packedGroup 6 0x179c19e81b3138e0df44e589d9074a1ecc2d789c303ca2434425884d10a620cc43f889321362e642ec90bd13a2134410589ce84d706cc135427b8a1a15b482042798ada1cea13ac4d10d4625a2139c6f7059509ae4e283911399098e8ff8b6f0ab2197a113c06111f5082e85d89d2816313446334061a0e601841318573187202c20ffc7a515c1077e5ac800716cd02c683980610162098c1be81df15762ae410581ff237e17c20ffc0b103be2aec105826304f1077e03080b104c60df40ef947123ee46fc0ff833f0bae089c135820b04ea12641978a5f06122aaa135ca9b156e29c45028aa5151e1eac9e742278682077a0ffc0b100c244f4131837d032a2c9c597810b067e43dc1e981ff04160fbc1f041ff844e2ada0efc37d00c2098c05881df04e6509427a81ff0a32276a0ffc3b9035209aa0efc06101620df48df91f703be07fc11bd07b067a0e6a0ffd16903fe2a945478ab714e21eac8ce41ffa2d2082c28c836b03fe2aaa0efc061016247dc8b491bf04c60df454d89d115262a1454c8a9506ce1cfc2c083dd14d241ec15b40b1a0e611540ef82c106fa02c44d28985134e2b8446390830eca12ca058c1df0582143c05889dd15720aac262826300c244f487984f10b6e2a4455791b107fa3d4412986968163143c0ef82c104c60184058823704f60df4570833f076d09ee94389c0846f15cc03085cd06fa08dc89e8b27165e057c87983a1095a162c2ad870d04ca450211bc37d13b22b84463908306661d9413d839a8163276c11b8ab7227a2cbc87984f1016216dc92e91b129062932287c2c10a1e1a9c55c450f8bc2018416081df0a1e098c1be81ad04d517860ca80610582077c287826306fa146487985b706820e6c34a907b14be1586555818514dd14664e9894713b1143e55b89db154a08dc5938b2f074202e491e870f0a130cfc53844b3867e2652184c5b50611126652a8a89030a299a0efc1df03620efa22ac20b15761eac55b427f99be33420efc1df00c20df413f81b123ee264c93289a486ab07f4685427f8582098c1aa81b1134a268c19e827e87ff1cfc3a18a8086ab0e4419e81b128ba26944b58994858341cc1318061058247dc54a42c184c60b041b38a9a8583098c1aa8a9b0a2a0ffc13182c087ff0df4131835515360f7654e926314ad0d9e3d38a9c86ab098c1aa834113a10d5613192a486130ff42af86e918c6146213aca9514ae06145344273a64227ea135c66b1405098e2dc80610bc1088632c89c284171ec428741ff8ac214245518a8d157207fc53742058e860d52030c20500c21eec55c87bd156e1cfc3d1837d0416453c1398a9884170184105826a840b0184102820b80c2082c3de8ab6841701843dd8ab90f460df413a81d1867e29ba030c7bd0f76074410580610f460df4110826307360c248a783ee861315cc50389f31382498c4ff90b10d3613d433542218f462aec5029169229e2a9454d830904422a02184c4c70d3e0ea43a193ff1096243450f42638f460df4131914f0932453c15b8a9d150611541b342b7a29e0dac19e8a770752197450a426384161e8c1be8a0704c60e444f782a1067a17b2131c20b140e15cc3d1837d2162098c463908311de27c20e8c2b70f761ef41be87a300c20c240e883ff03bd0c2610580610f460df44ed89c1130a277415581e90966272a15bc7bd0f760c241ee837d067a07440ef81b1133e26542d993eb056d0f76184806113ba276c1be89d50b660cf44e589710ec9082e3dd81a907ba01843d1837d041627748a789d115c2231c84188ef138d0f7693680618f7a0182148d0e714a908de0d68a0480c30d041cd806100d20df414880890f7648ec3d1823715762a6c1138a1f151e0ed415384d90cb20fc4164884f154a442c4048aad24ba157c2204237a4760fbc2f883dd13da27e411b89fa8be32a745108a91046f0a9c26c8659046e4bca1eed23b076a0cbc27a880915ae16a41ee8ae1118e420c3b288ef067e28f21eeca57142a2a5415386e907e24374837432f8e7e0cbc4a38ae111e6285a197ca93142a1a7c153886a85230d041cd837d07ba1eec3d18661044e0a444d3898b133609941994227844e2aea148c2ab0522281c54e90690be20e8477e4291865e0aac0f482908d2b1a5454e86a7954e25e452746958cd60cbe19783330be22362335c9fb128e27f2330c7a3035a26944d3899b076a2b84469885524820fc22f8c4df046d0f763dd8341073601843d1837d067e19ac1ee86610be2262a335c57521ce4c6c0308e17280517c62f88a068cc315d42dc85df0982439c98d81ad1332264c4d3899d083a1cfc1da869f0f0a236446e887f10e612742be906f0dce1ba44cf817b06bd1976534902f14ed19362db90de8c7b06b44c7463b8cb243e401340fd8e864422075c0fd01d6504a07ec10301e203f4661432390760c8a2fcd07726d917265a491d48a7b2e148f6445d89f6046a137c2a1052e288a135c2671345098e4fd8bcd13ed01862b982632162018208cc69f13a501863dd826f134e13143dd826f134e04643ac826b0736098c2dc85730b9a06340d8931b00c22772137c11904c615cc3d1837d0e7e09bc29e85c90bae4c6c22e869f0f0a238442a85f1121a26322f8c2ab035a17b60f489f48baf0ed41d789f48b9314f419f92768a7b09bc08c875904d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa562808e1500c218f44f7829514720acc1c184a714510ace14a8a39056628d424f8061160e1eec79d4295944628d414a8a290ae6133c4c78b0701f24c6c51642958c7a27bc14a907b144d0a564c78a23052a3854583876511ba22c4a3c8a3509ca30fa267ca23099e51744e244cf945e133c4c781ad13dd133e4c784cf0a03140451944cf960e3854a3c842d099e10748108a3907661cfc56c4861956e0e2c52f4857905a2832428c851152e131c550485189a2136c549484d94ea0dfc52a4849838a441a41fcd5f03f63baa41eca5f06fe29fa41dd07b05bd09c61388e4d04ee373a138c27d04e2374241ccc05196e08245bf4835a5ba3d847dd86cb1f6d20b61bf8a108f8738146a990450f8520a67a58e270a2e3d72410c23b1de5205e0c8821f1795202e3259257254e04423ffc56310c91fde528893514bd078627c8ddb022e4dbc06581e123810a4e1498c968c23131c251869f11561b3a0f0c1e10bee08b2301ca1f15762adc538813d149912b6088811b095a037a1e1c5fb0c06184430488f4853328ec8d48a5284ff15bc40691ef256e514a07cd1a90d420a645b140bb878602ea076d30704fe03b407c8d6a8fcb32fc652851717b11f26618849686eb3f7c82e802906ea0b5c7a247c5947639944e344e389c648a23d7ca8114fa1ebc53f457f8aee15fa3d4d30324ae436a3cbc6a5154504f61e186a102791c6e5fb871a8f132b544109420889b1134a1a47738ea241741bb47638d0a3f2c8569378870b0aec1c28f6e8e330a4c0f287188a3b1d041c2851c8e371c6c50d474d949e079453947199d8622945658fef0e323bea3a3cab314fa0e1452e471b956a2acc5368a490be2275a38ccf6104ee37d238ac5a30b22125a388c9f503ca27c237bc0850222046c279894e8d2b0c349a6466b8d2a19ac9e492548d8729243508ab08d832dd40c046b9944227b450f8a0d141e2cf41e246b783e22ed496985f50e2a4e3c39d46a79e8e353c07c8db48d2b19ac67c81f91a1519ae69693c91cf119863e78bc08cbf432c8b0465d8dc24b3231bc1f103de180400c82dc8bf30f0c9d745f1a8d20f0c41d917e8bdf056c8fe90cc8bdb4a8c9d940238046005c007801f0bc10f0655a8a6d14920f0455845e1a67a4ae2166c0a505990816a5d86248287180c30486b1175104f61028fe680cf0224855857902be42140a1813d06760ccc03342db85b60c1a2e4c73511311136392844c80cf00a455f80668b6742f42708659268516260d294631f4d1606069948e8667174c7f78cb925a50b6e0af85d3031244d40cf82db01a6180437083328aff1c5489645598a1a2b1a28cc5c11936152486c43c187860f02222c6270889129e1e684a68a1f17e460d44c58e8a1edc1db44a7803a1724a1544a3898e525a242c1fd0c6d10562af885686d71eac1b540f581ea47721f7c0f5117d0f863d4949287bb038482842ad805a4be202ec05d05590f6e05290d6878f1c241e343bd814a422a1dcc5530afd0ede05290c6862f029418b439f814a0e7a1ccc0a507310e6e052839a873b1d1c577439780c24e42092d3a702490e4e1ed883c87230b8c6a642c9898e0b221b5c3a9205d0d9e3da8c8e8667144c694432f909240920ecc7b103b10c4e1c58b5485ab183416a42af8f4a121214dc37f21110a261128d7085034d6485e42138f5e320a102d0e10991014e0298f3a81631e8c02940a58682018405289d70b12018405280b1072e28cc1028745072629f43db918520a647fc524821314da29245198a1b055e0a22102c34100c223ec1a080b100c202941cb8a33072629f4524821305162ad41d4837d13ae286c19e8a6d07a651a40f28835107220fc40f820505360a02184c1e514350be623884ef23a243640c58189115200a2102c3bd04090b2e2ac94110f350b1e2ae856513a90ade3da85ee84c7084c13142838506208425140a58682018447d81b3067a02c41cb89c5138e0a2c1c989cd11d60df44ec87b5056e1edc0528ca2856f272c4e689c7074a27741e9870f16d631e414dc18322b1098e3a183a505161a848d488d911ba20fc40f896f0506060c8cb40a58e8a174c7fa826316de08940528773124908c60d789ee83d306bc4fb4175836627320b4cb6504622d72058c06102d22acc058806102d22ad41a0822702d202c4030837d10862ac40ba8a7d056e0a840f4907b14d905d603081690162210c0308ab1075201841be9095149105a61a085e7067a02c4030884302ea05a41638a6f0e7e42044708855075e0df453f8391146a0a6c1f842c78b5e0df416393d9118e420c4778a3c858f1cfc2d7837d12e242020b4c0b102d10b060d989dc82eb05d4135c341041505d60588061108605a40d981750682272a0bac3a906fa06cc8178341138505a60d984a6816302c40b48061156505a61358171044e02c40ba82b7045e01841be8929156229f416382a10ea20f340c68a6d149205a41d582af05f10ade0308a7d072228ca0bac17504d702c4030834113ad05d63a080b100c20df4558841514360cf4536815720462134427887f0fee2e6454b8175155216cc3b1417580c24d8c189812f1516159c0ba40b1868202c4113420b83662762058c34100c2082c1ce84150bce414438990a30d3a0f341be85af036647544ec89e30172034c05889d284170184828822f04d6) (ReplayFast.packedGroup 6 0x106c05c86a5094909961c182650ec923fe5469073156e0ea439f81a9140645a447f8aa28ac32ac48398ab715720d0452f818523ee0cfc2b049019406091487f45018c0e1402404c0b11e15133e3d191c31085061652f82450f46133c3de87bb156e2ae4480833f14de061455581ad1012268a480cab9156e297c55181d10e7e0ed40c28aab035a1a6c4d184fd09f62a3454c88ffa32a292a267cab1035e09161228ab914061e8c3db8ab7067e43945378a4b162229fc1c1834114be0aec2678a1c91e7459c1e7815f20f6473c0d280d30c0e0b7c9c642b99eae389417b8e70848b1df43d18a0302be23cc4d188ff0f7e15ec1a0833f143a297c53783af1496112419981e50e5a064c46d88e1106e215418e848305720b941be883d05d20e240c68ec11cba08c41228bca83271c3c882819314fe426455148ff94961ef447f8ab691e723cc55b8a4b11ff28741a08a5f0626074247ad40d005123ce3de83ea8e7b1cf452e48e591ca09041198cc691d7351468d823b19a12396664823b1a19234e4ca82bb132d212633e8612802b00544244763802a1d8a1bac01506e91c0600a87008cbf005432f4067802a019a16dc01505b5178600a85e085f3005417c453d802a14f2274c01509d11e7600a879c8657005419542b1802a0ac2468c01519e9233e00a91ba860f005418348cd802a3c32465c015227111ce00a8472910f005444348c3802a42b245fc0151fe5229600a93ca914300548a1489f802a42e244dc01525ad05b600a816c912b005482e4889802a4452235c01508d5221600a919a910700548864703802a1c0a440c01521a51bee00a86fa828300540a04879802a432a435c0152151219600a8fde8fef00547f04773802a3f3a3b0c0151f95184e00a861280530054014470b802a1dca36ec79322b91a3e5eb8e6a825b00540bd812c8297052c0a78047294d18f60308bb88c4b155c2a391228c1f06bc55e460d8366270a304c1af13fd171e03089e08a03473c83d82dd1ab110de626911d1781104e7908e1f0a2e3c4a1bdc0612121054e389871707a5006e485841302a6006c1bd4385852e0ecc801437b871607140e3892f1226241c0d788fd1ab224dc60c907b121d054e0a989328037054c499860d068a054c304860b004a004c01081c3038e006c1c1890b06f614041cd8437070a0a6c15d87931ed63b142e3890686f7104c304890b068a054c2ea81c70f7e0dec1cd838486f7104c0d988e7004a004c010801b067e10da0a9c60d02a607140e3860f125e24dc489818d0e962f2c1bd837d0792243c60c89068c1f242c0a986090c1e2fc4209460f926e0dfc1a2833f121e248c0c1947682a7054c20985d5038a071c4898d5924f5054e48390a707421edc30481c1004a004c0e38345121624bc1bf82970c4a054c3078399278d18968598625067e4d3a307c609082600940098021003624442ae83f110a61a3c44991f31235183693584128c13104c3da892e8827104c49445018e3e070c0e383cf02d60ce2209c4130f76140448545c98d1e08c2280d1f70a01104e49b86091252172420988fd0c1a06a4473460d92160a1c306860f0f5624ba307c90b00c207040e387bd278e41b437e8b788c1b23f4499838b0f4e1cfc19f890f221e41f2209c90b00c2070401280130042071c00d8413086e0cfc0a58e0f0e5a01840e080250026071c19f814b278e1e9c839893288271834143860b0bfa14042b4869b23ee1e8c497860f123e13c498d94ad0825183e59988e28c1b45a448f850126324cc48fb8917125e246c3d1916e8a0301840e080250026071c0a985011c1d182649b8929038a071c03083a106e20ea448945fb92aa480470c45c992520184245410187160402245c1c50382122c6b882308a03183c2fe90730e150fe600a86710c8e443430986dd0ef502ee38780ba87ef17d48f543f5836627221e1c015038a46d21ddc8ff14750c868398a5c856706cc558426194a2294c52a874307761fda109d2170425050e1308ec6802b0acc0a18eaf056600540a183f7193649fa0a1c2b3002a0fd430685c9125a17ec3ac8143126224741e194bd09b60c843db8909052e3d447ac83fd09e62462190c5010565050e2fd85c9125a0a1c3ac85c906421834498891d078652f426d8b6d112222c40a187130f6e40e434e86d28287050c4988287056600541fc83f709e6043448c84bf0d3a16cc48045fb8c1217ec34845c98566005427a8bdf0f765092280cbe724fd127e2b191f085670acc5f94391885e352a130c26126be3692159c8e525120acc00a857b0c1217ec98d8690856741cc946429587da02c213dc7450f6e522a137c5c90cd508c613d8231146638543ac8295160e28d42b982b30f7628e4511826f21da23ba159cc950d2d09ee51a827b145e08c4519857328f24c6c26c8a2c84f708c45199479099a28d2118c27b146a08c414a84d109b613845178a2d217628aa13dc1b304f628dc1598a39093e28944e281af13de4394514839906fe0e42267d3f309050e46511815f160e15eca5d87b7144e2824199911684f70acc51c849f144a27142e88295120a240c5838759073e06bc4f7815f21ca288c51487611462257c1e78a270e2609ec50481e507210ace15981b3093f0d044e242b394460acca488a26856728943be8295035e27bc98483131411)) (q (ReplayFast.packedGroup 6 0xf1c0df90db05b90f1e35a874704d90c2633c942b06f64a04136430381ba1e4c0c5893d26c107765248ab314fa4ac414b83831e5d069e06e84ef01a611c464d91d10aae0c0c184878b0f26069c2c881dc861345a455880d31bee23e497383090f622aca184ca6d14922acc53e838306123b5a181c47109de474406e85c10e8a14640eec18b0f2d037608080dd0d3a32845a941db8c5e205a06ec8a3020207742f181db10860c0c5278ab5052e16bc06e847121422a442d98a2081bb0404527829701c211fc1b98aa71ec213447db84f9021a043c5488dc91c1235842d980bd005a06cc06e8e028607228c39f810103ba178c0ed884303820c0c312855702be05ac64d83730e3616bc3e28f9b071a0f1c4e38a45147a159426881548f8b0e7c12a471b8202210c52483c1070a0df438d43038bc6210c0c6839b0f8a29f41c183031f351f1639f85e31086063495f878511be224c1cd85a3020216bc85e81b30ff21f1498589ce8ff300c41c190d100ce29d2312c1010bc6210c3fc85af12fa21ec44590bd12e645440cf90850172034c1b9895512ee18945448fb70216233a4bbc4f9009625dc7db4973820225f444581b30b5e42f44e784f90b020dcc4b989d292fb1cfc841878511de0e840d380b901a6303452247f98202178c4218a49052e23bc1d988dd103e1fe44be8a5d07160e123fcca49020203840ca8171033e02e4069828506e62a847b081b7021204343fc8dc91ac23edc3eb802d00a2133403a497d814a178c52483b31086162438d8c8906e51c6e7cd838314fa0f2438d47c5858e308c3e281b3217a489c4e784d112eb42844e947c59116223484186650eca23bc51e833d0f8925ce2688fb692ab0f8454390ab00ce04bca4e8a58914707742f181db10862aec0808a4d0d4207041818dc911460e7c7cd823b18963c7a451cabb149a1a841e3c29704a23d82181c37322ba2cd464d8425102e23320edc1dd0bc6172434c81dd03b60adc31785c1014a0c0c08082a1114600c41c086ff0ef6255453a89730b5629ec1e3817492e74dc4508495589f225549c948a383b617040ee88a3014a0c0c2e488e98d2e00c2451c6990b910c0e3a5818d17960c0c3bd42b7856e04043d58ab484432e941208c5c83b717242e081dd11461bac00790f103b507764ba8973008207742e48b1908b907764be897303ba011408081c100220c1c47481b30442273a183c57b060d25fe52a8659141923a64ba8973009248c40808c370f46413c0ee88e90ee62d14369497d8f4625d44b98049209e48c40ee810111d21dcc4be8c37020125f608087a30dad23a63b988ab10de420c4be8ab515422a2c3c1841d277223a453e80b921b629b24bec8b5112622ac4378b6d155e2a7c544869f217a15f464f47738c4a2a842668a8a8c4b13842688a8683bb25d44b980490082070427c942d0b9218944aa84650c5e199c3b981dd20aa09cca3a497789a22a7a4b9c97312eb453c3df49738b9218bc9c94971918618ca4b7c18b26c125ae328861285830b0455a49698366273a4afc9c712b706cc52449599e5e36a411a8f008f2f174c8e481c10f2e00a24aac5a10b1e1e5e02484968bf300a418682fb22690dee1c68381150109ae0588c8a83a306bc54b419387121722080cab9020212940e8826b032507461d98a4a832704042528ab90f5a268c0d981af13b2280c2bd818502be0cfc50e8a6f14961124199819303ca17e446e83d31c5a207c84c80b90f2e0a12080c1b5156204042db81d084cf1ef41bd41019562099c080422f845e40aa253c22f094d205e117905e8463205c11841e183c208c2144c22f0511005600a8230929b307c118437586ea08c24a5d1c10461008e01182308bc317841184941845e4cca274c4e90461041e11781068fb708bc3ed493f845e424a1e3c22f078d23364668230927308bc8944887910e08c2375c22f0dd5228e11788a2898708bc2614663845e198a49ac22f283d24c61179096865f08bc197492d845e256a492c22f2951248e1178e36923b08bc6094919845e45d248ac22f162d244611790e2921f08bc85a490b845e3a02484c22f27451f0611787c0920b08bc9d44681845e1a02481c22f25b52406117934083b708bc0ed489b913608c247fc22f164919e611786788ec708bc5a446f9845e419234cc22f20491a1e34382308d0b1a14118425584aa08c2128c2510461075e0eb823083c708bc0f1425384a608c21cac3950461093612682308497092c1184249849208c2123c24704611a5e1178fcc8447088c11841dd845e0772112c22f04491a4e11786968d1b08bc34c422b845e08aa114c22f04511a2e34682308ac31a2c118425784ae08c2292c22f0d250e7e117839e873308bc1cc421f843e08c20e8c1b103a22762133c2670b7207460d6824521e5040655884a502022adc0d6890104cd040655584a515722a640d889d90682297c374810103a10dee46285b70ad2018485986fd24621be42b0837b008e1d2424891990ec614923b0c16b26091c1e3b082308ac318b43838c56894b2ac41328ab920e61e9c55b42659562158455c89a313b241cc55b82650352280c83d8a6f149617c450e42658ae609948588a9884cb276453f88ff1fd20ea48398ab70e7e15cc2e6858b0b2206a45019169154611bc1328a6f0e2e05ac2ad819f1496) (q (ReplayFast.packedGroup 6 0xe6c13cc7a3014a006c3bb876b0ef20e542e485610d0a0c2c44388790f3609e431f929309d20c941e8812b0b3232740cf427985160b2c3bb8395014a006c2b08685061621e415c83cb13b21e8c3b5879b04aa055413c8aab026613241408e13064a4df41dd44c980c21f2a1e5c7a30af61cea15cc0a50f46006c2b08685061621e43bb82b88517029400d85610d0a0c2c43c877705961e8c12a825302aa0a2c15cc2b902fa1cea15cc7a3014a006c2b08685061621e43bb8279029d0a2e14582b90d8e389c7ae82f71ce50a2e3d186cd0d92178c145436fa23613a2165c36f0f460b2c185c10100c22322165c6850ac217243b58777014a006c03088790f360b2c1a18325073a13a445f907509910b2e3b580a5003615843428879110e0e543bb82cb0af61cec31f903b25260c2a1b7c7a3014a006c0308843073617443898161161a0d6c1e59385068619c42bd8501245a124c24685fb113e14341b7420580c20812307c0a7051e183c56446898b9e4c5233ccc75180a0bb466046258e5a46322fdc4931fc517be2a485110ca223322f1cfb305ee38fa095c0a506c204ac16c4559a3c638aa28cc17b11f514063d18c391085132635484fe890b0554184806124c221d447d43098bf63a0c1848f7c88e72b441ea8fa91d2e0bb47b9445d80c2216a1fcc949021622621facfa91d2e0bdc71e43bb87760bdc70e8d6d090a38fa140c2811d4239fc1778e12877737047d984851dc50a061408f7505d639021d6cea31c860bac7bb430985ee38ca145cea31d3a1b24738428185da0bdc7174213814e27f2102c0a715b503060528061225623ea053c1af00c2029c53681a9067e275a053c1af018208140aa806106fa2ad40538a7d072a210c5598a1b0bde2922106c13f005103061028195014a006c0308161035e4c7c94b871304260e6c1068281156203045508ac3135219a4595888506ae1cbc37240c1835e01841d68205032a084c1408a1b0d3a2acc1be87b1121a212c40e8a4901821322140c20d00c206bc0ca8205263e4a5c1098ab3014a05841d6815523062ac43d18a49052e4fbc425881d13522a840608a1b04930794a10420d80c206bc0ca8205263e084c55980a502aa0eb41be8a8b04921e8c0c28a49052e4fbc425884f1066204450d865903ca083418e82ed255109260308a8b04262acc1cd80a502c22cac8c183571492092439794611436079455887b10cb23baa124c0a502c2460c595857b0e260554030873b28c222745588a1b0f6207947778e5f05da3b22109c319072a0f448534205835e08141cf815506320654052806104260f64524828b0f6e2c6438e8a1b0396079434c8e4e842701848538ab4840b01841be8a4918322ac20aac061014a29740528249032a08141cd8a610b5e1ecc0aa8a5f042629541408a630612295c4c181b3036a272452c909913250c262b6850d031a174c052801b06fa419c37386f520f211cc3b08a508503092410282808427029452f8249032a081453087b302aa16bc1cd818d0ba6158c85e888b10de0c245318161079a1c4c8c8869d0776295c10983c7852e28ea1ddc50d0b7a15642d3932f14b10c260528a5f040a29842d787b3217a222c84188ef14750c1e19f91e485bf1e0c34f88dd10e6327a102c249032a029410290eb14c61eb40aa877122910816052820514c6294c52f83f5014a0df419f8a5106d62832102c249032a029410281550f6a297a142d37714b50a06183839a849306bc124415584920a040528155067e0fd20aac0a502aa298c1cd80a514761edc1cc8a5114be2834129871882ab02945288a530746296c2d5855d00360df43be8743036644140aa81b513922384260899328ee057c42a9085031222049e9811a85030924052828105be0e545288a61060e298c0d983af0eca272446e815f036a207c64889930172034c51d8a59141a0eec352828f05090c1e05283cd217e0fd2181c1b513250b7e052837d073e29448758a630e1e06cc1d789c9036a264c84c8a0d147629648389300850341ec124c0a513e507864e481b11325069e3178524802300440d380dd0f6e076a0d3c01101ba0704317867103b621e42e0874522ca0e64117877a802309442e480dd00220954125942a802300440f0869d032a069c19f8c27101622741248a1d143e284450985af0e820e0c140424983c20c0c0f0839b05be0922181ca4b048a29bc2248cfc85bf16bc15385b3148229d453383832221092655b8a8f0bd20a9c32c8ebc834f00440f081a70c1907861cd85d501621ebc3da8383156d069e00881a703c216bc2f341e1836627644e782a726e1069e1cd81c109f2078499d8ddb022e020406585f88023037400880a5034e0e7c1cd8249031a0f343e982df01a6140216fd0db22ae3f442ab82dd1936181a0d3c0dd002243ac1cc85c88023037400887b701ba00442e081c10bc6172434483f922ca23a2008c1a701ba00442f18a49189619c40ed942b0d6609440ee864b00a602c49c5880883bb2acc1c18a7c8023076c06e81c1078e0104008825108b9004606e878b0f260c0c0d38607061207041e380450022075c16f8ab1060e2fd49c6825103b90f1e3c98888861303743c9878b038222240eb907e860703743c981c106060034235430381ba1e4c3ab8a491fa2069c30381c1060600a418481d72502) (ReplayFast.packedGroup 6 0x78207eca5f01fa05ac0aa823914c61eac83d8a5307521d0c0d28a3b0172034c350826314b20dcc8fc8f8314ae1724161423982c223cc4e480a303661eec52e40fd82d60e841e783c901fa29541658a5d0472298c52987431476040414c86a111be224c180830314b20dcc61984d11f6e295c5b682850f7d0c0e0b583a1079e0f2407e8a550596297411c8a630532237c449841f0612295c64d8302861347cc2b28305867e2722180c30114b213cc18143019866295c27c83028597298c529874314760b4c1658a59247223744398101060213f427b899316a2295a180ca530e8648e446e88730ae2439c8928c2b14ad0b2e53182d30202294c14c88d910fe439c5628a571732298207ec3cf14c60f245298a3b07420b2c16980fd14b245a44c98a3b14c604042b990732636298407c8a5685a71eac08040fd94c61d0c07e923914ae23744398c6d229e264a165c3cf14c60f24529874314760e840b58a5d04720b2c52c86a52472237446f88731126327c2be922a8597298c15c888b21060a6408042b981aa006c0da849f1326295c06984ef08e2067c84391d1115200a211cc7a30f5a028c531421984720862145c7a7070903e63d280f88503133489b403d807a4c9a102c1c5040909ee2df827a84630e5411842579ae2095a13cc3410035098e3d5826284d3133431d425b8ac213a212ccb530201095683989a484a7163c5f0424f829a0c5a126c1fd1a0508de1c58a1e843b01541e140b7843a02dc527421d87620ecc503409d8cde027410e4215912a0de2102c63f109106861c4838114a50246216809082fb1cdc0f6417782ee05f480d418582d60f2419c409390d61e8202fcf51085e3d6201cc0930072061402f812b8ee218f4872839a80bf04ac01cc09300be0814126825504a605540d0839b1ab218f4080855907ae0c243158039075a1b1411b82151d5508de33886b106e648dc2128c9a842b3ff41758f7a8073095402f820502aa18f4184862b01c2094c2ac81a1049a1cbc10a82370072391c35f8e48846f479c754421589560dcc64d9236807300e41758eff1b4e3de404d928f0b2906860aa87770ee20c220c2c093014a04ac3b8839b03420b4c1a1412da51e3f02095c09300be081412a825302aa061409682150342144437080a5064a0d5c095839b0b320f4c0cf87790b92327210ac15507c60fd20d0c0a5181e473c41d82dc830b44c436f8301181e0682049c09300be081412a8253030a171c0aa8215046e156210ac155042a08dc73c812d1d861cbc0fe8f5e846f01843078ae8842b0c9c95141858126017c102825504a602942e3866b030a06461938636830b05541848bdb23d21cc40f6412d9cf238ac17b8f628127081412a82530c7a1cdc2e88227025a07b40c88092825b085411380a5030a11743b8839b0e5a1c9c39a863d00be093412a82530036055403085490b36167c5e985c70fa61e4c11b92a3025a17bc91a84ff0ee60a0211bc6610f9e0bac621412d80c2022493040938e5a029431e8161042a463411381850ba21dc41cd87270e6e081412a825303da156c09682370afe024c0308bd4846f02940b085d100be095400d815500c21dcc14084ff119a17ec324835b0f4104b639b87270c7a17442ad80a5044e07b43968161042a46343b8839b00be081412a825300360184a178425084e23342e3826f289a14ac93085c30106225423c812c842b089c22e80a50c7a05842e8877107361c9c39b820504aa094c1ab936b0c6e1e8433881910ab619243598689096a01843ea419182f2024e13785c680bf018404988fb00be06443b882368323017c0b580a50126053c2e982370ada1434052801b0eee1de48f2836e814705848294093867e017e102825504a60184185817b00be1dc431e839b21ca171c1378bd124c1017e185817d02f605dc102824d04aa094c03080930eee47a4182839b042a02e405185d31ab2017c335810100c20df45058603141e288450d85af0a1d028e1298255049a0814185817102ee05ec0be809323d21ddc1cd8061042a029493080e10e461cbc1458fef14160ae42ad9127095a2d840c880a30a42093c12d835d0b4d093e7af8e791b4a34b47618965006a01445894215822232449304093861605f40bd8177040a0954129806104d20e6c13c821506ae0d841b1865d259a42fc8b085cb166a093c2fd8092849f04042e78b531979085612a820507360d14126825302aa01841658d59090a4984070821480bf017c8ef4215877608541e08eff1efa369c69b809b0c3e00d40568d890a1508567348d7d19f2026c01680ad0fba401c12782151d5609648c38e5e87830bb47908dcb17ba026c01a80ad0fc21f747fb900721f6491213cc155014a09e49d042cb82aa0eec1cd82cb07ae0f0484c859d0b3e433a1e0c155077619e41cd80a50036018416583d72132046c08892e907b213bc06880cd0782477c46793b70cd61ae21ddce791ec60bb47964269861605f40bd8177040a095412980a5003605541ca809504d219e41dd83d308e6069495882cb0d4e3dcc06988d287771a142b0888710f2156c32484e886df1a142b088c306de1cea185c0a506850b2e080837316a63aac7bd82ed1f7d0ae65828af4851719ac35b85930bd909a60aa80a504d231cc13ccc0305da32fa102c06104f20a2c26782048517)))) (q (q (ReplayFast.packedGroup 6 0xe2605387108703293414b8ab686df1cfc30842b3856627621b1c133130907362e681cc802b19f400a88c3234d0d860e38013004a093a1a6c0052769019630f86211f59018e032806328da4b4a11cc2391d2a0ba473e423985e60b947b841eb83d633b467b82e919d507ae0f58d3505e634ba0f5c2e505da350a0bbc1770471077e0f581de86070c0c6ce42e7a4c20b9c82843398e96242219ac33d01750cbe6e38d7d03fa361a182cea30486370a175c34101750b9e0af857b068224b437c818084bf080c726424d90f21e6211cc42924b108ce1c480ba842f085c75981fb1a2d085e10481fd19f507ae0f58ed903f6352a0f5c2090499077e7498e55040633ba0decea91cbe080c67c413b8366261209bc345012901c60388137178a0bc45f4413785ce0b945dd4131a6f6163c3208238823f0c142f9824104862f92043ca1d0f62287a038cc6117da0bac5e3406d8706265a035c06b0f5a2682035c77d20e60efa026d34513f100ae015869904a100ae052830d05f60c3c12880c303a618bc9c9802b0b3e1434003900b0b3a06f41088379009a31ec0988b9318c22f1c19783f31512286404d811f00d601c409b404d8a1a08ec5cd8b8117462e4428b834b14f5001e003880d06821434003834d22f9001e026830d009a0c3c02680a5010e10b40e085110a2615242a5854d0a7e0d84233833906c6077c0f583ad000e2e045cd8b8d039e4a4c90c88591742074c814900704be19bc95d88f10466085c5c38b911f8a0d141708335172d001e1d681eb05c61434003802d178231340e7885f10c60dbc3f987e714f6395c09d838100124e6c0368a18875b2e8c0038c5886c70d841b14339809a0d8419c8363086d0ce6143833886c301349a58361086e0ce619c800717450d869a581eb0a1a0eb453d83810496074c1a5932b06c10eb62cf80a50c5e01042ce82fb2726092c1bc436f868a31645e08c4d039e21644158c1706c30bec62141eb814a07aa19cc437000e2e0428b8b9a809b013402092c8809b0f0401c853f0a92119c31481c10a220eb419c925b0a7e15242318467009a167c2ce850d0b160dbc1a187350ef643f499587e506c23b9c42143c18a7e15244878466875b4e3c3338706870b0a9c224436f8a1a2f04623843718b20bd452d404d8a1a144c4f2804d06c7167c29f854908c6153492d8cb106c349dc27e88fa809b152429f93ab009a11821aec1d304670d745c9823317190d7611d8235188d021e1ae833906ba15341a6808725910d761a0834c86b7166c2c58496869b167c2ce859b0a9a162c873905111f613e4842819f019e1e5a19cc045274d0c1618285f285970b2c41042619b2209846d74321864208cc6d786bf1b610c866c986bf1b210c264ac82cb1b310c165c6823d17050c0e79982431ce10c060588f9c85f308f46bb41198232277216fc2fd25b10b2e12082331b190ae66f28de30d7a378214cd15d12310a467e4893d11410a163b38938844b1a041b4822484c719dc317868c84c308cc6cf42258d021f04671822483c305b4881802881fb1eb48c040bb817627cc41281e101fa0c8453040fd8eb2078452e80fd0ae61eec64a8c3884731eec8c140fd8176251407e8a51017627cc0d4830481fb03f41908a6114ba08e452f8a63017627cc3b288d911ba21fc458826114ae07fc0d681a907d2264c4e49171237e26a452c426184c603f605d89f3104a297c53180fd0d4228ea07eca5514c60c84530873f14ba08e452f80bb13e60ed43c288d911ba21fc45880fd139248ec52b84d903fe0fa4369423985a6298a0f0c0bb128903f605d81a913e502ee52f80bb139203f445e41618e1e1aba07ec0bb01fa07848b48a59098e133414840fd81fa29648b4816081fb03f452b914f02c302ec0f040fd81fa1ec414c40fd82c20f1c07e41618d4628ea07ec46f01fa29448398a610da622ac456886f210621fc2508765173202e45318c6914a502ee0af8a3b052e02ec4c9816114ba0c848b4923b14c2296452b87b11e4a1a8c26385b501721b4ca01819f1156294c0c187410b0d058605d899302c2136c27084d114ae295485d8a5882c308e453181610f6a057c05d8993210a28ec14b801b0572296414280d30b022234448819f210e295433288b10b22167c2d1888104c20be434e8a57097e43d4213812f119e31c452d42b98176264c11c8a6321ca294c3da85c502be421451d829701fa29441d5801b0d460ae42bc8089215604bc1658a570b5a14c416f8b6d14b6143490f912f157e1c4c19542df88de222c44b883310de215481683f10a7214d41a642cb8112006c27c804b14b60b0e2ae85ab16da09d444686530cca146a15cc6a314aa098445588b510de224c56f857d217909864bf86d484731ed405d89931476057c07e8a510036306c46e88df10e6224c1428a59290a09842688a5719222db405c8a5b0502012c52a40bb847228ec14b80fd14a20eac2ba80bb14c643945af8a5314c243443d882b914b24c6c52b92ff17990ae64bc946f14ad02ee51d82970f563f9c46e887311620ae452c80bb18de0a461488a56857328ec350931b14ae4f5414cd07314c10a160af91690b02297415c8a5484c31a7c5298a510f56441446f88930e86006c2688c3316da295c52d804b04c229542be82de84c7439c52e4239836a297207ec0fd067e) (ReplayFast.packedGroup 6 0xb2e01c82ca8fe700e4475470b80721c2a347c0390d1d09ee01c827a891700e4245428980720a223f8c0391299014e01c805286eb00e41ba47c980721f223f3c0391295008e01c80228bc300e42f040b1807202c2055c0390155016601c805884db00e413640c580720312082c03902091f9601c924e8fab00e477b41438072050a3e9c03917f9198e01c8662853700e414d47cf8072203a0dfc039037d1f2e01c94228f8b00e4a1547c1807250a23ddc0391c1d1ed601c890a8f6700e499e47af80722da23d6c0391a651e8601c8bfa8f2f00e48f0478b807241b23c2c03917d51e0e01c90d48ef700e4690477980721fda3bbc0391ca51dc601c8bee8ed700e46d74761807232023abc0391da11d3e01c8e8a8e8f00e476a47438072321a394c0390ef51c6e01c8f848e3300e46d5471180723dfa372c0391e051b8601c8f308dbf00e47c546cd807237ea35cc0391f211ade01c8f368d5f00e46a046a980723e52353c0391b611a9601c8f9a8d1b00e46ff468180723e0a33fc0391ed519f601c8e908cf300e4743466b80723a12330c0391791197601c8f688c8300e4710463d80723d9a31dc039188d18de01c8c488c5300e47974611807231f2307c0391f01180e01c8c8c8be700e471d45ef80723d922f6c0391c69178e01c8c768b8f00e4645437780720dda2e2c0391e45170e01c8d388b3700e47c7459980723cd22cac0391f2d164e01c8f388b0f00e4747456580723ada2acc0391cd5153601c8f328a9700e47674535807236b2299c039199514ae01c8e888a4700e469e452180723b1228dc0391b2d143e01c8d1e8a1700e46fe437980720de2280c0391e1113a601c8f0689bb00e477844cf8072343a264c0391bd112ce01c8db2895b00e47c944ab80723e62253c0391dad128e01c8f9c894300e479d41a78072069c62586730cea2e2c1ae85a6890b3c6411d8dc2890711c49b242578072095a018c03900610d861b0801a87731ef4930408d8c8a0ee4394808c88f300e43a744459b7608ec78943e380724c8c74841f98072482c79a81f91d150eb63a8867e81d308b443c90a28003211c40c90010132126c07480ad00023db21cdd27704ca49821c4c42d0a450df631492de86e30bec0c84363826211521acc13109490d5e55881af036609144ec430b8072129a15bc3ab1321099683989a50262269c2ea806b04ca0a544c582b713360d042da806b01760f142594303894623b215bd073134a0ed42ba806b2636267434f936711c221541a080bb24824fba14ac9a700d61754132926913220c0c46e8873052a266c15b80b9067e4e1a14ad073134e01ac2ea826513220c0c46c887f134a0a545cc818d132d0c0e4778254852b444c1d089a7134a268c3d5926907ae4d9c46e88b10da6130456b829513190ade2ba85b92636439c98b899d2086266214ac9a70f5616442dc9419133602e4934899126ce04f446c899510fe41ec5cc8996847b04c44d342278072481401c8303047a09046bc41cb9ce20b9479341658a960e220aac0390529052e01c87f706e206341ec412b86c6267a052cd5d075a3a9a051c4df09b901868c5917b093d00e601c82270256029403080a3029504b601a812c8297029401c8342818322146784061814a00e4060856d00c20e6c85986fd0296072c8e785bf02ca174c0a9835680c3072c83d812b039603048a48039020201841be83e30bce0b040d9828b138d030603082b7007201840aa80a5029e04ac1ac81b30616292450d80c1051e38aa0aac15506b3029401c834306fa072c01c89c300c241ec95f89c70906212c8418359020105560aa8061026510a63d887ab15750fd627a84f113310f2e7998c291e6d0eee2fe860b0d210e7e50a8a17143e251c51043298e2e0ca21ccc62b072b19dc292439185c20b7410f81d70051030601c80c10072018447d8287007204ac052806106fa028c08082b7257e0fc4425908306b30b041ac81b307ea27321acca7d235229221abc039025602940a7850d0ada48c437e873b008e11120e5c039044d029e9458818807300e43bb80a700730e7c01c40a7a06604ac1c883950732029c1ac8169963205a2053c15507220e541ab81cb073204ac19f80a5161a3a5c85f80a70bae281a1abc39907220e541e5812b02aa0d5c1908b1907750e6603087f1072204ac19f857b014a006c0308399119250ec389918506ae1cec1ce8eb8873305541ca81cb02560404537943b230a518458c91fb14950e461cc8038864310a450e40c9819235247cf84331f4503260648d47086a3e82064c4310721031e0638005019109861308bb3177d0c2619082350d7e090478442cb92b20b2c18443e78b9e0f9a239c22d0d6a398222ed2a7206204421d6c1fb1dd10e262a4851112d504ae3b8839b02560302109c1b30582271c4e98533139504ae030812b24c21cd43b8833f014e280450285af0f46280c2e382a7014e27d40308a0106fa27c41c483ab07e2212c42988331126426c85e85d9075a13445618212889329f41d28a48886f1edc55a4429852e282a1fad1a9138d0fce0ba8a7c87c701841be8a4914da306455a43cba17e171a1e4c7271c710f1e85f9050875b029c4fc42e781c20b9a099c13307590f0e0d989ca841b051410643c190f21e820b2c16502be24ea1dfca0109b627ea1d6c1b31551)) (q (ReplayFast.packedGroup 6 0xe0c3ff42b782620a1c062835702aa1a7415b82b314910ade06980c50f2604c434e82b70d561c4c143835702aa174416d85e3056624a453e83210c1e0fbc26c800f152e08b464d826d0a86155c820432189de08de11b8a9685b7034c4ab92b0818b04c4062869d00620ade14381550eb20e0c0ee8a7f056716bc23640c581a645cc8c185a527122c0201cc07301a61c4c082813103261d6416d8ca112c60eec15b80c50a42257c1598297256200e431440c581a62294088403992be031496782b3097e0a5c2a185570a920e4c01c42db86420414039849925620b6c2c2879303063cfa2c2c1310a0f05540c18f5885b704140c9875900e61264958813102aa13bc1dd85070d6a003c00f818b0e020b6c290c759070605d40ee45078d5613bc1fc449981a625821fcc257072318bc348432189820adc03942db830609aa15bc0d3022d09ae3148793094104161e691d520f60f3438991910f6606fc3e2875100e604c40c987b501a6033c8c386e31fca088431f8105071602ec166808707220fe48d18ef50f8504161e6871323221f140698fe50c7e06fc3719187019e1ed43d991cf0722021c1f2810907f101ce039813111a901ce0989051032601cc058c38b05d501ce098804d00e626844ca8105134613840588997079a0adc16d40b1826202c40c989a10b5e01344d190bd112e21541d1813b921a021a082c13102762682039c131009a06d45368073079a2ac42728a49075606c416d89d680e704c40da8a6d01621c4c0268a7d03620e8c4eb857b02be2ac486184e514920b6c039826b0a0901ce25686110a9a1e4c1c986b90a9609f43668073020909ae09890c302be15ec389850704d60c841f383e9856a18ea135c71302621e4c1358688864311c40988a4921864ad497382b500710b6e0af857b0e2604c42f1860f0a0a1a241f38c070b4a1fba0c9c19302622acc0aa813121d629f4a5d8a6d14920b6c4dc8aa90f6e1d1402683210dfe1ca4043871d0b82079454b92e107fa3b72190caa90176053c39e837f0be50b6ea5d87b7026215ec0af834102aa02ec043833306fe0c820c9c1b3036a064c49989db134a43942bd815f06820cfc54082db0bd20ccc05d90d107d229c20c9c5d502aa06cc8c2869d137201340c989c713aa16ac4ec829708db16cc0434193a30a1a744dc87b721d6175402683410176021c1c28031107a064c9db85b2873f1a8c26582930b6622ac2be886f15bd060e1c28086809b060c4cc804d152206d40988a8a8307013454881311516060c0d7839f13f1060e0c18a8f14ea0e0c0268a9102622a2c48b81b3035e273c4fc834102be0cfc2bd8087066602ec5208a6705b607941f4c2bb012a14820c1c04d152204c40aa8a8b0f6e060c4fc90eb2976290453381b3139e0d04426808703ca1f520c1c04d152204c49a2404d830601348398a8a809b06cc546804d14ea273c1a0884d067e299c1b5c36b010d01360c19073009a0fa4546815520f60634a0c8a6714820fd605c8313827a021a0c1c3f51516060c1fa83130b090fd65468a8f0c1a12643a58a67075e1d9446c88e110fe21541fa89cf08da0d040ff80bb150a4fbc91d82ab13310fd6547849907ea2a323a5c499151a2a3c19f83f5139d12663a58499139d1d2e5478585035227e483d8a6714821d9433ec8db0c9b20dca34808689331264547460d8f4e1eac59d4499867e0d0424c4585951e29d45468585139e18341c18c191481183619f8a6687eb1a6c0d8899907ea4cc454382af150916161c181b3151606c40d4899913f2453c8b48a85128e2a1a0c1c183017511b648b82670c9a19f405d43e992d22a2a189ca8f151629040d789f920f6299c1898086873f06cc87289ce86430794253423787062e6414b92fe83070d044b44087810e278450581831442021c50d85d3036a06cc4c689c3067e0d045078a0d143a306c60c88dd046e20b4439818d0e96500c84c80b9142e2ce41f0846d171228620c1ca0b010e27840438a1b030643943064183873e283c1d58a1d052e021c0aa8a1b14220c844e183e9143e1d040da898d068228349f787cd1096060c2c2886f283202e40698b3f142d0fa619089c3010e1edc1a0885700610e7e0438a1b067e1832190c0870366286a181c5bb262d021e8398131010e04c440483211442284c2b9830321622852181ca1d09b2287c3d3880b0da61a8450540879012021c181901113850c0e404808722d206a44f640879012453c50e808707d20e7a043ca17143e288439f8087143a205c1818a14902f453c404480f8b722b5a404c809131a0cfc0d889c29017287c455908311de282a404ca21141e0ebc50f898d0362270c3b288e110aa28749208087143e4fbc17547778e6a00c23b9c54d0a1e10c4370420783f215941038776860317cc17b8300876f0edc1cc467d87162a3a1dbc2f305e2392a1cccead0cfa0bd470c424f890640649ad422f89b6138454242218ee62a3455184cb1561071e0aa822f08f2095c3b68398804b088413540138e8a071c00980250382006c1a086ff076e093a32dc8830e5100e601c865a879700e41e5416f807205ba184c03906110d7601c835c860300e4180426180720982038c03900e10f9601c83e483d700e40f5411f8072047a3fcc0391715094e01c8252842b00e410a426b807209aa3fbc0391779) (q (ReplayFast.packedGroup 6 0x439484c8abb01fa2a92057ca4d156e06d401c81af140a06cc4ed85d512662a041d280af00220cfc0338399011215e453880bb21a24eec55282bb00620a6c35181b6815f2adc0af85d502aa2aec3df86a122021622025c1af140a06d401c804b154a0e6406984ef049d012e1c08a4d156e17540aa804b015e0132025cab709a20e0452681b5007206bc50281b313b617540aa8933011242ac02584f9025e0b0c55643b7826205521ccc0110b02057c2f342d589e2013211cc2390e3619ac17685ee82cf010400c801f08fa18e496f82d50b4a059a120c241048639ba180c15507320edc18043d781c249821e3c57900990f0e12b82fb06f10b3e3098865059d0dd63d9837487771eec05d43978c8618fc25e41d183a227ea13ec6cd0d7209f42a54309835e2a82064c0c9046d0b7e9c283d10f3d0a763ef80ba84ef126c13b8a44850b084c58542338466027a11acf4908663d4a115c34505bd03be29180ef0d9906ee3df8030813f2c6404f40ef81de038c29a41038b3a165c2d2828481ef119c02640dd8022037204fc10304ae0a7407b895101ee0134081809f04c2081c1158433046903de081829d01ee095c31784f909862464216809f04c203840c383090a1e11740dd43538616066ca2280dfa5620b2a04fc09f20e61dda04fc29d02060d743fc80f70d262474498849309f613bc339901d00621efc3928733180e044404f819b1026037a14ec11b01ed08d62998235099d08ae38c82350dc9040e07b8103124a0452081c10301ee0e5c1dd83c3092213e4026820706a60a7404341e38c5e19dc1158935001e04d40f143c3872e1a4c90c876f02550eee27d87bd0d250e5e081867701ee038401885d509fa13ec02690370d264864316862b08f21eb410383970d921292081c0f7023603dc3118677206e13ec3bb40f780720eec08180f700710eee14f850e873f04c4080439b87ca021a103c50f040e166207bc0f70a3506ee2cc856509ba1adc0dd851a87270c3c34a436b844a198a1acc62b017d0d5e393873706550c867f88256856b25b480788b2852b301c3df4111822203ac01c428b82be0952101c2030ac909ae2b8857911f5081e21986e083f307e4103875684cb15342cc842f0dc105be232816f0099095684388f4847b0bcc2f5422388660132095c2570f5e047c08340bfa58e095a036c41f009901ae482847304464ec201cc20100da265c05f89a704aa0dac1cd8255017e269c035806d132e00e41328295133e261419e80bb029e1474095823c84ab01b44cb8383134a41cc01c406d932202fc4d3806d007208041458254847b17cc3de89a4817f04c401c406d807208f44c88039073641ec4ca83ed04021df47f3829511b619344c2403984024984828806d031a00e44d3806b20f650644ca83f5132101b64cb87ed040202ec4c4898500720dfc4d3833f06d500e6930806d0072265a036d05100da1edc1a080bf006101b682882012482021c0af8345134a01b401880110aee1c4c0aa85d107d215fca17899d04d60f3c3c98967132a264415a8ebe84d708049208991056a0e94351826b1e85099e1c580ba84cb0d5c4cb8267134a01b419082651309099e471826686af238c1338357031a15a42db85d3203d0d5e0988991134e080493483d711c6099c4d288ef11ba22c41ab84c1101d0d5e03586d304010c861ab80bb06b2269c0d989a106420cf41b5c36b13290d6609889de86af277c1bf88e30642099c09889a5134e0a2c4c842458ae20132105c1e50ac908064d1818782020d6485381871562040410083cd246508060c38ab1040220f40d989d9035e061c1224201830e2ac449781010402280c0088067041508061ab818782020d643dc85bb21e627640c3820086b304040988ab104160d645018101002224bc033886104890d66080813106ad0916122803086af06bc5584353956204040089232864317541ac42db9132021a167c2cf04290af633b8229124a003c00f8d06856f15dca0742b38a1a001c80542838112013211bc465009908866388acf0b61086626591b8836f1e4c33f4193a1ce01320c3cfe900210566238813ba31e0132090d203010d04161e18a6c818b12bc0d240bf86fe02ea05ec06f010d01ce3da8c6880730f341e34011807204140988193009a05541108011156229fc2b185af244e0e0c3a09358802304c401c822102aa04140c9804d002228fc1c18131149216bc3a0856326b2489a008c131007208840aa81050326013414b801100e60e0c53c80af873e021a039c13102aa158c913889710aa0a5c15986a314f20e9409d4011852e00e408280730262064c3ac81dd14fa112455087410d4602bc1fb801108fe48da008c1050262064c3ac81dd02aa0a5c2248073007229f43a08aa10d4602bc135804d083a088454b8011017a02e408687d1050614ac29a86590caa086205ec03907ee041409881930eb20774550807312c224a40aa804d017a275c2bd815f210a021c199903b210e22041f240bd84d2021a057caa11256249c11080e1032a1adc34086b9079e13fc086810f14da11fc34686a70d5e02f405f802d015e1f843f187c70ff6061c0ac82bd036e0d4c0b98121108100e608280730262064c02680d302aa00e40628357056e32844b192b105b60c8411b8a7c86430a1c2d79371010d0b6e51f8a491486) (ReplayFast.packedGroup 6 0x118402642f988c60132169c40d00990b2e275804c8587114402642bb88a6013214fc40500990a6e204804c853313e4026428d89e60132042c08500990a26225804c84d7111c026426188860132121c40b009908ee203804c8463199c026422f8cd20132111c4590099086622f804c8427113c02641e388ae0132040c081009907362b5804c838f108c02641bd884201320d0c5770099061e003870682db0a243f841418f061f22095c38d013d0496214836f0095048e0de883f04120d5208ac04d1fd200e2080c04d09fa00e2031c06303e503b6839804a81d71cd43cc40df800e1722039c4f70099019e024863522fa48541c9880c804b045401c4011808600447ed8631216640fa008c011175605ec29440118022486c02180070ac22eaca2692150ad6114c223802500ce177c8284067867a41240038685030e021c2628e5b02aa01cc30281c3123624a403394050d623f4c1094073898a020482482fd026a001c2b08685028225c4118812301960f4c23540679292136c7f48928804b51342238043000e158490a8bab0dfa006c2b5850d000e42741a1889b004a14f4033852d065623ea012c01b000e00941a14067800e1a142e693d70ece0492012c89b039a32bc296816c8023010c31a921522fa0e4c31c4007800e08ec1114007963204ac003802500722c6408082a303ce090c0768b1900221d9c04f835d0ff2037c2fd811103360f7c1654011804a00e458c892501d5001e06f80ed004a2c6403387450f72071c3419261038218bc43c8011000e068403981e28343004400381c10c5e21e42e8809f0f8a0684828815f0af2156c21084030c25037e04f802500722c6490c88e5124203b410c87b9163248643fc835d00ce18bc81b901d0cea1d9c48c80250a0630d4121818d22ce12a406f421984322c6490c87f906ba019c3179037203a19d4076876712320094121818d04c2140c61a84a9045d09863de80ec848703b401283b884332c6490c809f11ca0094490803881db0864839802500722c640338155038e03b439480a10671086658c82190285090644a901d059d08fe787842f086a344a11acf151e2210c468b40dd88ca013406e823f046a349211fc42f086a348a06ec46501ba0132083c10704820be46cd41078e3219e411f86e081bb3d4c69384311e9500961118b1904d6009427c84ef01ba18bc48a8111129e4e4a012c2230c5e2c640338919004a001c81b92190e9219d43fc85a7020e24540c6811103360d4c117d2bf0595041e31786f7272500961359073044618bc58c804d201a041c1218025030e48641a78915051a027c3fb88e508661cd41304107844618bc58c84ff01a608ba012c1551632019c0128107028509ae111862f1632245408d42438a82154c09a86f91206476a117c9150221088e58c812b80ce04aa10cd07302a906de1a786a313f905a639a8ee482b70f7c0ef40f38cb2021a033c5c101e616ec3b7806725da055410c406781e618bc2e080670b7616342608919030e21448c7815a81e703cc2dd81550ede11e2079c067098216ec0aa85c10b1a1dbc079818710a2056c8c79223123224fc084862d08c903ce01c8169249203cc07f8d6a82b7013411784d9152d019e0ad85bb0ede06dc0338223047718bc48a422382aa11e408792ec836f1dbc2dd81550b7e17048be862d08f22bdc0b4406780ce027c12187750ede16ec0aa85c10b2206dc23c816919f23a6c33b924912463aa4219804d23a6067c3af826b0e7506de033809f04761dd43b785bb02aa17043ac8223036e48642618f212232243c216892d05c61bc470f4223a43211120dbc76f0b7605542e081b7043348640a141b78c5e019c04f823b0eea1dbc0ad85bb02aa16fc2e0859115ee1fcc78e8433009a474c34c92ed125a4e4c0868413239a067c5bd415b8b7605542e0876f095a0c1490c848480cf16ec0aa806700720a7c0ad876f1b49056e03392ec811336dc6668dbd08ca088a033c5bb02aa17040c382a100ce02243b78da51b8612cc0868697280637dc16082990d863722044c0670b76055447d876f09660d044804067830e16fc033815b0c11019e0c385bb02aa16fc2e085a90b2206dca0c80b901a60aec54a891b14862a4c35183e104322a74026830b00ce022414d42bb830e0a8415d8a4712f62a7a15dc18716da2234448886d1162121c24492f5009a11bc12c8089123e0c2c033829b8342027a0dbc5bb02aa16fc2e085a90b1a0b1c2ec888d10da06cc58589d5090e1224026846f12e9056e2dd88fb0b7605545b688911162223443682a10b8216a40d781d1090e122436b804d08de194c56189fc815f0cfc1ec404b949a012c55980af13b606c401c81a9140a0a6c55d82d3156e15cc0ad8a7120f605ac0db415b8cfa3f9a057c04b156602bc0988aba815f0d040578a4d21a22adc60c8508815f29340578039035a2814872907b28062aec53880b905a60c4c55b40af949a02bc502829b15762adc169833f076a29c42f4815b06463f9a057c04b156615d40af80af053606dc526429b809604c455941b795020e940258ab322d22a948588a9b15760ffc1699195156e01348fc84fd01724492057c04b156645a4552857521622a6c872907b20d2500c55d8a71074202e4169870f247a2ada025c1b3035e06d44ed8a050072012c54d8a4d015e))))) (q (q (q (ReplayFast.packedGroup 6 0x73436b88ad10da21fc8b586e706be18b41894269a0b6094a131c1310851094e03c84910c5a02fa0e6c6591526290c99a86a313f609a425889d0837722543bc414b885a0f2c36586c50d5101e6406834108820f7422088fb056e019c02581c10c6a01248be80330882094c130833d00f206ec1c18263258a0bec0a580f080f30adc8be8635009200cc0e682b303821c4c1958393019601e405442a7879a03c2129cb0b0402021c1538251040205540e082530efa1efc19e8f5900a6098c96282fb09b6052c0ee42538096080412984db036615344ee82fb070606fc0784253826a070455a871304a6214403680d301ea18ca129c54d05f60e4c0ee826304a5110615b917d0b6e0e4a21fc1e5073e06cc4e342b7809218d415b8423087d0ade12882b68303005c0c042b7868223ec2208135009218d415981c1056e111c22580cb11421122225c11702220abc14c4449856604d40248635056e11240e081810bf1112602b80cf0221111e34388c288830d041ee443b887614bc220443f887e064a222c4e50cb23d4a21fc43f0615110e02a8090887f4e6496f909e80b70fb486c847100b6225221cc4e709aa2a8221ac7e10fba3fdc80390fb03a908fe00d8186846b08dc11f823486df18b41b7442d8796166c35f86b8884709142b4830a88430684182441f81764e9c03842e98b323d741748f28882f03cc10044138ef6165472282f11d4d10463de90f2881b11c4345849700860c2a205c4b90976106c34e843f10ce1b3a204c5df0b1a034c25c85572249101e87280f0880b41ec07844038bea17fa077c0f101de34c45b8834b0b4e4b3c68a43ff8c9210aa1f9c1bd00990f562488032879f151c2ab8304878b18fc0dc439f94920794536435d8372190c31f913a863b2b5c3df431b84360e3c33687590d210c660e380570099079e0f38038855f015c048428f824e05ec17e8b5a84730e0c07841ff80da0a3417c41e184620e7a0cdc3050022013209fc29b005104be38f85d103c103160b583cf018a5112092c471066d03c60928a7d036603c2092c1250ae608040988a8320e6012c0978a7b0b6e08e42ef412f810e41cc025813f02620804214812f02622a0c07885f1147d04fe1008131150603c4529804b085243449314125836203c61478a7d01e204c454140f1840203c446c831b00961d941578a6481e327341478a7d0636012c2ba80f114f24c6c53b887f027e07fa078c9cd01e21c3c0cd40f18d3e2734092831909ca0c6c02587a50e7e4fa43c088dd01e222c407986d4863327341478a7d0636012c092831914f2134c53b807316ad0c664e6828f14fa0c6c02587a50aea049416a931b00da4c5c53b858b0b1a0c6425b869d063a4fa446e88b10da60aa4043431d939a0a3c53e85750b9a1c34387855b02c6299218dc28f20e629f218cc9cd024a0bd626f8200855f0cfc4e6428f939a06d4092427f80da0a3425e423987d20fbc53c82af14ed04be19e8a64824b0494097420b886603da04fc35d013d0496043812502024c5c2dd804b227a1e8c2d4859102620cfc5418a6528ee27dc1e28404824b082c53b817502620cfc0929317227a1644100947709b22b441ea87351f45082e1f78b56824b0fa41008a79026241cc0928a82825f04bc0cdc33f14c90606065825482eb19641004145883610e4036412f94fa06d420189cd028a04bc09fc34121a104be53e8175025e04fc53d814514fa05540d789f702be037c53b8177228e23dc17a840482ef0f1c1418180825f29f40d989cd01be04fc53d8a77028a0ffc1a0812f02aa29f42ae8a530402021c8f9888b111a20cc33290af05d20c740f28a3e827f0514489831914fa082c0d981af07be27344fb870914a602562df815f165a174c384850d04f642cc37e9477027e025413f818b073a08e40148187033605da105ca7d028a43440d98341139907a618c808706660a3c105414587e60c6c53e81e9036a0ffc10089130ade057c2e9850d02aa021c486884b10a6420c4498407009616bc3b290bd15060a0c38981810ab605140e3828b01960832203c34114a60c642df827b21661bf413f809507a608e2201c1b314f907a653e81e914f60c6453e8155080606cc4e6815f0af628fc199808703ca129c3db83410e5a012c52986e90e8d10161a08a5288072a0c1008c19147d0ffe18c92b087d701b4182439f837a0c12100c201073e0faa1fbc1a100da013219bc06d09710386070833684bb038412e432381c20c8a1fac0e10a05036607080d881b7038406d411b81c24bb201cc11b0071044e0898038822f045c01c4299853200e2146c28d0071021604280388103020401c4283850600e21f7c4fb00710fb6277803887d313d401c410d821a00e2085c10b0071043e0878038819f033c01c40d181a200e2069c0d30071032e065803880ff01fc01c4083810600e2066c0cd00710426084803881d3071407441a7800e069a0bbc17b02ed0f8666d823686d717441b541cb8396153215ec1c50579096e003825a87731d5423d41038b1e040a060c1c501810a460e2829087331ecc38543958f66197a131c26304950e06003839480cb186c03241db800e076a1bdc00712610dbe003852486bb001c1bd4355800e1a4a1a9c00712810ce60038560864710b42824313885a1042185c42d082d0136234804c860b) (ReplayFast.packedGroup 6 0xa0c0428193024a007c4ae8c3b06e6279c074808b01be012c47d83831bee03c2045cc3b010a0a0c084808a81d30554016808ba65211ac47d402d87c6129a00fc13f032605540848125010a0a0c040822904020a1c00f80df1842078402586870d16091c953802d0e26301c1d0808b01d2184c09792a90dce46341928342825f184c167870304e60b441e8896f005103a64838929123e134413e408b87060e2c07880bb0f8a0b3c47e89290356239a016c01f01be012c09f819302aa0424092822904a211fc12c82e11d561a947d786210716467a00fc1a1027e064c0aa8109024a0214141808104520944111823b053e09ac00f825905c23aac6e486a51c12037c7dd861b028e154200fc15504a2037c389804b0d0e091c0168651003e234416c87cb120d00b62e8808b03d5007e2e8872d005a0d84981812f067a059400f920f01d100b638986510ba21cb41a1836102ca00b443582cf0ab6411c0cc83d0827f064c09f41c3809a0fcc5f181c703e504fe09f81590452021c0aa82d3046e01e411d825301be00c441c81230096070c12c8eab1ac208247dd41c38386386c3ce82d9065a1512129c2d3046e0a7c11d822900f2094c04382e10ba2037c123849500960684389804d07e6155c2a481c720820f941c1838b0e5a0bac07880bb06c20902170c0df0f7d0b4e114813f02b20b4c03c823b0e6a055404380df0062012c17082e984b20ab665e8cbb0efe0ab2170c71305b34e1411c42d398420d6c128815502b2021c0d082f90aae15542a790410e6a1e6412c82ad9d563bb40fd8d60827f064c114808702aa04fc4f3823700f2044c92b812307ca0f7c99481de831f279c129413f824a01b406880d3019a037c025813f0e6a0fda09fc03107060e2c47d927b01e202ec159818f027d08a658c8007009608041568229059b0e340a5422986a646b40ed8671024a095c0668228855b001c025862307020ab412b42c38542001c025838d0a990afe003812b00950aee1e180ba85670f1c14182f8855b23fc09542798c460e0412b4261859a00a212fc4cd09c20a5c58a405f80be3d7a113c1db08f1041e1138107085e1eb212ec057102600920f0c1a103c1094e042829b046d090e6278c510d7a315210bc42701a212e2109c0210d3505767518ee503fa3ed20a3c38b009504a641a8200823b15cc39a94a481d302ec3dd832905b100b643c86510059024e7d38f470d8a3e92017c19307ad00b643c8092803b00740784021804200b410081010b9a0b0c13082bb042601e404382a920b600bc44c402d805a021a059c3a1256242fc054c8d713ea0eac4f84075842e339c12f8e66805b008416182bb00f201d444c905b005901d6016905b00f20084109826105760b0c15f802d04020aa4017c1eb18a22f941048b66805b008416182610576084c03c8299051a03a416d810d005e01d49578155010e048c10087270cae00b40548176805b021c20c88fb005a05ac65c855a805b021c1a181ef05c607346728d6f1b9e382c01682ad009e05cc08e40a982aa048c3968201067e0d040ae815f01760d3c3dd82dd0c0e2f8c0db86a3061101d6074802105760b0c03c808702aa048c39680790042084c15d82610586021c07482db021a01d405280a9082604a430f80b280eb2fe403a40b383f602cc2a88cce825339646ee8d830c3e1542054c021005e0a64957402f81d2008415d82c300f2021c16d810d07ca055409182010532098410985150a1a0b4c05480750e5a029430f82f3017604a40a382fd11f633fc36d82430eb21bbc81a8803047a00bc01a8cce848733fc1f2815502460b6c3df81bf01e24b941a58216825301e401082c30576021c07483e50426098416d810d0a1a080416980a900ea0a640aa81230e5a029417980bb0486106484e8317242a0ca43df87270c660d0409488fb0b9648dc00e82e080eb10646eb8d7b1cb233cc027802d055a1f843eb807502e223ec0f78717224102a628a808708320f940aa81230cae1cb43938633015223ec0b5834305c607340f78ce51cba35bc6e7802d055a013c3f087d7117201d437681730db21b6c70592cd1ca107be21f8104839b08240fe80b30aa23312054c50d24b244bc1a0827928be00a405d909d0a520bfc10f80a881d30084074850d051a098410981eb0ba617445828259016e49c464c40e980420a64074845b0bea07cc0f88b7506764832074c0e900420a6416182bb042601e412980870306073405d83db03dd094e0108299021a09740f7c1ef080607c2074c021051a0a6415d80790c623f6c129903f001a03a408681ef04bb0cc419681771029094e01082c304c20aec10980790a1a021c0aa872d107207aa074c63102aa003c8a5825702220d64678831f25c619dc3968c3d0ed21dd4074818d04b232ec2d341eb81f64b4a0e6c2bf05c606440f681eb05d208245f2402184a60acc010835f039a01e402182570c5a124412e9285062604342b690b3213a48dc9658591097e155c403435f839a055403c86310922094c189800d008642cc04392c503e606e439681228043124403c82b3048e18b405f90b30625005e010800f002e0f7414583d6856f0cfc1cf42b3808e094a134d2731071094e31683d4839b41cc1008253039a416c1f741cd84c6094c143804b09820fec80a8043008e09a41f480870cb2)) (q (ReplayFast.packedGroup 6 0x1ec402d8623114e194c0118287003e1b5c45588b510de224c914805d13ce091c0dc8645101e292455086a31c0e0a0202ec3810f41016e0118201003e00ac00a801f01be012c100847f1632021c12882470cb23a7478a8dbd0b3600d409c809b07160e0c21a402b89c213344078aa08047008c00f862306b9008e06f804b002a008c09582510d160172011c4710046125c2c8880f002a042425c8557033e23ec2388023092e0054084935b12ba1a742d4880f02aa037c0258201050e007c58c8087048e19642d98a4901621f02011c01f002a0804011802b010e1964238821700860244084848326b6406425c85490836257434e806907f6203c0aa80df050e18b424a82470da222d4434843d0ac624a4524834110d6016c86887c080572c6400a402388e2085c2e780150c5a125402e81c100f200ac1a9802280bb044c069880f02aa11c406f82170402007c02e808725021f0c1f2812309c20b843c9872d11f624a40ee888503be1d4c059405d8226034c40780df0b9e44ec2a185570a92012c04380d707ca02c447d4049877a03c2020c0430846177a00ac80f0029008e3168079018601244888241013d0056011801501be115400f82e1008218b402e4041802a0b8401180df08aa122c00f822706e62cd45828079049e12d44668495011e1fd404582db0c8e103447d817f0a1a05e42ad4023802a037c22a801f101e0b8401187f500bd008e00a880f05c2008c06f8455040201ac05b80928047203c02080230d160d6c00a80df08aa007c170808b07b223ec060805d8252017489d8425037103060b183732032023c3fa872102fe0b6a045c01500d60dcc80c80d3090501ae00a82e101be115400f805d01a64d6a02ec20104b23d8412f8fb68083008c34580df002a115400f880f05c203a43fa818303723d84321913b04b1008e00a80df08aa007c068825702861c540d385b905c1005602e880f0916005408b8039019e032c0218029114206248628321092a069c03c40158916007c020825701a21a2c610867701160f0443c820100ba00540078473031a008c06080d30106279c6788ee70306021c32c81ef1d79008e12b848b0cee21e43cd83c101a20804012803f0306021c1e286590e5a104c7a58e731b3e37c47ae861d0aa10056245801f0082095c068868b0cee022c43c805d004601ac0b6818b0fde0052011c08b0082095c148805c802b3084245804104ae19dc00f80d10d1621e4045879b07820d6c02e85d10e6e097406681bf0046178416b88a100290336610848b0082095c33b801f01a21a2c43c808b0f361cdc1ad85d100d60abc012408b803e010412b80d100ba0f343f38116808308041ad805d003e18bc06180cd022e034c407808b01be017401c880f033a01043e282010ba2007c07587930206052c399844c820743441a08442819b1c54061805d091600e402080cd26c20ac2066c0550196473c014405d81be012c00f805d019a040c01280c101e21f9c090807913e20e0c1d385c30c1e10c438840c189161a2c3438879072a1d448c880c10282049438a824b06ed049612b873505b633c43ad8327226503063a8848b0d161a1c43c9191072a174424a848f00f2095c09282db19e21d6c06091330e5a1d4a092d293040a0db4395918c8243080406f83450fce01e408382970ee5041e1c1804a8207122c066868b0d0e017406f804b003e040c12b80790e2a30841bb83c101e20f1403c838303060992081c48b019a1a2c343887900ba040c08b85b9003e028434d840d24f1040e08b806b00aa02848c892790d5a0dd404188fa819b017410080df003e040c066826301a2050a081c0d104ae18bc0ed8103180d034633b80c306f60dbc083405d803e080402e80d10262055409281830241049647d848b0d161a1c43c801f078a0cfc16f40eb8d161a1c245801f04ae01e4610824d078a03a603c815500bf060c02f40d18402174406f80cd0b725294131853f044a050a066c155044e1f6c0a1405d8402007c3c9813100ba022c06f804b071a04ac0a588ff057a095a045c2c309c21334550405d81be1e4c3c8878d04021744025808b00ba095c03c87150e6a052c1c1838b057603c202ec73500ba030c245801f019a2334068864f05b649f408b40d18ca20c7c08b40cd8a22033456e405d80ba045a066c5110c02150c12e842a81171e4c3c6848b26b644ec21288cd01163fc41b286248117122c89d8425119a4d6c06680d10d16095c01c80410052059c1e882d70429007e0c9801f045203a403c825701161a2c343848b01d6174443c81250b3a0eb44358025037a0a0c11181e30ab623ec328816b2545049607585d10452007c074848f092a01e412b808b04021a2c343848b078209340c181250e6a090a092c369250503ae0c1812481d3007c0c982290306049424580e90d0e1a2c461808b184203aa092c1550116056400f825905c23d82074cc21046e0a0c0c9808b003e08040a580df0096055447d812905c20a541e682388117064c114801f0d16122c045812508e201b406880d3019a23ec1e382830566013403c82570536125431f92930fea1f9c3ca8374811708a4043808b00f207848d6408b8452279c1b9818f003e122c12b80df19e2012c16d81f901020a0c1c1838b11f603c405d8751043e0f34130401f8452021c128813f0212) (q (ReplayFast.packedGroup 6 0x46608c820084c30ae4100416182c2080212fcb450401097600389fa84930924100425385260802127c007152d03e607c8200827b04f4100424d8f120802125c007276d09062d9820084774dc4100423984ea080211ac007123508b60038c3884531054100422785920802112c3670401009e013820084474f3c100421f800e2eaa10bc00716150856003881a83b30764100420f91de0802102c00722f907d6003942683d73f6410041e3800e4b120f0c0070b95077e4bc820083bb317c10041db800e486a0e4cfe7040106fe003923683773f7410041ab800e116a0d3d1a90401067685e82008333001c7ed41978d7e08020c9c2a90401063e35d8200831b1b1c100418b8d4208020c4c69f04010616003869082ff001c54a417d800e27420bcc4c7040105b626c820082cf1b2c10041658d7a08020acc4db0401054e0038a9282831b3c100411d8da2080208dc6d3040103f6266820081eb138410040ef852e0802073c7ab0401039636b820081c7001c1aa40df8de608c40c340db800e46ba06bc727063103262a48b7d194a082c65a40bd854a021a037c06f11f502ae07a80ab033e168c10b40ab81ea0952044c0b1009501be141803880b70a0c47d402f800e4052015c9c701fa2772011c0d7004900560fa834701ed001e1008007002a008c01584e502b2203c21c402b800e0054155905b1b3a00ac0728dee8057005482d80070556008c01781590056021a017c0df0156001c00a905b0d0e122c345811d0556008c7aa88c30296036c02582590706023a011c01520b600541558087004600ae08e8007088a0052011c01502360f74055868701be00ac3df878f00462c14017864900da1aca017c57b01560504017807900b500ae08d8155000e0054037802b02a501be08d8155023a00540378dc70d96416c6d2406f81fe0052011c023023600541ee83d70af6209a011c11d000e008c0d083f707e646b2011c01509ca046c0aa800713d2008c08d80df0f7e050c0448015055601ba044c0470c5a0c2a037c0c907ad008e00a84e502362c1405580070a1a16f4207856d017a006c04486f50712125c0378687119a11d423880db0046230c324832a817b16f400a90df07b9022600a84e5000e02ec05e8d5680df02ac08e8007002a308424b83e10112168c07380e301de03740cb824700dd0326055811d000e0374064824702c9008e006802282cb001c08e816f01960d2411a405d867e01720a9c2ab1eb1050e3c987be823716e40038ad68157005408d80ab0401050608e8007084102ae06f804b000e00540a081db04ae1d8c1c680aa8283037c025811d000e0b3208ec141002a0f74003811c8283001c5ab80df00961cd4175813f871600c2017c0150ab6057c0174139813610d2097c245060904ae0e380f681e331a40784125837603c2077c34501dd02561a2809482430f0c078411f877203c2081c34525c503ce1a2832081d7061407840e9868a054a070c39901e103663d480f081af0d143f340d5868a4342068c34524bd033687580f081971f1407840c5a80603c2060cc9101e1027e3cb80f08127436c0784091a17e03c2047d0a301e1022e1a28ff080e706340784071868a08b2037c37901e1017e1b280f080bb0d141e9401f8ba23192003c0070d16007a015d05b0029007e043801500560f7406f804b00ba007c16583c720b6060c02f833f07ae0f740af90c501e20ccc03583830ac901ae0da839e80bf1efc02f401f802a00ac1ee83d702be174c06f805d0402416c0c1865900d61efc62e8f5f0af6007a035c06b040219640c1801520b600ac1ee83d702be035403780df0096017426090c5018a05b40e486d7116a22bc449881109c60e7c107406b802a00ac191405f84b2522202ec0df002d00ae00a8073005616e42b990fd0e6a0804043865920b64d52015c02b18a5016e288851302f60d04175833f05ba01c2015c4ed002a00ac02d905b04020054155807301e6314202dc2010556279c82d8c5502620962015c0150b9a01cc27680070d0e176c10082ab010e1cd482d86590916367c46180e500ae37c40708023801e036200fd11b0371005e1b18154800f005408d8015003e095c08f84930cee1bac492836b002e13b4003401f803e0b9c00a401f802a13b4098800784020a8c003804b04b20dcc1c686b6802b037c00f801504020fbc0aa83ed0532008c1b982590f7e03cc7dd40238046174400f801504020fbc0aa82990306021c32c802b0ec21664255810f02fa0f92015c01500960e2c1c180f10056043463480bb002a0fbc3ef402b802a0fbc14c83ed0402021c025838301e21d4426086590306008c2e8801f18a2095c1ef8493091a3d04411805a8047012c00f801504020fbc1f682990982060c04386590046017405d802b070603c412883df1e820f343ef405d871600ae1288598803f00541f682010ca60fbc260829901be012c4f3801f0056060c02dc04b02aa1b5c45588b510de420c449922914922a8499a88ef0d460a045008ab50d6e02e46ca81dc8057279c3118653040205542608287021e094436b8087116a224c9148a4915421a8c39a82ac8047001c0aa804b05421b5c45588b510de224c9148a4915420e3420e86a3093a15f42c1401f803e23fc15f401f84f2005408782be802b007c10080230056005410080df0096) (ReplayFast.packedGroup 6 0xcf4396872f1806008c0438cb5180607f49518c24804732d45be8209010d007601189430039008e01480250e5a02ec119804b00460084462813e8047008c02540298e5a005c012802908fa1cbc39880870176012c1c5860303da00b2014c47d1806171c5ec82f10175009600b872f0e5a1cc40cc8029004a144c28693fd019100a62e985cd0a3232dc653854f04162dfa012c7310e5a1c8c18a80170e5e021c0f680252422048a012c087024600b40bd828f01aa0d0c07591f711f5008e293813e803b18ac0c2400b813204b2004c183000b038c0618247018e194c0028e71004239bc0048ce908660a3408882db248e0c7c045803f1ce900260718247000a030c0638e71004239bc30c841701c635cc0108e6f006e042c6e98099015a1f8442e808505060404200815511f6145473c9087029a00a470685171ced00160718247018e07140028d9d00123324085808702ea07f40428283020235fc47d921d08d500260718247000a031c6ce80211b3619dc2198965041204041468805276a05543ec8051009e01ec6bf8d6502e2491c050831f00e2368400e840504fa097a002c0e3018619dc12380c70ca600d4004800b0a9a0374692802500aa18b44b28209000a061440188050eb2050c40087d91eaa01dc011818f00660e3c02380908017002430d80c301c6091c32980210016015404b805280ab186c32984d7025a14ec44c82f105ca0bcc6708d1d1a56049c1938b0280a7002404c8087018619dc07182470ca608240ba889919ae0a347f7882f063d00fe00e82588017016428782070dc20d34096400981c6030c1238009050200a4005907300a5002e06180e3048e00241408759005219dc05880c70016025c04c80d1007e00f4401880102060e3a01fc0c301c6091c17182f105ca015402f8def1c4a00fc10e405f821637d46e6815502f600fc8fb815080ab01540858de7024e373202ac1cb024e3892005c0e3048e030c00480290502186c063812d0a7605d40fe82e305ca0a0c0058ebb1d8604040aa400b8ca60d0c38b8327066206840e38c43188a156a004c61b0186038c12380c70ca6002404c8551025a0b8c0ba81fd05060d0c0d0800b05e60b9476083271e55002e31b863b0a9a07e414480fa8013038c12380c700121324085854c8013031c07182470cee02c406880350c36002c6f982f3047a14ec3fe8097001220ac08183df1bd6017c5d68de6801700d407180c3048e071408580a11eae0bcc11e853b0ffa0014004882b001500a63b68280801701540058e25007e00a40938f270db603cc16240d19e92042c6f640c78ca613040b28167031a031c07182470cee030c0ef80b10dc23d447a68d9b1cde03fc30d803503ce15440ea8ded10062014068880120020e3c001875907be05b40628f3c83cf1b84179872d1e9d077e071824702ce13040f341438186038c12381c505b61fac3258351230e1e3c3b6832704b503c619b8272818f10bc30c816702ca038c12381e91b42038c0b380c3048e186421781e91ae6146c0c681df0982194c0a1875901e21db46cc8da305e600f48cf87fd10060bd40bc88010fd20e3c06883a5074e031c6b241e981fe120401b91a083bf369473c803501fe4cda0a1c65307f6130421781e3027b46b4036842081f304c413940f18f2603c40d0819a81e306f40368fec818b1e4c0f181431fda02f6036812e8163004431681848123024417882f31c561db471440919cf21db4347406b948e062c557405d816209e404380f100d604c40f4829106c603e402e8405018a0a1405c813c80bb02f4078905b03d2012c058827900d604c414883b301f201743148383012103e605881ad04b902c682d806b01e202f40f4804b026203e405780b7016218a207cc06b03d20d8c025808701e202f40ef81eb01f2101406280b904ce29ac09e8a4484cf01ac07881df01f203140af81e906c6012c17a905b0aea02f41a080bb07161534250863b0e4e0f9a07cc0bd03d2012c0f582f520b6021c03580f90706076414b8a4483bf01ac09881e906c6012c17a905b010e03c405e8a4f03be2a9c133838303b20a5e2a6817505a9099e0af8131010e15d4202874d06660d041338564847f08fc06fc0df045e08c432d423f838e03da078c0f1009607a6839806a81e303c420b806b01e206c40f489dd0eb205f405e81eb13a6194c16a806d025e084631692cb037e04ea0f4c13100d5039e1db80e713b9071e5cf81bd0dfe1bcc11f40f183d2071c03580bd036206b44e08405139641cc025836301ca22ac40e90830eca2774065801d01e2271c108869d017232aa0f4c2f5036205f20e3c06b017a06c40be81d901d906d62eb8a7280d706d403540a3810e08dc02680790a92071c702833f23bd01ae1eb905b010e174c1ee815f053615ec524824f014602f4175833f0e4e29b4199806b03d23aec604837f052e0f9c060429b87ba15ec0aa80bd010e416c62e833f25a601ac761420190fa0802121c2430401001e00388308067001c0194299800e4a120a5c14b04010a5e00383f4852b001c18d429388160802148c0071539066e003819a80cf001c0334011800e0042142c00714d10a060038358836f06dc100427d800e0a1205fc007017d09e60038a4284eb001c1fc41d1800e0742139c201000e2142132c0070721098e1008007077d)))) (q (q (ReplayFast.packedGroup 6 0x26d404e821b013635a48188d82804b1b7c3a784e9009e1daa00ac009000a000c0f18017009600742e68c57070a00541c582e30ef616649088050802b0014005805d002a130417581310ae60094097806d04b10096260816d01fa05f40128152802b002c004805d003a315c1c28017002a04041f4802705d604c408c402781ca22d4434802f004e2a7a017c0e5116a21a445686650abe08040a983fd18e205cc21d401580ba0024002800301c6012c00e8f53048e00fa004c02f017604d400581650006185c00281e301c6005c1a0833d010e05d40d0800900424b2c31682150422061403182590c1619dc4a4815d0f8604c402e8043021209ac47d8fd706ad002604381750342078c00a805d02ea0684071800904ae010411b83cf060a0424040808500da2c7412c81b3035204c44948255036d010612b817502020a34087810d039a043458e827112b500be0058165032e001400181e103c6005c025801d028e00bc02e800c805f14ac17b82ed0bda00b431e400d801a0b8c2ac8771005d003602e82e305e60bdc176800d005a1904330802f821e0142006c7850f16171439b810f001a33fc043402d851e4b34193839a8047012c00181e101c6005c00e802100460e2c295402385c60bcc17b82ed095a17b431e87370356147c18392cc8017001400180e3005a008431681bf0016008c020802f0d710106071862d037e00840438175034208440e18273043e16dc02040238d520bcc752400b805a18b40df92cb001600140f180bb01c600841a0833d03e2021c82d8be30212087c25d802304e607bc770402d80ba00b201fc0351d3a019401f402d8016038c0438247050e00140f180170096014c0238055005a0e2c1c180bb00e208dc1e78081010a017c08481a501c2012404f80a920320c747d3407182da03d40ba824f023a22ac841820f02620a4202fc2370102021408483cf046e494c19e83051c5a01b407c402d81c6091c0f1816f02124a9c016826d0f8205d406285010f9e1a3202ac27902da05e40ac8a45017a2922029c00b010e00140f180170096043c134805100a60cf40f8405397c6048c1f281bf0dba056a028c08701760e2c3e983e50e6e06440064047810e001400181e30096011c05d838b006a1ae40ba813c808f002c1438017023622dc42a80e3048e000c1718047037e3eac74f8f171b7e013e30e8028808f0b8c0718087048e0a1c0028017009617f430a803f02ea08dc1e782eb02120204042833d04aa02a447d83f102622b5c1c183d9013d00fe78a8dbd1d3a00a604d853a8017001400181e301c6012c12b80bf0c2a18b4005803f00ba002401481831ea500a60238029010e0e146cf81e91e95011e04383851b3e12047a5403f8096078c001800504ae02fc30a862d00ba002c07180090306367c7ad8e73196615446f8400b81c600fc02e800907161dac2cc874f0d520e14659800b0a1500fe01a805d001100d61c5877b02de1d3c147803385da1972017c2f31d3d00a607a80fd049e054c175857302fa009620481a904b9001e1298086800b07d433a86710cee182c311800303c6038c00b81b90e6a2344002825100ba001c00c82591e3e37243528eab1f5e026c31082f30a750066146813a800f021c01081db02760ba2002c1e303ea19dc31187350372021c00180e3002e02fc1be807900ba0e146d28efb1c563d4404d81cf1ffe4e6a001c08703c6038c00b804b003a001402e8385000e0064939802f04a2091c01485951d4e37140128002805305d40d08028805f038c2c98da31eba0e0c1c5800300121f743f182751df2401c40085f701360a52014c38500ba038c128824704f200a41c580bb067a0a140f881e51b0a000c0128e5c80531d0c0318028804b1f847fb803507060e2c99681391e3500660718dcb1f7a128c7b18003071609443f08ead1fee00d49964007800a005c00e81f50e7219c439a822d1f7e0a440c58278800b078c0718017003a00140fa8623037219dc33887351982372c65f8fbf1e42023404d8eef12da206480080071d5a0df41288e4b1ec6064c9cd4007806a07ec0568d6305ea08647dc4005870a038c00b801d0032001c00287bf1f7a3d8c777825103fa3ab2002c01d000e00640148025011200bc1ee8004804b007400380190052038c7ae8251048e00bc01282ea805f012c47d83830195001e098801d003200a40a380bb002e012c2b9833d00ba0e0c0198937000e2abc01783e902022a9c0ba807c805f00fc0b68179005e0fac553403f8e9a3b8a017c2050c5a087c10881bf04b2070a003c5730b9a038c00e850d2902315c2db81490042001c2ee811f119600bc06b40338b6a1cfc3ae88c721061d941078a3c8053038c2c985950e8e09440fe8586804b104c0bd80a48033078c00e80190b9a15cc1c3800d18b2018a006c0e304a207c40f98063067a003420f401983c2078c00b801d004a15ec19f834105d607dc006801925920b743c2878b083e0f22012c1e301c60074012825103e207cc19e832711820eea012c017003a3d8c2c98c5b18b223ec3df87270e6e38e406c833d01a9008e1098310803b005c00e830f067a1cb439781350e62008c012808725a6048a012c023003a0c3c19e872d0e5e1cc4043870501b60d0409a828100ba043c2f292d3042e07bc197815d09023b72011c01d061e) (ReplayFast.packedGroup 6 0x10dc2564031800201740af800501a650640d2859f0af603a419f8689230a44fa017c00b1402006e0aa8013010e0e1411d400b8682000402e80bb06fe00c401587b70036002c500401b81c6000400d8283078e057c19f873502ee04dc004839d037a061a005ca07001627f2015c28d000900a60148b0f005600a498e8087076206540d78ba715420adc01b402b81c6000402e8029000a0a342608021005600bc9188b0f076205540d78ab515521b0c01ac08702ea094c45588b5210621a43c38537006900be2bd800100ba00141468341230a1edc389801b0d561ab437d873b06720f12015c029263d003e0008005098246143db87130d3a1aac356800e805301740178575005600a2017c00100ba16ec01e83e9082200a600080290262277407389d3076a00bc00c89cb10e221dc19e89b30cca215405d89d5010e0e1401d403d98d60002014c00100ba00a2015c3e90009000e0158002807708840014039893e000a01bc24d000500d611480028067089c001402f8446000a016cb210005009e298800280470184001401fa2f2000a00ed1f5000500660dd8002802f11bc00140138b5a000a008c16d0005001602e80050022045a002c011003a034c009806f000a007400880d3005a004e4f88013000a000c329804b1cb605545008027093e1edc4488a071162062c11240138046021a008c0050006012c00e8287010e004406989f1001a055450085ad0026090434e818b230a281a009c01101a6003400e826311f6055407189f111fa042404385cf00da0acc1e38009108a189c0098017003211dc461855b02c627d40f281688027189c31f80128023000c0438287022601a4008800d02aa00bc2d688fb0366239c055808502ea09042b1869d016a007a017c0030022044c0348087003a05544eb8a01125202ac042816d02ea159c00f855702d612f425c92a303de168c23b8edf1dca40f40d1401f800605b40cf85a305250046002811300960074041807f060605540088a0112520a2a008c00500060a0c0b6804b002201a404382870b5a090424f85630d3a223c9189185097a442c0a2806a803b000c0ca8087003a05b40ba801f000a012c72d81551f6a1edc47d80b7015e3e8a00fc01d005e188c00f402f80060014025801d1cb605540b68087032a21140d788fb067e0e7c0b4401d800a06b400e804b032a01b401781a1033608bc1188033021207fc00980190b1a168439a872f0e51004e002804b00ce406413d87b700261aac0d588fb0df60c041754033800a012c03681a1033609fc19b867b0b1a1edc00980de805f00140d6802d809600a62dd8114804f000c0b68506803b06b40ca802702aa060c00e8003010e05b401187351eb1009e0028e5b00950076002804b003a00e2011c00302da0e140ba8f52803f0e5c0dc401d80b6091463540178a92456a00ac0452591003e37d873b0ca60502005c0030b5a11bc0ee4009809a008407b400380ba002c002804b046a003c0be8009002a033c001820d2165000e005801504f2034c0a9800d04e6003c0be8003016602e4142824f02aa05fc5b6888b103a092404340158016000c142800f02fa057c006823501c600140258155283203042c8859f0b46169400b80151116420c8828291003a0a2c0418113004215ec38987b72306007c34483ff047d007603f857b06821b0200bc00b00060a14007817d02be03041d18235000a012c38480950175000e0078002802b093c0aa817f04962db40ce84c101e1003e00681b3049d002e005824f001b0014076400b8baa0742004c00f02be0602002c7590001000e19f817c8003005c025801d01c6078c0018005000218bc061825104ca19cc00484c100164b7c03c9009010e4cac00682fb06e202ec31c838b0a1e080c2cc400da656003405d838b0c820bbc2e2400da656021c0bf82e306822754006838303b21b8432085c502ea00ea006c12100e606a44ff400b80ba01e40e086e901760c340eb82fb010e0e1441489530fca05d439b8383024a02040954009800218bc0df80e300f2094406181c1000a078c00b804b029604a493981470176075c17d80870e6e1c9c0a5838507060374121805702490006002800303c2078c071800b0d3a00240068021259618b40c2867700021d3c0a5859b002a009a000c00d0c5a02fc006862d030a19dc071800b2596008400480050006078c82d802300020bcc01340019cce35ec000809b1bae04248188cf3056a3962013d05b010e1a7430f80271b2200a46b484bb04ed00a60849031199e07ec6c140278aa214ec04d8261021240c403a402381c6003482d862d030a19dc0108009000a000c74e8f151b7a008c012c61f005100563bd82ed005a1972006c00d010e0054004800b0d3a00140018017004a060c7af85991ce61efc39382f3011e0a72012c009000a000c0f0804b004a1dec1c5822b00661d3a012c00d010e00140f180bb020e07e402c833d068d003602e8009000a000c071804b048e00340128383004d0036143805d0012001400181e103c6005c025801d006a051c006402781c6091c0438003000a0024017805d0016078c00b8027017500be30f861d1d31009e0138e991b7200a47884027805e35ec733809b006e029c013402f826a00f43fe9007004e074c78e8d910e6e154419e92d31bc6042403a40278cde)) (q (ReplayFast.packedGroup 4 0x1e0008005000609ec0a780bb0f6e055400381330be5001e00080050176429c1bf82a711f500160b8800380020014014805d138200344eb80070056274c00194bb000a272c000800501ce00344eb805d000e00ac4e98b1d004e271c0778003005a00a44e081a1019a1edc13d8713058e275400e82391116194c419886f0e76007c37f85391f8e02ea003c005138e001401489c100ba039c00689d70072222c437800713ba00644e980d32106069c0e480931395001e000800501ce00344eb8039112222c40169185138e1a7400340058052003400081550016004450080090072224445888fd0af60014007918513fa1a7401140058002038c0aa800b002228040048039111621bc1318a07003227f40028021246227fc4f880b7031600d2004c00b00222804009826302aa01741e38283005627f400b8009140e062491080270f0e058419f81b480130004071805d005627f48c2827b0d3a27fc4f88b6d01de222c11c886f003e194c20d80088023055402e815f0182101c20280d304b20dcc139801102be01740bb82830ba60d040438fef0036043400a826e8037038c02e8283078e3edc6aa873501450046139837304b2055414c8fb70e6a021c0ba8fb08017002c017801b00620a645508001002205541a0808701760e140ba837f0066) (q (ReplayFast.packedGroup 2 0x21a003c00303660024202800102aa2ad404383a9070a1b0ca1f88e110aa0fc41bf83348003000c0d880010f6e0024a5d80070002000c0aa808703061c740078ec2800f038c00080030f6e001c00494bb0dfe0b8c0aa8251048e021c38e800b001f06cc1cf400b81c63ad46c38eef004a397a004c00511f5) (ReplayFast.packedGroup 1 0xd000a000c0d980070002055416081050d86055c38783af14921e1c46d88371176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34483 : (runProg 6 (evenMask 217) (s34483,get4 s34483 0) p34483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h70 h78 h84 h87 h92 h96 h118 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z996,(R (R Z5068 u14 14) u78 78),Z996,Z996⟩,⟨Z1755,Z6344,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z7144,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,Z3713,Z174,Z174⟩,⟨Z1169,(R (R Z5146 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1956,Z6582,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z7442,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z369,(R (R (R Z4128 u14 14) u78 78) u84 84),Z369,Z369⟩,⟨Z1340,(R (R Z5414 u84 84) u120 120),Z1340,Z1340⟩,⟨(R Z2098 u120 120),Z6797,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2986 124),Z7597,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4720 u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1521 32),(R Z6034 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u45 Z2306 45),(R Z6950 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3232,Z7770,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1077,Z1077⟩,⟨(R u107 Z1818 107),Z6390,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z7229,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1216 32),(R (R Z5173 u14 14) u78 78),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,Z6630,Z2020,Z2020⟩,⟨Z2796,Z7477,Z2796,Z2796⟩⟩,⟨⟨Z429,(R (R Z4164 u14 14) u78 78),Z429,Z429⟩,⟨(R Z1383 u28 28),(R (R Z5582 u87 87) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2200,Z6821,Z2200,Z2200⟩,⟨(R u107 Z3045 107),Z7632,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4763 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1572,(R Z6090 u70 70),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R Z6979 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,Z7798,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,(R (R (R Z5106 u14 14) u78 78) u87 87),Z1109,Z1109⟩,⟨Z1863,Z6446,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z7281,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,⟨Z1276,(R Z5223 u87 87),Z1276,Z1276⟩,⟨Z2049,Z6712,Z2049,Z2049⟩,⟨Z2848,Z7510,Z2848,Z2848⟩⟩,⟨⟨Z495,(R (R Z4300 u84 84) u120 120),Z495,Z495⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5828 u120 120),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2227 107),Z6853,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3115 45),Z7662,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4904 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,Z6186,Z1589,Z1589⟩,⟨(R u109 Z2363 109),(R Z7025 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1153,(R (R Z5125 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1884,Z6498,Z1884,Z1884⟩,⟨(R Z2652 u60 60),Z7411,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨Z1306,(R Z5309 u120 120),Z1306,Z1306⟩,⟨Z2066,Z6752,Z2066,Z2066⟩,⟨(R u113 Z2934 113),Z7554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4600,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1498,Z5974,Z1498,Z1498⟩,⟨(R u43 Z2246 43),Z6882,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3181,Z7686,Z3181,Z3181⟩⟩,⟨⟨(R Z933 u84 84),(R Z4943 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u32 Z1629 32),Z6298,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2484 u80 80),Z7101,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1005,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1770,Z6354,Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z7171,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3756,Z185,Z185⟩,⟨Z1202,(R (R Z5159 u14 14) u78 78),Z1202,Z1202⟩,⟨(R Z1967 u54 54),Z6596,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 Z2777 118),Z7455,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z385,(R (R (R Z4136 u14 14) u78 78) u87 87),Z385,Z385⟩,⟨(R u92 Z1345 92),Z5508,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6803,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2991,Z7602,Z2991,Z2991⟩⟩,⟨⟨(R u109 Z657 109),Z4746,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1530 32),(R Z6050 u70 70),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2313 109),(R Z6959 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,Z7776,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),(R (R Z5091 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1830 107),Z6404,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z7236,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3825,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1220,(R (R Z5178 u14 14) u78 78),Z1220,Z1220⟩,⟨Z2026,Z6654,Z2026,Z2026⟩,⟨Z2810,Z7482,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4170 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1389 92),Z5626,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,Z6826,Z2204,Z2204⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7638,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4779,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 Z1576 32),Z6110,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,(R Z7001 u70 70),Z2329,Z2329⟩,⟨Z3272,Z7817,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R (R (R Z5110 u14 14) u78 78) u87 87),Z1126,Z1126⟩,⟨Z1869,Z6460,Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z7291,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z325,Z3874,Z325,Z325⟩,⟨Z1283,(R (R Z5231 u87 87) u120 120),Z1283,Z1283⟩,⟨Z2053,(R Z6719 u70 70),Z2053,Z2053⟩,⟨Z2858,Z7521,Z2858,Z2858⟩⟩,⟨⟨Z505,(R Z4392 u87 87),Z505,Z505⟩,⟨Z1468,(R Z5848 u120 120),Z1468,Z1468⟩,⟨(R u107 Z2232 107),Z6857,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3139 109),Z7667,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z883,(R (R Z4908 u14 14) u78 78),Z883,Z883⟩,⟨Z1610,Z6200,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7035 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3322⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,⟨Z1157,(R (R Z5130 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1888,Z6510,Z1888,Z1888⟩,⟨(R u124 Z2668 124),Z7422,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z357,(R (R Z4052 u14 14) u78 78),Z357,Z357⟩,⟨Z1314,(R (R Z5335 u84 84) u87 87),Z1314,Z1314⟩,⟨Z2072,Z6781,Z2072,Z2072⟩,⟨Z2965,Z7559,Z2965,Z2965⟩⟩,⟨⟨(R u107 Z556 107),Z4644,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1506,Z5984,Z1506,Z1506⟩,⟨(R u107 Z2269 107),(R Z6896 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u118 Z3189 118),Z7700,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z958,(R (R Z4975 u87 87) u120 120),Z958,Z958⟩,⟨(R u32 (R u16 Z1639 16) 32),Z6306,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u49 Z2491 49),Z7109,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1042,Z1042⟩,⟨Z1778,Z6366,Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z7193,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3761,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1207,(R (R Z5164 u14 14) u78 78),Z1207,Z1207⟩,⟨(R u118 Z1981 118),Z6604,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R (R u118 Z2781 118) u120 120),Z7460,(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4144 u14 14) u78 78),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u92 Z1349 92),(R (R Z5538 u87 87) u120 120),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6810,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7613,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4754 u14 14) u78 78) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1550,(R Z6058 u70 70),Z1550,Z1550⟩,⟨(R u109 Z2317 109),(R Z6966 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3244,Z7784,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,(R (R Z5096 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1850,Z6418,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z7246,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z5183 u14 14) u78 78) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2035,Z6678,Z2035,Z2035⟩,⟨(R (R Z2835 u87 87) u120 120),Z7492,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z469,(R (R (R Z4176 u14 14) u78 78) u120 120),Z469,Z469⟩,⟨(R u92 Z1394 92),(R Z5749 u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2213 43),Z6833,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7653,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z4821 u87 87),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 Z1580 32),Z6136,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 Z2334 45),(R Z7006 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u32 Z3279 32),Z7834,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u118 Z1134 118),(R (R Z5115 u14 14) u78 78),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1875,Z6474,Z1875,Z1875⟩,⟨Z2626,Z7400,Z2626,Z2626⟩⟩,⟨⟨Z333,Z3878,Z333,Z333⟩,⟨Z1290,Z5257,Z1290,Z1290⟩,⟨Z2057,(R Z6730 u70 70),Z2057,Z2057⟩,⟨(R Z2862 u54 54),Z7534,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z509,(R Z4416 u87 87),Z509,Z509⟩,⟨Z1477,(R Z5864 u120 120),Z1477,Z1477⟩,⟨(R u107 Z2236 107),Z6863,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3147 109),Z7672,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z906,(R (R Z4913 u14 14) u78 78),Z906,Z906⟩,⟨(R (R Z1619 u87 87) u96 96),Z6210,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7069,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3337⟩⟩,⟨⟨⟨Z161,Z3682,Z161,Z161⟩,⟨Z1161,(R (R Z5136 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u109 Z1918 109),Z6528,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7428,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u16 Z361 16),Z4092,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1324,(R (R Z5386 u84 84) u120 120),Z1324,Z1324⟩,⟨Z2080,Z6787,Z2080,Z2080⟩,⟨(R Z2972 u60 60),Z7569,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z565,Z4692,Z565,Z565⟩,⟨Z1513,Z6006,Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R Z6933 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u118 Z3199 118),Z7710,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5059 u14 14) u78 78) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u32 (R Z1647 u28 28) 32),Z6318,(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u49 Z2499 49),Z7113,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1065,Z1065⟩,⟨Z1782,Z6374,Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z7201,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1211,(R (R (R Z5168 u14 14) u78 78) u120 120),Z1211,Z1211⟩,⟨Z1996,Z6620,Z1996,Z1996⟩,⟨(R u118 Z2785 118),Z7469,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4156 u14 14) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1360,(R Z5572 u87 87),Z1360,Z1360⟩,⟨Z2176,Z6815,Z2176,Z2176⟩,⟨(R u107 Z3037 107),Z7622,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z762,(R (R Z4759 u14 14) u78 78),Z762,Z762⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6072 u70 70),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2321 109),(R Z6974 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,Z7790,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1101,(R (R Z5101 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1859,Z6430,Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z7263,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3845,Z300,Z300⟩,⟨Z1254,(R (R (R Z5189 u14 14) u78 78) u120 120),Z1254,Z1254⟩,⟨Z2044,Z6702,Z2044,Z2044⟩,⟨(R Z2839 u87 87),Z7504,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4188 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1412,(R Z5798 u120 120),Z1412,Z1412⟩,⟨(R u43 Z2223 43),Z6848,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7658,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4896,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1584,Z6168,Z1584,Z1584⟩,⟨(R u109 Z2357 109),(R Z7017 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3293,Z7842,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,(R (R Z5120 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1879,Z6486,Z1879,Z1879⟩,⟨Z2647,Z7406,Z2647,Z2647⟩⟩,⟨⟨(R Z349 u87 87),Z3882,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1301,(R Z5288 u120 120),Z1301,Z1301⟩,⟨Z2061,Z6739,Z2061,Z2061⟩,⟨Z2893,Z7541,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z528 43),Z4512,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1494,(R Z5954 u70 70),Z1494,Z1494⟩,⟨(R u107 Z2240 107),Z6873,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3158,Z7677,Z3158,Z3158⟩⟩,⟨⟨Z927,(R (R (R Z4917 u14 14) u78 78) u120 120),Z927,Z927⟩,⟨(R (R Z1623 u87 87) u96 96),Z6230,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2456,Z7086,Z2456,Z2456⟩,Z3357⟩⟩,⟨⟨⟨Z165,Z3696,Z165,Z165⟩,⟨Z1165,(R (R Z5141 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u109 Z1931 109),Z6572,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z7433,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z365,Z4116,Z365,Z365⟩,⟨(R u92 Z1334 92),(R (R Z5404 u84 84) u120 120),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2088,Z6792,Z2088,Z2088⟩,⟨Z2978,Z7576,Z2978,Z2978⟩⟩,⟨⟨(R u92 Z599 92),Z4704,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1517,Z6018,Z1517,Z1517⟩,⟨(R u107 Z2277 107),(R Z6940 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u118 Z3204 118),Z7726,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z990,(R (R Z5064 u14 14) u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6330,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z7137,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z999,(R (R (R Z5069 u14 14) u78 78) u120 120),Z999,Z999⟩,⟨Z1756,Z6346,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z7149,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨Z1172,(R (R Z5147 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1961,Z6590,Z1961,Z1961⟩,⟨(R u118 Z2768 118),Z7443,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4130 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1342,(R Z5418 u87 87),Z1342,Z1342⟩,⟨(R Z2099 u120 120),Z6798,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z2987 124),Z7598,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R u32 Z1523 32),(R Z6042 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u45 Z2309 45),(R Z6954 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3234,Z7773,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1078,(R (R (R Z5088 u14 14) u78 78) u87 87),Z1078,Z1078⟩,⟨(R u107 Z1819 107),Z6394,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7230,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1217,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1217,Z1217⟩,⟨Z2021,Z6634,Z2021,Z2021⟩,⟨Z2797,Z7478,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4166 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1385 u28 28),(R (R Z5583 u87 87) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,Z6822,Z2201,Z2201⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7634,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1573 32),(R Z6094 u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2326 109),(R Z6980 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3264,Z7803,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R (R (R Z5107 u14 14) u78 78) u87 87),Z1112,Z1112⟩,⟨Z1864,Z6450,Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z7282,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z321,Z3866,Z321,Z321⟩,⟨Z1278,(R Z5224 u87 87),Z1278,Z1278⟩,⟨Z2050,(R Z6713 u70 70),Z2050,Z2050⟩,⟨Z2849,Z7511,Z2849,Z2849⟩⟩,⟨⟨Z499,(R Z4312 u84 84),Z499,Z499⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5834 u120 120),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u107 Z2228 107),Z6854,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3121 45),Z7664,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,Z6188,Z1590,Z1590⟩,⟨(R Z2381 u78 78),(R Z7026 u70 70),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z5126 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1885,Z6500,Z1885,Z1885⟩,⟨(R Z2653 u60 60),Z7414,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z354,(R (R Z3978 u14 14) u78 78),Z354,Z354⟩,⟨Z1307,(R (R Z5327 u84 84) u87 87),Z1307,Z1307⟩,⟨Z2067,Z6758,Z2067,Z2067⟩,⟨(R u113 Z2937 113),Z7555,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4616,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1499,Z5976,Z1499,Z1499⟩,⟨(R u43 Z2247 43),Z6883,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3182 u54 54),Z7687,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z934,(R Z4952 u87 87),Z934,Z934⟩,⟨(R u32 (R u16 Z1633 16) 32),Z6300,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R Z2485 u80 80),Z7102,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R (R (R (R Z5074 u14 14) u78 78) u84 84) u87 87),Z1008,Z1008⟩,⟨Z1771,Z6356,Z1771,Z1771⟩,⟨(R u113 Z2517 113),Z7188,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3758,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u32 Z1203 32),(R (R Z5160 u14 14) u78 78),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1969 u54 54),Z6598,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 Z2778 118),Z7456,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z386,(R (R Z4138 u14 14) u78 78),Z386,Z386⟩,⟨(R u92 Z1346 92),(R Z5521 u87 87),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6805,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2997,Z7604,Z2997,Z2997⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4751 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1532 32),(R Z6052 u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2314 109),(R Z6962 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3239,Z7777,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z35,Z35⟩,⟨Z1093,(R (R Z5093 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1833,Z6406,Z1833,Z1833⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7237,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z257,Z3826,Z257,Z257⟩,⟨(R u32 Z1221 32),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,Z6662,Z2028,Z2028⟩,⟨Z2827,Z7487,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4171 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1390 92),(R Z5643 u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,Z6827,Z2205,Z2205⟩,⟨(R u124 Z3089 124),Z7641,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4795 u84 84) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 Z1577 32),Z6118,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u45 Z2330 45),(R Z7002 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u32 Z3273 32),Z7820,(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3614,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u118 Z1128 118),(R (R (R (R Z5111 u14 14) u78 78) u87 87) u120 120),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1870,Z6464,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z7292,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨Z1284,(R Z5233 u87 87),Z1284,Z1284⟩,⟨Z2054,(R Z6722 u70 70),Z2054,Z2054⟩,⟨Z2859,Z7531,Z2859,Z2859⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4406 u87 87) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1471,(R Z5849 u120 120),Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z6858,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3141 109),Z7668,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z894,(R (R Z4909 u14 14) u78 78),Z894,Z894⟩,⟨Z1611,Z6202,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7036 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3323⟩⟩,⟨⟨⟨Z151,Z3671,Z151,Z151⟩,⟨Z1158,(R (R Z5131 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1889,Z6514,Z1889,Z1889⟩,⟨(R (R Z2677 u84 84) u120 120),Z7425,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4068 u87 87),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1315,(R (R (R Z5336 u84 84) u87 87) u120 120),Z1315,Z1315⟩,⟨Z2076,Z6782,Z2076,Z2076⟩,⟨(R Z2968 u60 60),Z7560,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u107 Z557 107),Z4648,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1507,Z5994,Z1507,Z1507⟩,⟨(R u107 Z2270 107),(R Z6900 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u118 Z3193 118),Z7702,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z959,Z5023,Z959,Z959⟩,⟨(R u32 Z1640 32),Z6308,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u49 Z2492 49),Z7110,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1044,Z1044⟩,⟨Z1779,Z6368,Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z7196,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3762,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1208,(R (R Z5165 u14 14) u78 78),Z1208,Z1208⟩,⟨(R u118 Z1983 118),Z6606,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R (R u118 Z2782 118) u120 120),Z7463,(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4146 u14 14) u78 78),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1352,(R Z5541 u87 87),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6811,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7617,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4755 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1552,(R Z6066 u70 70),Z1552,Z1552⟩,⟨(R u109 Z2318 109),(R Z6968 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3246,Z7786,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1097,(R (R Z5097 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1853,Z6420,Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z7247,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3830,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z5185 u14 14) u78 78),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2038,Z6682,Z2038,Z2038⟩,⟨(R (R Z2836 u87 87) u120 120),Z7496,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z475,(R (R Z4182 u14 14) u78 78),Z475,Z475⟩,⟨(R u92 Z1395 92),Z5789,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2214 43),Z6834,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3095 124),Z7654,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (R Z4822 u87 87) u120 120),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 Z1581 32),Z6138,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u45 Z2335 45),(R Z7008 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u32 Z3280 32),Z7835,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u118 Z1136 118),(R (R Z5116 u14 14) u78 78),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1876,Z6476,Z1876,Z1876⟩,⟨Z2628,Z7402,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3879,Z335,Z335⟩,⟨Z1293,(R Z5264 u120 120),Z1293,Z1293⟩,⟨Z2058,Z6733,Z2058,Z2058⟩,⟨(R Z2864 u54 54),Z7536,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4420 u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1489,(R Z5865 u120 120),Z1489,Z1489⟩,⟨(R u107 Z2237 107),Z6869,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3150 109),Z7673,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z907,(R (R Z4914 u14 14) u78 78),Z907,Z907⟩,⟨(R (R Z1620 u87 87) u96 96),Z6214,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7070,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3351⟩⟩,⟨⟨⟨Z162,Z3684,Z162,Z162⟩,⟨Z1162,(R (R Z5137 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u109 Z1924 109),Z6530,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7429,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u16 Z362 16),Z4100,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1325,(R (R Z5393 u84 84) u120 120),Z1325,Z1325⟩,⟨Z2082,Z6788,Z2082,Z2082⟩,⟨(R u124 Z2973 124),Z7570,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4694 u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1514,Z6008,Z1514,Z1514⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6934 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3200,Z7711,Z3200,Z3200⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5060 u14 14) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6320,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z7116,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1067,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1067,Z1067⟩,⟨Z1784,Z6378,Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z7206,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3769,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1212 32),(R (R Z5170 u14 14) u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2006,Z6622,Z2006,Z2006⟩,⟨(R (R u118 Z2786 118) u120 120),Z7473,(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z4158 u14 14) u78 78),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1371,(R (R Z5577 u87 87) u120 120),Z1371,Z1371⟩,⟨Z2177,Z6817,Z2177,Z2177⟩,⟨(R u107 Z3041 107),Z7625,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z764,(R (R Z4760 u14 14) u78 78),Z764,Z764⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z6074 u70 70),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2322 109),(R Z6975 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z7795,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R (R (R Z5102 u14 14) u78 78) u87 87),Z1103,Z1103⟩,⟨Z1860,Z6438,Z1860,Z1860⟩,⟨(R u49 Z2579 49),Z7264,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z310,Z3847,Z310,Z310⟩,⟨Z1255,(R (R Z5192 u14 14) u78 78),Z1255,Z1255⟩,⟨Z2046,Z6706,Z2046,Z2046⟩,⟨Z2845,Z7506,Z2845,Z2845⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4259 u84 84) u87 87),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u92 Z1442 92),(R Z5812 u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2224 43),Z6849,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3099 124),Z7659,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4897,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1585,Z6174,Z1585,Z1585⟩,⟨(R u109 Z2358 109),(R Z7021 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3296 124),Z7847,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1150,(R (R Z5121 u14 14) u78 78),Z1150,Z1150⟩,⟨Z1880,Z6488,Z1880,Z1880⟩,⟨(R Z2649 u60 60),Z7408,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z350 u87 87),Z3883,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1302,(R Z5303 u120 120),Z1302,Z1302⟩,⟨Z2063,Z6742,Z2063,Z2063⟩,⟨(R u49 Z2902 49),Z7545,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4524,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1495,Z5962,Z1495,Z1495⟩,⟨(R u107 Z2241 107),Z6875,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3171,Z7679,Z3171,Z3171⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4919 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1624 u87 87),Z6232,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2478,Z7087,Z2478,Z2478⟩,Z3359⟩⟩,⟨⟨⟨Z166,Z3707,Z166,Z166⟩,⟨Z1166,(R (R Z5142 u14 14) u78 78),Z1166,Z1166⟩,⟨(R u109 Z1936 109),Z6574,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),Z7435,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z4120,Z366,Z366⟩,⟨(R u92 Z1335 92),(R (R Z5408 u84 84) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2090,Z6793,Z2090,Z2090⟩,⟨(R u124 Z2983 124),Z7577,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u92 Z605 92),Z4708,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1518,Z6022,Z1518,Z1518⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6941 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3207,Z7731,Z3207,Z3207⟩⟩,⟨⟨Z992,(R (R Z5065 u14 14) u78 78),Z992,Z992⟩,⟨Z1731,Z6332,Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z7139,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,(R (R Z5071 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1768,Z6348,Z1768,Z1768⟩,⟨(R u113 Z2514 113),Z7152,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3722,Z180,Z180⟩,⟨Z1173,(R (R Z5157 u14 14) u78 78),Z1173,Z1173⟩,⟨(R Z1964 u54 54),Z6592,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 Z2769 118),Z7453,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4132 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1343,(R Z5484 u120 120),Z1343,Z1343⟩,⟨(R Z2100 u120 120),Z6800,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z2988 124),Z7599,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4733 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1526,(R Z6044 u70 70),Z1526,Z1526⟩,⟨(R u45 Z2310 45),(R Z6957 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3235,Z7774,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1089 u87 87),(R (R Z5089 u14 14) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1827 107),Z6398,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z7232,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3818,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1218 32),(R (R Z5176 u14 14) u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,Z6650,Z2022,Z2022⟩,⟨Z2807,Z7480,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4168 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1387 92),(R Z5586 u87 87),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2202,Z6823,Z2202,Z2202⟩,⟨(R u124 Z3083 124),Z7635,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4766 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1574 32),(R Z6098 u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u109 Z2327 109),(R Z6981 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3266,Z7807,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3601,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,(R (R (R Z5108 u14 14) u78 78) u87 87),Z1122,Z1122⟩,⟨Z1866,Z6452,Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z7285,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z323,Z3868,Z323,Z323⟩,⟨Z1279,(R Z5228 u87 87),Z1279,Z1279⟩,⟨Z2051,(R Z6717 u70 70),Z2051,Z2051⟩,⟨Z2850,Z7513,Z2850,Z2850⟩⟩,⟨⟨Z500,(R Z4314 u87 87),Z500,Z500⟩,⟨Z1466,(R Z5843 u120 120),Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z6855,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3134 109),Z7665,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4906 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,Z6190,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7029 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3653,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R (R Z5127 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1886,Z6504,Z1886,Z1886⟩,⟨(R Z2654 u60 60),Z7417,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z3980 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1312,(R (R Z5328 u84 84) u87 87),Z1312,Z1312⟩,⟨Z2068,Z6779,Z2068,Z2068⟩,⟨Z2942,Z7556,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),Z4630,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,Z5978,Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R Z6889 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3184 u54 54),Z7697,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z941,(R Z4962 u120 120),Z941,Z941⟩,⟨(R u32 Z1634 32),Z6302,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2486 u80 80),Z7104,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1011 u28 28),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1772,Z6358,Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z7190,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z3759,Z189,Z189⟩,⟨Z1205,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1205,Z1205⟩,⟨(R u118 Z1972 118),Z6600,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2779 118),Z7458,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z389,(R (R Z4140 u14 14) u78 78),Z389,Z389⟩,⟨(R u92 Z1347 92),(R Z5530 u87 87),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6806,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z7611,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u32 Z1534 32),(R Z6054 u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2315 109),(R Z6963 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3241,Z7781,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1094 u87 87),(R (R Z5094 u14 14) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1837,Z6414,Z1837,Z1837⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7239,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z268 u14 14),Z3827,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1224,(R (R Z5181 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2029,Z6670,Z2029,Z2029⟩,⟨Z2830,Z7488,Z2830,Z2830⟩⟩,⟨⟨Z455,(R (R Z4172 u14 14) u78 78),Z455,Z455⟩,⟨(R u92 Z1391 92),Z5662,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2206,Z6828,Z2206,Z2206⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7642,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4806,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 Z1578 32),Z6124,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 Z2331 45),(R Z7003 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u32 Z3274 32),Z7825,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u118 Z1130 118),(R (R (R Z5113 u14 14) u78 78) u87 87),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1873,Z6466,Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z7398,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z3876,Z330,Z330⟩,⟨Z1286,(R Z5234 u87 87),Z1286,Z1286⟩,⟨Z2055,(R Z6725 u70 70),Z2055,Z2055⟩,⟨Z2860,Z7532,Z2860,Z2860⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4408 u87 87) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1472,Z5856,Z1472,Z1472⟩,⟨(R u107 Z2234 107),Z6860,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3143 109),Z7670,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z904,(R (R Z4910 u14 14) u78 78),Z904,Z904⟩,⟨Z1614,Z6204,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7041,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3325⟩⟩,⟨⟨⟨Z158,Z3672,Z158,Z158⟩,⟨Z1159,(R (R Z5133 u14 14) u78 78),Z1159,Z1159⟩,⟨Z1890,Z6522,Z1890,Z1890⟩,⟨Z2681,Z7426,Z2681,Z2681⟩⟩,⟨⟨Z359,Z4076,Z359,Z359⟩,⟨Z1316,(R (R Z5339 u84 84) u87 87),Z1316,Z1316⟩,⟨Z2077,Z6784,Z2077,Z2077⟩,⟨(R Z2970 u60 60),Z7565,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u107 Z558 107),Z4674,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1509,Z6000,Z1509,Z1509⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6911 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u118 Z3195 118),Z7703,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z960,(R (R (R Z5057 u14 14) u78 78) u84 84),Z960,Z960⟩,⟨(R u32 (R u16 Z1641 16) 32),Z6314,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u49 Z2493 49),Z7111,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,(R (R (R Z5080 u14 14) u78 78) u84 84),Z1063,Z1063⟩,⟨Z1780,Z6370,Z1780,Z1780⟩,⟨Z2522,Z7197,Z2522,Z2522⟩⟩,⟨⟨(R Z193 u84 84),Z3763,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u32 Z1209 32),(R (R Z5166 u14 14) u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1986 118),Z6610,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R (R u118 Z2783 118) u120 120),Z7466,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4148 u14 14) u78 78),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1353,(R Z5567 u87 87),Z1353,Z1353⟩,⟨Z2155,Z6812,Z2155,Z2155⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7618,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z724,(R (R Z4756 u14 14) u78 78),Z724,Z724⟩,⟨Z1554,(R Z6068 u70 70),Z1554,Z1554⟩,⟨(R u109 Z2319 109),(R Z6970 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3252,Z7788,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1098,Z1098⟩,⟨Z1856,Z6422,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z7259,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3831,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R Z5186 u14 14) u78 78),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2041,Z6686,Z2041,Z2041⟩,⟨(R (R Z2837 u87 87) u120 120),Z7500,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4184 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1397,Z5791,Z1397,Z1397⟩,⟨(R u43 Z2216 43),Z6837,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7655,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z4824 u87 87),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1582 32),Z6140,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2337 45),(R Z7015 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u32 Z3284 32),Z7836,(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 Z1139 118),(R (R Z5118 u14 14) u78 78),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1877,Z6482,Z1877,Z1877⟩,⟨Z2640,Z7403,Z2640,Z2640⟩⟩,⟨⟨Z341,Z3880,Z341,Z341⟩,⟨Z1296,Z5267,Z1296,Z1296⟩,⟨Z2059,Z6734,Z2059,Z2059⟩,⟨Z2865,Z7537,Z2865,Z2865⟩⟩,⟨⟨(R Z511 u78 78),Z4484,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1490,Z5868,Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z6871,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3151 109),Z7675,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z908,(R (R Z4915 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1621 u96 96),Z6222,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2435,Z7073,Z2435,Z2435⟩,Z3352⟩⟩,⟨⟨⟨Z163,Z3686,Z163,Z163⟩,⟨Z1163,(R (R Z5139 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u109 Z1925 109),Z6532,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7431,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z363,Z4104,Z363,Z363⟩,⟨Z1326,(R (R Z5399 u84 84) u120 120),Z1326,Z1326⟩,⟨Z2084,Z6790,Z2084,Z2084⟩,⟨(R u124 Z2975 124),Z7571,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4696 u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1515,Z6010,Z1515,Z1515⟩,⟨(R u107 Z2275 107),(R Z6937 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u118 Z3201 118),Z7721,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5061 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6322,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z7117,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1068,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z1068,Z1068⟩,⟨(R u43 Z1789 43),Z6382,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z7209,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1214,(R (R Z5171 u14 14) u78 78),Z1214,Z1214⟩,⟨Z2017,Z6624,Z2017,Z2017⟩,⟨Z2787,Z7474,Z2787,Z2787⟩⟩,⟨⟨Z406,(R (R Z4160 u14 14) u78 78),Z406,Z406⟩,⟨(R Z1381 u28 28),(R Z5579 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2178,Z6818,Z2178,Z2178⟩,⟨(R u107 Z3042 107),Z7626,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z767,(R (R Z4761 u14 14) u78 78),Z767,Z767⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z6078 u70 70),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2323 109),(R Z6976 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z7796,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R (R (R Z5103 u14 14) u78 78) u87 87),Z1106,Z1106⟩,⟨Z1861,Z6440,Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z7271,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z316,Z3848,Z316,Z316⟩,⟨Z1266,(R (R Z5194 u84 84) u87 87),Z1266,Z1266⟩,⟨Z2047,Z6708,Z2047,Z2047⟩,⟨Z2846,Z7507,Z2846,Z2846⟩⟩,⟨⟨Z488,(R Z4272 u84 84),Z488,Z488⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5818,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2225 43),Z6850,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3105,Z7660,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4899 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1587,Z6178,Z1587,Z1587⟩,⟨(R u109 Z2360 109),(R Z7022 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3302 124),Z7848,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R (R Z5122 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1881,Z6490,Z1881,Z1881⟩,⟨(R Z2650 u60 60),Z7409,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z351 u87 87),Z3884,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1304,Z5305,Z1304,Z1304⟩,⟨Z2064,Z6743,Z2064,Z2064⟩,⟨(R u113 Z2921 113),Z7551,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4536,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1496,Z5970,Z1496,Z1496⟩,⟨(R u43 Z2243 43),Z6876,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3179 u54 54),Z7680,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4920 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u32 Z1627 32),Z6294,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2482,Z7090,Z2482,Z2482⟩,Z3372⟩⟩,⟨⟨⟨Z167,Z3708,Z167,Z167⟩,⟨Z1167,(R (R Z5143 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1939,Z6578,Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z7436,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4122 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u92 Z1336 92),(R Z5410 u84 84),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2093,Z6794,Z2093,Z2093⟩,⟨(R u124 Z2984 124),Z7579,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4714 u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1519,Z6026,Z1519,Z1519⟩,⟨(R u45 Z2299 45),(R Z6945 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z7732,Z3211,Z3211⟩⟩,⟨⟨Z993,(R (R Z5066 u14 14) u78 78),Z993,Z993⟩,⟨Z1742,Z6338,Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z7140,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,(R (R Z5072 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1769,Z6350,Z1769,Z1769⟩,⟨(R u113 Z2515 113),Z7158,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3733,Z182,Z182⟩,⟨Z1201,(R (R Z5158 u14 14) u78 78),Z1201,Z1201⟩,⟨(R Z1966 u54 54),Z6594,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u118 Z2770 118),Z7454,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z372,(R (R (R Z4134 u14 14) u78 78) u87 87),Z372,Z372⟩,⟨(R u92 Z1344 92),(R Z5505 u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2101 u120 120),Z6801,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2989,Z7600,Z2989,Z2989⟩⟩,⟨⟨(R u45 Z637 45),Z4734,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1528,(R Z6046 u70 70),Z1528,Z1528⟩,⟨(R u45 Z2312 45),(R Z6958 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3236,Z7775,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1090 u87 87),(R (R Z5090 u14 14) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1828 107),Z6402,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z7233,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1219 32),(R (R Z5177 u14 14) u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6652,Z2025,Z2025⟩,⟨Z2809,Z7481,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4169 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1388 92),Z5587,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,Z6824,Z2203,Z2203⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7637,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z776,(R (R Z4767 u14 14) u78 78),Z776,Z776⟩,⟨(R u32 Z1575 32),Z6102,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2328 109),(R Z6991 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u32 Z3268 32),Z7816,(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u118 Z1125 118),(R (R (R Z5109 u14 14) u78 78) u87 87),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1867,Z6458,Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z7286,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z324,Z3873,Z324,Z324⟩,⟨Z1281,(R Z5230 u87 87),Z1281,Z1281⟩,⟨Z2052,(R Z6718 u70 70),Z2052,Z2052⟩,⟨Z2857,Z7517,Z2857,Z2857⟩⟩,⟨⟨Z501,(R Z4376 u87 87),Z501,Z501⟩,⟨Z1467,Z5846,Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z6856,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3137 109),Z7666,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4907 u14 14) u78 78) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1592,Z6198,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7030 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3321⟩⟩,⟨⟨⟨Z139,Z3654,Z139,Z139⟩,⟨Z1156,(R (R Z5129 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1887,Z6506,Z1887,Z1887⟩,⟨(R u124 Z2662 124),Z7418,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z356,(R (R Z4050 u14 14) u78 78),Z356,Z356⟩,⟨Z1313,(R (R Z5333 u84 84) u87 87),Z1313,Z1313⟩,⟨Z2069,Z6780,Z2069,Z2069⟩,⟨Z2946,Z7558,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),(R Z4636 u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1504,Z5982,Z1504,Z1504⟩,⟨(R u43 Z2251 43),(R Z6892 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u118 Z3186 118),Z7699,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z957,(R Z4968 u87 87),Z957,Z957⟩,⟨(R u32 (R u16 Z1635 16) 32),Z6304,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u49 Z2490 49),Z7107,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1012,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1012,Z1012⟩,⟨Z1774,Z6360,Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z7191,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3760,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u32 Z1206 32),(R (R Z5163 u14 14) u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1975 118),Z6602,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 Z2780 118),Z7459,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z398,(R (R Z4142 u14 14) u78 78),Z398,Z398⟩,⟨(R u92 Z1348 92),(R Z5531 u87 87),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6809,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3018 43),Z7612,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4753 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1544 u14 14),(R Z6056 u70 70),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2316 109),(R Z6965 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3242,Z7782,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z5095 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1849,Z6416,Z1849,Z1849⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7242,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z269 u14 14),Z3828,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R Z5182 u14 14) u78 78),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2032,Z6672,Z2032,Z2032⟩,⟨(R Z2834 u120 120),Z7489,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z459,(R (R (R Z4174 u14 14) u78 78) u120 120),Z459,Z459⟩,⟨(R u92 Z1392 92),Z5746,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2212 43),Z6830,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7652,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4808,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 Z1579 32),Z6134,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 Z2332 45),(R Z7004 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3278,Z7831,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,(R (R (R Z5114 u14 14) u78 78) u87 87),Z1132,Z1132⟩,⟨Z1874,Z6470,Z1874,Z1874⟩,⟨(R u113 Z2617 113),Z7399,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3877,Z331,Z331⟩,⟨Z1287,Z5247,Z1287,Z1287⟩,⟨Z2056,(R Z6726 u70 70),Z2056,Z2056⟩,⟨(R Z2861 u54 54),Z7533,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4414 u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1473,(R Z5859 u120 120),Z1473,Z1473⟩,⟨(R u107 Z2235 107),Z6862,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3145 109),Z7671,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z905,(R (R Z4912 u14 14) u78 78),Z905,Z905⟩,⟨Z1617,Z6206,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7068,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3326⟩⟩,⟨⟨⟨Z160,Z3680,Z160,Z160⟩,⟨Z1160,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1160,Z1160⟩,⟨(R u45 Z1892 45),Z6526,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z7427,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z4080,Z360,Z360⟩,⟨Z1317,(R Z5384 u84 84),Z1317,Z1317⟩,⟨Z2079,Z6785,Z2079,Z2079⟩,⟨Z2971,Z7566,Z2971,Z2971⟩⟩,⟨⟨Z559,(R Z4680 u120 120),Z559,Z559⟩,⟨Z1510,Z6002,Z1510,Z1510⟩,⟨(R u107 Z2272 107),(R Z6932 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u118 Z3198 118),Z7704,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5058 u14 14) u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u32 (R u16 Z1645 16) 32),Z6316,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u49 Z2495 49),Z7112,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1064,Z1064⟩,⟨Z1781,Z6372,Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z7200,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3764,Z194,Z194⟩,⟨(R u32 Z1210 32),(R (R Z5167 u14 14) u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1991 u70 70),Z6612,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R u118 Z2784 118) u120 120),Z7467,(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4154 u14 14) u78 78),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1358,(R Z5570 u87 87),Z1358,Z1358⟩,⟨Z2175,Z6813,Z2175,Z2175⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7620,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4757 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1563,(R Z6070 u70 70),Z1563,Z1563⟩,⟨(R u109 Z2320 109),(R Z6973 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3255,Z7789,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1100,(R (R Z5100 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1858,Z6426,Z1858,Z1858⟩,⟨Z2575,Z7260,Z2575,Z2575⟩⟩,⟨⟨(R Z273 u14 14),Z3832,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z5188 u14 14) u78 78) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2043,Z6688,Z2043,Z2043⟩,⟨(R (R Z2838 u87 87) u120 120),Z7503,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4186 u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1403,(R Z5792 u120 120),Z1403,Z1403⟩,⟨(R u43 Z2222 43),Z6838,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7657,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z4894 u120 120),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1583,Z6160,Z1583,Z1583⟩,⟨(R u109 Z2356 109),(R Z7016 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3291 124),Z7841,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u70 70),(R (R Z5119 u14 14) u78 78),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1878,Z6484,Z1878,Z1878⟩,⟨Z2641,Z7405,Z2641,Z2641⟩⟩,⟨⟨(R Z347 u87 87),Z3881,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1299,(R Z5281 u120 120),Z1299,Z1299⟩,⟨Z2060,Z6736,Z2060,Z2060⟩,⟨(R Z2866 u54 54),Z7538,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u43 Z522 43),Z4508,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1493,(R Z5871 u120 120),Z1493,Z1493⟩,⟨(R u107 Z2239 107),Z6872,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3153,Z7676,Z3153,Z3153⟩⟩,⟨⟨Z926,(R (R Z4916 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1622 u87 87) u96 96),Z6226,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u16 Z2455 16),Z7077,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3353⟩⟩,⟨⟨⟨Z164,Z3688,Z164,Z164⟩,⟨Z1164,(R (R Z5140 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u109 Z1930 109),Z6570,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7432,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4108 u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1327,(R Z5402 u84 84),Z1327,Z1327⟩,⟨Z2086,Z6791,Z2086,Z2086⟩,⟨(R u124 Z2976 124),Z7573,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u92 Z594 92),Z4702,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1516,Z6012,Z1516,Z1516⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6939 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u118 Z3202 118),Z7722,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5062 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6326,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z7119,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1076,Z1076⟩,⟨(R u107 Z1815 107),Z6384,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z7226,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3795,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),(R (R Z5172 u14 14) u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z6628,Z2018,Z2018⟩,⟨Z2795,Z7476,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4162 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1382 u28 28),(R Z5580 u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2199,Z6820,Z2199,Z2199⟩,⟨(R u107 Z3044 107),Z7631,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4762 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6082 u70 70),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2324 109),(R Z6977 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3262,Z7797,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R (R (R Z5104 u14 14) u78 78) u87 87),Z1107,Z1107⟩,⟨Z1862,Z6442,Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z7278,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z319,Z3854,Z319,Z319⟩,⟨Z1275,(R Z5222 u87 87),Z1275,Z1275⟩,⟨Z2048,Z6710,Z2048,Z2048⟩,⟨Z2847,Z7509,Z2847,Z2847⟩⟩,⟨⟨Z489,(R Z4294 u84 84),Z489,Z489⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5819 u120 120),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2226 107),Z6851,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3108 45),Z7661,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4900 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1588,Z6182,Z1588,Z1588⟩,⟨(R u109 Z2361 109),(R Z7024 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7852,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1152,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1152,Z1152⟩,⟨Z1882,Z6492,Z1882,Z1882⟩,⟨Z2651,Z7410,Z2651,Z2651⟩⟩,⟨⟨(R Z352 u87 87),Z3885,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1305,(R Z5308 u120 120),Z1305,Z1305⟩,⟨Z2065,Z6747,Z2065,Z2065⟩,⟨(R u113 Z2928 113),Z7552,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4552,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1497,Z5972,Z1497,Z1497⟩,⟨(R u43 Z2244 43),Z6877,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3180 u54 54),Z7681,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z932 u84 84),Z4932,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z6296,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R Z2483 u80 80),Z7098,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3373⟩⟩,⟨⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z1168,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1168,Z1168⟩,⟨Z1943,Z6580,Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z7438,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4124 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1337 92),(R (R Z5413 u84 84) u120 120),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2096 u120 120),Z6795,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2985 124),Z7587,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4716 u120 120),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u32 Z1520 32),Z6028,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u45 Z2300 45),(R Z6947 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3220,Z7769,Z3220,Z3220⟩⟩,⟨⟨Z995,(R (R Z5067 u14 14) u78 78),Z995,Z995⟩,⟨Z1754,Z6342,Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z7142,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34483 ok34483)
