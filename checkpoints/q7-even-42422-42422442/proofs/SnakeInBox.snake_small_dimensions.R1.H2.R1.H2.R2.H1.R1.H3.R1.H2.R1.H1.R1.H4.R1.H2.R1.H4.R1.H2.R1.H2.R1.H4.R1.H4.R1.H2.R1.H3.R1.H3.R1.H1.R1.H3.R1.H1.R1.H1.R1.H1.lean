import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 9445804930211334963268) (lf 57349)) (node (lf 10920940896786378440740) (lf 3087335452) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1663051) (lf 122604673761288) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 8781496933888400261134) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205152083657170950) (lf 3375437) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 64325524332597) (lf 10603528222) (lf 64325524332597) (lf 64325524332597)) (node (lf 14027448525) (lf 1004407181648838694) (lf 14027448525) (lf 14027448525)) (node (lf 66528306159701) (lf 8560090981101837107236) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 139646433361960) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711884953) (lf 950373883738456132) (lf 16711884953) (lf 16711884953)) (node (lf 141303956300009) (lf 9445588740936546369574) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 86871821664394) (lf 16643981379) (lf 86871821664394) (lf 86871821664394)) (node (lf 11806492703664705601592) (lf 524346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 9445579717244617195528) (lf 1876069) (lf 1876069)) (node (lf 9445881521099733975230) (lf 855787287454646328) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335435) (lf 3424553) (lf 1335435) (lf 1335435)) (node (lf 1941669) (lf 98959939239964) (lf 1941669) (lf 1941669)) (node (lf 44535388872717) (lf 950350790235832332) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 6936723450620822208532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403045515) (lf 3539285) (lf 10403045515) (lf 10403045515)) (node (lf 103915996881045) (lf 1144001175226892318) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 1071972721200316458) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 8781496945983028166692) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 99516071190675) (lf 100060054863900) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723839311931) (lf 1117004865827602478) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056415) (lf 1153052361456877678) (lf 2056415) (lf 2056415)) (node (lf 8255266875) (lf 846770192461004842) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140077751713934) (lf 1116976278524887064) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 13690830912) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 9445471633052583362572) (lf 15906676901) (lf 15906676901)) (node (lf 141304291885304) (lf 1153029265336860728) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 112155286831132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886822541) (lf 950362884998135822) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485263) (lf 7231970434992514236436) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13758472331) (lf 3228009) (lf 13758472331) (lf 13758472331)) (node (lf 105015642841255) (lf 9298275992726942973982) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 116011227922488) (lf 729111) (lf 729111)) (node (lf 9150688575524852891828) (lf 9003074047650059616292) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3691241495) (lf 4496818222) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244511) (lf 1135006070465888308) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 8781388844198808289288) (lf 14832804045) (lf 14832804045)) (node (lf 141304224768245) (lf 9445669807928862441514) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10773348927599102173218) (lf 100065759117336) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490512007) (lf 113263120072776) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 7674692288364302270476) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 8781505966376422457404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 13825064988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967695) (lf 950352990869733412) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084153425) (lf 6936723459416915230756) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9597722761) (lf 3178869) (lf 9597722761) (lf 9597722761)) (node (lf 35737953558553) (lf 112155286831144) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 1004417078730031164) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 936839987327336486) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410057) (lf 1335360) (lf 3825410057) (lf 3825410057)) (node (lf 69823216672799) (lf 1116992771199598646) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 9002812823478508863496) (lf 1892581) (lf 1892581)) (node (lf 9445872510601273245884) (lf 8781496953679609561138) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100066766635142) (lf 900803495874592792) (lf 100066766635142) (lf 100066766635142)) (node (lf 128107132035271) (lf 139652204838996) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487591464) (lf 6936714440123032567822) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490067) (lf 9003074060844199149628) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 9445795929609149972560) (lf 155659)) (node (lf 58827831894059) (lf 112155286634524) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893214411) (lf 1004407179635572744) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 9445777878926756741134) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187370119) (lf 3490125) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538661720085) (lf 86865713938462) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1062965521677123622) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 9445534696641506197540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67624059232307) (lf 918834384642424878) (lf 67624059232307) (lf 67624059232307)) (node (lf 778315) (lf 1153037516237963332) (lf 778315) (lf 778315)) (node (lf 141303956185305) (lf 9445669805729839185958) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4093878293) (lf 17046986878) (lf 4093878293) (lf 4093878293)) (node (lf 1630403) (lf 1135019264605519930) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 1062952873400696888) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 100059450884124) (lf 15906152589) (lf 15906152589)) (node (lf 59929625468941) (lf 950362884863918092) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484325) (lf 7010564470111323176980) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574692) (lf 1116979577060065310) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704738771093) (lf 116010422566962) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028069) (lf 8781505953182282924068) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108257235077) (lf 1335324) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738221977629) (lf 16643981358) (lf 35738221977629) (lf 35738221977629)) (node (lf 1728667) (lf 639585917635510280) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 1098971775351849002) (lf 17114816755) (lf 17114816755))) (node (node (lf 4362313753) (lf 83566776352792) (lf 4362313753) (lf 4362313753)) (node (lf 7822338331541218279556) (lf 1144027563506122816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 9445480640251838119948) (lf 1892455) (lf 1892455)) (node (lf 17249059064) (lf 1153035862406725688) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 13221601413) (lf 13221601413)) (node (lf 63225610018867) (lf 7516717084) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707854109071898132620) (lf 950352989795991572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877774) (lf 9445579723841686962196) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1679501) (lf 3195245) (lf 1679501) (lf 1679501)) (node (lf 135802505322663) (lf 7516569640) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 107758515421240) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 6936741474914936373286) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893319) (lf 1597486) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956087) (lf 12080513076) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 6936723444023752441864) (lf 1040479) (lf 1040479)) (node (lf 139105067245757) (lf 9445831937515448074282) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12148056197) (lf 954846689523875864) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 113263388508236) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9445579719443640451084) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 8707746011679214305340) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 33538930286643) (lf 116555749425180) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532684431) (lf 122606552809508) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242064) (lf 8781397866791225835556) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14026924169) (lf 3408249) (lf 14026924169) (lf 14026924169)) (node (lf 66524279136281) (lf 136347495432232) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 1071972722408276028) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621122617) (lf 1098969576328593446) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 84122707067016) (lf 13423108168) (lf 84122707067016) (lf 84122707067016)) (node (lf 17047216310) (lf 112162400469046) (lf 17047216310) (lf 17047216310)) (node (lf 1876131) (lf 936823494652919816) (lf 1876131) (lf 1876131)) (node (lf 115457138711704186097745982) (lf 9002866889763781591090) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1035927981061849222) (lf 10201464856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 138555109113976) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 9445498655749859262478) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277077) (lf 8560226103384309628990) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 9003083092232709718120) (lf 1204357)) (node (lf 15771984011) (lf 138546786926620) (lf 15771984011) (lf 15771984011)) (node (lf 13893197963) (lf 1044957718224109576) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 738671706507608084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490135177) (lf 3457359) (lf 13490135177) (lf 13490135177)) (node (lf 93089501971846011145191444) (lf 819741997492781086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728707) (lf 116009885696042) (lf 1728707) (lf 1728707)) (node (lf 66528305913909) (lf 1044925280483213348) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 139646432919598) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608356753915930) (lf 1153037517043269712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933528) (lf 9445777892120896274470) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302559) (lf 810731499300290584) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 16643981370) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564517) (lf 9445777875628221857800) (lf 7852564517) (lf 7852564517)) (node (lf 70927023808625) (lf 882809985133166648) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 12214255644) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 950373879980359692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 855765297222058004) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 3490139) (lf 42333143932933) (lf 42333143932933)) (node (lf 1499191) (lf 113260301500446) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 1004407182454145074) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205941) (lf 9445615761434799013924) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954846693886673028) (lf 10603487262) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11658900736126696767540) (lf 819754092120686644) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9224371956932425629850) (lf 7674512142180183867400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889558125) (lf 8560136020396645777450) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 352291) (lf 918817891967942680) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 917568) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 846753699786588172) (lf 7986798631) (lf 7986798631)) (node (lf 3227907) (lf 1099008059235991608) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92487031319406406334308386) (lf 918844280247222300) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523139599) (lf 1004407180440879124) (lf 44535523139599) (lf 44535523139599)) (node (lf 70926084202605) (lf 9002947938064399990804) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107986125593821334) (lf 1116991671687872552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 134154579509304) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 801731996895559718) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671546503) (lf 13087719478) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148527) (lf 100059853570102) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 8781397851398063046664) (lf 1826975) (lf 1826975)) (node (lf 141304224522429) (lf 936846584397103154) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 30239724216359) (lf 918817891968090136) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 138552156323916) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 9445669791436188024844) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260685) (lf 8781587031169715273788) (lf 3260685) (lf 3260685)))) (node (node (node (lf 22541666164743) (lf 3293509) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538661834789) (lf 16643981340) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125265038) (lf 1044951123033391140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 6936741473815424745508) (lf 7852679219) (lf 7852679219))) (node (node (lf 1712269) (lf 3506553) (lf 1712269) (lf 1712269)) (node (lf 31339638497305) (lf 13690830888) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120901705) (lf 1153044112770859068) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943320) (lf 7674692302657953431590) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 118757524684936) (lf 14228414548) (lf 118757524684936) (lf 118757524684936)) (node (lf 139650796011678) (lf 136351656640566) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892515) (lf 1098953083654176776) (lf 1892515) (lf 1892515)) (node (lf 141304358985919) (lf 9002947954557074407474) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 31338833174537) (lf 86864505847836) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 950336496316022792) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 846754799298215950) (lf 136355080093896) (lf 136355080093896)) (node (lf 3522841) (lf 8560226106682844512324) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 9445804952201567518828) (lf 1204359)) (node (lf 1400973) (lf 113254932529180) (lf 1400973) (lf 1400973)) (node (lf 59928551710789) (lf 1153037512211431432) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 8560027921910960783380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460787) (lf 86865714036766) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327403610181) (lf 950367284923760682) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187077582389300) (lf 1153011673150717988) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801187861) (lf 10939990040) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 7516717102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056413) (lf 1153049062921994344) (lf 2056413) (lf 2056413)) (node (lf 8523849851) (lf 801734195918815274) (lf 8523849851) (lf 8523849851))) (node (node (lf 999886538786652302) (lf 918817891967795224) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 13422362688) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 9445399575458545303564) (lf 15638241477) (lf 15638241477)) (node (lf 70926889590849) (lf 1153025966801928248) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 2483200005) (lf 2483200005)) (node (lf 34637770711055) (lf 116553870163996) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 1071979316256817164) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 1062930883168108564) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1207006483456303114) (lf 3162467) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 93694038668630720082395158) (lf 10604118046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 1099000916571226162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 9445669804630327558180) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087250813060) (lf 1335336) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16912982196) (lf 1116991671687921716) (lf 16912982196) (lf 16912982196)) (node (lf 6241820701) (lf 6936714436824497684488) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419772) (lf 9445588743135569625130) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 5302181895) (lf 139646433361984) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 1062926485121597452) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 7231979464182001549372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3178813) (lf 4764803079) (lf 4764803079)) (node (lf 133602945179827) (lf 1135017065582231580) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 1062965520469164052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084202577) (lf 9445804903823055896596) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 13892706443) (lf 3441009) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813353) (lf 1116992771199516712) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023635) (lf 950363987596787772) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 9002812839971183280166) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253401) (lf 1597498) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 1144014369366425654) (lf 69823216705583) (lf 69823216705583)) (node (lf 876647) (lf 7674611221371986198536) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 1098976173398360114) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88858040197222780681601030) (lf 83570400428056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485861384) (lf 139651802185806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 9445831921022773657612) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211535) (lf 8781695117560772362300) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740061028098481635332) (lf 3424585) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 64324987412517) (lf 86864505929758) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434573) (lf 1099000915631702052) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880243) (lf 6936777502612443775012) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 3391869) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023593) (lf 917544) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 1071979319612260414) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445145505848) (lf 9445579733737291612198) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959676955) (lf 917571) (lf 3959676955) (lf 3959676955)) (node (lf 4362575929) (lf 109955995140154) (lf 4362575929) (lf 4362575929)) (node (lf 1990851) (lf 7674692286165279014920) (lf 1990851) (lf 1990851)) (node (lf 140204578889919) (lf 9445777898717966041138) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57728185999397) (lf 86865713807388) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 1004392885984198664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 7010609502809062080526) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 9003056050843736145988) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3244321) (lf 8707908152260916215888) (lf 90117)) (node (lf 10920940896786378440712) (lf 100059182333980) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5302231115) (lf 950362884595482632) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 9445579720543152078862) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205152083657170948) (lf 3391821) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31339638464533) (lf 86868935114782) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448521) (lf 950367284655325222) (lf 14027448521) (lf 14027448521)) (node (lf 68727329415253) (lf 8707664933691781955620) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 12080021550) (lf 34638710399027) (lf 34638710399027)) (node (lf 1117012018828214424) (lf 1044951125180874820) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 141303956283625) (lf 9445615762534310641702) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878299) (lf 16644595832) (lf 4093878299) (lf 4093878299)) (node (lf 565315) (lf 138546787123258) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 8560145008904202862600) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099197104318) (lf 882808885621522488) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597579) (lf 3457321) (lf 1597579) (lf 1597579)) (node (lf 1548429) (lf 98960341893148) (lf 1548429) (lf 1548429)) (node (lf 59928820162573) (lf 950352989259120652) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484331) (lf 765693304271880212) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 3359063) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 927828389891932190) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726246480931749908) (lf 1071979318270083114) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641320629) (lf 9002857874867945439268) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117108257235091) (lf 10939219996) (lf 117108257235091) (lf 117108257235091)) (node (lf 33539064504349) (lf 13825065006) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826971) (lf 630578718380752904) (lf 1826971) (lf 1826971)) (node (lf 17114833147) (lf 1044928579018096682) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612377) (lf 86871619387416) (lf 2080612377) (lf 2080612377)) (node (lf 125908377247941) (lf 112157702848576) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 747674507715854348) (lf 16443547845) (lf 16443547845)) (node (lf 141304291885304) (lf 1044949469739221048) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 113254932676636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132676) (lf 1153044109683851278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452495) (lf 8560136008302017871892) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13758472331) (lf 3309929) (lf 13758472331) (lf 13758472331)) (node (lf 105015642841239) (lf 4295344168) (lf 105015642841239) (lf 105015642841239)) (node (lf 680007) (lf 122608297689144) (lf 680007) (lf 680007)) (node (lf 9298262528114529304756) (lf 9445795905419894161444) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691175943) (lf 112163272884270) (lf 3691175943) (lf 3691175943)) (node (lf 69823350956091) (lf 112162266251316) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353237) (lf 9445471630853560107016) (lf 16980353237) (lf 16980353237)) (node (lf 141304224768237) (lf 9445777894319919530026) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10773348921001831055364) (lf 9150404799263056248856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 116561655005256) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 8560136003903971360780) (lf 16577781927) (lf 16577781927)) (node (lf 3227913) (lf 9445588753031174275132) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 13355786375) (lf 13355786375)) (node (lf 1089970077883973778) (lf 113257214492700) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 131405532717255) (lf 950357388916310052) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184976) (lf 7010510435711887654948) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171597) (lf 3277173) (lf 1171597) (lf 1171597)) (node (lf 66524816023607) (lf 113254932676648) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 1044951124644003900) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 1044926379994841126) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252196339615170568) (lf 548928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216607263) (lf 1144014369366474806) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925349) (lf 846751500763332616) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 9002857882564526833714) (lf 2089087) (lf 2089087))) (node (node (lf 126456052375714) (lf 112160387203096) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595147913) (lf 16643981424) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 9445471634152094990350) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522835) (lf 9445795918614033694780) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 9445804936808404729936) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 327708) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15772262603) (lf 950367282642059272) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 9445795893325266255886) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268778629) (lf 3359055) (lf 10268778629) (lf 10268778629)) (node (lf 64325524299813) (lf 10603577374) (lf 64325524299813) (lf 64325524299813)) (node (lf 696403) (lf 1071972720931880998) (lf 696403) (lf 696403)) (node (lf 68727597867061) (lf 846766893926121508) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 12214255662) (lf 33539064422427) (lf 33539064422427)) (node (lf 680011) (lf 1044951125986181200) (lf 680011) (lf 680011)) (node (lf 9445854497302812360920) (lf 8707908129171172032550) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4093878285) (lf 17047249022) (lf 4093878285) (lf 4093878285)) (node (lf 1663171) (lf 14227767354) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 9002947931467330224136) (lf 7852630117) (lf 7852630117)) (node (lf 70927023841401) (lf 1071960072789655608) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 1062952877562298508) (lf 100059853537308) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100344827939109294114947140) (lf 950363984375562252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 9002812830075578630164) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 1144001175226941470) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206597) (lf 122607492333618) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 9002866882067200196644) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136316053) (lf 548892) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311925) (lf 16912449582) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056395) (lf 6936615357632695353352) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 1153014971685601322) (lf 17114816747) (lf 17114816747))) (node (node (lf 158331687895064) (lf 83567179005976) (lf 158331687895064) (lf 158331687895064)) (node (lf 8412634141899923931268) (lf 14227767360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 801717703244398604) (lf 7449944167) (lf 7449944167)) (node (lf 17249042680) (lf 1062977062656868408) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 11074183301) (lf 11074183301)) (node (lf 32439284424723) (lf 136347495432220) (lf 32439284424723) (lf 32439284424723)) (node (lf 8707854107422429315212) (lf 950357387842568212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017663182) (lf 8707745989688981749780) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 139646432821288) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038938879508502) (lf 127557509644344) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 7010528451209908797478) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 13087703092) (lf 12282175639) (lf 12282175639)) (node (lf 35738356146207) (lf 136351522422836) (lf 35738356146207) (lf 35738356146207)) (node (lf 778271) (lf 7010510420318724866056) (lf 778271) (lf 778271)) (node (lf 141304224719085) (lf 846774590507515954) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369412773) (lf 10201022488) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874309) (lf 116561923440716) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243881) (lf 8560172032700990390284) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178765) (lf 9445615774628938547260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579237) (lf 1117009263874179100) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297862) (lf 950363985986175012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323209296) (lf 9445480653445977653284) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1712271) (lf 3424633) (lf 1712271) (lf 1712271)) (node (lf 35737953542185) (lf 138546787123240) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 1071979319478042684) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 1153012772662345766) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972861642219094152) (lf 13423370312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139650796011678) (lf 9298077847537477845046) (lf 139650796011678) (lf 139650796011678)) (node (lf 1925351) (lf 1044909887320424456) (lf 1925351) (lf 1925351)) (node (lf 115457138711701987074490430) (lf 9445588747533616136242) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 31338833174565) (lf 136349643374616) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 139654620758136) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080093924) (lf 801718802756026382) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408153) (lf 9445669818923978719294) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 9445804950002544263272) (lf 1335429)) (node (lf 128654337392778) (lf 100059182383132) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772246155) (lf 1062965519663857672) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 6936714443421567451156) (lf 1941613) (lf 1941613))) (node (node (lf 900803497552822404) (lf 3490127) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337364) (lf 819741997895434270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990867) (lf 950362886877184042) (lf 1990867) (lf 1990867)) (node (lf 68727329300565) (lf 1062939679261130788) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46732801155093) (lf 83567380234264) (lf 46732801155093) (lf 46732801155093)) (node (lf 94902964506261946789871642) (lf 112155286831150) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827037) (lf 1062977069569114216) (lf 1827037) (lf 1827037)) (node (lf 1153058410315186392) (lf 9445795906519405789222) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 4228112399) (lf 819738698689249304) (lf 4228112399) (lf 4228112399)) (node (lf 46734143692805) (lf 16912449594) (lf 46734143692805) (lf 46734143692805)) (node (lf 6778560549) (lf 9445804897225986129928) (lf 6778560549) (lf 6778560549)) (node (lf 70927023808577) (lf 1044939574134423608) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1409392645) (lf 1409392645)) (node (lf 34637770743823) (lf 1116992771199516700) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724082885) (lf 1044951121422778380) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929871) (lf 882786895388934164) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1206980094170578948) (lf 3539291) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 116558836432926) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 950367285460631602) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641074869) (lf 8560226089090658467876) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087250813074) (lf 10940039198) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11658900734477227950108) (lf 100067638165556) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1810525) (lf 6125057697579801018376) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 8707709972986590625834) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 417827) (lf 10200924184) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 16643981376) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 882782497342423052) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 1153051255569743928) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 954873077803057180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806735) (lf 950367283447365652) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 8781695095570539806740) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961593097067773902854) (lf 3342703) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1107989974220062870) (lf 100059450884136) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023641) (lf 134155384815672) (lf 2023641) (lf 2023641)) (node (lf 17114800375) (lf 6936777503711955402790) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 10939269178) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 918834384642457654) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 9445480638052814864392) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 1044932977064607794) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 56628540153895) (lf 927825091357048856) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754527527676485877828) (lf 116562057658446) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 9445777877827245113356) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 9002947960054632546364) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134925950983) (lf 3342661) (lf 40134925950983) (lf 40134925950983)) (node (lf 33538661834773) (lf 16912449564) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092016033906830) (lf 1044957720103157796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 9002776810074652622884) (lf 16577896691) (lf 16577896691))) (node (node (lf 1712265) (lf 3187075) (lf 1712265) (lf 1712265)) (node (lf 66524279119913) (lf 113257214492712) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973286937) (lf 950367286265937982) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943288) (lf 8560136018197622521894) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118757524668552) (lf 14228676692) (lf 118757524668552) (lf 118757524668552)) (node (lf 35738356260921) (lf 138550679928886) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990891) (lf 1152996279987929096) (lf 1990891) (lf 1990891)) (node (lf 141304358953199) (lf 8707908135768241799218) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57728185999399) (lf 810734797835190300) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 1004379691844468744) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080077512) (lf 882783596854050830) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375389) (lf 8781587035567761784900) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 9445831973799331790956) (lf 1335431)) (node (lf 1941675) (lf 376860) (lf 1941675) (lf 1941675)) (node (lf 42336231399437) (lf 1153044109281198088) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408036) (lf 9002749779680795328532) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885804043) (lf 3424597) (lf 2885804043) (lf 2885804043)) (node (lf 99517816152213) (lf 954849988058759198) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 950373881993625642) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 7674692301558441803812) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83417800140907063963435012) (lf 10201096216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 139646432968750) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1099008065611399276) (lf 1810587) (lf 1810587)) (node (lf 8389615675) (lf 6936777505910978658346) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459926) (lf 927825091356753944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840344261) (lf 109958679560256) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 6567779557548658819084) (lf 15638241445) (lf 15638241445)) (node (lf 70926889525313) (lf 936856480001851448) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 475164) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 1098994316951322636) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 1071938082557067284) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797112474035109892) (lf 3228003) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407855654) (lf 136350046027806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729171) (lf 1153044112099770418) (lf 729171) (lf 729171)) (node (lf 9298276040563618513108) (lf 8781695104366632828964) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 1597480) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 954862082686713908) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 7010501413119470108680) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 9445615764733333897258) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1466531) (lf 9150395792063801491480) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1135043453861691456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1098955282677432332) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 7674701321951836094524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3244349) (lf 2617368583) (lf 2617368583)) (node (lf 133602810945683) (lf 13690830876) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644899552838074382) (lf 1071972719723921428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084186217) (lf 9445831925420820168724) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671480967) (lf 3457393) (lf 10671480967) (lf 10671480967)) (node (lf 31339772813337) (lf 4295442472) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728663) (lf 1004407183125233724) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 846767993437749286) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893641) (lf 138549404860474) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705567) (lf 918834384642506806) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 801715504221143048) (lf 942183) (lf 942183)) (node (lf 9445872513900345000124) (lf 1153019369732112434) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120685952419553314) (lf 1116976278525181976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912455614661) (lf 14227996756) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820840) (lf 666610813934665742) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293455) (lf 9003056046445689634876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205143286557491204) (lf 3457353) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987412501) (lf 819741997224230942) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434569) (lf 1153044111160246308) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 7010564478907416199204) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 3416479) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 16643981352) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 1099000917376532542) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955257345633878072) (lf 8560145025396877279270) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959644179) (lf 1597552) (lf 3959644179) (lf 3959644179)) (node (lf 70922862567481) (lf 112155286831162) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990819) (lf 8560136001704948105224) (lf 1990819) (lf 1990819)) (node (lf 140204578824383) (lf 9003074055346641010738) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112224777) (lf 927828389891653660) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 950350789967396872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 7674692289463813898254) (lf 7449960491) (lf 7449960491)) (node (lf 3408159) (lf 9445777908613570691140) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 8781695128555888640080) (lf 155653)) (node (lf 1400875) (lf 3892641820) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 1004406080123928584) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 9445615749340171108366) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268778631) (lf 3440973) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864357) (lf 819741997224280094) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 950373881725190182) (lf 14027432137) (lf 14027432137)) (node (lf 64329148440629) (lf 8781451909986754379812) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 100059450884142) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 1062965523690389572) (lf 761931) (lf 761931)) (node (lf 141303956283609) (lf 8560226090190170095654) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 33537051025421) (lf 16912769148) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 139646432968762) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349)) (node (lf 9445881518900173848766) (lf 936852081955274808) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 1941693) (lf 12080021532) (lf 1941693) (lf 1941693)) (node (lf 51132458639373) (lf 950357387305697292) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726093) (lf 801722101290909716) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624270987) (lf 3408215) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 954849988058808350) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 1098994318964588586) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576213) (lf 9445579732637779984420) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283283) (lf 10939269148) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570860085) (lf 14227767342) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728715) (lf 6936606350433440595976) (lf 1728715) (lf 1728715)) (node (lf 16980599027) (lf 1062942977796014122) (lf 16980599027) (lf 16980599027))) (node (node (lf 4362330141) (lf 810731499300388888) (lf 4362330141) (lf 4362330141)) (node (lf 117111747289221) (lf 1135019264605519936) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 6936723446222775697420) (lf 16443547813) (lf 16443547813)) (node (lf 141304291885304) (lf 1062963868517138488) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 116553870213148) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 950349691261059092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983758) (lf 8707709960891962720276) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155205) (lf 3342697) (lf 1155205) (lf 1155205)) (node (lf 100617327796375) (lf 113254932529192) (lf 100617327796375) (lf 100617327796375)) (node (lf 974919) (lf 107757710114872) (lf 974919) (lf 974919)) (node (lf 9298276040562678857908) (lf 9445804912619148918820) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893331) (lf 116561319460910) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211759) (lf 9298077846437966217268) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980353229) (lf 6567788562548890320904) (lf 16980353229) (lf 16980353229)) (node (lf 141304224768189) (lf 9445795908718429044778) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88255274414891845003001860) (lf 900803493190123544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 13422690376) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 8707709956493916209164) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 7674728343549600366652) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 1144027563506122780) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 113813078204559) (lf 1004400584444756004) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 7674593222366639472676) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14026924173) (lf 3252619) (lf 14026924173) (lf 14026924173)) (node (lf 31339772715033) (lf 524328) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 1062965523153518652) (lf 1630359) (lf 1630359)) (node (lf 66528440393785) (lf 1062940778772758566) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84122774184073) (lf 1597504) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200551833759) (lf 109963377180726) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 855758700152291336) (lf 1990885) (lf 1990885)) (node (lf 115457138711704186634747998) (lf 9445579740334361378866) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 126455045701766) (lf 113259898847256) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311039013061) (lf 16912449648) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915977) (lf 6936723447322287325198) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178773) (lf 9445804925813288452156) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 9003074085033454960744) (lf 1106053)) (node (lf 10994736874783047434250) (lf 7516520476) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13758980235) (lf 950373879711924232) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 9445804900524521013262) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490004101) (lf 3408207) (lf 13490004101) (lf 13490004101)) (node (lf 64325524299797) (lf 1144001175226794014) (lf 64325524299797) (lf 64325524299797)) (node (lf 679955) (lf 1098994318696153126) (lf 679955) (lf 679955)) (node (lf 66528306045013) (lf 855774093315080228) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (node (lf 67624059232299) (lf 4295442478) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007691) (lf 1062965524495695952) (lf 1007691) (lf 1007691)) (node (lf 1153058410315284712) (lf 8781695105466144456742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537050976269) (lf 83565568294936) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 1135023662652096570) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 8781695088973470040072) (lf 7315693637) (lf 7315693637)) (node (lf 70927023841393) (lf 1098981670956531768) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 34637770743847) (lf 900819985864507420) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827885064449117683724) (lf 1004407179904008204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484301) (lf 9445534687845413175316) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 109961766567966) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510330671253) (lf 950362887414054962) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 9445588739837034741796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283269) (lf 1597468) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723839311901) (lf 17046683694) (lf 68723839311901) (lf 68723839311901)) (node (lf 1663131) (lf 666607515399782408) (lf 1663131) (lf 1663131)) (node (lf 1144052860663513322) (lf 7010609518202224869418) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 303139) (lf 10200875032) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 1117009263874179136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 9002812825677532119052) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 1071984262045827128) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 63225878470707) (lf 138546787123228) (lf 63225878470707) (lf 63225878470707)) (node (lf 8707854109071898083468) (lf 116008409301012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017630414) (lf 8560226080294565445652) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 43433863536651) (lf 3309933) (lf 43433863536651) (lf 43433863536651)) (node (lf 1107989974220161190) (lf 98960341893160) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777875) (lf 127558314950712) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 8560054953404329705510) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 100066497396790) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956079) (lf 138550545711156) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827023) (lf 7674593206973476683784) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 855781789896474674) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1026919682161262724) (lf 1116976278525132824) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 13691125836) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 9445615748240659480588) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195149) (lf 8560226102284798001212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 1135023662652096540) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191291231262545068174) (lf 1004407181514620964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188991568) (lf 6567806592340562624548) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1155209) (lf 3449251) (lf 1155209) (lf 1155209)) (node (lf 35737953542169) (lf 139646432968744) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901717) (lf 1098994320172548156) (lf 8120901717) (lf 8120901717)) (node (lf 66528305946681) (lf 7010609516003201613862) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118757524684948) (lf 13691543628) (lf 118757524684948) (lf 118757524684948)) (node (lf 17047216286) (lf 116560447045686) (lf 17047216286) (lf 17047216286)) (node (lf 1990887) (lf 1062924286098341896) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 8560172053591711318066) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 139654889193596) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541542600) (lf 6936777490517815869454) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424537) (lf 8707908142365311565886) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 9445831971600308535400) (lf 1597573)) (node (lf 1400997) (lf 3892690972) (lf 1400997) (lf 1400997)) (node (lf 8634004080183119200394) (lf 1071972718918615048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 7010501419716539875348) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3539279) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593222676) (lf 100066161770526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728659) (lf 950363986388828202) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 1071946878650089508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004465157) (lf 83567380529176) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558541550665770) (lf 113254932676654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810643) (lf 1062977070374420584) (lf 1810643) (lf 1810643)) (node (lf 1153058410180968664) (lf 9445804913718660546598) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 86441664369572064459407374) (lf 83567178907672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 17046683706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 666609714423037964) (lf 15906709733) (lf 15906709733)) (node (lf 70927023743041) (lf 1071961172301299768) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2483134469) (lf 3522863) (lf 2483134469) (lf 2483134469)) (node (lf 61027123585067) (lf 4295442460) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886871749) (lf 1062965519932293132) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929839) (lf 936830091722686484) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424767508531) (lf 9150539910550412492830) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406036) (lf 1062965522482430002) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 8707800041680603316260) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230218758660702340) (lf 13087522846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11658900736126696718364) (lf 9150404814656219037748) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6241820749) (lf 6567779555349635563528) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 8781496949281563050026) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1351843) (lf 810731499703140376) (lf 1351843) (lf 1351843)) (node (lf 6912811079) (lf 16912449600) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 936825693676175372) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 1153052355081388088) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1006706695) (lf 1006706695)) (node (lf 92487031319405306755432466) (lf 13422362652) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465414) (lf 950373880517230612) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 70926084202601) (lf 9003056024455457079316) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9961593105863866925062) (lf 3375473) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653868811560468630) (lf 100059853537320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 140746078969912) (lf 1777815) (lf 1777815)) (node (lf 16712130791) (lf 7010564480006927826982) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 475171) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705591) (lf 12214288438) (lf 69823216705591) (lf 69823216705591)) (node (lf 876645) (lf 765686707202113544) (lf 876645) (lf 876645)) (node (lf 139104664395965) (lf 1062947375842525234) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 30239724199943) (lf 954846689523925016) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527523827993837576) (lf 13825343566) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642281) (lf 9445795892225754628108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 9445669817824467091516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666164741) (lf 3293511) (lf 22541666164741) (lf 22541666164741)) (node (lf 64325524299827) (lf 17046683676) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 1071972720797663268) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 9445498667844487168036) (lf 16846332147) (lf 16846332147))) (node (node (lf 114358739894408) (lf 3219847) (lf 114358739894408) (lf 114358739894408)) (node (lf 66524279119897) (lf 1144027563506122792) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901657) (lf 1044957721847988286) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 8707709970787567370278) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2080612379) (lf 917539) (lf 2080612379) (lf 2080612379)) (node (lf 4362592317) (lf 139650191573046) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 7010609499510527197192) (lf 1925315) (lf 1925315)) (node (lf 141304358953151) (lf 8781695112063214223410) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 57727112241161) (lf 819741997224149020) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 950340894362599432) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 1044913185855307790) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 9445669822222513602628) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 9445831974898843418734) (lf 1597575)) (node (lf 1548453) (lf 136347495284764) (lf 1548453) (lf 1548453)) (node (lf 59928551710733) (lf 950340894631034892) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 9445471637450629873684) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10403029131) (lf 3473749) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 10603675678) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 1044951123436044330) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676543674628493180980) (lf 8560136017098110894116) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 13087473688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 13422362670) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827027) (lf 1153051261139943532) (lf 1827027) (lf 1827027)) (node (lf 8523833403) (lf 9002812842170206535722) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459918) (lf 10200776728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 112713432342661) (lf 1117002666804314176) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 6936714439023520940044) (lf 16443613413) (lf 16443613413)) (node (lf 70926621089857) (lf 1044942872669356088) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585039) (lf 136347495383068) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323533) (lf 1153044109549633548) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 1098959680723943444) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1207006483456303108) (lf 3309923) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 93696104730989123407855638) (lf 138549069316126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 116011093688376) (lf 729159) (lf 729159)) (node (lf 9298276040563618513076) (lf 9003056033251550101540) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3691192343) (lf 13087146024) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244535) (lf 12080119860) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 7674584199774221926408) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672121417788) (lf 8560226092389193351210) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 819738698957897752) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 112163608428616) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 1152998479011184652) (lf 16577847527) (lf 16577847527)) (node (lf 3358983) (lf 8560145037491505184828) (lf 3358983) (lf 3358983)))) (node (node (node (lf 79187223900077411688054791) (lf 3309885) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 819754100241744018) (lf 112157702848540) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 114912858300615) (lf 1098994317488193556) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 6567788577942053109796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3482023) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136309) (lf 475176) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827015) (lf 950367286131720252) (lf 1827015) (lf 1827015)) (node (lf 17114783975) (lf 855775192826708006) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410069) (lf 113254932701248) (lf 3825410069) (lf 3825410069)) (node (lf 34638307647519) (lf 927841584031465526) (lf 34638307647519) (lf 34638307647519)) (node (lf 942187) (lf 7674647250169005228040) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 7010609522600271380530) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811084653856798556166) (lf 1134990677303099416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 136353669906516) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 6567779558648170446862) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326223) (lf 9445777904215524180028) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205152082650513412) (lf 3490121) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538930286629) (lf 86865713889310) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843418185) (lf 950352991003951142) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056519836713138) (lf 7231925407792333471780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279021593) (lf 16912449576) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 1153037515835310142) (lf 16711885001) (lf 16711885001)) (node (lf 141303956300021) (lf 8707718977986822127654) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10671579283) (lf 16643981347) (lf 10671579283) (lf 10671579283)) (node (lf 8657575997) (lf 113254932676666) (lf 8657575997) (lf 8657575997)) (node (lf 1597603) (lf 8707709954294892953608) (lf 1597603) (lf 1597603)) (node (lf 140204310388927) (lf 9003083062545895768114) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57728185999369) (lf 954849988058529820) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 950352988990685192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7181262891) (lf 8560136005003482988558) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 8781713136357328388164) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 9445777915210640457808) (lf 155655)) (node (lf 32438747488267) (lf 4295295004) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291179273090748661770) (lf 950363984107126792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846282987) (lf 9445669792535699652622) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490004103) (lf 3457357) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864341) (lf 86865311285278) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912791199944) (lf 1044951123167608870) (lf 114912791199944) (lf 114912791199944)) (node (lf 68727597867109) (lf 9002812838871671652388) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 100059853537326) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 1098994320709419076) (lf 1007709) (lf 1007709)) (node (lf 136905641238745) (lf 8781587019075087368230) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946329101) (lf 16913031292) (lf 1946329101) (lf 1946329101)) (node (lf 1614019) (lf 1135017065582231610) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181)) (node (lf 9408965512754617893054) (lf 1044938474622779448) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 1941645) (lf 1116991671687872540) (lf 1941645) (lf 1941645)) (node (lf 59928551661581) (lf 116007872430092) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 6936777493816350752788) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 846776247694688404) (lf 10603724830) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311307415701) (lf 1153037514493132842) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576181) (lf 8560145024297365651492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190661) (lf 286748) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860061) (lf 917550) (lf 68723570860061) (lf 68723570860061)) (node (lf 2056403) (lf 7674476113383164837896) (lf 2056403) (lf 2056403)) (node (lf 16980599019) (lf 1071950177184972842) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362330137) (lf 819738698689347608) (lf 4362330137) (lf 4362330137)) (node (lf 8412670172896167502018) (lf 13825065024) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 7010510422517748121612) (lf 15369543845) (lf 15369543845)) (node (lf 17249059068) (lf 1098992666072973368) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 11074117765) (lf 3473719) (lf 11074117765) (lf 11074117765)) (node (lf 32439284441139) (lf 524316) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707800064226900869260) (lf 950350790772703252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017663206) (lf 9002857866071852417044) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13758472325) (lf 3178861) (lf 13758472325) (lf 13758472325)) (node (lf 105015642742935) (lf 376872) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 116011630624824) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 9445831934216913190948) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 1335342) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211743) (lf 116560312827956) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 747672308692598792) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 9445804915917683802154) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773348927598900822020) (lf 918817891968040984) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 136352864600136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 8781496932788888633356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 8560172059089269456956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 14227767324) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 116009483042852) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312605488510992464) (lf 8560036937906308562980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171593) (lf 3375481) (lf 1171593) (lf 1171593)) (node (lf 66524279136297) (lf 7516717096) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 1062972120223285308) (lf 2023575) (lf 2023575)) (node (lf 70926621122665) (lf 1071947978161717286) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 119307280490633) (lf 138549404860480) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819284126) (lf 9298059833138968330294) (lf 12819284126) (lf 12819284126)) (node (lf 1876163) (lf 882780298319167496) (lf 1876163) (lf 1876163)) (node (lf 115457138711704186634616894) (lf 8781505960878864318514) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1035927981061849222) (lf 116558433779736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 17046683760) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 6936741461720796839950) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227925) (lf 9445831947411052724284) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 9445795942803289505896) (lf 1138821)) (node (lf 10994736881380117200906) (lf 136347495235612) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772278987) (lf 1044951121154342920) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 6567779561946705330196) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370117) (lf 3440975) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 950357389318963242) (lf 1745107) (lf 1745107)) (node (lf 66528306044981) (lf 936838887815708708) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 475182) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 1071972723750453328) (lf 1007643) (lf 1007643)) (node (lf 1153058410315284696) (lf 9003056034351061729318) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663780156267462668) (lf 83565970948120) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 917562) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 9003056017858387312648) (lf 7315693605) (lf 7315693605)) (node (lf 70927023841345) (lf 1153024867290284088) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 918834384642424860) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 950367282910494732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 846758097833099284) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 42333143932939) (lf 3440987) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098981675319459988) (lf 112160789856286) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134704470204565) (lf 950363986925699122) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 8560172045895129923620) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 810731505810817156) (lf 138549404860444) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810909) (lf 139646433361966) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056347) (lf 6936642379230459625480) (lf 2056347) (lf 2056347)) (node (lf 2072701) (lf 7674692304856976687146) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1116976278524985368) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 1135023662652096576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 9445534683447366664204) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 1153049056546455608) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 92484965266054652776169490) (lf 139646432968732) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 950362885400789012) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 8707800032884510294036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863536647) (lf 3342701) (lf 43433863536647) (lf 43433863536647)) (node (lf 1107989974220161174) (lf 12080021544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827033) (lf 129756532932664) (lf 1827033) (lf 1827033)) (node (lf 7986798647) (lf 9445498668943998795814) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 12215148598) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 139650057355316) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 8560036922513145774088) (lf 2089183) (lf 2089183)) (node (lf 141304224653501) (lf 882803388063350834) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368103) (lf 1134990677303050264) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 136353133035596) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 8560226075896518934540) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 8707800054874742849596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 917532) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297806) (lf 950373881590972452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 765702100364902436) (lf 1990771) (lf 1990771))) (node (node (lf 14026907785) (lf 3473785) (lf 14026907785) (lf 14026907785)) (node (lf 66524816023605) (lf 13422362664) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385241) (lf 1153037515701092412) (lf 5973385241) (lf 5973385241)) (node (lf 70926621024313) (lf 7231970444888118886438) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 972861642219094152) (lf 13826023502) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139650796011678) (lf 12214730806) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892547) (lf 1071931485487300616) (lf 1892547) (lf 1892547)) (node (lf 141304358985967) (lf 9002893911361545863218) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57727112241189) (lf 139648178307096) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 116009886015530) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 9002812826777043746830) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490073) (lf 9445804926912800079934) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 9003083094431732973676) (lf 1138823)) (node (lf 1548459) (lf 4295344156) (lf 1548459) (lf 1548459)) (node (lf 1679437) (lf 1098994316682887176) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 7674584206371291693076) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995733) (lf 9371765731446508404766) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 1004407181917274154) (lf 1744981) (lf 1744981)) (node (lf 64328208916533) (lf 1098968476816965668) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 46731190509573) (lf 10200834072) (lf 46731190509573) (lf 46731190509573)) (node (lf 94905178124558541550665754) (lf 524334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810635) (lf 1099005866588143720) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 9445831935316424818726) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 900803493189877784) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 918844280247222336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 6936642381429482881036) (lf 16443580645) (lf 16443580645)) (node (lf 70926889590897) (lf 1098982770468175928) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810447) (lf 112155286781980) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510062301381) (lf 1071972719187050508) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574799) (lf 1044916484390191124) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1207006482449645572) (lf 3514795) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638441930791) (lf 9298113863140357341214) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 1098994319501459506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 9002947946860493013028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087049461892) (lf 10939269160) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091061) (lf 12080070708) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 738665109437841416) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 9445579735936314867754) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1368227) (lf 810731500105793560) (lf 1368227) (lf 1368227)) (node (lf 4899528711) (lf 17046683712) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 1044912086343680012) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1153055653616320568) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 100617462112403) (lf 109958679560220) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 1044951121959649300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 9445777882225291624468) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480971) (lf 3408241) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558581) (lf 12214255656) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728711) (lf 140752454680632) (lf 1728711) (lf 1728711)) (node (lf 16712130743) (lf 8560090982201348735014) (lf 16712130743) (lf 16712130743))) (node (node (lf 6715326495144419672198) (lf 1335354) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576082975) (lf 1135007169977466934) (lf 34638576082975) (lf 34638576082975)) (node (lf 827459) (lf 6936741458422261956616) (lf 827459) (lf 827459)) (node (lf 9445872513900345131228) (lf 1071954575231483954) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 56628540203047) (lf 10201071640) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485877768) (lf 136353267253326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 9445804899425009385484) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162383) (lf 8707908141265799938108) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 139646433361948) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 1098994318561935396) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 801730897383931940) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 14227767336) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 1062972120357503038) (lf 14564368585) (lf 14564368585)) (node (lf 113643491687329514818043960) (lf 8781496947082539794470) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959660571) (lf 1335408) (lf 3959660571) (lf 3959660571)) (node (lf 4362592313) (lf 9298276005921082507318) (lf 4362592313) (lf 4362592313)) (node (lf 1925283) (lf 7231970428395444469768) (lf 1925283) (lf 1925283)) (node (lf 141304358887615) (lf 9003056040948131495986) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31338833158153) (lf 86865311154204) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 950349690455752712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 1098956382189060110) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 8707908145663846449220) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3375401) (lf 1204363) (lf 1204363)) (node (lf 1351821) (lf 139646432821276) (lf 1351821) (lf 1351821)) (node (lf 59928820162629) (lf 950349690724188172) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 747678905762365460) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624254603) (lf 3490133) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 1116979577060016158) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 1062965521945559082) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028083) (lf 8707709969688055742500) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840616371656237060) (lf 10939072540) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35738222026781) (lf 13690830894) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827019) (lf 1153051261945249900) (lf 1827019) (lf 1827019)) (node (lf 8255332411) (lf 9445534699940041080874) (lf 8255332411) (lf 8255332411))) (node (node (lf 999903581552427150) (lf 83570400133144) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125908377215173) (lf 1135017065582231616) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 9002749775282748817420) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002361) (lf 1062957271447273528) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594852390) (lf 138546787074076) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121509793800333) (lf 950352989393338382) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 1153002877057695764) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155211) (lf 3342691) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407757334) (lf 139648580960286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 122608163455032) (lf 974937) (lf 974937)) (node (lf 9298276040563618382004) (lf 9445777891021384646692) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3691175955) (lf 10939269166) (lf 3691175955) (lf 3691175955)) (node (lf 35738356244527) (lf 1116991671687970868) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369885) (lf 8560027915313891016712) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 8781587021274110623786) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10773132748219717271556) (lf 819738699360550936) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503794375) (lf 9150503904843137646664) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 7231970430594467725324) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 8707718990081450033212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177462849698) (lf 1135019264605519900) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 131405666967751) (lf 950350791846445092) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084186193) (lf 747687701855387684) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13892837519) (lf 3506545) (lf 13892837519) (lf 13892837519)) (node (lf 35737953558569) (lf 109955995140136) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 950373883201585212) (lf 2023647) (lf 2023647)) (node (lf 17114783927) (lf 882796790993584166) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759285257) (lf 524323) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672815) (lf 12214337590) (lf 69823216672815) (lf 69823216672815)) (node (lf 106994141370981130044981282) (lf 8560090965708674318344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 8707709977384637136946) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120682653817520134) (lf 109961363914776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 138552693194836) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751456828358694338600) (lf 738668407972724750) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391763) (lf 8781713131959281877052) (lf 3391763) (lf 3391763)))) (node (node (node (lf 79791760605869319544422404) (lf 3244363) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538930286613) (lf 927828389891735582) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858317001) (lf 950362886608748582) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 7674647265562168016932) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 94298575369917379513745432) (lf 17046683688) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564270233) (lf 1153044112905076798) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554793) (lf 9002866883166711824422) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671579275) (lf 16644333688) (lf 10671579275) (lf 10671579275)) (node (lf 8657575993) (lf 116553870213178) (lf 8657575993) (lf 8657575993)) (node (lf 8929278100447367282850) (lf 8781496930589865377800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099734106334) (lf 9445831941913494585394) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10920724715757726105608) (lf 10603446300) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8560262142083443753096) (lf 116007603994632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 8707709957593427836942) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 9445795923012080205892) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p32241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a62dd85eca24f1c943ad51258dae1c3a891c54309694486297875a908b23b442247ed91da1fb288fc6d50da215fa88ec90710820af2869d0d31209446e39587290afd446624987290cf9445e06f846ca22b123c2a084b4a227123c25a5111873212c2887c48108121112886c48f0961442e081825ca21305441e084e8a20f16d4882c5950bd9440e35186b10afd440638d83210e7543fe1238f5ca1fb14040b650fb8c721da287cc2db057943de0a9819aa1eb140486b50f382fe035c0cc484b90d6212a878c9071209433e19690cea1df152436683490ecd43b62a486cd06c21d9a875c8fb11f143a647e90e10941439e44d873b11da23f2872c3d911332264871c8fb10ed4386476889aa1bf152438c878f219e1d9c86ec8f921b723ec48447eb913223ec3f550d98b6a1dfa86bc14b02d9435634f86a90afd200645b88008feb23ec3fa50d3920e2182868c14b0dbe0b3a867c78f219b1c6439d50cb8d66432627c870e838700f40e150c78a820e6425950c580fa204e40988f30f7d430e2e285c309d143063058646a17f1b7c3c045858b0a1b9c2ed41e7836e17140f342638ae615dc0838262a17b15dc2b5806103c91fbe45b87eea1771fc440350b98b2a17aa857c5970bd5216e13390ae800b06b41278005038d202e42d880aa16f13f427450b58a0205ba859c4e702dd42c628086d30e2142be3978338853f06ec14f50ad8b461af234cc6e90d3142ae2ff822aa15317ec11b809b041909960dd8264a14f16ec838509f8b82427a852c6772119428e2da8646853f040c14f905ea143026c117820ca13f06ec16081e2a13b013409b509b904e201a438c8b510e142668358806a12f062c0595095877e0ff26a6c1ef1a99424e2fc861ea1230f04014508f813202ea846c103211706ec131508989ee13a2824c5970bd9079e03581e68e2b0134824470d8e1a134c38a48c191ca23023e6c8f50f99421e41587b320b142162b986468f5b1eb400550838b6a41da840c1af0566094242dc8e510b541fe3068530875f0e1c22083ae906f13dc25a47f191e620da3ddc7bb0fe141f63bb83688ec314ac22447598eb214643b0507b870e0eba83cc06b09d141de3bb8646a0eb16d42f650738b6a17aa471c8d111c5233e2fc81b10132109c467507180ca079282dc1e103c6005c2b58212919f416c10647b78f6e233a835c8f31025419e0da804f0b4e073282ec58b070600dc21383970d2a187a40bc5b50e0617aa3d9c7b3102d362e41788bf8abe1edc45f480591a22012033c38900ce11a42df83c69b13180430185309b0b19dc35e4d5d8e9a1c0c35e4829902a23d44144859904e21626acc8270f9534c61c3804f0b4e0eaa693c7770f5123861c3804f0b4e0eb2413c8f3104d11360a584fb02e1111e2268517088d04760da8221043a087c10a8d891af2349c6ac906720ba36142d381cd20ba36142d382211b1208746bc821f1a4e08546ac9067013217e413388e11a6204746ae829d1b16162c6c587351a6200cc0c680990bf23034835906f8c3e02ec836c8cd0fa722d43e9506b831a0e1c20b83ab075e13dc25a854314e51ebe1bc8a4c823b00cc0c68387013206c418380f7041e209c3d787cb0fca02ec08e8417092e0eba470c2670bf206c414d82a51ad235746c583070b161cd4338820f104e20ac3d787b310b2238441c83310d320b8c128505d843e349c10a8d59013208846c485f9036208746bc858d084e00dc82e906b1aba0c1c10788270f5e1f2c46380bb0c3e063439a8d31054a362a835c03707060a6c14e8d311b16063424d80bb072e41a63e7886f91ca21ba82ec21f1a4e00dc1108d89084e16341c1821d1af208546ac9067013217e40d881b5039a15942d28d8b0e6a187c46388cb0f5e1ecc413886f041e0e5c183849b1aba41746985067813217e40d881b5002200ac02781c90096361469883830b1a109c0c680bb0f961f3c3d787b3104e21bc1078397060e126c6ae905f1b154196465906391ca202a830c58f0072071a82fc67704c54176081826291771ecc45d855ea0b7187441388f3118d41660d8805b045e07723fcc9070ff1415e2cf8756a0ab19dc14e86c0a02f0be417182fb134d403617382fd137d390e7219017201a194480a4e43a02e404270cce431c320a3474e4e4385160a3c721501d80ae16b40ee5017a02e196c327901ca02f405c32a901aa0a702a4298505181461814109504f91d623b4432487b91de17ce46e887a8be317cc2b085f0a077153481d43eb87d60f742744c2d8c161922615cc2b185a13a2826c77d0c95412e81a81a107ff05fc01443f987fe13441fc5049870e12bc2d183aea08f1dd43d450458c12181c298504389fe05ba820c4ff02e1178e47d88988bc3178c2a985e0912705fc05547b98f72224a81fc12b02dd40f62a683bd081211fc236503b877a11c2326c60b0425192e326856b0c9540e6280817082e705dc191831682d305cc26a81688c3717e430d50378b5617ec31f5035829a05f40d050338b2e17a2310c6210c4e15fa818c6230c5215fa817c2d7067a40b612382bca057091c18e8292a05313d417486f4a04f195c3298fd6a04b2ecc55d81a713d52cd68128b3516c20b6c59f502593b6270c16b89ba966b0bb41708b34a047151c5eb409f813a027c29850218206098280fc1ad0385) (ReplayFast.packedGroup 6 0x18dc22a49078e3243ea47dc6d70e2123d601f8043096523ce0aa88ed80c613a2475c3a3221923962ce859f0e16138c1fa48dd829e00a2469c4fb21e523463c8917c9193154482548c58d9a45fa45ec2d720550a3614691928387164c0e148b98a7e433a45bc551221122d60dc905a916706bc85048b185f24032457c1f5203921ae0d6906084a713ec81f41d9835e07620d9c1b304a509460d98250849f06cc12741dd835e07720edc1af03b508360d8820c841f06c4107420b8362082a1cac38307290e5e1c18396838306b40e041c7835a071a250c48b09411276245849c8947122c25147678a921d9a0cac54b03291da62a487688ecb15243b2476d8a921db222dc54708b511662a3845888ab151c22a44578a8e115a0e2c1ad038906fe0d681be81fb21ac07e485790d6215a43fc8b710fd1f8645b87e08f7b22dc3de487d916e21f2005c8e500151f9e47287e68f8723943e1480991ea2022456c8f51191221e46e88869047237441144cb91da132a410c8ed104122ae47688ea8fc723ec3f147b191f61ec2441c8fb110520f647d883c90eb241c43a405d920e0172427c907109d20c6483883090bf217c46948a990be2312439c85f10e50eee45a83ba8fb722d43ed47c7916a1f1a426c8d110991fa646887e88abf23cc2af47ad91e61eb23ebc8f30fad157e45c855e914f22f42af451191661442452c8af0a2121fe458851090eb22ac28847e3915a1442265c8a709951f8645484ca8fbf2294265440790fe101a1ddc875077503f63f180fc8f7b1f8407e47b18fbe03f202ec7bd00b9002e3d8800aa3c316b40efc1af03bd35762cb8d5ca3bf007c845511189ee150488851ad828e066a3b5c5490ed540a63659028873f150c1cf50d98a9e43628d2c5012349442e27f91aca15306ec8855071836242a282fc1b720e141460dc9050a0ab169482a4d3d8376417a326c1b90c9907360da81cc874f0e1c1d343ad870e0eb233ec4930cf9042624a810883d306dc0f441e5836e07920f1c1b703c507860db81e08973123c25c44b3891e12ca25bc48f096d10561c5841487530e1c1d443ab870e0eaa236c54d08d90f1e1c483c6842706e4109446f8a9a11ba235c54d08d511c62a6847088e7153423947878a9e1e1a3bfc54f0efd1e0e2a78782823b047469e42618376098212ec1bb04b9097e0dd825ea04306ec8105171829640e20cfc551033d06662a88198833715440cd47818a9e1e023c2c54f0f09446639191708db31b6488c50a7836e429a81ac551206947760a2816aa3b7010c04941a18aa206828ecc3bf09d1475e1de848307f947562048448a3a743a4014419d8aa2067287bc36521ed474624283f6a39f15b42f551cd827a0afa1cfc48f0d6a0e7a86cc6dd21b1472e273816ca39315341de84e8a3270a1c1478e8aa1e705b40b88123229543a62a890f2913f0f8c274489b8d2a43a2444c091028e4102442c66b10f3464c43c449f89d6122c29f8619071e222424f889f113622dc4768901110a1cf40c58430911314fc0c481870e7a10c448088b7111143a6245853f065e43a28e3d1851201438e8718882a38b166c2f650e98e76046487451c391320f4a8e0d14d0ded46fe06b80db005146f61fc83f70b2e16e42f548f98d921e2c38c853f065e1a2c47c873aa37704ac8aa51b9a09e0e028dbd0d3070146d639387250afd46ce28d852f0ebd46c64768878a35f15fc86a86d10e1546b60a391ab812205aa482c6f911ce241c2a489050ecd20e64728838a3531b5c8d3c6ad0e1d436e38e854906aa1b343b34851a1b621428d2c6d70e25468e38e8355225d468624a84e8a22f15441de8483222d467e173919d8d961be2896c4fb225942fe2a88365217d466e0638028a333122c24f519787660f5a419c8dd1066090a8cac66d11d6464e47688d8a24713e489151918e2616e4274518f8f3e4636369870ea3170e3c1e947b5801622d43da512d8d7244b225ac48f0a8612d28c4c1fd1a85461e272816aa30b22dc44f51839b1a35040f78d509117241c44551818d5a1d6a8bec5490d9245f28bfc35f22d545f631c866b0ed643c446a517b857e21044305123891e448a8bcc4c1097e0afa8bbc48b09da04643488539094144462479110a18f123c86348db91ba236a8bac4d509ce1c3a77fced51dfe09e473151738a8a1d5a258c5d50df10e7e1cf84b0a2e3153c3cf86d30f0120de24785430d7220da891c6ab224545be77a84231b4944b62478543225945b60a38551033205c40b680d70242452a41ac86b106945ae0e882bea2d324348b3c8dd10654596247912c91f31bd4166c2cd11f1458e8758862a2c3453437a4125825a0494014515f8a861d7a8aec4090a61456e296844a859b23ec47442cb8596139c16651598e361a2c8abc3250e7545560a5915389f605b28a8c48b0d12128287bc51b0a2643da8a7c091208145362f188e8a297022c0428028a2931b2486f514782f2451615e9143862e4506421913f91f6214289ec48b071e127289dc71921d921064838840a27343c447348a3920e228c26551378db21b742bf44b589f612d2434c86b10d144d6486889191ba2242899c6b90a861d6a816c6cb05ba40b2898c4ed0a7e122c344873b0312128212ac2bb057e03e412a512f848e05ca896c12b096944ae27885d30df143ee2a4836321f5)) (q (ReplayFast.packedGroup 6 0x1e299dc5af03b94ce61b682cea66f18942bf533581461932986c6b326192076454881ca66705744c653318b82417a675c035037d30e66758c390aa2064c0c5837513f14cbe2808712857709fc1418ea285730aec26482b8a65b13f4280809282af05940ab532b806e0e5483480b4a65300bc80f532780d6019423650658b1e4c94832861c88c317fc2e084610c914c9601a901ea6474c8c71282891ced4c8e13982711c21450616d9140a64318f43b447658d921e443b2531f8cee098298ec47908f62ef298dc5ff0c5d03a623580e908e53ad67278eb505063e92982c05f02ca4c1298cc4f90a861aac88651ed8f1647b2906c54524194c5e1f7859900860eb2986c5010256445498684b6a4d313ac93453158b2a1674385531382020284014527d8e3a49f2925c4f10ba6492a988c4fb011604a40b5530f8ce24202986c6d702964c2e388816f2613010c2cc83ef0755399e2ea85d315dd353e0e8835f1db934fe6a78e911cce07c469f4d4fa61207ac0fb8d4ea61335ac0f68ee2a60f150c2a2907a9daf39ec0c98ddc9abf167c2d187589a8b357c0fd81ef1a89357e76b81ed1abd4c1601f8092a6070abc0818264a603038c078846ca5ff003c00f8130a5fb003400c8130a5f7260c2e9896aa5f3006c00e9136a5ef25ec4b5847b12dd3ea67d18fa90cb63e9297ad28d0bd5415e2a186b520ae4432979c1d11dd54bc65a58b91048e2dc2977c01f026d38ae9778e2b1d0e0a1c7074e2b850a0a0c71552ef9eb238941478e76a5db037c32452eb808a04da974c04d00514b9e025804f09654b962b785750c914b8e2b18648a5c3143422a52dba21a4b6c88952dfa0621d7233cc25f0cf619e43c052dda226443408192db809a04ba96cd03525ae0684464852d078a11b296bc4e502a211b496ac4110051431e27b90c6a37f011402484b28a174b2428548a7a36a1d72285d1bf07ff4b240cf819d02a20ffa1ddc71b0e7501662858403080a228c453805907754b4e2958442a5a312141fc52cf878a037423652cd8196067a965c5730d814a4e86d929525254b260be814d03354b1e13a82bca2ff05f48bf52c586a6050495b8179109220040ca52c38a8a18b43ae52c1a2ee04641918247107d230e2ee807d0f8e230a95fd1a310a2436a95ec17d0a61115e20184568f0714ac3c151ef82a247ba806c47d08060ecc806449f88fa127a930d2610df1470627691c109414aee38d86190e794ade0a092b6882b105429852b9848e0d4c1928f5ca51703449458194a4d314d41c79268a56f0d4c81652b590fe2402959c72b0f0d4ac6250883f907e0a4a957d0630f9d055e07f8156a55b15b436052ab8ba62342954c04d20f547d629a84032386196c8fa52a78a6a12821f0c3f107c213a2952c5b90b6e13a2951c47d21c94a8694691b4a53f14d4217888709414a362cb928c9017202c19a529d81be06621b8c5510a9e0dc294dc6910a6a458294cc38f2331471e8e390cca52f1b243658b74a52b212c488483fa30a20fa949c3552059450609e824706aa1b348d1914105794376413820c82731c641ad90f321ba1d9a099c139002204ca948c6890de94a3e27591f4917718e43b544079176101a946c5950eb1226e38c889aa517483c22c52898e3a0d643b35287915640a2942c04320f54a0e1c58530a2af1a548ab5281871e3f1293fc5b5223549f61ac920aa4f717fc2bf51578e36455a93cc8a710e20e5293bc1c710e6204293ac6430c8215fa939d113221a1d5c09492718b3e0eaa937c6cb05ba1bda936c0cb033149ae1e384e8a4d312744438430a4cf1274932d14d0de1498e37892618fc223c292fc38d089549762b686bca4b7168c1d34857862e215c4815259881a112a92bc6750d79495616e86f4a4a70ef42355251829605c2927d0e911a5493631091b50ead492e45591b120c149260488168a48f1b4433e50b389a642ca922c52d0891490e2d183aca4830ecc825523f81ba00a291ec3ad0b3e112291dc06503d148e62ec919ea46f484c3af52358da61c4a919d0d90bd948c63cf8723245f1b4c3bf522d821601bc0b4518789a2461a915c6cd23d548a62d3907aa44f139c0b85225828e05c2911c38d07f54886368825ea43f0fdc1c69198a43b0e3433f910ca437138c239521986ca066a872c38f0a6a43948cc5161a2c2128290bc049075548560a986df06ca0b3a909c52b0895484636f83650f0d483e44887fea41b46d4298520b8c721da2904c4c90de9481e205857e84b31b6c12c867ca40b0e841fb5203921243ac87948f989ea0bd447c52018e321b243b247df89160ff41fc83b1071a1f7c2f1849ca3ff007c097489987b2226424e4109829e0422233d04508ce10528cec2e9233947f61de846ca3f746d43ad51f9881a11128fbc043075123760aa88dca3eb0e3c8cc842b110f221c44e51c38a6a0e3c8e191988f731ee446f51f387a6438c21551f1820206628f7c14d005147b636491eb8e321d9a8f4c369033d042612b8108a3cf168c1d551e5a29a12728f1c40908d51b1631d84588d7f1b142b286bea327162480f517f829a04223dac7b5114d45f636f8780a21316641d550f38a7e1c6c193873aa0c3418437850cf8ba60f62850c7230f01418626283d2a0b71c8c3bf504b8806115281fc04d075540ae204846ca03b18e41af876aa01b) (ReplayFast.packedGroup 6 0x133c29853c989da13c45e153c78bc6454291fc0d9247d4f1687088a4a78716940e64363a7860d6c1b18b0ea7872e541ab8b2ca50f4a1c47e53c18b3a1aea9dfc3c508e54ef6391875ca77715341de9088a3cb176429a838f23c94ee62cf92a8a76f0ef439f52558d9649529dac59d27674c6c959862ea597158c965535f91ea05aa5acc33f0c760e0433588db10cd2a861a3834116b12a5e9af8a9715414ec6195868b0e754ebe1c091630e714eb631d93ab0f7219a29d5c63b08ad46568ca86f8a7531a2c30c87389e4b3e2479283071ea92d065a0868b0d122cea5a0cb410d222eba9d3c389092213a29d2c54f091e150c391809ea74702fc0628028a3bb13ec09191dca3cb13b48f253a19f423ecc2138dbca73f133426d816aa73b133426d816ca397134c8e5406d829201b29cdc1bb036e0b429ccc4d90926422c1684fb182963ec40b84a9786822a5a9cbc3fd07ee166483d5395921244fc18b5393891614d43f1539188ae020e3dc866a8103020400080828de71bcc25f86faa71f11f42e990e4a3cb479437d43d988fa0f629c6c48323f90f6629a838f09ea44ac2e988e911de178c2f9919902b60f629c5c53525312a5e19e8343152d4aee29d92baa54713ac95150e589d643928e1c4eb238523962ca88e4a70313d49c05389834a30429acc34926b140de1b19036902f165c40b530f84de4c3a80ec6cd203946760a6819885770a1c15d49078f1a241a3dec4f52339123624687bc81fb123407e47b1891a1ec29c2c79327094df62a7937c8a1f168c28743158e320c529c3c5b52171055e02f8156a433054c90c41c3835a070a1cfc4f7073d4e1638e83430ecf1b243b352d588e211bc1e292d4a707236c3365089891e4222233c531014a119a031c06307be0f1a9c0c6cb05d21bda9bfc14702e243a48a5537d89220e2428086d309d14dee19092baa6f33e246d884271f054dde35687589d833b049bb828105163a4a9bbcf891fc20a1474f4fb189a60b42760cfb11d8209f47f050e78d2a439c2505375921243ac86651838d1240526c6d1831b1a07f40fd8e94a6e70e1c2bc856709f612cc886812b0d794dc60b284e89e1b38ac71e826b1c353aee297875c9b1b363478681ed1d754bee97d897aa6db153c248838926ab1b7c9aa528188ee4a029b0c4f909654d5e280849107121b5c9aac14b09d14d4e0a982d2a1df15fc877898312ca1e544c586d30a9e259424883892692140427481471ecd4d2648e90bb835224b27cac6ad0a02463a7b3d0bb12593aa67ca8ea904d63d9a877c79d12c91cfe06c841108d9180698d862f0c021dfa287c4af07590c563c790ee86270c5428783128e731ce4283873e875f01242cf83ae932707444c950dd8c2215fa85dc1a5126922be0d788ae9a43069455f4cf9830e26724d1c1a9134533de2dd81e2985700d46154cdb927624e48a54bf997f2336c6344cf5901e1f1c03c4cdb980207ec6664ca380fa325e3e3880e99031484289875f18a3153c3d34c43806a025c615d35d038d30460d189d6981316ec0f44b858f521d6a588d3551555233e2c688ce94c716ec03081e8949b17e4106423da6c2137c2a784e10aa208f41b68b1114c6330c10e8a4d18da30241694b118aa2153c11e836d04ce137426f84e1099e2c5c5888217043a088c1128c9718da30ac67b80990bf200d4106882b20c6163c0e34a638aa22c449b6854f0aa22aac1ab8b84847b4d0411e436f849e42ec0e3423d86de4d8426f84e1047a0b4c5318cc318da30260fc81f719ea4da4604436fa6c2153c2a8836f047a298c526ccc318da07ac0fc81f7182108f611e8215043e08845318cdb1986325c1bc84df099e13742708c2b013233dc2fc8cdb04ce29346588307066221641074a4d89be133c26e84e11856336c2908513053a0a6c3af8c51031a2932531c54f0aa22c44531935326ad30f62e081e290bb18f45934335866a02cc3e9885c965f17ec11890dc80cb01940f04a6394c62c469a48b1094c7153c2a8935715320d8c5c2423d847a2cbc2a6854f0c961cbc3d38c811886348467880e3187a062c651863d0c72298a651c54d0a9e299431d8a769903153c6408be70a9e1e6c5db4c818f1a1e3c5d84b2f8e5e153c3d38c810a9e2cba640cc4319e2038c61e818b14351e8631b8b22847b1e849a0823d0e5e153c3d38cff165f2c5c3cd878f165d1e869a0823d19b61e849b04c398bee18723d0c72f0a9a153c3258cf9046e325c10a821b18da33dc39a873319f633fc3d08cc30e0607e467a423d8a9a153c640823d0466192c651821918714db61ac8363153140de1a78361160d32069ab8b118a9e15446408b11069e2a1a640c54f0aa20d041a18a8c98e7114c81b4c11a6da32025fccbf903fa07dc6394bf9982207e45fc536f80c207929b6c1e303c216ec0308c10a6d701840f0536980c24d9e2dd81e4958b18e431b8ac495932b2431e8af2a6cb015403c53638792121a9b0cae50aa24d6c540535f869e0d241a18a90a6bb4abc059535b834a282a9acc36106aa2a629abc54f0aa22c34544835b16354cee02b933aa6ab0d4c5c2535386ae0d64555535180c24d3e2e081e4a69b08cc04d820ca6971e543cd8beca693153c2a89347869a0d2c19f8aa0a68b015c0ef534380b608ec99d53418a9e15441b6533f8a9a153c325533d82c2))) (q (q (ReplayFast.packedGroup 6 0x299c53783c90dc617c47c98faf0eee286c7d6863b14c2479452d92638a8a03243169446a3cb13c423e92991f46042c07981689393150c2a28a6714b61a448f2462184b218843af49c79392271a8afc2ef05f20bec4d2515189fe04a402842d5837606dc16a48fda8721f7c0d288fd14ce13b4a368a3105c629bc9ad86cb0baa467c47388411b16286a47ed46d14620b8c47e8341013e44b4512831d256e2104430838091fb069451d47df834a29522bdc5d52859110e2ea866a83a71ae48af409fa5222ed4948854b03a6027c245868909da23f4a2c8bb10fbe2d7c0a086cb088612042428ba717320ecc2e99262888713b434485370af62e642e984428af713b43448537012213fc2bd47df83a623f49488bb1013e1a24a2c946d1732174c37187ab09da14dc5c090f3120246148a880c90be2061c6e9457b8fbe1724378816911d2042c9e344438de2499c474838d0bc643aca2f915103121ce204fd29111fa2eac0e986e3013e110c37187ab252217c4a338bb11cce3eba221d4590dc6074c04f87ab252246ec2f88b3d1762399c197943a813f1214863812902564444968809f0b2e15ea04fc4fb0a82123c86383990122110c09183f709ba424404f840d289d4ea6a0f88e921d64ea20e9d45b2522074c4eb945917422eac29f868909da2ec48308b99012213fca388b5f0d9605a40859151112e178c44588e9162e1bc49fc85c923ae2e9aa38c68917624184a37cb9928db052c8a7546b815a063a47ed45b25224e244ca41d3a522074ca2c8ba1167a0cbc3458bb1275223f44559469a83e2b928b5d3f9162d21fe8ee8028897745ac47341d3a8b24e249488ba1176246eca338ae516be2e040a085d512c6257c29f81750a960c9c38d835303a64aec91c919f11ee24045cc84bb0ff221fc0ca84010806032c9c68ba6a2d7210458b8d8b82820d748b541d38e36050419381750d960d4c8a2824d0a7e239c47487f91082213c8758195057e0c64879873d03a2074c2fc809b041a1a1c6c5546796be0b9c572546588f6518e1d9946181a218eca184045808a04c2a2fc6130192111aa2ec47b232d516e0d19459a522291a815c4812055515e1ab8b1aa8ab174c2ec8ae6a8a705040ca542985e650a2a28d06708951b161d986c4a80714dca01544f890a0e64222529988fa4a62a10c245039e0b42948d1012841495e2769290a20344040d28a31068e0b8c0d2925707024f761908a3aa4af06945058141068e0b8c365886110820afc0e88a1aa47313c491c5101a4ae50e48dd81a52202435c27f8a6714aa1a245058a3b05f217641a08321285944069ee8a6721c214dc34488fd220228eaa26c02f03892e365368a59071e297a5c3cb87171a2e2291ed23d0889512e0938168a7bb042c9ee8a66a8931a248804b0586962c12a23c40909021122a22c589038d510e2728170a883201c0e353f7884e26628dfc593038d23d61c793f7248101461d088f5237e4b9c028524188ee49029eec53727b950a62ec86f2a5a30e6404892d0a4af50a40d2925714e550f623d866aa86f13c42e983b309164982a16d1b90de5495e195868b0dc61eaca1686bf24ad50b6a16943706560694a1c8a6f09f61b8ca1e943fa2220e640488485237950f637187ab0be2399ca1dc3391fb950e60d381a5133950de0d28a5aa86b14dc880525786723f9a221c52b0a3244441cc92570b3a110aa19c329147d50c633587b908b148262609208a85f117c274542da85206941778a3b14e60d04190871b0a7650ae8b193b0a15b12cc8569112a8530694512442b8a761cf4286842aa84f019c27446fb8ba613c445586fb098a44aa830c47d20c150960d3899ca84718645375421834a29caa0fc2f328192b7e2ea85d315bd4fde9fb941ea0c314d41c785d320c1507e27685350939507637091d8a8370be41718ad6a833167c1d3506189e24182a0bc3670f01458e8b18380a82b0ef42419396a8270be41c054118d6e1a9c2bf540f871e3e822f4d0d90bd1499e2769266a31711f48c55061893a22742f185f311d24182a06c5d50de5502e8d883d2a8133f142138dc0a1230e2484852998a6a174c94c91c30bc61314474912aa80f167c2ca83f4a43b1f343e046fb915646c437d921d07a52e361c78b8ca80b1b7c3bf54038226439a37ac6cb05c61bd2a00c5950bd14ffe201939295430d3c55050c5915e015c86253fd8d121cea81dc48320754fee2e9847d0cd54fe623c80d12755483e23c80d1032a483c9d553f79122227235ec403111621d4261c4c3209515ee2bd86bca7eb4fd41a58341161d4fd65c093f386ae2c5a9f8c047278549762b0925ca7df3e341448e96a6474c8c7458f4b04ee38ba9f6c1e90786170423953d98ac24f629f5c5670ade17a28b0d2a50bd11b6e276916085970b4c16586db211548a60279228a71f05740b0938e93930e3c4e448a5899622929f4cd5f074d4f9e364871d06b6241297ad0d925e94f9602581cca7c70fcc2f85303a6060aa29f0c6e10db640c29efc1e103c601a486145058152084a218c3c1211110b6216850508614e0e26984d505a123fe9c188fea2130f9c88453dd89da45429edc59f0c0618ba9ecc56b0c5d4f5e39a900ea7ab19d439653d380ee058a749cfab1d2607ec6b6414f85960b4c0a7908aa7a3168c9e7c04920f54f3636f8784a797) (ReplayFast.packedGroup 6 0x4ea2a40c0a3042551fe020947d8b360732a3dc495091e04da9afc4fb02524d7aa3cc67704bd4f9615293e4a8ef0154a3ac02d00f9459627d916480a313dc0284ea39d463a1c7b1827d1eb13a8ea3a8ea304d63e32a3ac26904e23a5aa39c24705b23b42a38c1d1048551be280870ea8db00cc0c680b2a8cf025c05b546380c2024aa30ce1104f63a5a935d0c324d54dde19b9376a8bf150c39187569cb7396c7db82831d8d516e080812ea8b3123c24986c2a87f0d3445d540d86d250326c5c6cb05ce362aa1dc6df0f0d50a636f82130c1a1dfa89ac4e50331116e3b5913508b550360a3819ea7eb00b42c1842727cf0f3c1ca53db9c5e38f41458e10a2db45b40be937ea1bf12fc86f415582aa0b3a4a6c94d2757052c36b939aa717179c2f2911a91d71abc27c88eaa6f711e49d54a9795422a5a8cec79b26f5239627e88e4886b10d49ed460f89d64e2a284c17d23391416307850480b3142402c51f588f647d2939c54324e54b5e0a692d6913313ac44c537b8a764dea90dd21b0f094ede2f2870aa6b7102c30848338cee1b0a3ffc8330ffd4be698b8043075a168c38852998bca0efc1fa52938b4a1b0a948c5e50e254a0e39b82810e79499638c873ca4c312542498260a4ab0f0c236524985ca2312571cac301a22b8a88ac4f92229479636b82a90e1a1c3c2cd84d509fa44a4168468f8d1e1ed28aec483276d433e1c790ce96a30d5c5a8514d881a02aa766c49125053abe17c940c8ffb174c331474f89021b1e204846e897718b43af444d8d224952150c49509260992084c54d22b9027e371809f0d8e4a4415087fd07920424226806f12ca258459e8ae50bb20bcc06484bb02ca291c757854511a610342f88faf1b6e062c7c3874f01e6112225dcae505e6176452384bb1d5f2eac43dc69122ee453437944bb95ca17644b089650792151437184fb222a12cc33f86a50d6a0e3425d83b107662e9c24091e324ea1ea42f88eae897713c4379887b07a911363638109167a1ff42268bab0d2212eca148ae489771b1c5d5810923ca2cf2226c44d0d8e12ea226c44d2521361e6c38eb303da3c12084c6c7021212ee5af84bb0ff9042604f9291054244b43fe83c90a8a1b1c924896101da03cc045923d071614b42068ecd2296059c0845249a522027c3fe82a10d8e2ec42e9924908ea12045d387fd07661b1c5d885d328b149265d88169024e44b41e48545019248f42048ba708f6518c58b521fa4ca12828f2c8e90bc645dc52347fd85424d6c242929109fe02443fe86c70a9649448f28b5f17622eac0a085392492042c57284ed09161b2c2ea921ea4934924948521f85ce4f1c93088e90762178c90f4ecda4a2435c0458085024200a420680c124791ff694882a10dc613eca1f935a85431b1c1508ba08df7494486b806f02164a8a150d2930df61b1c1508b3d17622eac34890608df71b1c5d092931d9a027c363929125f213ec2a18a4717622d7c0ba847d05ba1bec3fe88d925322c5a9b6c5f11f5d4a6636584f10ba61be4473884102820d740ca82bf04764fea766c6c71742027c94892930d8e4be476684f115ca2edc17985d927ce2e028b5c3c309d13b3604f85432522052c27d9293079213c498886c725f2123c371854f0e461b7c9b6896115ca291c274945505e605d41d88bb10be211f437d888f22d62e9c1e283c31d9a23bc2f983d707a601bc1c691dd221a00a435286b5082240c42bf927504221842766c47d15ca0bcc27d86fb11b21ff44b084f1091e50a494c867f0992444c0918029082214c405393fb162e4fd40f28195047608dc76652f9a25a2cf294cc5d905e61be2949c6c725322edc1508b3d25f22d7c0a0929317014be694886c728dd4b1695285eaa53701341fb529985421b1c5d08b99167a291c94c8b5f0d960b749628bab09da046494d52c58d8e027c94882a11742291c94c8bb116be05040ba8091167a25844b2854323ba0e7c8a892f900524e945c08353258a032c07a848328754be60a0854f162e0d749078ba701ba4e340a48431081e4be2a2cd461162d513e1f380f4a53351b49484eaf9ba6061c72b4dcb8e3a1fe2150c09f0d8e4a44a2782a1148d12ee57286cb0d8e48e417384ba85432e848968bab071e0f2437182a102d22b94037808b0bb20ea45d885f108fa4a8c7f8818701de372a150cba1225a2eac1c784f107921b8c085812707522ec42e9847d25464a6457285f103ee3fc475782a101e23f1c0c58dcaa89f1b1c9ad8bb115ca1b1c948809109fe49445af86cb013e44b45d584ed05ce12ec9e3543b974e50b69078b16a78f17548cf538f828a04840b5535b8d8e2e62968c11109412cee0888b3aa56f004c012812ea5234e248f243d9a71e0f62933c409259d489e2cf907aa3cb1b1c5234acd959a26ac17989b6959b0bd417e8acc960b012c09b450f809a143a1a3c34716093eb6268846c9393134c913490582960daa47ec4b323ce444a363d35b034a1b1c17c88fd0bb213c453a93e714751fe636489048d8f0694a1c809f0a9e0be447e85d909e224b44948a3b14de05e41a08fad144a0c744e4857b070219fc348886110ca299c3fc8841115646c424784fb256e44ac88691130df628c436384c9098a0e34026812308ea11ec0a584e9032a0f5453083c5019601bc01493a501e93eb604f85d9225a)) (q (ReplayFast.packedGroup 6 0x2444434892d063e24ecaacc2df0701555e1a18768aaab051c9be47698e3a18dc3b4555386ca4462aa8c4ef0656500aa9cc4f90d6612da786c6b309f654e274bce2b1e1a09b413b8e96a74f1b5c2a88153274d3aee28d8ebaaa9f2cb419f8b94a5434a843ae554d8a86443242fc85f105d552e36b86df0f5118fe2fb863eaa630a14a26408187a20202203c3b3076a101a901c547080621d4a9851ed8f1647b43449202a2a704ac8a9554991a62c92aa3d5471c5e0584697554782ba056c6b1554583a23b72aa1c0df222e14b40ce55418a8a0422a9fc3690a1543e61aa86cd21f2436aa9ec90d11224902a9dc5d30ff15416355875aa5c304cc71f4765876611ec31b92e10ec9537e087853929bd1a9e3539504a557117c3255295869a4aaa87cd295027a091c87c5539825612da9fdc04d22111ee61d984770c764fec3dc904aaa6f04aca805535a4b60e9ca99c5990e1954c6440842ea56b4ad495d552f828e0da40cd5099a1324ca2935d07924d54af624a92bcaa5b1b5c274483f8d2220fa428c6cd0e3a468c428876c9dd33ba472f82791da154ae72f82771da1549629b9524aa5349440f15249827a492295bc841205d36262a1848f26321aac891870d21920e1c2cc804d256e137c36a86d128b615fc8da8d88aa4f15b4370908b059d4b0634882dd258120fe8bb8323023220fa974c091229e52e40b4814525d13d567aa865b1ea51b9e44786e72815161e0188586a7171b4c27e938b0e25549627584a0aa474fbc6a454b5890a112293fc6d3296a49fc3c055218a9e30f49ef8527245d3b2e0e883511d960c1c7765143a2860ae2a8fc1e3187a1b7482d551d83c601940f0856f001a0ffa766c853108a0ae20c0c023004e0604766551b80ee044487245ef8ada17ba3f5c7eb02c543fe19e90fea28f091c8a34d899b121d5a940c3c928324a02a50c26f2941207621d91088bc3197437583d103fa17823eec5ad03e6016c117881c8c7f194c2d7845301aa18fc42f87dcaa3313ec8865217879210ec90b55178a9e1ea2938c04324e148d63cf9234aa2b1e7404f551385f22b3aa88c1a91449543e90c852f242154368f784e8aa171b5c28091a520921c3aa84c71d0ed107fe0e881fe906b20d444a5507908a45e2a82c72504b1540e0889198a5a313f48c6521b8a724b423c1c783243554063599114a9ff049488954fd8a8614c2a7dc50122d953e636a86d1206153de3599164a9eb4a942f650e78a6e13ac87351c989fa4722a79c14521f953c6296851b090a0e740638444a46f15143169236a9df13f41fe52c58b364b129f2c5a527c94f9e27483e302e1161e2c393e68ccf18643334559a0d6209c82c8559116553b626e84d109ca135c95283e30bd953ae7988ef3045e37f279fcf3f045e3c1a732d4eb1cca07d46c354eb837a07ec6c3481d83ba20742ed54e98b2a18baa73cfe51e6e08c477c54e58d221b6a8a4c5370d124522880c72f220120ce36b8501234a1c3c2cb8832a9c718ec12154e1828a048487e54df8d220bd436d54dd867a1cea7bdc26b1ef5536e2fc9086958317e404c80bb1ab2083255bc49321152ad60a38198950f2a1c560869515692a1e3458691156d2a161a38a8715220cfc5424a87867a0d1454354d9879e4caa9aac54f26a92eee0a488ec868f0d041a34bad884e4caa5a0cb4117762eb434a8b3ea89b1644a2654d7961a2a241a98b06a9ab052c0a38366a9a716dc95283eb075a13e42f850b78bda17ac36b90b6a04f534c8138fcd0c9e3f3aa69cfd11fb219747ef54d181c60662a5dc4f90a8652eaa67cf8f1d4a07ac77c51f1828e05c49bf80e723e14f5e0bf8198a02b4f5c80a46e9a99e1bbc3748fdaa99f3f9c3758fdca7df07dc0f88e60a7b73bc40f58e9aa4ef00f493b8394a5eb1c8c97a428da7b60a349f74899851639da13ac2751d4520e641c826f050a39e241cce8b04f23d2a1b7c38f11310016002882b041e000c004836e800b418c41c8004a99b163c99254cb8dae0b3aa64c14b059d531e87a9171007e04daa62c5610b761b0c388528b87664a2a9cac247272a436a67eccfd27be3c02a61c71b064e05dc18b520b8e32482aa60d0bf0a5e486242bc06b03c91cee38d88570e7552f60e894bd070142f68b890f50296140436987230f3e463c91791a50d3e1aa414f85b50afe42f416854bf83a252f64308841057152ee3ad870d0e1e16dc8da54b98292022482054b7a1a6436a93cc5950e19466e061919a9b970d646e54383870649e22c2c65b0b09421e84388b2a96b1b4c3c254b38eee192a209c4130c2214bc05550dd8922124c292852721b952c65d88bb70f1a2ed2a57c5990759523e2fc934ca79f16649e7548da91e522ca468791176d52b604c94ab8bf2083aa54c5bb294f079c0f4806909d15296147886aa2031e6488054a38ca630e2a50c6710365527e04d907101aa1f6c416549d8b120712a4dc1eb0389526629781a0a92f13fc848802901120fdaa25d2c90a16452ca2554958292036c0cc51f9812213fc2a08399218e12148a883f70246424406091f89c5b38b414182771eb538b671f826b1c59046e07b811aa92736041e78fcaa923103c239548f97662f8c3ca8beaa91b2ec4a45c7930f3a2f9aa44c24703a23b4aa43c25d215204140b5548582020602a41d3d921714ea63cb832f0d16) (q (ReplayFast.packedGroup 6 0x51ea003cc930676073c5f7848909b2136c08f8c490ab60b4464782b3294219c498780f9000e03ec0ef85af0b660e5c2d88ca109321f8442a83190e361a6483e8ca6872f0e5c20d84250d3a1a6c38d86e50dda22922adc493092a0a5c845411f82ba061c24d811e856f124c24a8299211506ce0e0807f193200f440787c703d620645fe407f902222a440787c703d606f4247849500fe308c01a855b056e33ac5fe805719ea01e40d98c4899d7124c2479317193a16b46758c9b102a0f242ee85df0cc2197437186eb194e327c652874b27812056292848f0a2a2052675c48f07d20ea42c2c43904550ade40787c700fe308c2ad8811115200040f5848f056e33ac5fe931707d247dc64e9243075a10e42d68ca50ac2158c64f86eb0b0a176c653864f20ee3282675c03503d6206602b933c856f01fc611803503d60adc2adc043009a2ff4624805719e90ade64d88111152203c3e38525091e145415b8c9d0b5a156c1e48815a47a0ea22adc5dd0cba089464f42b7891e4c5ca578bfd0792015c03e407f902222a440787c703d6123c024855b19360adc64e9317295e2ff41e4802f00ae058403f455b8092123c40e843b193a4f441d485ad194a0f2437585de856f123c1d78c9f009216b432e85dd0bb60f243759243194907060f581c103d6123c2ad400183d6073c24784d909b60b4c0ec8001102a202415b855b8b26163c64c8c9f075e33ac61142b78002206442688151012136426d81cf05a6076464a82b703d6123c24a949b005600e4624837705fe06ce0ac81308003136426d81cf05a6076464a82b703d6123c0d987f1100e00048f081df193a154ca4d803d005e326498b8bfc800307ac247800100ae526ca4e8bfd0b26076e64e931719310766133826b24c2323a0d9cc95056e07ac0d981db268a08e45fe80e7187d06ce64a82b709b2136c0e782d303d6156cab38c8f0366420400381d9067e0d5c29484db03362a4aab3c4d909b6073c16982a08f471ddc3d15565989e057c60153cb899a4f2a67ac1ed005e0a0c0af8cf5293555862a0844884a7052c129513d88a64d0c40d87db01a93dee1428f7a9fff109c6804a7b85f20b8c53d4ea38b3a5162568c2f715a1386e2b085630c8d37562118d049b9b13ac89e4db59b6a37347fa84231ffd37462a684d708ca14c26dcc52508d536d66da9009084237526dac41f084e374244ccdb5113236e215dc367280a0db2146c28d1c360aec70982851c8d20e65cf838f175d09d613a88391d4536ce0a582d09133107c6d9427584ea2262855c647218242aa70dc28d057609f41408e1aaaaf00bc0df8c9700fd54c63db861e8aab155410748298bf608c499d8829041918fe02d823b012e18faa81c7a90f4e1c0c3af54d7820604c2a53d2752461202e40581c6a93f08dca4f5463950a535a867c47d219d15ee3ce857aa3eb0ecc8fa5365805a4d92428c35510a150fe2779502a84b163c84953eb8f2a50fa9ccc4952731486e0fb9530a40313bc90d486b851221aa3c5c78b24014ec6020946291d715044754059870a0162310c5450c41433e27690cea43f13b490f457b85f215ea35ec5470d794eb623c93aca72311e49c851f589d647d2939c4fb24e5110e3ce8442a733136c9cc528f8f324ec28afc535251d3abe3ce8eae889b13b422651578a6e455a566d15f15990dc61b894a6a0f301a483c53738daa16ec9975361828e4c44285486d8bf20264436887110e6209c46687d5041e187c19380baa6934bec95794cca5f700d421180b6a5ef0a64972c1071a79482e13190449cbf3a440fa8e5ea32f197c3298fb4804706e4007802301460ffa8c1c15b1c7940162c793288597054c1654ff182ba0bfa4d1c9a31ecf4e24a128a46934727fc4d18aa69d2f15948e7496f8f360d34905496b826e00a40a488d2830306044ac4765911e242c3b2494b8122410a4a2c09107f5250e2eb91968d7715049b0457d8bb23b8a2bcc579289106064b28181125a06a448e81a5111224d22bcc2cd24ad15be27f93548acf1e54aab41819ece260c35d81810a860e1c2b784fb221a19fc259810b225a3d9c4b2856727d64bec4a5937305de558c379895111d215d641e88bc8adf4d244b245678aea15e42be856f0ace3a5a0c0c97b03024bdc24391831ece4fac4b790050c7625ac1c385d31fe2250c1c78944a00b3d9c97b848727d625ac2e992e52009060649686bb0a8a25948c18f6727d625bc2ba85790afa15bc2b3831f25f64bdc4bd90ef26e6153c39181812ac225441718b5912914dce2bc857d0ace15d42b7897b21de25bc4c586450f5218dc80951839ece260a35dcf67130615e42be85670aea15bc7b389650f564dcc4bd90ef0d764fac97d8987230625ca9b9c97b1ece260c2bc857d0ace15d42b790ef1ece4facab2937325f6247417d8faeaacb15e42be85670aea15bc8778f6727d6121c97b92fb200d4ad638d854708064ad29b9c54126e5558e248838909f64d52ab0c5750ade1924a87555f86ca52660a9819ea8c30d9485f815329314e9e9d389509d2f43bc4bd4e2b9d2e38ac137827928c12266751955d113220e2aaecea3050220e2aadc32725753d9e7b38964a17714bc3ab4f679ece42ecaae955b12f555761a1898b2aaa2472aadd0bb123a15442ba85790afa15bc2b3955526ae43bc4c5895121b6) (ReplayFast.packedGroup 6 0xcfc391833909320cac394825f21fe2c2a1a3c347068a2c3a1a3c347067628a454885dd035226f22eec52f235916ce025947c8b571ca4280814b21a2157e846816c893312642af85aa8b631dec3b78fc28b571c8c2c245a9845e08dc77b4585834a2af22afc55f0e462e4a2afc4990e5214bc90c825f0e46109419c855f048e2dca2afc52f24321c8c5b9872b0e461c5c16b833d225e3d74429877b108a3d8415c8b2b0ab708ec1188ded29023c6a2abc84f10c112663918a728923149c2a7814b0a0246949c592a52a1512260fd8e60884b0c74a19441b865a0c8451043af892a2ada1cbc61911fe46721bdc2d706420dce1238f4a86af31140f68c46838307047ff8d0c866b136426d82ce85ff316468d849b1a090ade39a8d16854314942478515245223841f3844883bf4e749d841dba13629320ecc035006631120e2c48f09ae1334913941900860ff20e0c4211ba906f62c881c683671f9c08d41af83e220a20d6c735180505760b8815c826b136c2668170810305c409a4001800231841108c9f043a324c293851519220204652875f0e6a06b41bc8aea835b0004630821d1926088464f8081194a1cd46488281035a2ff410f8c23005a06d429284d909b613340f881fd18fa327485385bb0b3630fc86e8097225217ac3878cf703ca00340e681af192a0b3c1b9829b066a063462441af8eee4e343254081992206b45fe800118c2087c611802d043a324c26d84cd27ca31240b7827f031a057c4c8898d053a07c40fe8c8f18fa327408d90a70fd230fc3e88080835b039c0008c61035e4f946528c91008206d429485270a4a124424784950a2a087c10e82210156324c3af8c9f00520a0439a8061035a31f464f8c2319220004630852509b2136c28a8c990896109c5a2829b05a2323c1598b6a835f30fc648800118c201040da85290a4a1244247849509b2136c624821f043a088461180ab1926327c04b8033031a00a4029806118fa06bc0d993c3053a0b4464782b301ee280c490800b03e61f3c64e80bb262e109c64c41b3993e324c293848f0a2a32943af8735142229b40f9849b03b506b691488e107d211220aec48f092a04c208fc043244d020604b946c808b16d402240018002324203fc491092a06dc03080290a52149407680e70155011624984910b2a49ea000c07f19260de40008c7d008a32849a88bfd0b8206dc249849109ae136426680810bfe15fc2ca859d0b3e3274652871119320fec37583cf1739020626b8525010206f403f9301045502060008c7d008a32849a88bfd03ee170403f8c930a4e14540408ca706f603e464f875d0e662baa07cc5ff0c9102060008c7d008a32849a88bfd03ee170403f8c93037a192c32487770bfe32541b9852909b608ac5618adb29a20d5c53e4045800231f402290a720be32742d481f901d6326c32b80e702b90116022863100fe324c0008c7d0a4a135c61f847301f232742dd936f17fa07dc04040f989ae14943188473187e011403f8c9303f202061bc8ae2808b135c292863101f202040e08bfd03ee06cc0e08bfd03ee18c40008c7d0a4e011464e8cf7242229e453f863b150501160e08bfd03ee00bc040807f192601140d685890b560574a4e880706f2047a0e0c0810c6201fc649800118fa149c9b7936b0b7632740fc81b324220de453e41b395ea2b2c31d8b00823f16ac31885270926125426c811f0f0e070458a8941151218cc2af8365160e09940d98b0c838318c426c85270f0e124c24a86350c762574551855f06ca2d741328b7d03670934647415d808a2ff4017949d102222a42c4807f037a123c2ed85dd0dd60f241e883cf194a326c64c924324b601242c2411f96362ea431d8bb8810318c429284d7010203e623980eb08d5020603f8c93010232740fc80f906f22b0a07cc081193a18f431c81f915e502060008c7d0b764dbc5fe81f7158a2b2203fc223008a308c01a80f917fa07dc03f8c9d293a203c3e38c9d17fa057461f8161010203ac64d407f81f22ff40fb8c23006a01fc022800118fa429c61f8055012e047c0aec16126c9047e0d687bf0f8220240e2944d0aae32943d682990546323c07b8c4881f3000463e8061023e000463e807f00c206dc29485250922125407c82a3007e00a40ae90a70155057665284d9099a327438886eb15f503e66118c49273a061c999407f80fe31240ae807f273a000463e80f917fa018402289a5023f07e49b38c9c81f301fc624804509b6133403781f702be05bc4d2407f891e04cc26d84cd092a04dc01f8170808b124c133828304d631248468c8e800f1d4c7514001839e0004133939903b100060f5848f0382203c3e380010b26163c2c885891932327c6528c9d075e4c5c6118bfd006a015c03e80790792057c2878c488003124c24a800105620acc1328c8e8003000461180070446324a003c00118460704406884d03d6123c24a8379023e0bfc6248159008900060e0807f193200f4407880d11c621343f488070fe241ac00081eb0366001c07c8c8f03be0ac42478379023e0bfc6248159007e535a0efc1eb00020704403906b0fe2203c03f8c99007a06cc40687e911c6001c07c82a1191d047e1bc8ff081f3062c15981cf09b2136c12282d11405001e4388c93000e329415b8c8f01f231240ae80fb830e046a07cc03f0546))))) (q (q (q (ReplayFast.packedGroup 6 0x264247922915222fdc6098035016e1f3c3ea90630f6e216a548c0e7091e48a400080eb01c62a1c5418099005a02dc3e787d520c61f0c3db8a9114f2429c2cc8c5f074e4aa402b83c9153731140ad807a94f331bc1fe8a7918e12a4607580e7091e216c68685811912429c1fe8d1314f30f4453c458180ae07b403e901f079216041d3485b8b1e509442d81c6950f0004247922904562a0e04c848f2452489ca0c93b9038a004c01583c902d6429c02280b70f9e1f2c3e18827114a25b460a8c7500ae07b403e496d8bf608c410648a597f6311c0ad818713311f7e07380eb09d222946068d0101c6149428a844507ee1f7c5de83cf1a162f3407380eb01c6149428a844507ee25b253fc09903da20a24b6c0eb214e32140738c0d12da16d48e28c6f03da2bc24b6c52508d6343c5e4863b163d1f7e07380eb09d222946068d0114fe0fdc065848f0382109c4b68a8317321f7c58e8bc1275a08941be8cde95074144000848f079e0e3c6858971214e01146428d0f04622c924b6cbc5071e2f6a452c4e914fe038c07585250a2a111407383f714f22a0c60583d11a0622940e0847708fa2f544bb804508d522960738c0b07a2340c07180eb0a4a14542228bcd263a2e844b68bc908d6037c58f8045155e34141a5865f19e622946844a8381d6039c07185250a2a111421083cd0796303c5e680e301d6149428a844501ce4c745d0896d179211ac06f8b1f008a2abc609834b0cbe301c4528c1894ff038c07585250a2a111407383f718622fc461783cd14f32f145cc931d17821f7e06f87df1559288634f867c942318b408f49f78a8a11224f9c02d2189275658b8b270f3a2ca24e6c4f9075926f612d867c934b2c5c59389918f362caa4aec7770f4d253636b8368928313e427449218a824752452c77706d9214e2cd85ea8fc313f41fb47298b8230f40f2806b216d1b9696d81328d3b0a3484682748c6b3f0c7b2830f1e6d16ae1a881d12285156e064844886f74abc05b43739d3209b474443478dca0dec3f087290e460ce41b988530ab60d1c158825f0ee20c9c1238f5d06a20ac429791ad28c50d1e31a855b0ee20dcc1a385ab16bd156e31a8373068e156c4a6869d16bd156e429863506e61c8c19c86e506f61f8419383470e520ac412f88a50a021b4c0a382b10a5e46b439585270a9e1dec2ad48a586f61f8439482b104be1c8c19c8853068e2a9c1b392b88d3b153c34e4489891235221b9c373068e14bc45248ff8c322ec21b9c7290562097c372837b0fc21c8c19c8853068e0c9c1b989d68c6b0d1c59e88ff0c6a0d1c394852f04be0ac445248ff8c6a1c8c19c86e506f61f8419383470a5e229412383731e960b744ed48e38232043c4ea48a5934648645af4779801e47fa31ac8e30a321c8c3948635211a13ec42983390dca0dec3f08347114a0c9c395852f0a4e153c0a39219235a1dec3bc855b86e22d7c58b82471ec2156c76948e390a61c8c19c86e506f61f8419383470e5214bc5a086bf114a486412f87e91ec522965d98aa7013e1e5c5d84853868e2cf2406c147292a474a3f4c24716bd1abe27c86ae8fc30d1c5c046af89321abc3854753813e27e21b9c2db06e51ccea6985ec8dcb0d1c523469b822629122d8c24705ba3d3224cc5990b2e443220dc2831cf50dee3918bb5068f1c8c1a38b4d068e2c0c372837b068e106c39183390e661d4c24c852f235a051c34d85b10e5614bc3b88199290252540f094e68ea70d1c51247338f360d1c5a446e5868e26e41a395108d370cfc1a28b3086f714bc90c837b068e1a6c513910113e51a6e1a38499834a2a3a1bdc37b0a5e486437289a286f714bc3b892190b56268a1b8d0c306e10dde56b824715b90d1e1a3849906561c8c19c83770f320bbc3998f8086ef1c8c19c8499068e0ddc34d87530e5214bc90c825f147a0dec51947538e5214bc90c825f06561cac38b87530fc246b43bd8b2917222dc497882d7225e3d842ad8ecc8fc32cd47a581a9139a091c4e14753865614fc38b87528e671dc47c7469b868e126419587170d3614fc39987538f320bbca15473386ee1a6c376c1a515751a6e1bb849914e2124688089fe86ef1264195872306721ca41bb869b1476268c24885ab04be43fc5184491925a24a44d1877109220d9a34dc37714761ca4297921904be0ddc24c872306720dec518437789321c8c19c86ed03220ddc34d46ed834a0ddc54e46e58a9e4eac34ed35709211a6e0d4852f24320cac293854f16aa272c16b850127be2b7458781d11db512262448ef286ef1264195872306721ca429783772432097c0d4869b21fe46b44e0469b83521ca4297921904be0cac3b8869b1eca0dfc7a5469b8ef61dc4297921906561cac293854f048e27045858501028e4f7c874821329ce1e6c5b74699a29605aa1bbc4990e460ce44d18933126a0ddc2d5877109210dde195872904be2a541b390fe868f14bc1a3921906ee268a338c113133918ce3cc8be286ef0d1c19d849906ee16ac3199101034a28f2319c33b068e16ac1bb852f243212644fb853f0a5e48640a586df0e521c8c38b8519153e4a3c480918522ee2a6c31a908d059d0dde297834724321264195872306721ca428c83410c66423487a86350d7e2a1c1bb8f8c8c6b13ec8564633868e0cec86845dda0ce44321a3c33b068e) (ReplayFast.packedGroup 6 0x1ed25e9cc631756316c0a58ab3164a2e2c18f8c6f179622243ce8bc3188a1ee494a8bd317c2037c1b2819e98df2e2c19f897112e61e7457b82f907022184878927d17c2305460c4c63834a2eaa630c7230f55317e23c955b0c761af447b4c5b975606a44f34c55881e1842624c4ff01225052468c5d511a12a1e5438908988b11f45e144c3921224343f18891098530fe2b885770c9130e636993150c0130de28b852b0eb5155e19e831d048e0e042ab831698670d940a386df05aa30640cf8c2381be060260fc55127564d5ca7d4c158c5a0d940a380c92432067c2968c1498330d942859219011614bc8b887ab217d305607589f6981f14642958444981b02442f64c0780de45c259dc59b0b4a1c4253cc1e526de003409b816e92cf11cc0c0495b8da61e1a4a9c09114f1250e0f78d46925f0b1c164926a8e6f1c64366814106c243b4484890b21d6211439b873d25064b1a492c4f300ee250a491c9251246256c1968952924b2494497831f12cd2496190832712491096195842491c72cec4db469b91c61a6c4ca4bfd9b023a940fd8fdc97f743543ac4ad19e4208bc6f849ab95a226ea4d3c9ab05da0b5c4d349ab95aa0b6c4d54bf7aa56387a59fc423113109de7188e8d04ee3d32568cacd05da0bac4d749bb959a26ec5688b3e9337266c7ad8e89050a3dfa2f7c5650bdd266e4cd8e9904f23eda461c0570b5a230a5fac5170a3602aa235c389071611ac0c04bef943627fc0688a60977b091c7ad49c78a6a37324e2c9c713892ee62a187250d4a1d6a1b1cb5106c62a2c1ac8abe9753151c9ff4b9d891e53f25bec013004a04da0b3c16728f64dc25aec019001a04da5a8c36315392d1659894849683447c387442d88fa0e3c2164b39814e066225cc54309712cd62ff90a283b702640ed94cc86e738b41b98e1c9663003c9774b1b84de318a57ac3af15e92c5672d8b15050a0a1c70e4b159c7e0a3c74c4b0d9f2e38c41478e8c88372c3420d8e28961b09ac1368e14960f14048924b018a2614843ab4af5a5ee14c2578c5bb26de052c8b890410be12bae36f815305a62b8ea879331033d2a0e2a0855102fe030c2068a830a6218b431293d495b715b484247678e324dd43b344bb8a8a12ea56cc52d0a36087ca28415583c6079436f8154838b34f400881c49597012c846856503992b260bb873a85974b240a9819f0596549c82f4ac58da61e0255dc6d3068e1e023bdc52b0ef611ca55bc54109f2443254fc485153718b42234a919b9e061c7264a85950a2a02543d13f29852a1650581a515c92a0e2a09258896f0eac25b4a7989fe475a51ec4830c91289e391879f0eb927ae91690ce93c349ac16849c393860ca418e8a3c9387289c18f8b38933709ac1378ec686ef0ddc56749459346138c2698944932f27fca8a8a6e914b04cca6b82a890b7139c26980f302e1204e542946310260d441ae8a9890272d4454947398056405c39c47df93d606a4538473985ee0b7c4e1446788ce0682313c62708950dee175838086af18643cd873883b314048d341c5853a4f0a0aec64f187101e62c68037072900ae01589ab202e26ba015c02b15aa0ba4574402b85c2405c56c400789d21494247851501d6038c3ef80070056307c914804584421122015c0e301ce2fc40758525091e125428a802b008a205454183c907fa112411290a718523084098805703da30740ad82892aad011607180e717e203ac009804d183a056c03c8045186a05745f88c3107fa30cc32e83d113c105762c790a71842015c67a8c26808b01140e2407981c6039c5f8804d183a056c28a801301d630c42928449073a011461983d113bd01168288001005e429c0228c21186e015c0f6823100f2204c99d402b81ce05c2003c7df09d2039c0158007009a0572003c0eb01ce038c2928515089208840b5851501c603ac292844920a2000404c841701ce07641ab90a7000e2a446228c5706f616062c481fb203d001e0ec809917ee2fd460780b70f9e418ca22826705120a3c6018007182d0d5e0ec851501c603ac292844920a2000404c841701ce0d5c5fb8bf517f6061c05b87cf0f96418c413896d182a1604607858903de407a2c0c92900890d5e28a80e301d6149422490510002039c2c08357102a0ff42da80f901be268a1abd0510002105c009839d008a216c02b8a9103b2026462a835718ae0f4405b921d28e9216e6238c85190e056c0c383d1132d160620b91e30b02322c6238a7902b622922c0c05703b2026405b87cf0f961f0c413896d18ea316c0f6815b00f100ae3ef84e901d6038c0738a83002600ac026816b10b6123c91480e701d62a1c000809913360714853804514f202cc4ce87cf0f96418c3e188270b02056c60a896d17f51606247922917ea31142c08c4694f329e40c38bf518b629fc623499b81ce03ac4cd4a8781ce03ac828899b93362a1c548c15b19f12a1e62c842318a9266e6068423182522964cf898f0c76266a42dc4e90fbe038c07580e715060134015885b114a1f3c05e81870316085c6274a79830e3112452c85b20a2038c07580e7150601340b5802b091e48a483187c3150e2a441d385610b32417c452858114f12a46247922907920ff485388a500ae160454d4a8797ee304c5fa886b042e300a541c48f272e205242dc0eb01ce000454180e3150e)) (q (ReplayFast.packedGroup 6 0x270c19c8fe716961a545f4423f847e29e401286ed0c67052c1b28ae314410dc63198be8862318ac99b423f804a1bb453c802516b22dc45f48b91063e2ca411f8789066e2beca8f81d117c64bd477985690bae08845e38e61012207ec6a4423f804a29e45948b91063e05dc5ac8be90e462ce45b881470a720cdc57d82df03a20e044308863106221042f182b922f20c4411f8c0d17c50c46a8f8ef8847f2f8c5b88b2903a20cdc0a390e90622081445a8213043608fc77a85630ad6193c2f58ef286232f3c5f1833716522e445b8897f028e153c24b831103c2547461e81e319ee079c032800d292a1dd42b0907b0a5214b41b8847309fe2ea45eb8bc7090e4a025d4c337204e03c49bc431183a23b2c7648777062216a45d48de501be2f5a606c5450c5a498c064875f17ae19fca71849d01960e348ad819896b30094319802514f22dc457d82df15f61cbc3d58be311122f1c2f885d71f5d2ce65b8833d172118ce3cd863294f300943ef4a218dbe0d949a949b58dbe0d944b4c78518c21e1a499d05b0c4644da498c1a5126522f63269335167120ee4dc82d713811ca64d682df138104362b6810c8707446c917429585be0b5c567405d863e0cb45c94025804a01741c1834716921ca43cf829503b11ca608c8b8f063e25dc4bd853917ca069434a8ab918322be45b782eb09810e0e012805d049314044bd897722da07660d28ab8804b017428086d30a9e125c12481d9068e2aec91794d5004a0e0c1b391a5160e43643548c0d02de0a7c1688729092a29e239dc5290331130612388bd256220ec26084bf256d0e0e1a38295852a1aa41c145699de6196c77a43838a021b4c389888924650a56369946e84b7146c0cc402580ba09240ec8c6f067200943cd8b4d023216145a68b9316561404619952115fa2f4c12381d11da642a4710402580ba09240ec833918de2aeca6a8347245e1b4c2a7849719de00941b391a5160e20cc2cb872905a1009655d94d50a024df424b802483b3092402e86d304ce07642b4825b052a017412486d303b215a42c2805d04921404369870f0d6219fc38981d90ad214e40d28a8b126624d454e927f02ee0cfc39d94d506ce09141bfcaf105a10a560d28c5a849301743c4879f06fe31bc0d28249029630cc87a914f151e2a7455e810b155a1c6c8734249834a1e7c6378789052a09245c98b4d16e60cfc12382d7297a2bf2124c7890f3e0a54637853907062a3c4988a95023209221c1c501092e5554012c147244a05b40458137004a47c214acc6f0a722cac5858b0f18ea2c0c123817729b9092634a834505ae0e049d7886110c6186430b8615108220f42f18293052a1284a9284a3049200f48bc81d707050dfe3cf805d0ad20dfc02e879f0ad21e2428086d30a9e14e424b81a50b0a53845458933126a2a7419f871b150215c40a5917121ea453c0428aad25f24e8c2eb849f155e25a4168936f15e2430c38882a319c525a638d82452986213c47b873d0c26172e07984468ae32a045458a9d067e0d9c54a82df03a233049ef8edc8ad31404aaa8c3322da22242b48571036e251c4a7893912d217b416f81d10bae3b8a1dcc1a51515096e18f832d04b50dfe196858484b72cdc0ec8b9282a30c7c19489b480bb268c02e81a90f12318c3919231217e0dfc0a889c11396125c09989b90232091c712825d04be05340be856d0ae64bb40cc41518da61e240d489cb063e318c91887231232247429c84970d5a031c19b937713c61d6c30985ff0c52145c28d83b9030e172c06f94a7222e0664510825b13be50640a893a3071e36fa2e5c63113d21b4c4f2864908f2100c86c842f0e16220427e888b2482277a1dcc6ad0e461e243ad851b246217fc4f183b901be45d40cc43b993d21e2436989e50c9247d486c89df022f13f4385410d8ae61922063c62d22e501764d181a9018e27a402e89ed0f3e26cc4e089ad2a3e0b7c979405d9382272c19e831f02ee246c48b853909161c6c4d983b913c60174064810d022e26b416f81d10b565564126886110c643aca1a873d0d26184c2e589e501be1204204903d01ea111c96791da8b97213c18c8207041220c42a394e310ea033c22887b50b962d62481c0df0e9d0ee619e831f233a240c0a1c8692ab226b202ec9c113960cf44d9871b063e05dc48d89170a72278c06489ad05be07442d59559049621844318841109e1fd42f190eb22f20c640c791990e7a081c1c680370c2602dc22387cf0902121400589e513be050c1dc80cf00e60172395c0df20550b562eb866a818f06a41b2891d0da6054c64389e305aa43dca87819f0a16037c0638c7d0c9203ac3954c8783520d9488c81530a72122c4f689e913960cb40bb92b513ca321606f819e8e571cac20592110bfe1122492c47b124931f62e082d291870f4446149cf863e0cb44e74c7596061a545954c6f86520cb45a64c6393d21e6c4f64c5b957a1e6c55c4bd396de1e6c5b94bc397862f6a261c40308f214f431c854902ee49f438e84c297872f0c5ee468f8a0e0ae4189871f0e4204fc0a19209022a075c103868e97872eac5e98b2518b61e745b681a515660d1417186cb17160c7c1c08865115644ac4448bc2988b07448bc93c68a0f0c7c0bb8345048e40bc8978291117a0ae4189813f0286141c38f87210b22075c103818f006a) (ReplayFast.packedGroup 6 0x8aa2d5c14721d255544ab88d28527037c81d416b97b62acc4b98971172253ec5b68b47065205ac5f0897d164905ae4b9897129f62d1c1948af7052a2db40a390e90a020d1c5c58b2502ee0cf412381d10b560ae438d8843108e2f7c41e91670f3e48c43188243019606640be914b02d6042c5ac867f05250cb60d488331346279c48e89190aa2123c27c832d0dae054c4e589b302ee0c7c19f874f13de1e5438e927d121244fc4c283168e9f054c87486d7091e15441b2950f21ee067c63e80db01be2f3c324920b29950cb641981a913820cb44f789ad13960c4e1a4879506250cb60d489c109f2123c4d1855110661ca44d68a7913da1d3c19689b327be074419c8eda8e9f26cc1a281d10d6627b4631832d2ab221844318867108243ac46d82b9048a1b6460f8919123a23ac88889df0bae2f5c4f280df24ea1d3a60fc9e3233a272a564c53f159130667cb8e8d04f23d3260ac3eb0e65303691f903a978f0bb45994b298a021acc09595371e1a05a48e58bc68e532ca43944beb9db608747744bd78c7650f25e8c3bd0fc12f3e27c86b329fd2ea627c86b302562ea47864bc7a6121c425d4d53726152e464b989710522279a5c2c63d2a7a4c825bed3ab26ae234a5b8cbcd0f362f425a5cb6f164e074457c4b3988da0602594c2e105ee2b5a53cc4f90d56463a4e1c6d72195127e242929886270c7c1bb4025a1e247aa00ac015004a523400a8b2917c6005453c849f16962e441a189c324fa0c4c48847a58a3614bc5c2449f802a127c18f8b90893f0054012948d002a1bb400a8b3914f200940a987df229e2bec24f8bc70f522f8c2f885d7066e3f7224fd14f12fe260c8b684d117221c743d28be9178e2bec5948be30be218e42eb849f20262f3c395864a96730054012898312fe1f7c376814721d20da4a254a79802a00945f549e186fe0b4a4e7c34d069e2a2a14ac29515ae0bac5994987869a0d245854985848a05421dccb7515fe074459642499f9a3a6c0f78ef082870d341a18b0e802b050c0128015077207644bb897b092e0a441248b4906522f9c5b782d7171e05dc38e8571848e16ac57c43b9802a20ca0a1cb27002b00940a18571002a0ee46908501092e0694547832912fa2a5436b814b298e43d48a7849502062a0455682d105d6175c5788ccd06fd25f61a6879512f90ee61dc80158ae2050c0128551092e00544c0d3ab26ae0a4200ac49706d24b2400a4291828e1544280937f052205f494e497da03a0b5c8db47b1869a1e5480e8295236d15c60a1823d0a0200940d294e10f1e1e543d88a8b069a0db454e8177063e1c7493e8909227e0c5c122857111731b5ca6447b1a9c214040d2878f11720d342809225028e1e54a708c1f0f6243a41b4831f19b6067c1bb894f12f922e64a388b892fb308ca7d48b9929253ea0a1c143134505461bf82d0828700940a181a902a227bc4d989b913961e541a6927d122221a41bd89ac8287050c01284970d5a06a44f789b30f2a0d3431c89cb02ee0c7c38e927d12122434488913f22ce21a418b8381048a0cdc39482ab05521b5c0a982d10392073c098824302fa49b242bc545249920ce0d489e886e30c7c1948b36802b051c280837102da005409b47b192ae2564a7d478f9312262c9bf8abe8d2f049c34b46bf829202140b84697866e072415746858a8a443a2c2c2d115e21c42260c311088e11241cd920686ff13a4861885686ef52dcaac4371828e140487e8b7d23e10c5619e95588523051c28086d7183e43d4a638889092a040c4f041438286009424b87a703aa1a5c1488585130e2e4c4c2837729f62dcc95f8b4c85231a5c01281d50f4e050c0d2831505220dc218ac32d092e1a140bb834309820c541bbc1470dae469460f883306fd0c5618a8951129e53ec599431586861c6418a8909122244fc43483172ab224ec49c94fb06ed1a164ac895715ba53ec19c8685166d1a5e0128bed004a07543d38143065a06944c58989157e53ec19c8b4f15fe1a161758f8e828700943d381d50352268c4e789ed13d227bc4e5814313821b5c4d9896f0c72242448690eb11b622e495d867f13c61c3438785c909a213f4335872b13be11ec4f24143868606a418a81431221141e2cc85ec89931c3c82487128523052c87a914f021614e43d381d5157a2afc5568b07065a13ac33f829089831e3c19685390d2a437c44d4371865a2a5418a8349122221a4aac8a808523471c250423f8b2a44a20ead34b17ca1e3c5f34025804a1bb435f823f068e0a443c490bf004a2dc416b8b2916720dc40ea8be286e34bc45b887f310820ae40e88afa83ab009411f834706e20a443c48a790a721afc19490bf16e20b5c08c8b91098219fc0638bcf0d2e1a140bb92f116722ca44be89810916063c05880af16b2032c06f902317ae4dec201888d111e1f8c41e913f108a1c8428382b909921b3c0ea87b096b3051c0cc851b112b1d6c38fc2250ead0a460128be3004a29e45948b91067e1afc194814706e20a441b2819f0196037c5eb8c15179e4dec44a831390d20dec57d4291804a2e4419f817712fa26041948119047e14e45b892f105ae0e042ab84c110c2218c390871f0d2e210442787f5107a0ae42838313031e0a440eb81d50992081c01a87b18f621ed235fc23f004a2d2a1b8c02506e21eac24b823f0d7e))) (q (q (ReplayFast.packedGroup 6 0x1740188abd00622a545458031150220cc01880150d961e641718345070221944559257156604ac27d88611082074491c82bf155a04ec8d5405d834a00c45458abd151e2a7400a879905de22f419f91628063005401887931066095412b8201028622248dd93c900ba2c3c58e8ac70e3a176417c87f880bb005444493c9028e43a43b1816b00ba0be449d893915ba336c57b831f270a05a429c91491212042c0938afd0bc61284014833706e1017600a814721d21b243c9876302d615f418d831f00ba25644ab8b8b229614e40b48189024e1b6c01483718cfe1e94a4a4257802a1e4c4c383711616095c58743718ec60da40a3819f00ca0054a0d89870afa0c7c5aa8d4f15b9095e171831f04ad095600a86c90f26051c1b88949128e2c0c177825486e300541b882ef2a250dc61b88143002a15f63648793168e46dc9c28b8e87730bbc12bd1b7270909565c890e92a910806090825722fd0766988887e806320cc0188aeb028e00540b58aff05f2522c5f387a90baa453c9b6403183b200c41dc80152836051c8748177063e05ac2b88bc309da14e41008b0b15ae2dbc19f879d0baa15ec1c0867f0d12218c432886716e61fd42f188ab2362236c39183370df212ec2628b6923162d94885810b031e466421384210cd90806276941b0d960cf42bc8201066e09543c4879d2a3e2d2c76d42558d9613b41c0886310ca178c45586f90b9215f449c8af904aa399a2bec4ed17b648e44bb8bc504ab13fc88580910216049c09091992122488a100cbe517b62bf2018cb0f16aa0d1400a82e30d9625541dc826715ba07445c7879d0baa15c45c584ed0a722f6c9e3818911ce23a4477921f1082178c411868d0d0209548cc820304021fc4018944087730ee43c480150f3a1e640a38015122e05ac8a78af917ca2f145a585f12a3e15f21dcc14721d20ee400a868f1616252448c468fa29e005448b8371067e0e04430886310ca210442787f5107a178c455868f12a2253c59988d322ee2db2347c33f002a1b2c3478c4522562bba1dcc01507721e745c743b9828e43a45aa80150d962cdc4ab8959122e2e444698b8a83b3005494b8b75172a25c41b482e3063e07645f092c10af22d3c5f68337077224d477648f58f3a1e645f246e791ea1b9c9204919928e2c0c46992c116491a3e4bc89750d1e2d22390c1d10571082639082090631245e17782e3166522f629f9158906722f441980150d921e4c4e589b3063e2d1c17c89ac917b247448c89a313de0054419879d02d626cc48b891b2a1e054c1b294c1117a142c0cf87ab018a072406580df066e08ac4f286130c5a4eb44f1491b939626cc19f8833063e00543ce901713820e044308865108222ac62289ac922f272c4d9833f10660c7c48b891b134627bc00a879d02d626e4177838110c2218c4328841109e1fd441e88ab0d1e270436f950f06ca2faa347c01505de0cfc18f86cb048e40b4347912e97d7054c5ef89ad059e40d42ea908b1d2e3e4a5efd33105a52f761c6881c97b71e749e3904f2ab11bd617191b90de92e4629c811929c92d1e9f5834d236d15e629b857896874eac85e497b8e3a25ea595c46b25a905762c1815c95d70d9457546278a8a189a54fc0c9153d2b3e04b934892cf14dc4b348478cae211a0eac1d5296124c6498892895970a5c85449ed85362b2a2c0c02f0b0101e62138078903b14e4a1f4407809220720b5c6e302d50e161c2840693cf0d4c8a349df89fe4f9a4c5c56d298926262b094d2930b33fc67e49838d5652ea2bcc7990af125fe1c392e892f70d549ca4973812e4bea4b8c1432a9d259e3cc9448926b06dca8e4847846e31ca3dcc79d0f711f7e0378e648f6300b484b478f89de500a376d0c7054644422d5c5d309e20f522b8c14722a5020e31b8083201900560b586ed0b5600540b5857117b91d3e2a686e122d51a660a390e90d3116ae0b587de8ae3260c4bf8557828e493a196c3890716259a194c3372062074a14acf8b1e4208dc6f841d993120da44c5936082d700540d281a9065a14040b5848f16520a540ec8931126a2a3c19485570dae052c87a9171229e01bc5408aad05d6175c54e81770ae22afc2a790bd26aa054419c908d1f0e1594a7645718f2a1c741a1838110c221944278821062e50841014557834a2ca414a8a8f0652076454a8557157e25f45454557852a07640d28a81165229e462d8abd0a9e2a3c54a82d70652123c2808a8b27be0d140e8837b10c2210415c82451dba2fac775867f0e061ddc9d78ee30c9e3b9a14ac5010aa20a549d59357096f43d4189c12326fd0a5614a8763028e14049888313274e253ca9f4313852a2ca40a390e9062625ec4bb88d286270dc43d88b0f0f2a0c4c95f8ace852b15442478501034a0a5436b93ab26ae43d48b88129024623cc3c7802902fe486214ac147052a262c4c4924e852b2ca414a81470aa2123c28086d314f213a4637833903ce4c4425b855716de2dcc5858b5517a614fc38d8177067e0e044308863109e43ac18c919d0e7a08143a78b688aaf051c9888b2914f20ce463785ab02ee211c38d8557164e15c45a4484796562d34a448afc896f2ca4280825f28f2521c85485650122445425b4557867a05dc29f879b0e360e042ab886110c6213c8758319233a1cf41028b430e9f184c47580c9039a) (ReplayFast.packedGroup 6 0x21fe017935d0b0120f641e8fdc90cf16345d6485d87ce34c241ec1fd1f1d1d9e70187a10f9e418c3b394cc90773a943b38d80906716d48e247f98b06109ca6c47f583e23e3a3a7c099012e1d3c79b47e99ab202ca3f1c1f91f1d1e9653f8ef88f1f20ac831878e8f43025c059478fa00a1d9e0fb8f8e8ecb2d7c58b81d115c90b8641d82e1178d1d3e8288e028de32e845d5838f17310d865508bb706c22d7a1a2c6f1068a285419e8a128de328d450b835114551a56a498fdc868b0cfc1a28a288d1f1a3c31b863914310d8e1b18a5b147629bc50d8a47067e3f0c505869502a60d9453a86f124fa037c4848911033243ac434851b0a5e4aeca09837b14e629c48c08a2486ef0ddc5184737a63a2f0423e8bc88de31bc43258fe50df31be431c87a08df32f6431d8b2c8de32f545f3864b10ba3f9236dc09f14951b263f48b808d2b28c450d8a0b03a23be461e8065116a3f9470182371e6d0d8e1b189a28d1f29dc50f863b14c91a069a88ef886c71a041b18a3b13fe291c1a08fc306d61a3c5388501235228947c782eb14151a3e04f89fe8d030d8c340911929aa0d9c9be8b428d0318f44ff457b84363cda1b1c9ff13460d8c24c8fe30af618f604f8a708afb0dc45da457b8a0230e229dc53b24c912fe282907e896f3e3c75294cf03ee4d446c0449994e6508c52d437191fe2e821b1c36d06c63f0a0d4c1110a721fd4a3581a886ab29f41738a92859f436c1aa8a8682d7040c9754025804a068c0b54291a7ca05a2100c9eb0c1d05ae0128191002a275c59e8bb7040205ac5c092bf16be1b5c0a594c721ea040c99c416b8a0205ac00a8bb7167a123c89193190d56048c5c092bf16be1b5c0a58711229e16642f692a504f74d04a934201802a00940d2c09f176505ae00a8bb50f4e00545db8b3d013e2ecc0d28b5f160e19fc0b588f721e21c645d890fb162d069629f801512ca25840ba814106c21b3489d87371212242c48786130fea43ac422880102d6065433f869501962eac0d2818f015a2ec430c8ba123f2150488a8b990246080423a8481174e18dc9458b168403112407a840d2295069613d8287057905ce4bf83f6804b005459e801502e600940d28aa6835314e424585e30fc62074200925e834b00541008015176e06945d581a917660564099810f189a2e045d890f916be054c36b829124c62e8416791c917310b3e00a860f112e43c493e8b16852300545d88bb7174e18dc3258e3a834b00540d2820185e22b920d2c543091e15440ac820102a6069427c912326321aac36b92dd09d21c4416882cf07ba12644979263207d069600a8bb70a922ecc36481a5174214f45c081770e3a0a445cc8371162e4a2448487e30f5233521b8c4010806445c5d3429189ea005458b94551b9506962a180150c5a03249318ba7170206945cc8399153d069636484f502a600541488371080214b458b819906b206921b8c9f708962ec423a838d0eca174ca054201802a080218fc6ab026506a636494de82e7009400a8173176a2cf45538bb70e321e3c5d581a917420dc418f8b5f02a61b5c9dd8b1717022e9c2618bb086e300540d48ba1167a2ed45db87190f1e2eac27c848f0aa225944b08b99063e2d7c0a986d721d213a458b8b8106720d645c28ba701be1d3c1e281990a3605f49d180290f4e2ec4973863921563f9218fc015162e0d7c915890b108a0c4e9248ae4835300545db8bb10f4e2cf45da87190f1e2eac27c848f0aa225944b080c903522d7c0a986d709d22c5c19c86391fca192c95585bf15b60c4449041a9802a06a2148c3b107661cac5d341a581960dc20b9c025002a2ed459e8bb711f22eca012c173004a0c7c00a8961154e25940d28b5f052225944b085010626448a0d2c015176e069459e446785ce311212bcbb904be3d920b9c31f004a005459e8aa7176e2ecc3648b8102e62eac8bb889721e24a2458b4173802a2cf42a184fb091e00545db8b81257e2d7c38e817717661b240a3855112ca258458b835925122424485913f115605cc18c820517621ea412b8b99073e50748da84671742130c5d393bb27c21d5c33f946888cf0e7c8da854322a2123c31680c7218e0e643528123150615fca4b935b08fe192a22dc46309d10dc631e845a84af13c489585d304de1bc20b5c53f2199009612b831f002a2ed458b8b3d12c22a9c4b28bb717020d64012816b17562ecc27c84b6863f00544eb40259136455c25f802511ed095e00a8b3d04032d7c0d4cbb7034b4afc5c0416b8d1614fc3b3414385ba2e4200ac1a9002901762a8846680631b2c17186f8802b0694018805d139e00543c98a81153a0c7c9c290d3282504ee36488bb22724f1a02ec1a500ba0c7c0188a9c80bb069409d805d00622afc0188833029600540b58a8105f2050c55c85d5040209568a785f084030cdc7c3414380622a2c540801505f220cc0a58a8f15721e742ea887b1566123c27d935507622a7419f857b06f619fc432954d23620e348a78171155a01bc2d5413b834a01740188abf00622a545458345002a0b8c54081d102761e24a8f83671db904ee0188a9515162a041a2801505c60e044308865108222ac6228ab880bb017409d81a50062005455e8a8b153a1e6419f814328262a020a1c71b002a1e64419814b0062218c2f190eb2262454c559413b834a)) (q (ReplayFast.packedGroup 6 0x122407989409323264458b49cb95ca1e6c57e49878b82079400b864c9187234c4ac80f32612230c4c34569939615a24e7cc7f197a0acc65649b99372273a4ecd5651979273e7eb86511fb1272ea75865b1e6608bc6ff49b98caa196c7ef49b3930e197c74f8ef5135b07ac7c44987a7b63e124abc9190cbe255a304c5b50c96191c70d860923fa41d248cc9191af11f263e48bb30f362fa23e4c79d0f9125e67788f2f04623f424bbc22f1e6525d61428fd292b32564a918eda92b325640f693ef1d15256669c81eb1ac5255e74f8ef503da35f24aacef71d4207b46bf494192823f3c32d8fcc9283197c3308fd6922f245c7e886511f9d245e32c865f1fbd234e46989171f0e07ac74e49199d3607b477843cd879a3f1c1e88d769187230c7e488c3123124d64a08934879b0f2c1e68d7a92a32b4476d494f92a245bc4a781ef08463a7a4a8cfd70846370a4a7cd9d03de370a4a4cfcd1d3607ec6bc49479a5608bc6ab4941928237941168de6928308e41198ec884db24ec73c826d1c2524ee13582831c4d24d66fc8eed045e3cb248bc91711a5247648e8e9d1a7207f4745491d923a07dc0fc8d7a925f2b344d582f113b524767c381fb1ac5246e7ec8f31046e37f248bc1f303de3a2a3fcc8f5122e1fe477a48c791863f3c4638dc4923310846e2491791ea0d8c0fa8fd7084e370a244c489122e07bc0fa8d38922f3a746bd81ed1de523fe247894091eb3f1c6bb81f51ddd1e1623f854f279a1e1426993de91a73bcc73081f91db5231e2108fc891875024211841f1b7d16a62d48ef71d9208dc6f245a9918616a41188e0091873cd411d8de6917b2dc45d148bb96e22e822edc5ad0bb5229e523889b94e21e4c53a48738c1630b48ae821290e31ab49e1483d802e003c04948199a62248447047f9884e36923ccca4714e21e6453945bd8b6a16f438947e3974611044ec47c98f2e2ed23c7c59b20e5110622093788d031544a8645fb976223d45f1458791ba0b422c1c42713a1141e83385450eb21d749f89212817b151445340b9808e013c22540038172000c05e447f89b2149c3bf44618282279a220c43d02be0d8a21ece451b2e109c7204395a5ea52321b1cd251afa109c6bb423f99da337424d8c4e83bb0f241d5415d83ba08840ae84b71d4a07740ae8363082e08fc6c084611e6e089c6e480350bee1f3c831901f038616247e58fdd07de441a11fcea503ba0d8c20b802f047e3be421e8fd508c23cdc1ca8dc90bee1f3c3e188191f1d0e5602b802f082e11047e58593079a0e5443987c900f910f675281dd06c6105c21c843d1f9637242c984611e6e17dc957932888c3086c0ee423f80de05740ee83630b8203e4204823f264e079211fc1dd02ba170407c8363087a118423f8dc91c0608fc2fd41dd82ba141c7ee858303ba160c283883c8b071a040ae8fe30a0e3f742c18d8126a23be42d682151e6e17e484387e28b070d8c0ae8fe30a0e3f742c38dc90b0600b43c78ef90ff23f5432e88c28ff3141c7ee878f1df216b41b1815d1fc6161c6e4802d0d02105c0758e03012e02d43e787b320b2085479b478f86c605747f185071fba161c6e4802d0d02160c20b9331187a08547018f3701361e842fc87f911761f547e583c90f6e419c470861d1386174c57d46818a0e3f740ae8ea50f1e2ff40f786808f1f0d8c0ae8fe30a0e3f742c38dc9006a105ca66880f0fa617dc05d8f37012a19320eecd8126a207722c3c5870ecf087c752458784323cdc2fc85871b024d4477c81ef26a23be42d682191e6e17e484380e31c05161e2c184170b02203c40888710f6e161c30e8fcb0cba10ec7ea450782ba0d8c2da878f1df2141c3b3889b238a1fd445e489b8ece12dc0ae476786c605743c78ef90a0e37242da87671d4a471410a8f37113622f66c088bd07de111a44dc363082e015c016889b0f9e423a44dc3c90f8651d23b3c36302ba1e3c77c85071b923f8c20b80350ece5332283cfe3043e12dc10f8ea504323cdc2da80e31c0615644039005038636047e583ef0a0d1e3e0ae85b506c633bc6788c3d03ca01ac03490b70ac61924106c40909024c9a0aec15d044208322fdcfdd06c6105c6c08bfd11760f44a4984391fa916be2fb92af26490836752815d1fca0d8c20b82270436372479b874f0bf617dc3e787cb20c6209c106907129ce380c853889a83bb23e477c415d9fca3f8c1b1841703ba3f740ae88c7104e16bc3c788d31b0123e60f98f8e91a7085479b90710fc7039c701478f8b5e3f941b1841702ba23343e98363082e085479b821f1b92026401680ba8b5f3f941b1841702ba23343e988c7104e3a942d78f3720e2380c2fb80e31b9117de01a908e8b5f193c2fb8ea506c6105c10c8dc90fc641920eecfe31fca0d8c20b81dd043e37242d78d81042a3cdc04c93691df225b441687d3017116be10f8dc91fca0d8c20b802d042a3cdc04c80bb0f96209c8388a4d1c06429ca7341dd9d4a0d8c7f181dd1b0203b46e48035082e4da40738e03012e02ec3e79063299e53320eecea50b1e07746e4878f0b5e3be23c7c02f06c6105c0f693290ecf203c3e980bc8b5f3a9401790a70ecd07762c78fe504323cdc3c78ef929ce015c0f685af213207723c7d0a71c061e3c83848bd87e620ca45dc02d012e51dc90e80b491373f742c487e32649) (q (ReplayFast.packedGroup 6 0x2ce232cc65914c912de030821b096d217e00a8ba6902b0fbc02185ed102a4c144c448538da21fe488f483b802a1e5453a44b780c2088425b47e3802a258232cc6610cb23f623c2c59d24f112de50a819701d6039c4bc84b71431144e3148932896f255432c8a6488ff43548fd4197964e27544c8923101df2c5c3ca8b2c80c303bc10a819701de261c0308fe5032e03bc0ae80151fc612dc561847f0c9e18e47ee8aed26ce33dc00b942888ff057400a8ae681df03bc23f80611fc6065c2898fe50dd333bc67886ef1fba4d446c0815d002a087c6e481871c924f947c7870d03fa1ba4574451399e233bc32786ef1fb912de0308ea50a26065a077c06102ba00545728061045603bc25b8fe481df01847f1847f0ca63f54077883a8ddf166c2e1c0bd19ed144e7c781f703f236049b48fdc88ff11fc03081970b8617049a881e503c601ac0348f8f1b02057400a8cf119de2b9c4cf85128b87018479b80611fca057400a81971f1e2b9c58c82371c06039c8538d810a2707f47ee447f80c23a941158f8f00c2057400a8ae703ee03b46c0436386b22eda150c809293a099c760826b05063d7c8528e44817b16ec9b3806b13d501860cb80bd130e144c4dc8a0d032e02f410c821505422474030936f01e615842e183630a9e1e1423f942920b60b1c1bf800f265a1f221b1c1d5291a1d643558363250a230a289c197017a06dc2dd90a726d24d9c67b832d001a005c0358069285228a40ea86d70eb24a3495088f90d561c1c89485130a2a0f849cb42a1832e22d405ec19710be08ac150885312ae4d449988c3d1afa23d40cb85c103ca01a400e800d187a3f5c6728ce7036e1d643f193e50b4a4f0ca08948d1c8a46d405e8f890c821b7c47686ef03fa057c1bf88c3135e13fc243485385423394673819710be08ac2dd8853238a13f44a78c3d26ce1b5c83c48bd83fa3e22150c19710be08ac4ab85c1266230f40f2806b00d222f499f82a1136e23d63e481d5234a23d24dbc85f0456065c4ab85c1266230f40f2806b00d222f499f82a1003a00340db87590fc616949e1948d236a02f4353927528c223b43ae88c30a2a121c31fc56f13450a868e2899f07920a846208c2919ba01e404b802d084e18fa45ec19710be08ac4ab85c103ca01a40358c3d26a234946028c03133e35ec32d88bd27ca34bc0c38a6e933f166c85b495792ae26e4532495790be08ac0cb894f836e16ec2cd90dd26ce33dc006806b00d251f411e90b6928f07e47c4493d8dbe547a47cc5452541217e47c80f11505211e42f8846922f247450c48f9832e16ec9b78197214e299451488f901e2245a47ccc3d01e218248b888f5a8c2268a476d3070eb9231e29880a70c9922f63ac870d0f9121c639192c28feb37ec1178f2e80bf017c476478f80824f0a31fd069016d065e31f8197142e05723b3c05728e918fe3b381971b923be47f1815d0f1e1fd46c088bd01ce03cc7018fd5030e18fc7248fe527ca03cc073870d10664b44304478f8ece065c6e48ef91fc61fd46c088bd10e24f8c3c785f1042a3f547f283ef1e6e539c32988cf1f9522f60cb94ce90e323e47ee47f9a1de24f23f1c8710eb117ee2b582128b5307c47c4444187e21d7221ed0670d7248a21b1c5692585065e3b385fb087a07543e486d306c6110410a87610e2629944c885a90b4e06d41c386d30ec21c4c93f82a10a9e245c83a83eb07de535407a8197134516a624280eb106616a23b0c4f909fa23822b4c5190ec111061b1843d0f9207544e585fb0ece111c1f8848501e603ac9178215106623d42208569132111065378b27002a2e6ca758947079e35221f8c51924250d8e21e81d50f921b4c4e585fb0ece231c07980eb0fc60fc44d988bb002a1fe42cd8215132216a483a84fd231a0d8c9f2816926f211040f889dd0c323bd21f8c5fb087a1f240ea86d3118e1f8c07580f313961d9c45e83f1042a16a459347e390ba48a469884f70e250fc63fc859b20ea0fc48c693e50fc5231e21e87c9139617ec3b389571176231c8339229138626444f381d1129d255e3b385fb087a1f2445e88c720ce48a44e18b4b129f45bc778443d8bf61d9c3ac85a527ca253c35686ab0a0e419c0e6804102d2267c00a8957087a110434d89b6933f296c220899c8fc705a422087e3002a267a4abd54713a1253e2fd8767291a28a4391875d0a86151491488c301e603ac4ea82150ad229bc00a8ba30ff22b9a4a0c1691345230e4a088c7179917ee46185fb01e6253a48cc5b5185917ee48c88c303aa17ec36989cb0ece08ac22389e312ae2a0e4a08a6492af166483a83ef12ad278e3bf85050a32112248cc8c313961d9c54189189367291c3cd8a72929f25644e5491992322504124894f117924664d98919117917ee46189cb1452278c2fd48c38ece286446185450eba14ac4fb8a8381e62562461c959118603cc4d98bcc94ff146c9224a7d81ce256248cc8c7261224648b78a7d03da3a7c2118d9c94fb35f42118d2494ef00545c0494783ea251a3b3c21914ee3be479b80e31c0608bc0ae801501da36043b381ed158529de07680f1043e255c50c4a0d95ce0054506495792ae29965d8801514dd272e4e58af89453523497a87c98f9217ea50cca0b142f00545724a158b52284e50d89ef802a2c5a4f5c069216d279e5e98b5e93c7) (ReplayFast.packedGroup 6 0x53ea15ac9a315d60ad2166c48f09f20dfa15ac9a317022ed410482cd09fa291c5d88b5f13ae2b9417286d3162e1d941a882b517560f54a90822508a20dc4772445189de0444172813d090a03242b48447245e0e3440e8897114220c43dd816300de03d431880cb28e10f561ea8ba7077a120c88b80df08e214b43bb819c87ab1e245af848b162e0d443b2853f12ca25842a389390c762e8424280c907aa0894223838d103a225c41887f508a2538a1eac0c9090a153c1128447073a142c3bb8d0f27be3c1a15ac4fd02ee14fc38d896512c2123c37688b717420f545d389390c7611e43c486bd056a23542e4866687ab445c8ae8517179d0b3652389d717322ec457285d700ee13cc5af82e5027a2c5c3b283510406207c41288410fde21f415f8163098a042c08883d517560e34a9c42b58d660ab627c870a84b31acc27c88fa841301c45d942078d46096203ac2b5114501c603a82070dc601c400a87990636286c5398a0b14760be419f838110c643ac4b391bb14cd081e038941b00ea1b8c00a87990636286c5398a31141628ec1a286cb282615e44308a671082362c2b889fe80eb1b8c03880150f3201d44ce81a715d627fa03ad017002a0c6c50d899d1462282c1a2813d0d96504c0e8917a80e31b8c0388aeb154e1f2404f40718dc62e045da80710f920c6c5af8ae505ce1b2c04f82cd154e15c45d540718dc61f245af8b810d962c5c1a88bb50e360c6c47c8a4702ee275c09e9145049a092c12284f512be258c458867f0d0e1d945728387055a210c4248841021644fc3f788e702c6082418c87bd00ea01c410385cc927305dc38d853f18bd17362e687b4855b08741564917915e2ed2458d28721e522be00a8a7289231244523489b802a221604f8aa682871b2c0a148538ac24ab23fcc69114891b9e1c784eb07661b9a3fac71b02ee21d2124c78d04911e9608591230d351d3e0f78d528dd31b5c6d943bb82f228d2166c6890a6e495c16683ba87172a5c1c546598f2a43e2300c71d063116062e98a2c8af72a9400a89fc8a77466c22344b782b222c41728b6088ff175c442892488d305d454c43cd86b60d64544438b87162c445b1438ba06e0e2a1cac547286d0e2e9ac8a92870f1b2c8e6434fa37200c2196c88321d610aa124c6190a7508a62b5856d0e59057646c866c822f22c401540d5869e27c205ec53727f901861e88ca30b01007600980d51fca02f47ee8061003a057400a822117fa2b9c32b80eb1fa9035600980bd1fba00746c0815d002a4cc477c81f515c902f6009801d214e3be46c0815d002a01841108ea503da2b9200ec0131b0200747ea80bd1fba0f44701805500c208847528bfd0b02325c08b40bd802602f47f28d81002601841138228817b00742da8061220e4e1c2ff85950712004c701815d002a33c4677821b1e6e18242e186490da63be49c6903d0c0208bc49f80bc803b004c701806101aa00747f2821b1e6e08dc009815d002a01841108bfd1585007600980d51fba057400a801d1df21ba45fe8ae481ab004c6c080d51fca03c4114cdc900c216540098cf119de086c1108f370b861e9475240d5930e018200ec0131c0601840788dc90e9e00740098d8103ea015c03088af13e6206c1e494930fb610e406a844f090d045e009806128ea01f46e4802f04523a9200ec22f0af5004e00e80e70492004c00e90a7266203ac08b8a1884930884030420d879a1fe20cbc01514ad045e32c8948817b435461b401d803a004c030820d032e02f410d8221022e1f244e5922f065a06dc14a938b0f0a07e4894891a841b0074196801300c252340ea8a190f0a065c10d82210c460a54106891b03f2045e08b8ea0841b06dc2dd85ed09fa214a08bcde1046e39c205ec93d20b5007600985c100c203e40f2820d00c2004c11093510bfe00744e594e9123900760308013044217040f2801d187a4cfc9a881b70c5240c424980bd122d03be00a889a802703bc00989cb00c2086c110848901e6039c4d740ef8026272c03084b70bfe16d4a749107044203e453e903c802701841108013072a286424480e701e6092410d895480270184110811701ce262407380eb00c203bc314862d0e4612dc2ff85b5220e11a432484fd070e004ca0a93072a090e1e1c384b700c2441c27e85b501de17fc86a918c822f0184110821b133e11fc08b89af1271045e23f899f00c203bc314862d0442086c25b85ff129e16fc321838b022e1fd44d7c9550491045e27e811707ea1aac508438b896e03bc03085ff0c52253c321862d0442086c244838b0feb28345058737002a1fd4561494f871219248d790d5129d11fe4cf838900c218a425b85ff0b6a441c324938d0a2e11fc3f1c7e31251267e030822101e612dc4c38989891228624c3c5ff0b6a28f48834957936629ba4aaca650cc253ac509494f986e3eb23cec0150f3a29c2499cbc5179a11dc5ea48f993ae0ba45af48f5976623b600a8a708feb1fd477844698bfe16d4883864908d21f8208bc6d3022d23960dc836907fd230e082825c90a743545a047f99f9a35e41e78fc4871717fc27e88e529de16fc1c5467da36a19f4818438b90a61c2c34f87f921a903be030838b01de039c50c8221091103be1c580610442286424480f30492086c532866129d603ba1c5c061166a12da1c4c3890716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c0a581509317018c0b449378c920ef449b49898a861d745dc927a926f13ec82b857f0d4a031c939491f926e005448f49878ca219547f649859b2207b47884981967a25ae1918b8084f74554896814b091e13ec091827a92cf150c3a5862d0756546213dc56d211a1b8413d815092cb030420689f692af31ec68c81fb18351f7e5618015140104763ef8d871a9a04724aac54302964d7a4a7c2eb05de283a4a4c6ab160d11862308a74893f03242a0849e927f11f42eb951a927b1acc55b446b82ea514a0c0cc0d0302120c235493ba8f2449c12f45fda64617f413f82691c1d24ce6ad82711a6d24b62938521254a46d2494d1b525bd177627d85dc80eb13d403a48f99dd6354c0fb8e6a897f12fc10948f784ea42a414648bf855e040c15446ed89fa1bb245bc6d509fa4a42458c1eb1a850d7e75f8faf03ee364209dc2e703a240741af813b2a0e242a1adc35f0c720d6a41ad37b106a538a3c6c78d29e922be4ef85f08b9b0c6c2e645dd8fda1772451c4d12885227e2df90889137188c818911f276d22160098fdc88c31c743668460909313d453848439ed60c1c79c432594e628ec1928a24906320c45c98323169920c61978327166d20964fa81d113e120866eb818d1cb1207e236846f07864302350ca1b0c7229ba130c4ef0941078e0f181e10ada006413044c18026009224fc3992222127c24286a109811fd6a3794f90eb11fb69f2878f02d1161e2ea82e71f5d05ce1de915d02e5009e00f8011004e040c2c383cd03c90d6e1ad901c8f7b04ac3598f0d2a6e34c415747bb86721eac00e47a195be51545cd4799891e1aac98c83eb0e211e36380889e8e7b1b4c28088890e2643642644459828e43a42a88459130114de00680190a6d1cee0c58dd68e6f1544032873b27bd1c8628285308ddb1b548ec41098a8a1cac26b81088dcf120c5e846cf802a2e941938b7a8d7b166460a46b18a364482351c18b1b4d14d609882ae86df14d41b7469388ee1b9a1aaca7b06a91a1e80b88f88d0713ac8c5466780e2482a31ec07126050e261c492d68c430e2496c438785d20e1a25bc2f7096d185639b89328bfb09f449d45cd80e200922c2c02d0f41127e27e849e86a70d941a941d380e2074a2bcc0712265151e0388d5c855701c415542af80e20aba154c07105510a9e03882a6867301c419c453792d604ba258c015132d12760388620810711e4041445982962df20b3c03f02cd0a6614c8af488a32bc467b43978f360e5a1eac6d523210f3636a898a872301c48f24385875e482a1bbc22115b10dc6173872082770d7c09d435ba2d251c2009c78900250d4e0a98ae2869f0d64300433789ce53543c04071866e01c219ec14b27350c66171834e8483090441a8458862b10242409447259e466a189c88517650b3e496801512c90ad65af8015146109267cc898503d63ab205ec343079901c648b8071017a07fe5db801514e904e600a889b176502f614b80bd00e2075415181390c7a00540d241398272291c05e807103aa0924151835b063607fc1bb8a848273005412480bd00e21e9c0ea82a306b607fc1b58b5f1f321b3416782b302723c0433f946f0e1a298c4e442a3954e00544ff4249934602f605e8a648413146c8ad40bd8412092414b8a130f1a49f41ac890921d615c438c831b0546005453380bd14e10a8e5238bab23da2eca124c249052f29dc51d42498412051c03887a70492284c31c878d06b20da47f7864b028e3212124cb070dae0a8c14c90b505a24dcc9b74209841228ec104807103aa291c4ce8a6506860c6c50d927d122221a41c082f71415082600a8b8100e207543d3801513ae14fc532871906362c5c104927d06b22ecc484890b23da13d487591b1175609249328ba10c26032437685411732511c2e9953b174e0584a2e420982ee005429f87190a920c6c58b927d06b22424485913f21d6211418b824921e649941228ba10cfe184c104831316bd082600a831b02a61b5c4e1870d05a22eac2dd81a90a36417c0cc41ff80e243d415187a7160d01d617e84b080e301c44578074812b005451d407180ea005451d820903fe01c43698075002a26744ab8501052e052c04a4297802a282c4ff83410a020c6c518831505be218c8758b2914ce50d433f871106ce286c67b9544841305644d181ff83fe01c403a8015133a24a449694fa83ff1c6c0388075002a0c6c532895714160bdc5758a31067a04f418a886110c6219442085e321d620843f6919d14b603241048a670a6e50d439e86830d26185450d861309de04f4495892703a20afc36788bf1022080c52a8485088e0e348cc815b294a07fa101c5d700ee080a104d5010dda042c52a84f327a501c603a801500e229c203ac075056a01c45d9850102961b7c04ad0f505460a5c2c2407580e22ecc36982b512ca25845da82090a9e291c03a8789265e51bc1b3845080eb2ca45d5848b29c22a9c5af8b8106a61c6c0ba853f0a9605042808ae51762257c4b2896106360dc4388867f054643cc5648169273a23dc480824d177602448a5884f0fea46149d18b99012a0c642fe85d709d6271ca92849d030e0e446db838500e90dc65af8aa717020d4c57283670eca33dc111821d044a0f5477e931701e6111c1b844518d621c0c93f43d59dba398c0fb8d4a84130ad4104955512c2) (ReplayFast.packedGroup 6 0x2994121863112061a3a121ca75148e156c02380c1036a090c0ea833914760c8406483111fc9090e53281d50322146c2a08a471436299c4b7834d121a459c2b38159028e066406580df0486192c53081ab01c6039c07588031bae364c80587c3005a015c23d807a8acf291c38c81d5133a5544512856709ca054c39587290c963ed22b3c071148e07542b3929d0c95159e9ee8fe48ab7030448b43118c962b6c395944707860c42283c58d21250306023850700e20302283c047043a18b428340e58c5a1d62060c62d01924b0c3ac852b0a8a1d1c35c844b296a2382023c1b50182004402587a90ace03943d3804f008e1a143c48a650ab600544dc89d7176e2e645d3863708fe2b922b3c5010d31156e532855b01ca29542eb8a0a8ab71e9c060804f008e1a140728a650ab60f143d38a650d0a1e24347866a8ab723548788a4714ea29842b38a3a878b298423d8a5481cb1e9c060804f153d03063d380c10f5212142a281b50aa218b4064855b12ca15a4292840b147a1bb410e84ba818320340da85450f5218b406480c107e208749e1875e8183151403886ad0ebe46cc1e283f101ca0304472ca3d033120360da855111c21e9c3d486ab0ec24454559801f0182035c0bf914d101a04bc12c88e4956723843d487a7036a28f4559862d019215a40e9906695671aac3b085410b4e06d421c906700e2074c47582cf0e2119664ce8a751462289432c8a3a898300544c084c0940715ac2058a0295570304552c17f22992a8600a8bb4953b154495e81b5005229ec02784449533035c5fa4a9785e22b9a475c6d10daa27fc4f1875e893b14044b388fb2441096647586b309f2123c0a98259059e4a9424e4a958e4a1d1c44d4a8f82a65072545c0131f1d2a2670187771bf1226e314889a86f752fc1bd4a87a4220d940a392c9033e037c086908b21a10cf6276833c94d74f5c0144a6994c61c42529cbc314d229ac2e98a528ce319c45124a859f121bac7eb4a8389a21394271815091fb23f47368e7304de39ba165d2c90596097253ec1f1267524b60098fe28c17182c2bf42cf859e24b2494c2cf1251127e167849e91370b3c44d480d859e20323fac2cf0fe90c5616783148cfb0b3c33e48e5859e2392340c2cf0d010e0e167838283b30b3c0ec4329859e0ca234cc2cf0d31155e167855686230b3c1884513859e144a53dc2cf233529de1678bfa94c70b3c88f4857859e215a52bc2cf247d29161679410947b0b3c8f74a2d859e53ea514c2cf1685260e1678982942f0b3c8f8449d859e127250ac2cf27c1284616793a291bb0b3c46e4a0f859e4dfa501c2cf2419142e167850a87ff0b3c1ff4a01859e49d24ffc2cf236927f6167910293eb0b3c8a549f3859e4352092c2cf024927c6167913693d70b3c88d49e7859e45b2464c2cf1191278e16790308aff0b3c2bf4029859e00a24eec1611f111146458845106bf0d7c4ee81f903f635ca4eed1891d31172e07685ca8a770b3c29d49bf8eee386a230c461147504be0978133009a55324d3c4e509aa47424bac2d905e62d8213ec27d12ea3a6a13ec27d05023ada2bec9a705b20bac17889be8933126400a857c93970f242f648f784ce23da4e1c0bd28ae2aaa4dccb99174e11ec5d849ab959a26ac57449b7936e281c16c8a2a936f0bac16b8a02935f267c6338cd104f232a24cfc99f163631da4cfc26b050a32da4cbccd718f609ac65d498b8296268a4b3c5010e2125564aa8dbb04f236aa4aac26b050a36b24a6d0c928de04ca47ec8fd1e5209ac78e48fd850a09e478c48f99732005452a48b191f223f40f888b091fb35cc0f68e988f2739fc75b826f1d1d1bb616786ed21a91bd601f929a8bfb1b4c4a643b986861e4c18e83b884db17f413645198ac24b8a1e2c51925a501b61e280dd00d9006e00d8085082605a2333c29f211a19ec3af45db9aa23b9c0fb8e688a6f2cf422fc0151449104e16780170a6d0f6e19d917d10250df61be801287472dfc5bc838f16f50cf618e86910de902962eb946480cf07cc2ed406380c61b7c19e406384f6150c24784fb26aa1b7c0a5806727760e8c1b280a500c652144c584b280c7123c27d935500ce150cab1827b0cce029405383a30eee02849d284132a320f6c36f814b2776018c07a40a58cce0e8c3bb86df0296019c9dd84fb2ac609ec39189550a86123c9aa854f173a141422f9091274a0294209951900c64942479c64908f21a9642f8a608c932e8400a8a5a88bf09ec2a1814b09f6048c259806302dd0e8e36f806702964eec391943b04f644b42a1854f0c920e1486840678cce1e7c27d95630e4625548968543091e4d542a7814b11e60f1403386a50eee117c231853121a20e8c08389968747153c24787230a8614c48968123290a4e9469e908d2a32159481f854308920e8c4b346b597024fcc55346a58a86558c13d866711e6123c27d935512aa0f1447e9155024600a49d2854f0e46104429880a70826546459586a50aca120481f46a5891e13ec0a586df22aa153c896908d02a1104e35a86a50e96104c2bf48fd92aa123c27d9355078a1c8c2a195631ba24c4c93188fc80cf26d41b280671191265e69e84b491e7123c27d935504f60f1c2a786df11e649424c4cb3d126f0bcc57246678e46150c36f905b2ac6123c27d935504f6415c49b854f1312)) (q (ReplayFast.packedGroup 6 0x11ec23f467d8c5219f223bc38f08ed12de2009392822f4f148cc402b822e1ce425b802a8c1707bc6a544b7896e276a2aeca59002a2e7a15bcc89191a1cd463f42518a4e149430582b719c5093e17c82f71341035600a934701aa287a119c2331375002641387f1049e0944004855d041d1e4e00a82d71465186e5f88bf30a61182e68a8d130a6117862da860a88ef11dc7fa44df82961b5c28089e088371b5c4b3437785de0b745af4333802a0bbc17689a08467099c49789aa80cf5574033822306ed019e119955d044a3a0c20d8e8100ce3a143278a6480cf08cc743841b1d021bacaae82251d06186c47e85f90b160ccc26f8ddd01d61e4c211861d119623042f080671a6a4d4472e44df844a3a0c3ee8e5d26a234d40fe87b326ca1f0445684de8f6705641768802866708cc20d8e810c3623f404c955d044a3a0c715865d0cb61e4c74487b3082e109c0758e7d1bba0ccc415882d0f861f6c4a280f3090e40fc69a844f137e015476b80d2928b0f241f48d3503fa51da199c04d01d637742fc88b3269a397473d93510eee26fc69392ab075641ec2fe83328f67557411982250c3623f420d8e811d0619743c987b30bf23a1c2c589450dd91ece01680f31a691bb604c80b688375574112861b11fa08cc7418e871c56267c20d8a6512aa1bb4742894f12d91bb604c85f90b1619443768e89105620bc3d9886f0f6e187c82e872f1cfa1eac2cc83e70e1244a472e823114fa34d4982878c92db02644b68e7d006e02da4b6c59907ce41d24aac2332aba0894741841b0c3623f404c80ad1c56253c05b802d006e34d473e88158b3220524a7c2332aba0894741841b0c3623f42fc8e870b1625163ea88318f6e118c30f47eda08a15fa20dce2b082e109c20d46eda0e225b46ee90a71cb9186e10b955c8837108c73e93fb0f2508ceaae828504d6106c5328233042e3c72119c3772aba08947bd826b050a38ac1198d6101ce37bc0798f71159e194c0f58f7d26a23b62119c099044a3dec0fb9005101e1f4c0ed803504d60a1405980b7082e109c2118f6f1ee2013488488310cb6193c7bf8f7d01d637bc1198f690eee173226fc61b08c71cbc19c441b844655721eac3d5050a09ac65c43d598f209bc632437792aa253a13bccd304f231a20b2c16506ee01c43f683390d521d243a687550d56282ca3c8501044a1f8c1a6932f246a136426f91cb14c60dac1c58b45208a280c2988ea90e2a103c4a280f314ca1bb44c38fea82cb0ddc03887ed06721d243a687550d56282ca3c8501044a0d3437f83671026289413b8165168a453c20d8bbb07a9106e6368cb104d6330a1eac1650a021f8c0b383d50a620f1c4f9850508c631521bbc0710fda0ce43a68a0b28f214044e48171265e0524604836710260ddc7468d651dba07b450c4377869a0ddc1358ed503d628621bbc3771a7607c450c4277883609da512ccaf198209ac6354a0b86721a7c355874d234a1b5c03890f5211a2d749b38db293874f943c7816e936713eca8c903f2225269e0a988c283c70b040f149658792024a4a7cd9b04de367a3c3c9eb0f0d2326403932491371544547483184d60a147bb40bd96a2270c05e833f012a2a3240fd35d203d20361a390be90072a5c4f4479d88fa2e623cac3af135d1d1e27e889a8e771e7453247218a9a50ba147c071020e0972143c28f1c2e3adc1438e8e851f0a3c72882851c690a3e141828f1f4d196615a8297069a196400a89d722822eda32cc0710cb2291a38cca81012a2b921e2c9b9002a0f12376c9b9012a299435d847b15591aee5588095174d156e5578095174112c654989f902862aa20d2c0950349118678f82791e910d0600a894e82f30ebc2808d3d2116156ca374095896202540bc834108c2064400a831b056a284c35d8a7506da1c74a1c88b9048a0c5c532913f0f2a242493e46bb89620ce423082b5002a069c514899c896312c4476455b92ce15943c6437b869a0b5c18d837a88c3156c1a682d7002a0c6c2304699824600a2303c0910a0205ce24181728ab700540c884b114e2156c19c45678bae3c422adc2b10a770d9c88c44b1832212c21bbcc6b18da4f7c731434d80e214da199c4f90e2212bc1fd433193e21e02192c7710e410c4601781be85c30ccc00a8330848741b430f410985c2265451182db1455030610e80470212043406082430f3e1ddc02387230a8a06d431684bb06220c94555819f0b4a06d426a8a3d03924b9c36043258aa219342828017001e05fc29884db1191090e02388710183090c060825b01ce007212dc25b14e64f7452340c1808e090c5329461187a0302188c0db036a142c964804f01d614ea121c0470eee042408681b50486012c02781c900821dcc3d586bb25260c4426a89a710661c42188c3770335090e3bb850a834320c41924109808e120406f84090e564b3c272810906221dbc3bb81a10a36090a188ca6501be51849f680c18182004c4d9825b802a2e041938bb481830ad450980c114e6291c51d83211df2074450540c1802a2a840608b808213102424092cf008e15143918109048705fc54e40c1802a0c9c3b28ef8808f011c060848101be102439592cf09ca0f0c40f86471556181c12d8a9c8183192c023c04714ca090c00a8bb7062203040ea85cd1fca032439d43118c6218dc4818ba68487) (ReplayFast.packedGroup 6 0x20417f829d1a79020624784950077012c14d813680130874004821f12da339465a8ccf091e06cc4708d050a4a1454225830706f20e8a004c5250a2a123c0d988e1043e112c0da85290a4e147424a84d709b2136c266803b042a000410e800927ca1d7c0408099035e046c9d88007015627d20d7c5f919ba32cc66389ab060e09a4107815f90b20b8208dd3e5042a000401b84270936300c0e58ced03661a2408d85bb2389046e26c84cd0e22338c1e78bbe8103123c0d988e104a1002610a8001043a149428a848f03662384225808102be046c0048c2e82bf06cc0ef411b891e06cc470939f02be046c66e89d927ed046e0d68c531966331c019811a835b17e42c68037084e423c5208a370faa0c84a98415f891e06cc470801502be06346298c4b060e0e8a0afd39f19ba27642c14081842a000410e87e50b4a14542948527091e06cc470851d0926135c26c84db099a099c3c794590d82270c3ae8a270e0620e42be833506da001c0cc403b891e125426d84cd02be012c01d81ad00e202020d6c03b02be149428a848f0366238410f844b0a4e085400081af0ebe06b4128cc2f185230944d08307170d06be025848f092a136c26682a5010106b629382150002136426d82d10a4a145424781b311c2112c3af81ad035e33744f08cc6835f136426d82d1006e109c24d89cf16d506b62938215091e06cc47080010a4a1454225875f130e02644dd82b7035a00b44d5849b04a206bc65e4251805a149c28a875f0a52085400081b3079e126c128883319d100ee0af85250a2a123c0d988e1043e112c293821d27ca1d7c10e82b327ca123c0d988e1042a00044c38393071e00ec24d8c2513420c1c5c4403b89b2136c168803a89370264367908f0f961f5441387b72956141c1838735196d0ace9f2806f0216136426d82d1091e06cc4708c2f19ba32cc6838c83198e1bac39a82b30b92072c5b3842321c9057e2928515091e06cc470821f0896057c10e87e50f1e085413380010c3630bc66e8c531966331c019849a8c37136426d82d10012109c30d803b997a32b463f803b0566267a30dc4d909b60b4430d8c4d19520634497461b807600540c68b5b188e0acc625403b9412290416f8a2e8013123c6138c29183a309401d830707460054004415f8a4a145424781b311c2087c22585290a4e4e7c10a821d000221b46178c2718523074612861b060e057c4e2486d843e149428a848f03662384225821d042a000426c84db05a225144ec886d18a6302c0af8cc690db0854000842710da062c5048a41145e01dc16f8bfe928b14549cf8525091e06cc470844b128a109c4cc801513a1251666e8cb31816320c663830703e226a241cccc717fe32f466583cf129d1f9628a848f03662384293852508961d7c10a80010fca20e44dd89db19da255465b892f860e28da41cc48f19ca272465a82ff060e28e23f2c48f036623844978015174a2ebc5c188390fc924be24781b311c229b45c68a3f0fcb08fc1838cb2836706cc24792290a4a1454110821f2969072e5d2801514bd06b60d68c16836725140e581b305360a940258071125e0f240da852709b2136c28a821f042a0884000875f0fca280c168898719ca333c65a8c3519120c1c1598b5315a607040f883f31825280e2478495099a16ec86e935119ee4944098498789b2136c168898719ba32f46568c2918fe163404c842705664cac4cfc01516b5261e26c84db05a2253c4c3873513c221b4612899f184127866598c83133f0c1c1598b56930f341c4368c3a929f309c4368cc68fcb135c26683f501e60fea375c4d909b60b4426687111a0e331c6598c831a061cd415986eb16ed06ce11081b289370c1c0c68008836725b41e4894500e2126c4a7829d043e099c1e481b3184a309c60e8c2f060e00ec0c480088367099c04c87e518a634146638cb3031a00cc2fc8307041e28d4502882b05ee06ca3f2c07104ce00dc43689c918b2333c65a811b860e002651a8a0505ee0b7c08d80090fc921b601b858d084e21b403c494f989e3374672821f042a16346148001084e02640c3932a8937087c4a78221128a01c44978527091e14543af8987002a25544e489db175e2e944cf849a93b7123c4dd8735047e2f2a4e4cc3519ca063462c4987928a24bc03885270a2a1d7c2478987179629b44dd899f186926ee4d084271357341c39a8cdc934330a439a8c3a930f25141e482ff130e126c2938515128a01c43af892f047e0bfc1e489870e6a297c4cfc0f30381261e038823f1a0e30ec01b80790b1a109c436896d842a000224dcc1d093630ba4aacc5d187606346764945891e12545828945129f14a426684d707ee136c9cf89a301d606624a2c4d7099a51fc07983f4925f149428a892f0442112a497c1b5092a29eca5c85290a4e149426d851513461214874819901b62a7245fc647117e040c13a8536919739dc63280668df31be45324647855e0a3429b43c388da11bc1e1864691833e240f98ef4915b052c4ef488788be288a401c8dd234200a23f8c60f110e10b23eec79f10e11f6e3f185568b7b1e7c918918f0b7a19044f947b389ba2a0a3c9c723150d1e463f18a6888271f8c209469d84ce1a72177c2ef0f2504ee3c8813a8d8b11ec3624739807a46fa2f0c1b90bc101b6042806c837706ec33b857e88ff))) (q (q (ReplayFast.packedGroup 6 0x80c14c879f06d90a661b284590f51080e10185970b3615940a7810b0672063c3cf8368831f1e241a68181148e299c5388691031d09be38c8765002a025441240938b2e166c2b280710126053c1018132829f0d34038825f1c55024e0a78071134615442cb859b0aca15841a6954b02a60d9419c87a90446080c3a887450e12179c0998e2b21160ebc00c8011020e13a42988093078e117423280f4829f01c44d182030266165c2cd8565069a01c4715825f2116552c0a790a72069080e2cc8339073e4c642f841fda04a027c54041d5850a09bc46541cf814e414a0c7ca31069a11344748575052d06061a6801517862ecc0a18b5e826b0a8c04a86da822f20ec52380e583aa523406386ad01ca089426040e583aa523406386ad09820054a4681d5018e1aac5d5867f01ca275c900889d1046225c42786ad167a14e42458bb70a9204d415185510fc61e2418d87550e922e0432c81770e3a1b5c0a9887508020a6458b834f040a045c38982d109fa073c5cc8a1905e2080a08bc1530dae1aa416885bb13e6184432591170bd90396a46813505461164a46801503aa031c5db82b5002a1ab407240c78fc600545db81d5291a1e240638b0707260ad4072cb3d1702039442840c7818e00543f1813505460754a46878903022eac0c78117044a0bba08bc0150f1252340ea813505461f8c06381811756063c4eb84ef0222192429e82b3176e15249bb8133170205dc38e811703fa1bc4a9a8e4a822f122c213841d022d060624784f92632150c8918181009a0eac15b82250cb21d5c44d89fe856f1d6454a875a831f00544eb80c70c920acc3f18bb7026a0a8c0ea948d0f12125c08882b709fa063c0fe86230c52298c38741fd89fa15443ac93770266196462c8e4f0dae054c1f0870a831f0444245853d0a920054309875906362e040bb871d031e1fcc3fb887521c207f215bc01513ae031c3248b99035324fc50c40e58c722c5a063d48d002a06a45cc84fd01ca1f8c5db8135054607543c480c7056e149c32c86d711361c2c2f389fe8353039418d81d50a8a00545db8549026a0a8ca468789044a031c5c0871702ee0adc4eb8659059e13e45d581a910ee498c5d3892514310b3e36b87890e1d0ade3c480c70e4a14ac00a8b81044a0d3403887e30a022c1c0a382b504be214412386550ca23dcc16782230b32189a159c01503aa523415b82b324c626e2159c7e30f120aca15bc1350546075400a87890c9211f423c8b99174e445c0b3c5170a561c7c61b4135826a075400a948d0f122edc5d5854302ce2e9c31b938929ee252459e82ff056906062a193190d5e357c36b865882cf0054608948d03aa005409a8bab2632448c02687e30246059c24189530302295c30441678f12075400a813517565234931854326321aaca9989b2826b075400a948d03460b843248bb713ae0cd433f86ad167a04641d18ba7026a2e6423e860f112e213c0b382b70569059e00a8b990cfe1e248d285c9180e0dba09ac54d002a2cf408c83bd06c2052c36b90f52392059c09a43618a72125c1b082b508321fec2f1809109460e3437343a3802a0cd40d189d705c219240ba83a306c20ad40a0942c874752340ea80150d5a2cf4505896b00250cd600a81a313ae2edc170864903aa523419a84bd083e2e9c31b847920960e8c446441f802a068c4eb833509d62e641708789291a2c1c15a836103aa125c5db84190ff60e8e89f83a2883311ac065809109063124373804901e90cd600a8bb70346275ca4681d5066a225c42783a38f122c1c15a87e3002a0e4c15b8b3c872701c43fa4335802a068c4eb87e303aa52343c48335069a1fd219ac789291a0b8432480150346275c5db8b07056a14e408c860f23322e641c680910dce2e9c31b82ff90a22e02177c18b00250b860ea948d05de068c00a8789176e275c1708b5f0fc614048d286a902960b3c50592c285c31ab400a8b3d05c2046433f8539002a225c25084a309d60e3454f8b9885df07540d1853902ea0054a46878901ca0c6c1a687e302322edc4eb8b0706c20ad40a086cd05de063c05682ff112e0acc245854b03222e642759199071a1a141e286bb076618dc265888f12161154286876c85ff03941a680150346275c3c4948d160e0ad41708bb685df00545db8789291a2c1c15a80e5069a1fcc170c84f056f468c5c040e583aa1e2407242b3916e13f4386870f0bce1b4442b42a5a58618b41f8426d802a1e944714251885a438c34141af8d2619448f9406b8bda44140d7406980d601a4a9693de835f158c109822a835b06bc0d6423f9492290423c8a42841f27a44e9847913a107f620c881c83bf423487e41cb8e821cb20e0c9f10efd06be0d78efb03da360a0d7c1fb0c1506b67538e6303ea34ea08dc2a90a6d02ae177897515d20b7456a40819d7e39ac0fa8d42807707cc0fe8d32800f09b49914001843e14a426d84cd09ae136428e81b3091e238411080010a4a14542258bcb0076001c0cc80f3026a268a01dc1c1185e30d420f8c3080132f0c53340018442123c24a800900760204004848f0366238429385250a2a02ac08d829d0ebe08fc10f844b042a00040d68735035e30bc6298cc7031a1eba0d7c55d171a0e3c36741ad987625540d68d0682370ebc00440ab801201c41d740818012123c0d988e1092a) (ReplayFast.packedGroup 6 0x436a13bc01514ea0a5c1dc834c823304645e140098e9a12d40044249869a1fe45d941398f3e04e211fc971162e0d8c5c0423180e21f8c4d1945b0ef223920fed02514ca17540fe41db83b6105c11841db842e388c1118d95044a38e410e8e110b1e17e40ed822f1bb608fca668831102108fe0f680e71a59076e10b8e230446365404c821d1c22089471c858f0bf2076c52681ef105e38dc3db80930c3e187471f872f132108c61118d95043a384410b8e23044a38e41188e31045a076c0f681ef1a5a38dc04980f3261238fc71a8e330cbe233a118c2171c46088c6ca821d1c2200d41128e390b1e08c43978a13013217e41178ddb01d638d42118243016d08c61128e39042e388c1118d95047e08c41178e3b1bb603ac71a84231176257471f423f8446365410e8e11042e388c1128e39134a076c71f81ef012638da0d2c11314cd04e609c87db0f12063e04a83128303027c1514139830204e404ac095054504e63c4818102721e245d9875303031ea43c483650302291c3d483650f12060419d81a5031e0a5a0d2c78900e24bc45198a1d06f62bea0c7c78906761ea41b28181026b0d3415a833d14cd04be19f8f92817b0d34049812f031e027414f823f017a268c4cb859700e21f8c20981a5025215ec3608135092619cc45685ee817b0ce404e8749012604bc0c78071166212a411f89a30b2e42bc83990d904f60aec05e82490e3108fe1118217013a08fc2dd90ae847f0c6c038834d01260ce4097818f013a0a7c131872f044a09dc12a8341047d09de74c8fb31e5636f42c780990bf209e47d087150a1e0fbc20b88b10b5d098e00a80251766485414b82b506ee2ef204ec12f0672063c1128093069a01c44cd90a90206423433d87570a8604cc09b814b007e027212ac34d06822b92097c12f0e762eca0b7c16f02ee11a20b7c3bb13f104be09782250672024ca46945f02de07560ea8baa82df0ce41128093025e01c4a46834722e619240c7945f02662c040b7810b069a172434884ed254e178c474926f056a1b7c0a588ae847f0bcc5d9412f867204bca4641df9f6e3a647958dbd274216442d7412982521a620c7c33901260d340ab8b150e76063a0eac01514cd063e0ab82250126063ca2f8bab1766291c0ab834d0d22046471e82f31431063e0ab8093069a523458a416b869a01c45d98989107d055e038859702ae05ac33b94791a7a1b040829155291a024c03890af046617c42dc85b719ae42220b5c093069a055ca46837282af165c049834d00e204bc6c287c906e504be04985970e9243642f540a183da35ba04ed04102d217bc84640938142024c33b8546812702840978071013a024c8e7825e825f08740b7809d01261ea4a8b85eb0be2170c51085b90c7d0286097834d043a1d344d78751013a024c3d480a102d617ac2f880ab0b7215ba050c34d04aa38ac4d180710be2055c05082ee82d704bc3a6834d043a09544d7809302d6170c14c416b813a1ea4097834d043a1d34715810b04aa26bc3a8809302d6051c0c7951909f645841f5877518320acc1a2415780e217ac2f880a102ad05ae097874d043a0d341b38813183104be04e87aa814313fc27b8132813b1c24381821d069a01c419c87510f3e027409784e101fe0bbc372814b014209740ef838b03aa019c1358eaa825f0874381816f013a0ce4380870901260d34038816b04aa04bc0ab878d208217b20b5c23f043a1c0c0b7809d06721e7c3a28751044a024c038816b069a0db405e8c6d19860a1467d416ba11a15b42f685730e021c243c6879907d60f845988b4502d60b8211fc21d0e0605bc04e80930e121c0419c80710aa204bc0ab89df0bd905be1a680710f29055e1a680710ada4a9484689ae825f04bc0998011092a4c643cc8732813b1e24049821d0e061c2438083390ea21d143cf809d14ca0d34038831b224638ac1d7815704c61544012878d254a05bc2f691c907d60f841438a9f133a299c34781131c760bb411f4263843a1c0c0ab90fd1345055e1a68e2b00e20b0a04ec34d00e216d483a809d1c560ebc0ab8263059e230c4d3827684c70d3471580710ae60e1412f855104ed055e038834d1c560ebc147826304ee19144d391c8813b41d42da807105ea14a429181010dca0bfc04e89df0143051c482409d867201c445c8333028e055ca428b45013a0284a2793188667148c29489de85ff14a4038828f04c6052c8e4864485eb01c417f810305ea1b9217fc7e3069a26bc92382550fd90bd61d7908d215215cc0a582ce85df05340a386e485c3111c3f084dd077a1052169c33314960bd44ca42cf8c8a153422d85308587230c4d3898a856f0b0c46142b3802a0d345d98b5f052e2c5c1a885b08533052caa582d084f300dc2c6842720dd09561ea825484ef43d44d1426f869a005443d8bb2826b0d340d28135002a12c212ac2771955080e6fb82791bd507a60d28a8083bf0dac1c58c18812707a42cb80930b32077c3d587512a32166c2b2814f0216063a0f4c597012616640ef87ab0ea2546403887a904061584aa583472876052c169936f269e17c45ae904283bf080c04985990b2e166c2b2856100e21c2419c879f03d2052c0ef88b883d30ce4aa6834d00e2097c7158b5d03d20d3471587e3142e02f41378efe8407024c10182990296095214cc3390126)) (q (ReplayFast.packedGroup 6 0x14c085810080a70594004807103fa014c0638249101a0ce4084818e80a707f4131821700a6002410e845104a909ae0048277156a066c075810284c707f41a6822385a6085e0298217001235cc7958223043a36f405e8e99013221fc7d74231813200b43f494ac83fb0d340b2800900e20c6c012880d002a07f45d983771c7e42a413141fd802a05940048071063600944068b5f069a031c4eb833905b6063e53c92e082cb05940c7410182d2014e111821d00a600246de834d00e23684142828304d637646cc90a51b5d01e669e837280a7002403c810103fa089407980e72012382c118901908a6527c029805b26ce3c4a118c225001201e410e80ad1a3a347c0fe834d0b6a08c48578707018e1bfc2648fb3050e15f2118c0091d860d3480d82851f6507f60808079043a002411280f31d86403c07390090b12382c08a901926a23c4c0f785591191045642390708203085c0048079044a3d1203cc21d042e002407380f300f239d46f48f410b1e2b3c21189730faa1edca518f4726a23b3c0f58f2a80f301e4021821d001203cc0738115082e108c9848eb9200e344470381011e124dac9b785610dc20eac83d84f70122226c38981fc820307bc08041158bf2026410e800901ce04543e587d5104e1edc1188463284908c66f1907111663b149a88e6a822b01e4021821d015a002407980e7069a000c05b8015006a045463d8e1d102a08c475f80c701221e845d94079843a085c056861301e6039c00485cb1b6a0b0c01b807928ce02dc04c8de880f3163410b8009069a01c43e787d510de1edc03c83c9059639d47a083cb29463d0c7a390750c12165c2ad810308c2518433c42cb8faa1edc23185068587002410e82171e763ac470285f9006a519c3e5882720e222cc80093511e050ade01a881e856701c43f18009068e0cc214cc00900e22aec124428f869a01c41b38813183242a45864287844a00241f783f307c6111c6da84e902a6156a13dd4791629092603880c704f6092419c427b822e09ec038831b004a031c09980090532042471f427b80e20c6c01280c7069a1a6c0d28071063600940638a75053227044c7834d063625f453241a5834a0d32124c0091b11080e2b6856513fe12ea030c02f00c107a695781c683bf16045b740638e9200243c0828f00c60b420abd34f20b5018e0388d3d00220adc112800906da0ce44a089a301e6031c031914f0e32055c92185cb044619246da873b14ca0894004834d0f3a3ea475a82f30cb62a44525414f818e01c418f83388207040c004821d0e1a01c42fe870f09fa04740ef894d029d077e14c8102823b15942b685ec820701c40ef834700120d341128217043a0274081899b1c5623f43e4945f02662d7408e81e1269e501208ed4d5069a26bc0ef854f023a02ac36f938302a104761a680091336275450c8ee903a208bc08e80e71f6209ec518411d8406377a081c21d013a088c112807103be0d1c004834d03c60adc19c945f22e61d5c28b81e914321cec081823302661a6c0ed8e1e8207040c4a582870c2a05a40738fad02d9040e3f18103166227d484e811d1a7e0acc3308bcc83d301c40f187e300120d3458a8acb020604cc598880d13ea22c40f441df80e21f8c004834d0636523453282250446085c10e809d162a266c081908b06720db42b2872515b600948b987571c86150c54c824902664aa44fa834108a2077a15dd1c90a4a4e32159c03b023a2cfc749429982ca0a64004821d0dae031c1a680710aa2054c40682d1059a04cc08b83728533002410e80c7069a01c40b28153101a0b2c19c82c11b12045c0998b1525ee066407388b11431059606389a2820316b4a6d40c782ca01c40638101028e140433b855e851f0024a0b427b802a1d940978d451cb90406080807100120d1c39e8164820314043f1827b02ca54bc507810122fd09ee50580c682cb05940634117822e299213bc51b2175031e0048b070a0201c41a6918d28de1c3436891cb0b6640844cd8a651076031c523426f84b6004a0b7c2130c9a4aca0a1c1ed1e1d04e644c8421167e3e7a01dcd3f03f200ea097c6c9069902563b99426812700545af82a313de1d94068835d0ffe11aa033c777187a3bea004c33900e20c6c3c4812f00121e7c0128a4680131ea404a800902a61d1436f836524222f7c0cf4009825e291c0048071025e2d7c4eb8bb300ce024c1a6810f052e2994123813904de3d4a004c12f1766019c049834d00e21e240b78b5f04ee050c14b8a650012091c8548ae50baa3d4a13bc12f148d09be8548e3682df04bc523812f1766019c038831b0f1200940318a65175609bc09cc5d515c9019e097834d00ce24dc5d94067825e025410e874d01260d34038831b0f121e7c0128a3500ce26541788a0680cf154420d849d16be091c0334135852e0cfc509412f825e02540a380150ea201c43c4829704ee284c3cf879302720cfc538935f026904be00a809501260d3418d8789052e26741768a1914ca284c19f838110c2219487888ab24fa29d43cf884914e24f1c2ea82b506ca04ba04ac0950e9a024c1a6831b0f1205bc147879f1346106c14c827b14690a66147879f0f121732147c789062504e63f181390a1509ee527897b145509de00a874d01260d3418d8789052e29d41a1827714e2106c15a82d7236e) (q (ReplayFast.packedGroup 6 0x1f477a81151fbe015c7eb85ad00b63a7c05b864b017a3f8c3308a0c817b002403080471bfe1ddc7df82390fbd02de2df856d0ac216240dc8035012e113c500846d0812464c15b8a65100e204400a80e50fae22a457080d308fa027c2ef407d801203cc7e7806100ae011c6ff935126de3f7c81385c508a611c457940618012015c7eb8019128e3a7a02bc00900ae15840308ef5005e0064115856303ca005c1094061801201f46be80570b2e3f8400c8e9f00c2202490d8f8880c300240238dff005e371400c8e9f00fa35f40f687c100c101f600480191d3e011c6ff802f1b8a025c07993691f9e3bd405b807d1fbd02de00480471bfe4da477a80f31f9e015c2cc85cb1f9200bc6e280b704723efc4df892c816f108458f407d935a045202bc00919ce33942e18ef500323a7c4d6800900ae35f40798fcf19ce33942e18ef5005e006411580471bfe371404b81151fbe16d4439907480af00240238dff19ce33942e18ef500323a7c0178dc503da015c7ef934310361f1c030c9dd26c9015e00480191d3e339c67285c31dea07b40178dc5008e37fc83a83c9125a51dc40b87c11fc23b04404944c803300246728ce700321bbc08140198012046402b811b005e371405b8d7d005a011c6ff805501de39140258061036a3f5c08080bd1dea4d3c61e93e5039a00641588fe104ce3e24542812f1f92047403e83c9018e206421b8314823b025c08e412f805a015404b83cf28ee04763df87c10f8a1f5c3e6884d01a602cc0d183008203002408c811b008e37fc05b8d7d00aa01840178dc5012e169c70d8fc9079e51dc3df87d70202034a08dc44f00ae04660048fdf00c2011c6ff82151e6608dc3ef4057801203bc722804b0a32192c05e8ef50b82073414d805702a902de00480b70205045602d823b227902de00480f31f9e011c6ff8215016e4d447998fd7022a3f7a077c00900c2046405b811b01e64d44077411b80c200246be810b005e37140c3815b02d2263208cc00902073bd405ec00900c2011c6ff87df042a25da030c009008e37fc0178dc5012e01846be82151e6602f47228033030e02cc3e5882720e23f7c9a88ef5045e284a05ec009042a3ccc0308d7d01e63f3c0178dc5008e37fc67380bd28fe02dc40a829b1dea3f242e58f89045e108458982f705be0be44d88b090dd22c8205ec009042a3ccc0308d7d01e63f3c0238dff1fae04547ef93511181018600480611fae02dc2d48ef4816f00242cd8ce519ce170a030c009117900be10f80091d3e03b46be8f89005e03c47e780471bfe01540fb933d0f82202490d8fe1017a247c05f806103860c447eb8fc904ce02dc381897f046504060c980571f7d02ae2cb81ba80af1ddc4964047801224b400480471d3e03ac7e780e71afa02ac7eb81fb00c2015c77a933101df409c50640ab8012011c74f80e71afa038c6e2802d214e3bd402b81ed016e0f243b387bf0f8241ac40481bf203e154c2c893451fc20ac438180ab1f1102de00485f10e063e247f0933d192e486a023c2150012038c6e28f33013208ac0758fcf01ce35f46728ce7008e0f241e88fd70dde20cc77a8fdf0b5220a2023c00901c6371479980990456039c6be802d01d63f3c6728ce701de011c7e483f908421bbc77a810100ae01ec3e087cd016d011e00480e71afa038c1158101009e03ac0da8fcf008e48a408189a323ba295c4798a648207036c06f80d7147a07644ce8015041d040600489dc808f002407580e301de371479980990456039c6be802d082e040405a87cf0f86040c4d1804714dd040e0048d7d02b252e427f807b00ae3bd492881e08203002400980e30456039c00a8a65008e268c151809f17661ad48b883671f7d011e004892d009e06d40758ce519ce011c06080d7147a142c813877507d503be004822b1f9e03bc7e48819078a065c4dc40ef801237147e7838d0842111c5288015172d031e00483c9079e0eac7e440bd801224b204ec00904dd01c6004864680c7002413a811a80a70df4004c21d0011006e6c781431d7900260298117018e006c1128053001201c41a38063013a28643e4945f02662d7419b826b017a1b7c0ab90a102020b4205ec01b017a0d32063c053022e006c07789a3018e027419c834d1c5600240388a190202428436f86788203006c038810303c603cc01d40ef8672006c1a68e2b048a08940388009020215942b987250eae150c077880d0566547c08c870d231a13f408e41198036027450c803b01e6040a077c053049203bc4538b8102d62eaa080c053001201c412f880d022d02f6055828e80c7002403886d31299006e02981010f921d2408b80bd044a00241a680711432006c03180ab28f204bc1ed8367029d00ee01d811880c7006c0808053022e288436f87c90e9200244d1833705a20a7c031401b8202014c3e48009022e01c4a8f86df101a055c00d89a2825f0024038880d00a60d3439d8b5f17660b740978f5514c9053e7468edd03de3e4a08ccd3f0232250c69b411983f6397a084cda31dbe109c772410186721a7c355814f001201c41248347245e0a64063834d13460d9461e857d1432097c5fb81db04da06944c9898e80a70874029810b02ca00241a6807102020924406827b06e504061a681090202088a084c05302ca1f8c1a68015021e04642ab89d68203) (ReplayFast.packedGroup 6 0x11f40078a5b04261cac1a084d109ca0dfa0abc0df0902067c3248153028e1ca405740d381be0054a4c834480b7014c06f844f002a0644a30834502e606140c583bb02aa0074076935102ae050c04b805b01a61f643e68a65002a11f4001418b8e5e096a0c2c72f01e6060e12d801c82e7037c3c1922f0a5e44d43bd416781be02fc208889281630054538801514e6014c14b80152aa628c450d80b114f2299c3cf872311f2059c35688951432547c2a281d114b60bd41c78f0282cf0054533845f026619c418e82388163554c3cf8501028e3e54029845f14321cdc18e80b0822f091c0e140fd93d60e0c02c8ac481f7186400c40e98c2608aa058c1d1028502be190916323390256294809480b31b4c3bb86410c860982019c03301f5014e02c87c9291a1e2419c8052813b06d40dc80e480b3027402983c7022d014e02980af022e01645d984fd07e602bc02c8bb3013a045c9188a470f121f8c0098297021a0c8c59e93770d5a1d1a02cca47174214f44af8a65016219fc371809d022e1c8c05783c900261e240c4818b01d242fc5af86cb052e0c8c59e8579178613b458b80bd0942225c2f1884111d203f44eb8687027a0e1c9c08203057a075c2e786610cb6093402c929e81fb222405740e98026291c0c18ba114ca25840578aa7134613fc048925116be050458b835d241e05cc5d340b1815e02c44d184ff0122494405889a3015e13fc5238a65154e2e840098183013a1e240b3828f0dc62d7c0a08b1706ba483c5d383bd0906254c929940720e502c65238a651742004c0c581830dc6027408b87230f1222542a18bc3091614cc147861302ce02bc85f8297017a22245af86cb13ae1a1c09e9117174e11e42019203085e0c2488e8880815f014c04e81170f1225840d780af066a150c1e585130c86278a057c1af14ca014c0d48bb31732174c2788ba10f3a027408b878905ea2eac37880e9015e184c147867f138e22742f185f311d20f4c26286f712c22ecc39180b10c82190c522898881631dfca028ff310b61a1a057c0e900a61bc45d58789013a0bd40d78ba10352291c29e8a6517662e642e9879d12c2045c0098251098e13141db83b5082a06340c280b1015e457c20280fd0a263ff207ecbb3173213c48cc88a114ca174c4b1895f12c2004c3c486410c8603f433f9033148a47047fb8b3d04d218a40dd8f6c81fb0a3ca0089e31ff219bc36c868d0f6a091407e441597322e840c487f081d3014c5d58789013a06bc5238a6517421e745cc81170e4618c4328877f09c6105493487f10cfe042c088816713ae03a4859441580a6291c0c5801284a3470c0c68250835f014c5d081a9148e14f45328bb31732174c278879d174e100c1d9841517561bc40d7441580a6291c04e81170e46004c3c48579130106a60298b99013a045c5d08a650026291c4c08a4714f22eac7ca81a913ad104e4ff889487e71f8c2de809c87d73e6c7d28427113109864fe946e84071fac13040098012080a106c00904190f8e004844087c3002454543db801222121eac00909110f4600488be80d7002403542a580120a921e5c00927790f1e00487dc878b002496143bb80122a221dcc0090d290e8e00484c087270024475438b801248da1c2c00909750df6004891c86f70024333427d801209f21bbc00912750dce004869c86df00244944363801225621b0c00911ed095e004825686a300244bc434f80121ac200ec00900390d3600489508683002449a429580120a5219ec00912350ce60048870866f00248d9433580122ee2199c00914ed0cc600488a4863f00248554275801209d218dc0090c690c5600495028627002475d43118012551a180c00929d50bfe004898285fb002481340078012001a17ac00927d10bc600492f485df002479242ed80123202170c0091abd0b76004928c85b7002470c42d78012370a168c00919c50b3e0048ef2859b00247de42cb80123bb2161c0091f050ace0048fb8854300247e3429980121d7a147c0090eb10a36004875c850f0024674428580123f42141c0091afd09ee0048fd884ef00246e3426f80123f92136c0091c0109ae0048fc084c700247c5422b801208aa12fc0091c8d09560048ce0849f002466f424980123eea11dc0091c5d08e60048e48846f00247a5422580123362111c009197d08760048d74842f00247e6420f801235ea0fec0091fb507de0048f8683df00247c641e380123bc20edc0091b8107660048e9a8387002476941bf80123b6a0d2c0091f09065e0048dfc83270024797418f80123cc20b6c0091be105ae0048db082cb00246b1416180123e020abc0091b9105560048fd4829f00247ee414380123be2097c0091f1d04761e28a64823713f42f290948233102492a4115828a00a2081c009051904060808a4b05fa2652080c015049d03be3298d6c81cb002431680c90455031e1f79317261254042f840bd868a00545af8a1306a20a5a05bc0091d4a07bc442407d8012234a030c00900563e3a02bc5d314c9011e0a2816c805f0f2428740198012011c017807d1afa018402b8fd71b8a006474f80351bfe3e240b0936505421f02009c009002501f600480f31f9e018401780190456011c6ff8dc5012e01f477a81151fbe02dc86080bd125902de004802f003208ac0238dff1b8a025c03080f31f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x479c043824c82e71f8c0218246824b0b9c01581730a86047c98480e714ca074c14782990a421c9c3918213024a1ea427e883c83a7286438a86ab11ea08cc2ea8e371f5607dc6db8df51d22061e2c781870512310a092c543091e0cdc8898779097d047e01582e7023e010c1d58563107a084c0b9411f85ce010c08f907b0d6e0aa4a6b82ae823f0fb40159309073e059c0e987270e460bd43d4402b823e49c4184823d07be0fa498487e3005628548448153134500ae27b86290c460bd447a87e3106e021c5328a19005604942ea915d11e63e8a184d271008618a4983811f05ce0c243a587150d56014c11983e11d3238fc1448536861313dc96e82750a6d0bd6355879085cf0884698922909ee010c2d39307261210f414782990e4e1c8c3c887a885c71d0c2b442bd862a1ea42f289fe851b2ad44eb4285887641ea141c13f0e210636509863b03190a0647c847d0c9109fe45189a281631e9c02980b1045d09ee029809e84ef13bc3f5919884db014c58a426b8332268a134c323052d098627f88f884bb47744d142578b7216d42384251a9c2140435f8028849b2844125c5091345091e19b88e5134509069288360845f1e9c00e422587f623e2106c7230531080e6ac87b08403256c3d34181828e075a076c181143203b410f837c8303286410080ed03021c2410f8363134645c435f8c08830308043c4818111e90806076821f041a2864113820109aa1ea43dd83630b760d4c857923b066e0662100ca1904060894273820106c50896101820d0aa2089c95290af29a20cdc3dd420d94321c2438080ed043e0d8c100820389b614a4a6842018aa252a40a9837e83bf0fe410688f883af142453541bd851606f20e1c50129aa13a20ddc221088d06ce109822a835f0ef447c41ab8656117a0d4c47508fa00c20c6caa3002a27ea0b7c6df06ca26d406092190a5e05fc85f816f01ca1eaa0c2c27b050209a413f90111eea0a7c729417b845e293209cc13907d505ce076822a82cf1ae41474157895e1b0a09fc4fd139904d60db93df11ba0dfa096c48f03662382009c0130771047669e8006812729944f7863b0125033e04888f8819b222400540b181e6055204ac3f911f101ae28b852b0519019e27b808d2409014637a805080af1024018d25311f1002e018825b0062015c00586e30f565304018805700161b8c3d58053019a1b8c00a81df0be20f6a02bcb1700ce015c532805311f228642eb8aeb16be1d9403582cf037e050c2f8870905b20b943f1853713ce275a035c8b5187a33dc19e40678062096a02bc0df0196014c53288f9023a02d431d86c51116235416a8ae4806300c458b8057052e02f4035879f17662d7c36588f909e229942e9805314321d942f882e7233e019c47388ef108217cc46d838706e20afc5eb89d7048e131c05a8537120644b432486831755015e035879f136a00c45d988f914ca174c0298057023a02d41d9863106ca054c0cf80cb2861015e1b28153190900c647c80150016015c53380b100620ad404a863313390256035879f11f2002c00a805714ce02c401882b5136a054c0ac85030a9e067c04a819a8063299400a80530d960b8c018899d027a0e54530926307b21922018ca13028e067c53285d309e2014c01888ef11b600545eb80df14c102c600588f914ca174c00a805714ce13c4035805306ca1ddc15a8a130d9600c447488ef0bc617cc46d8bd714c2033c4ce82010161033e1ec80b19206192202bc0b100ae23e400584f100a604d4067836506320ad2067c057016204d4035879f0be20b32058ca6500ae002c0298723052e23e418e845f0d720e14324847d225a00544ce82fb0fc61c8c0e986130d7213c4336919511be1314365887d07a60ad41c68365097204b428540578016015c47c406b80a61c8c14b88f9217e01ac53c85430af202c429b8377027e0054005831d07b6033c12b413f80a62d7c5328bb3048e174c7bc406b80d61c8c85f805311f21b8c09f801502ae174c0ef8a5305c60ce417a940f14b9055e00a86e3016223e4029833905ea3fec324838f14cd04fe37180b100a61c8c47c8a650ba60f1417a86f11ff502c639182dd0bd101ae391872f01622ecc3f1922f078e04fc320864306660884391872f01622ecc91783c7027e19043f186430666037c36989f30cfa0d3c85f806b0c9a003c00f8b590a6a0972035c0df02ce01ac06288e480d7299439190bf00a623e450c951f0eca01ac2b3413f816a014c47c82f50c92121c23b8baa819f091c0ef40cd85c604ba05ac85f1485016e01d8a1880172994509805b01621cbc00a825b147604d4530871b0c76002c28c80b5082e186498d8018816b02c4397825b00a604d400a805b14761c6c530863b001623e41d9811d14b6030405a80cb01d6038ca18824103b2076c2eb85d10b5d02d602d851911da02c4397825b002a2984aaf87e300a6005447c80b5133a14040a390e914321cdc83a850913ea0f5205ac47f1431002e530892b124e04740c8826b050a0d9424380eb01e203cc518841704da09dc14180cd019e00b405a87cf0fa2002c402817b027e092c0d5831702b6123442a405b91da02c400a88f914ca016c4818a3b0c9211f41cb80d38bae286202dca1301be016c3bb818b0c821b4c5328053002a153c06982250fc628ec0ab82490c42) (ReplayFast.packedGroup 6 0x542448688db1212019c9318ba102a6024447a86d7057623e43ce81368123037c1d185e3002a2edc14b871d02ee498c5d085490fc6054c37187a90122184c50a80a12776445c25b8baa8143014c47c879d0ff9024600a8313051e059c07e867f24022eaa033c01500a6014448b853f14ca019c47a87ab01222edc31c878b121244fc875829704b608fc0bb955b04de180493286490182081430980c9045502463d594c080cf0174352806708ea096c05884830015019e12d80510dae299402e86a500a6054c50c80df057623e400580670bae1e9c31c814f0c1209ba035c72f0c3d0176532863b00a6113c00a80a1014a245c14b805d0c962edc3d4826f09862e843168545078a0324035828f07e252d4287882080bb0a5c0528917014223d400a8961089e01442a786df0e4602440a9816f00160d9431989b513ae146408680cb0a6e043c191805d178604cc360869104bd017624785430862422427b805d0b7e05fc0be8c2d01f200a450892e70455032e2278051014202444da810d0016054c05289170e461b7c2a7801512c2032c5e1889f0651032e048805106ca054c96680150122029448b80510c66275c08880a111ea13d422789b5021a14644b0816f174229949bd888d0bc64a9c33f90f7024a170451040a5852e1cbc05088f5002a299431d8053089e0144193893901262e840b7827b154d028600a896114ca18ec029844f00a2024414b80a1122e096c49c80931742002c1b2921929e2142a050c01500a20244aa98bb708b2275c2a8896114ca014c26183590ed20e8c5d0890904b21ab406485e317562f741c5409380a6192c3d3826e812300545538a6500a601444d1814b229e286405288f880eb176c03a8d4103e23a5203ac1eb014101a603481e480a30144532406d84f623d2033c01500162eda028c2b500da014447a80910016019c049888900e9024e00a867f032a44445d54075802a275c09e88f509ea1a1c005848500a640a447488f10bc61fbc9008bab09ee431c1cc91110216058c03791bc80cf014447a8053056a005403388d511b2210445580bd08ce2b92033c06d0122002c00a80670c6218ec14980b480cf01d447485e300da024400580150fc6024c33f80cd13ae480408b8bab01be0ef48ae84832a86123c27b806720761df4340409380ea239c445801500da1924048800b00a2154415a80930d4a23cc22b904b01960ec4068811713ae03f40a384ff0a5213a4823819e822f23cc03a88e711161924352904b098e210415a805111ea1b2c1748117017a0afa08bc0150ec9034602982971272245c068828e8127239c420800b11ea005406f938d0a5a03f4aa1833b0eca0e1a03ac06d0122002c15a805111ea1b2c029809311e6037c9c6852d01fa01d450c40fd802a0a32068c6130cd1024e049805111ea175450c409380a619aa048c2b5002a2edc02888f502762862028c06d00a60ad400a8051176e4074485884515ca49241ad89d701965032028c06d001613f400a87e3056a01440a38091145a1cdc14b94870eca14dc191811680a30ad4036805100161f8c0498a79093e245c35280530c9224e414b409380da0ad4028800b01a2121403680150d4a19243b282b513ae2b941728093001613f40298297127248d448b40d180da00544eb8bab022214e415a813d00162b943b282e501a203f4049ccf7012503f627e94ef07ea01bc1c6827681a300543b281e70127014c775879f04b606fa028c00b09fa1b4c00a87e301be120c1de911720760aec28b8ae50eca30f40a3838900a2275c37a8bab05ca044470f406d8546034413d88f50a760ad41518175002a09ec47a814106ba024c5d0920f0d4a03440c481a3167a00544b089a309fa4574241809112a6046c67b85e7271e01b407e80290e06049c0e482ae83470ad4151814102ea0d7404980151742483c3528189122e2b944b081a32752275c30388f48313024c24c8917002a1d9457282a301a2153c02982b511f20a042eb866d11aa235c42088830bc643ac6c589a311ea14040c4848f0f7a4f7c59e832f00320b3c9ec9104831323e400a8ba100a62eac378860f031210aa049c2b505460d74068827b11ea268c00a8ae50eca024c352848124ce078400a8961078e245c1068b3d065e0b640df420d8902499ca708a7b041a01648f186c701ce228a106c6a30595065633f8689122e05ce2a2862d0419046628085bc81a30a8c1b58053056a00540ba814106ba05cc123901d121e20040ca80cb01a21a94204903d09024b3c23788f902324fb470d85ed15ca1d942eb8efa848f00545db4173802a2edc029901d0c72243444888db0c92268c9fc86a500a6027c47a801512c2181c47c8281026f0b5450c412593fe278c14c411fa45234c427b804f0b4e4c1c0da8221023e0bfc3558a7907260af4388411f8442013c2d39307087a0a3c14c87230f5103862a786dd09d1018ea8b8b9c8057010c01580630b4e48a4983912d0bb9018e015804300c602448f340638056010c031912d01220ea2031c02b00c6024493840638fc600ac021806301c202241e8802881c3010c1d5856506e614da031c043003e038409b854306f6018a070c1030a6d00ae02182e7023e00ac83d83a90aca168c070813323be38ac29b40e18fc6021c01480e7049500ae3f1802b0086049405f80e102e6)) (q (ReplayFast.packedGroup 6 0xd400192af03790a6607186090ede0a6448b42d182ca086c6aa82270442348c69b80990b220a2c0ba42b780a635ca159cd291aaa41c46b742a5843a0f3c159406380c60c6a0bac17518550a060ba8c42846305d4118427982ea0ada080c175020109d60ba827884e705d45f7426182ea2b0212cc175136d08060ba884883fb05d435041cd82ea12420c4c17510cd055e0ba8584820f05d42fb410382ea202a059c175016502ee0ba80ba800705d400140b982ea2672031c063052d02ae10087aa80c7210c18283031e3d017e7d991971f51001e0ba80c9088e419c44380630206018c00381070daa286400480c9088e419c2b685610fc6516436184a50a820e9408884490a3e103409a803b00be0a04a79802880c70324223856d0ac200240ab80c9088e01340838561027e001c2b58790800f05d408388870192111c83385610fc602c400380ab009a00bc09f816328f61504224851f254a23741b0400782ea16e408386d5110e032422390670ada158400480b90892147c20681030d860e9447f8063000d02e62b685610012150405c4107801229943d581751432245c443925d11ea1e5c34582f31f6d02e636181028157111c00f840d2ac24272004c00904b205bc83380aa801302e410a8009020e02e42a2862d01fa03240178188801305d400441898a0a112a004c8870012001a0c2c0ff005105e613084fb02c5041e0ba8887001209d410a80b98a8a18b40728107057e02e2083c17501fa039400485450c5a4f949f8906708960a944438a19081229942eb8179078e1c0c37c864b030a041a0bcc17514ca28642eb888727ca23d40a582f3020f38dc7a9827303ed04160b987a9051d02e605c81cd20ce087c31340ab8a0a0392031c7e3020a237498f400981fa002497280090c5a018c393872302f207f403180091a7a007c29085270a8a419c0c4406380120f14055843300c600242d182d302c5018e35580628157041c004854501560a7c25940ab80120a7c05583af00121aa416881cd05a7004469e42d18c5a1514064844b0a3e49640c4c4bf01c902ae0ba888714ca0f1400486772a2e23d4965885320aa174c05580e523be0b8462b82d1051231c2083c0090cee11d42a284cd05d206243a082f50d8213ec17f8107279655042008175110e0b4c47a867f00a629942e986f311ce222c3528a650766115431d8a1285ff34f400442f58012133c26686770b4a03948ef92e505c3151425f418985d219dc31682f505c216940c4821901c90bd631686c1094a07f2174c62d0e0a1aac3548d3d0022058c0fec0c9031100260ba862d0fc600240b9828f2116004444382e903fa1ea409f838b043e0dca174c0fd0a8a18b41bd91130fc60024845801103fa058c17441fd803e07f42d382e981920e2a173c5d714c907f61c2872704260392047c2db03fa39541448ebc8113023c04442e588da11bc1d8863107ae21e43314089811200a216cc5bb13950b3e0a480852071049ea708029024e022c0b442bf8a2e14ac14c40678292019a15ecf27060e3d5a15dc43903b90aa62da89ca8017284c0058a4683a3284c0e882b4852705bc29583c4851b272c2dc85b523c50a1640a80c682430c1c14b40478242011a140c05f12c909de1908296827706bc068813680bb02c402e402b827600ac0a042698dbe153c401425f8812072212cc0c915350946316828e849b06bc068847082df03240b7424b81be075a123c0d703ad08362d1816280cf019c27441eb819e098491241e7835e04ea02ec05d0275078602c81af0281072e0408111096507260d7846c83874d040e140af867e02ba0d1c4f905e906564998164831315141f141798cea072a0bbc049050905d600589ee82df18b44fb416787920e9a0b1c3c90759053e1e483a882970f242f8414187fa23e209dc3f511f104de1fb88f882470e8447c411b87ce23e208bc3e911f104461cc88f8821f0e7447c40fd890a23e2068c48311f1023604688f8819b0f7c47c40cb87ba23e2060c39b11f102c62f288f8814b179c47c40a187de23e204fc3e511f102461f688f8810f021c47c4089811223e2047c08f11f1020627b88f880cf0f0447c405d877e23e202cc4fd11f101463f1857e802b245400a8912807f153c1924027a0c61ce2012c081130a07ec3a7400b802a002c55380510122052c0139153004e00540128bb7012201742a6805300a21b7c04f806711e9009e00a8bab00a200945db86df12c202440a5805d00a6027c47a85010b7a43d48b886bf229e2994085806f007e286447c85d725462e84240802729c2094452b8b2b0e7e135c02c4027a1ea140401394c680b3153402c84de80cf052c47f848f21ea45c409181790f6500963b18053002a019c59e82690049019e048806d00a21d8c0298a6500ce245c3d38907160e242433f90eb21e60a5a033c06d00a20244356841b0b921a5c00a930d1756140402e92631892019c5d040918016268a02ec05d0d49019e37d88f8801701440a9805d002a014c35287e300ce024436f800b2aa629949dd88f51756028429b91770d22178c474941f1431028636f955306ca25a432186410d4e29144f183372431024600a8bb700ce0174352805324c62e8414b8091052623e4532863924fa1e7448688db026d0246532805100ba1a9406f823f00a60a5c00a8bb70c62) (q (ReplayFast.packedGroup 6 0x854064804f036a00b451e817f01ae4532016c2210192013c0da8063005a03cc0738a7f11c900b611e80330192088402f806b042a286414b802d000a0cdc1c2819901d615a2002ca65053a1ab447a81010baa0bbc0028f22805b08f401980c90442017c03581b5009e018c5328a1900a6169c096806527ca0a74023802901b6239401681632a02129447a87ab02a2161c15a4065847a0194035c04f025a1af2032c04f0b4e0a0c00aca6500a61eac00a87ba80bf299450c8053047a04b426984e700ca03ac06f8a7f033617f4823904d02024b1402f4065836a013c27384d314ca2864029812d07fe17f482388f502024b142ea8fae80c7005c1234047a7ca0a748bf40458e22032c2744033843e018c0328047022e00cc206804480cb169c027816302f204aca9b912d00c60a5c86b8571018e286447a85d9122e09ec5538355064207da031c29100ca018c0da806b09ce05240a28a7b00e60074128825a80e7169c0da807302e60b8c3d4811b12cd01ce3d587a712ce02c44f5406b8b4e013c0bc817080cb0194061803280cb018c02385a7009e05e40968065002e00ca032c23d036a4e3c014840d0a6200b607e802c80c7299402985a7009e0a5c0b1912d04a654dc3d587bb0296286448b88f50b0e0c845af405586d2018a023c545122e169c027854102c6286421f851b02f20a5c01980cf042a453406b92510016019405e83670642087416581f102c100ce2d3804f02f2011c2d3804f02f206d4014814902e202248a98162805b088453f40159432245c47a85d52029001600a802d000a04846d54005802a00b42fc803901e2087c50c80331ea23a3c18381ed03f6163c13880051dc23e8c1588cf68067005401680ef002a00b407880e30066299432e8653040a0a5c18382bd1ea61ddc304403394ca197c0908f5a805b29940b580f1034a197c076812e802b184c10281b1007202b40168099045601ac02a807b046e02cc9f287cf0f9608ec3f380f702d20c4450c8033002a099c3d6906700e60624161407b8c260814056807b045501560358613040a02b4115805500f70a740e2405580d600e402a8307046101563098205015a08ac9f28a6500aa08c404d8f5080ab026401680b30f96209c3e787c31c4a081430980ad14ca32ac115800101d637ac0ad8a1900aa05ec03d8ed10bae1bbc7a9409b8cbe194c32e8f5b057a205c7a9406b807202ec04d806a81df0a5c18383051e99026e3098205015a08ac04c802d0bf208c41838f590b161cd413a80ef1e9d01ae05d8613040a02b41158001013200e401685f9044607bc2c5810300d605b40ab87cf0f9629944378827149a0a541a68c3d0dde0b1c16481f702a24fd432d82c3025e026c3b087a280d700e401680b301d61f5453281a50f6e108c32f865300d604bc1318777045d040e11b8161061e0a5a05dc0390462184c10280ad045600e408180bb0e6a0c844f6918302d2275a05dc103040a026401c81ef0e6204bc05d87cb104e293409c816102ca0a5484f834c82cb1cbc0758a65034a194c4ae82628273057c0b6822d046a06fc9988262817700b404b80ba8207184c10280ad0456026401c802d0bf209d409c81ef02060b0a0afd48f1ab2055a09cc0990072080c3098205015a08ac09c89ed0072460c0b480b882730264185830d060a17e413a8613040a02b41158039005a162c0af861f01de10a420e82450c260814056822b013200e409c8cc9198a3e44288884b01d627b46f98e3302d205ec0ad8edf05720b044e0415f813223343e987b08207162c077c917013717e408f841700d641b437640978c32299201ec7cf0f96418c4138555038d00e604d8d2d007a348c01c8d5502ca085410d8d371ada00d42c780970f9e418c0de81c71ae20a7c0ca4097807a348c01c8d55042a34dc01a821b1ada02cc001809701dd026e01e8d23007235540b282150436026c69b8d6d101e0a242c787d30502000c077cd29084603ac6b4409b807235540b28215043634dc4358d6c807b00e410c8d54807300f404d8d6b01de026c6b582b31ada00f410281651ae2162c39a815f1a6e08ac16880390516038c08189170c120dd414787771ac9057e0b28d710e6a16d42fc821f0b36348c4e5809904ea359c027811b04864c1c48b409b856635b42fc8a65040a059432e8d6901d603c46948d230456026c15b93e51ae21cd413a8d6720ce099c14d8d5b060e057ca5542b7856635b4532865d1ad203ac694809b01e2348c32d8d73007a05946968a1928da175c3e580d1104e52cca478d64856700f40b285ff044e08846918d37013200d405987cf20c606f46b8859d01de35ac8c994450076170416940ef902e0ada01ecd6f01de35a453286530cae35b46b58221007903be6b7820501d603c45328d290566348c04d882d0fa602cc0018035006e105c69b8d67044221746b6864f1ad500f601c820518022ffc0778d23045602642ca80b30b861f2c5978d46807334dc01e8039006a359c6968d23080e03246b493cf0e2a12b41218d6f01df089c0778a6485a316d416880f1045616544e580d085a734dc0b2828b032a014433b8d7085a316d407c829981e208aa121cd711ad20b446b6858b02ca1cd414c8d37043e08546918d55084617e41218002853329946b48d7105a235b432f8d7302ca1cd414c8d230846) (ReplayFast.packedGroup 6 0x97c00f84170df2006c762826f2002164c023927680af008c02c801700a6039c12f808d019e021c064801f0142044406680570df2006c7628dd704de383414990130b12002c212828080af007c00583c700ae189410d805b0da6153c0db936b26de01fc1e6826909d24bfc16282a680b70f1c48b86d31432171c3f1804f00fa27f40d54057878e245c532827705f9008e00b80e704be023406780c9003e286453288f50baa008c05080c1019a024402b854f00b61eac0b78009013a18b415f8525081a102c4f88a45026a171a02dca190202014c7d7405780a61be43d490128047014c0648a9b088e303c48b87ab0c4a18ac01186f91d8a375c0498e0d2002002c2c9832b0501008e0e094051246018200fc02d0375005e50c8053002e0254016835f002e02540168a190036153c00f862d0f560164369814109ca135c1bf803a803f002c00b8095003e299417e802300a309dc48b4023819200ba00dc7a70f5205bc004862d0d5a0afa00bc053003e2864064801700a200b4060810f0196006c2b4801d00461e9c98383148047007c0648051005a030450c8053002e043c065801b0a9e002c02b8917004601d413b82870b85015e064802d045614140b740239432299448b827700320d8c329824f0b8500761498182803718b448b801b0316007200dc62d0c4a1eac3d387030e02008c05887e3009e070c00d405180a6015c50c8a9b088e303c028822100ba16dc2dd80b10f56016a02ec221122e286485c8059026e139427184dd06fe002c13b836280b71dfc37c8ec51e2a07b46c94017891e150404081cb02224434223813727ca139427184dd0b720dfc00b90b8803f032400f80810222111c04a813b004b16d407c401f801628640648053003e012404a802d01ea4cc401283d506ea52cc0d640498a3204342da85e101f20124223401f80164cfc50c825f08120364998816f122e016c3d587a70ee601640f087030c8204ec2cc87e3005a043c0118363003e013a02dc2770039014628a85250889013e1988070809300b4115403f80b20172017c16f0c5a00b4282822a8047124c05880508043166414280a12612001c4e5401f827e007c0b18067022a011200fc54129ee00240d0401b93e21e1a00ac32101f5004658b863b016900360068011022e046c016805a801b286400880530236045c04f802d001a0054247835f17f24f7c47d92510f522bac4d14015801a004407e8117013e00b4038804d25520cc42b09528801b004407e811b022e00b42d1801520f605dc006800f00362864029835f0e9607942fd822a803707942b593d90365005600880fd0e2a286453280530236045c04f802d091e048c255801500364f641af8bf900d21eaa00dc48f1432014c1af8bf901e21eac3d3822b0d661bf41a381cf0269005650c91230d7205a447a82330a6e17541be8e3705123a42008c01111ea00540168a650ba6007c00d81dd2212168c017401b803e01ac0088015005a10ec00d88f514ca174c02980f301d600740a5805e803f004447a8a65002a00b41c680210872007c33f8a190016174c27884751d5e23bc2f983d309020ecc352401f820a1eac136801e8043004447a8a650ba6005423a802d004203ac0a58023005f023c00f4023829623d45328053071a19fc2d1804f02ce126402180490d7205a40e940218436004447a801500a611d4016838d00420124115861314ca013c2e9867f02960b6c00fc2af0a6d00460168011003e00860358298803f0054008801f005a0124021822b0b3e10e49b1816701d613e48919113263610d428d847309ca461c135401f805a168c90b822b087201ac0b3800d0086448c50c93d90041005e38188b08023005c00a801f00221254109864d0ac618340ee8163086e540489181a101e60074117825d015605f401f401f803e010c0068017005a286410985630ad600864e581e50075007e00a802d004614dc00f802101a6299200fc05300f209b200bc01500a600b400b800f003e01ac53280bf045603cc07580a9014e28642eb802f003a017c9b388b080bf374c7048e57201e061c75f402f8042545c3d587a900361c8c5ce814e8043008c29b80210b324424381911502c5008e02f82ae8043099c08e808e80371eac3d4806502e50056044807b005a0134035801b087608ac1088017005e12040798a19002a16649b389cb0b6a008412d8362804305cc37c8074802b0134035843b0456005c044802f004615840b18015051e05cc0d187a8802b123c50c80a30042014c00a80730daa073c15682290ee20d1c1ff91651345008e50c8c2d03ca36341ea86f902e6096a00dc08900f6008400b804d00d600bc016814f03ba442424784a70ac2158c2b29363017e153420880d9045603cc0e78a1903ca006c3918e1b047e11cc0d684e504960db200dc0bf01e6014c50c801703ca0094115872d00361dc40114089809a10dc256814e8037299448b80f3143200542eb806900360f5439a89a31e1645c40e8407b81e20134035802f00a600b411580f30372084c50c85630ad615cc0b189cb024a123c253801500e601a412d83d480e731444ab406b8b3e0aea032c5a3041a077435c800880bf1acc106404f8ba6492c0ae40478656002a019c70d21621e9a016d067001600b408f89170c92299430c822104ee0062016c0331346)))) (q (q (ReplayFast.packedGroup 6 0x2c0c58023002a085c04b8019044207642c4821b0326089c0ed80990e5e00740aa87a700860e342cf807f010e218c19d838103f209e200ac0110016008c04b818b0032007402180150e5e007c0108059005a00c455881a700662792016c01100160074021801f00b20084011818b002a077c0f380cf0059015600580110046025c0c58019003a010c3978055003e008402c8077164501560088023012e062c00c81a5042e086c11382210326076c0ec809903f2162413c403b80d601a2011c0110016008c2e4847500a20a5a011c00b002200740218015004601644d18033819e228c04140238016004439780970316006401d80230c0615dc017801d008600540008055134600cc33f8057120246144e381d501e62504451812901b2524202ac0dd277d00ee0058011012e062c00c801d00860054397859d0b2a00cc4d1402d93ca069c55840158022002c00e872f008600ec02a87a712ba00b400a40558022002c00e80970e5e02043c2802e80770044005803b003a0a5c0338a128077002c1bc803b2a1e0ad416f8a188077002c397801d03fe1e9c0fe826e802b00440058015052d00b6008800b0e5e007402186d3010e015401d859500661c4403880b900b213e408581d5005a286203bc03103cd00b60088077005900ee2d0803a810f1b4c88c803a805b0b9c016408382820034112406382b2268a007c00f028e018a021c00b0e5e1eac04b88f501022864021802505f23eba040cfb306f2006203fc097065901f62c8809902e901ee00f80108013002405280b1082500c62cf8435005e00c203cc2eb0a6d005600a8a64800300049b1407585ca2992015c001005501ce000811e80d706a4532406994ca00044794067815e2992032c2d514c9018641a8a6480bf1a0c532405d8106299202dcbdb14c9015e1ab8a6480ab00049da4051872e2992027c7b914c9012e94a8a6480930004a74404791a22992021c001290500fe00093d8807b4184532403b80024eca01bd39114c900d68ca8a64805f000498d402da5462992012c5d514c9008e000862e804311e4532401f88fa299200ec79b14c9006e31d8a64802f19ac53240138cda2992008c0010c91002616e869f01620dba001c38900060664002c52d259d000e1c481d6800300040018a65090211d400880090c5a1514064800d0412112c92c838b081619fc35688f501d603cc50c800b1d5e23bc46d844304f606341098ab5052e001407240118002000c5328053090203f4008864b0df21e9c06990128023004400080031432096c079837c8023245c000800314ca03f420b8a190bae03240058277001a0b5c15080eb01e6088410a8037032e083c00c818f04c2057c19e80130eee0a941664007859e049a000c003090203f400080250b2a2994079822114320b6450986a50c7601d2000c003001a03242e4848101fa11d41f8814b00020f1448b80070a320aa2003ca6500a648bc37c866b11aa43c40058a1312de07fa000ca19000603f40a580f3000e003406483f10e061c2438082ed070a01c459d87a70002272c37792a50ada2504575814d03a20ad414b826528e60aac29b40078006003406483f1000e0044025859b0006003402980fd000208540a585b327ca0aa44e5893d053616dc2dc80170f4e02ac38480e1038603fc0984017852e1dfc1c880548023000c02980fd01e6052c50c8011002e165c38189cb0b7622c200bc537000603f40a580f3001a2adc0998501048100460648a19000603f40a58481045624640798007122e0034532893d002e4d9c1b1807504ee004200bc2cf25f9001e001800d019203f41c580090d5a052a001c01714ca00b40118a65000618b448b800b0f36001c2ca85c90c2600b400b80c90cda235444580490436272c2dd8a130d4a18ec79f86c4800f002c0168a65002e008c0018017019218b448b8a65082e286400f821b0bae3acc79e8dcf042e00d4083809906560c8401e40038192111c0178017005a001c064800b14ca28642eb801f082e245c01190031b9e085c759861700060cac01a81e8800f03242238599002e272c003823d0042005c4e585bb0192007c0a58a19003a006c00583c700a20d8a016c02d002e032401d84470b320a3201dc02d002e1654146402d819200b400f803a805b0324204802d088a146c073846d09ca06644d180c9081200b4222851b01ce11b427281990d8e4d44223816f122e4b3c532801701162864005821b0bae2fd43f18a13039a00a418088f529c206aa016c40902de245c00b80c9005a039c021846d09a21394271803f14fe24840cc820d039a1c4447a403f802e29940168a190bae1024967804312ca039c363846d0762138c27293510c6201bc1c6805302de184c2cf821b0cca058c46f887d0b5623d45098ba903420c02016c02d00771024967803b019203d406f827f23c500ee50c934f0075008e23d86a4802f032450c801f002e039c067808d04be008c9a88c3f0092002c01f804705260142023cc3f011a033c0738046807f014c01f8047a9660ffc4d1403f816e050a011c01700a6039c04680cf010e032400f8a190046015c54d8447181e00fc48b86130c4a18ac10d804700161b4c4ad833b04ee1f8c02d853705d64ebc33f8ab7009d016e2bf89fd040e26f41b38aa50051011e06480571536245c00b805301ce) (ReplayFast.packedGroup 5 0xad4013803c80370004009800f11ea007c0298a1905e200947d7400f80261e7c00780152aa64ddc356826700a6089c110821b1432547c0e88ecf1b523c5c03e8e6a802b001c4d1400f8026001c0008a79026614dc3cf8053001e08e408981d4801f14dc00c8296800f0564000c0b9002a0a5c00d82a30fc6003c01080010d4a001c47a802f1425001e00987e300f6014c0038a190a6e0b9c00c803302aa1e7c0ff40218026051c00180df156a067c29480f3004223d428085fd22e21c8491891e88043004c0a380df033e2ad450c82e714260cec03d805309e200b401081ff0c660ad43658031006a00643098537066e44b433f802b03a9006e0f582a2802b284c01b80b9143200540c8805304e61a9401d801b005207cc0fa82e7019e00e201bc0130006034423a800d1ece00fc13d88f52632284c00a805303fe07540fe8a1905ce019446a88df21e221f43b584c5006d00fe009827b11ea1f8c08c403d8d9600d2008c1090021004e009891680171ca4005403b80c2004201bc05f002100ce02e80108063016c005402f8022013c005402d8096002a015c03d002100a601b8010804f109c008402385ee002a010c2f90015007e17d800a803b0d240054019863a002a00ac34b001500261a1800a800b0e0400540038012000c06f82a28007004400a800501ea01bc50c800900a602e415187e300060104046801f05ce13cc00c84e502a611c4236936b03a214b42078f051e12420c0ce40198022007c2a681990a3614a4296852f08de01d446380e8802b001407a80090116021415187e30301001600482a3018a02fc28487e300520014472400980222864004801f05ce005450c819100da004c005891700a6401c3cf89a301aa3fa41b5841b1f461ab403c40158026002448b814b002a00642b185950b2e0b7415f879f07850056008800b0012052c00f8a190322039c06c90a71262268c00391710a6e09640e88ee08013004c50c89170a9a06bc036805300b200ac058800901ce036406e905f01c604ec039801d002a22c438187010fc601c4022804d03090076009891700e60c7c3f185bc8013004c48b81af00b200ac12681c90c12145c3cf87e30011006612b89ca802b135c6dc40138016004400e80970e5e010c0c58019004600542e48595009200bc2fa86050c0600b4010815500a2004c0c981a50e06088410588d704fa0764415802700fd0086008802100d62c8a016c011012e062c00c872f002a012430186050b2a00bc011803b049e09542e18350802b002c00880230e5e025c0c58019007e007402a801502aa086c01681df26de064c1a881e312ba08b4124402d8022)) (q (ReplayFast.packedGroup 2 0x236c434801700ca00142e48059003214dc35688fa801b00040068aeb00c500360008013001e005474b8a190006006c47a801f19ee07440df8ee1001a03c400882210e960a5c00c863d0a6d00560008003001e080447a801515d60082001c475000601a2010c0011432009400f80531f4600340788f9d1b6e) (q (ReplayFast.packedGroup 1 0x14c0ff82b5001607f409e86cd003a284c3b5890b108a231450c4003852e0004009800d00a6000c0ff8a190012008c0fe8a132a12011c486891111ea) (ReplayFast.packedGroup 0 0x1c0008003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32241 : (runProg 6 (evenMask 217) (s32241,get4 s32241 0) p32241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h78 h84 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u86 := (R (R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1252 u84 84) u87 87) 88) u96 96) u120 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u8 := (R u72 Z353 72)
  have good : Claims4 f s32241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z7831,(R u1 Z3 1)⟩,⟨(R Z1011 u24 24),(R (R (R Z5074 u78 78) u84 84) u87 87),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1890,(R Z5992 u92 92),Z1890,Z1890⟩,⟨(R u113 Z2712 113),Z7142,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3671,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1320,(R (R (R Z5203 u48 48) u84 84) u112 112),Z1320,Z1320⟩,⟨(R u72 Z2079 72),Z6372,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2949,Z7439,Z2949,Z2949⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1437,(R (R Z5414 u84 84) u120 120),Z1437,Z1437⟩,⟨(R u107 Z2278 107),Z6630,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3083,Z7545,Z3083,Z3083⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4699 u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1647 u24 24),(R (R (R (R Z5712 u48 48) u93 93) u96 96) u112 112),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨Z2522,Z6855,Z2522,Z2522⟩,⟨Z3260,(R Z7733 u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1134 86) 88),(R (R Z5116 u78 78) u93 93),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z1956,Z6046,Z1956,Z1956⟩,⟨Z2768,Z7206,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z231 65),Z3715,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1350,(R Z5267 u93 93),Z1350,Z1350⟩,⟨Z2178,Z6438,Z2178,Z2178⟩,⟨Z2975,Z7458,Z2975,Z2975⟩⟩,⟨⟨Z488,(R Z4143 u78 78),Z488,Z488⟩,⟨Z1523,(R Z5563 u87 87),Z1523,Z1523⟩,⟨(R u109 Z2320 109),Z6708,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3125 45),(R Z7588 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z776,(R Z4918 u78 78),Z776,Z776⟩,⟨Z1772,(R (R (R Z5763 u48 48) u96 96) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z6945,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7753 u92 92),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),(R (R Z5149 u78 78) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1988,Z6134,Z1988,Z1988⟩,⟨Z2827,Z7258,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z277 72),Z3795,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1397,Z5310,Z1397,Z1397⟩,⟨(R u43 Z2214 43),(R Z6538 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2996,Z7484,Z2996,Z2996⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4383 u87 87) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1575,(R Z5615 u96 96),Z1575,Z1575⟩,⟨(R u109 Z2360 109),Z6790,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3185,Z7622,Z3185,Z3185⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4997 u48 48) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u107 Z1819 107),(R (R Z5797 u48 48) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z7003,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3352,Z7773,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R (R (R Z5173 u48 48) u78 78) u112 112),Z1304,Z1304⟩,⟨Z2032,Z6298,Z2032,Z2032⟩,⟨Z2857,Z7402,Z2857,Z2857⟩⟩,⟨⟨(R u72 Z380 72),Z3842,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1419,(R (R Z5374 u84 84) u96 96),Z1419,Z1419⟩,⟨(R u107 Z2237 107),Z6580,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3045 107),(R Z7525 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4570 u48 48) u96 96) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1591,(R Z5669 u96 96),Z1591,Z1591⟩,⟨(R u113 Z2506 113),Z6837,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3210,Z7702,Z3210,Z3210⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5025 u120 120),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1869,(R (R Z5856 u48 48) u112 112),Z1869,Z1869⟩,⟨Z2653,Z7073,Z2653,Z2653⟩,⟨Z3408,Z7792,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7839,(R u1 Z12 1)⟩,⟨Z1057,(R (R Z5080 u78 78) u84 84),Z1057,Z1057⟩,⟨(R u109 Z1918 109),Z6000,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),Z7166,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z176,Z3677,Z176,Z176⟩,⟨Z1324,(R (R Z5225 u87 87) u96 96),Z1324,Z1324⟩,⟨Z2102,Z6386,Z2102,Z2102⟩,⟨Z2958,Z7443,Z2958,Z2958⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨Z1473,(R Z5524 u87 87),Z1473,Z1473⟩,⟨(R u45 Z2303 45),Z6650,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3095,Z7556,Z3095,Z3095⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4706 u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5730 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z6870,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3264,(R Z7737 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1140 86),(R (R Z5127 u78 78) u93 93),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1963,Z6066,Z1963,Z1963⟩,⟨(R u86 Z2778 86),Z7240,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1355 u92 92),(R Z5274 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2197,(R Z6494 u92 92),Z2197,Z2197⟩,⟨Z2983,Z7465,Z2983,Z2983⟩⟩,⟨⟨Z500,(R (R (R Z4170 u48 48) u78 78) u112 112),Z500,Z500⟩,⟨Z1531,(R (R (R Z5578 u48 48) u87 87) u112 112),Z1531,Z1531⟩,⟨(R u109 Z2324 109),(R Z6738 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),(R Z7595 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4941 u84 84) u93 93),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1779,(R Z5773 u96 96),Z1779,Z1779⟩,⟨Z2575,Z6958,Z2575,Z2575⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7758 u92 92),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1258,(R (R (R Z5153 u78 78) u96 96) u120 120),Z1258,Z1258⟩,⟨Z1993,Z6182,Z1993,Z1993⟩,⟨(R (R Z2836 u87 87) u120 120),Z7264,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z3811,(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨Z1404,(R (R (R Z5336 u84 84) u87 87) u120 120),Z1404,Z1404⟩,⟨(R u43 Z2224 43),(R Z6543 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),Z7492,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1579,(R (R (R Z5643 u48 48) u112 112) u120 120),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6797,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3191,Z7632,Z3191,Z3191⟩⟩,⟨⟨(R u86 Z926 86),(R Z5006 u93 93),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1837,(R (R Z5818 u48 48) u112 112),Z1837,Z1837⟩,⟨Z2628,Z7008,Z2628,Z2628⟩,⟨Z3359,Z7778,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1308,(R (R Z5179 u78 78) u120 120),Z1308,Z1308⟩,⟨Z2041,(R Z6312 u92 92),Z2041,Z2041⟩,⟨(R Z2864 u24 24),Z7408,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u72 Z386 72),Z3859,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1423,(R (R Z5379 u84 84) u96 96),Z1423,Z1423⟩,⟨(R u107 Z2241 107),Z6590,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3065,(R Z7529 u92 92),Z3065,Z3065⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4602 u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z5682 u48 48) u112 112),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2510 113),(R Z6842 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3235,Z7710,Z3235,Z3235⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5047 u48 48) u112 112) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1876,(R (R Z5866 u48 48) u112 112),Z1876,Z1876⟩,⟨(R Z2675 u120 120),Z7106,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3417,Z7803,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7846,(R u65 Z21 65)⟩,⟨(R u86 Z1078 86),(R (R Z5086 u78 78) u84 84),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨(R u109 Z1931 109),Z6012,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R Z7192 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z185 72),Z3684,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1328,(R Z5247 u93 93),Z1328,Z1328⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6410 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2962,(R Z7448 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,⟨Z1484,(R (R Z5541 u87 87) u93 93),Z1484,Z1484⟩,⟨(R u45 Z2312 45),Z6670,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3102 u92 92),Z7560,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z724,(R Z4908 u78 78),Z724,Z724⟩,⟨Z1745,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1745,Z1745⟩,⟨(R u49 Z2531 49),Z6877,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3269,(R Z7741 u92 92),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1161,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1161,Z1161⟩,⟨Z1969,Z6078,Z1969,Z1969⟩,⟨Z2787,(R Z7249 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z265,Z3739,Z265,Z265⟩,⟨Z1360,(R (R Z5293 u48 48) u112 112),Z1360,Z1360⟩,⟨Z2202,Z6504,Z2202,Z2202⟩,⟨Z2987,Z7473,Z2987,Z2987⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4233 u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1541 u22 22),(R Z5587 u93 93),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u109 Z2328 109),Z6758,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3169,Z7600,Z3169,Z3169⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4971 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R (R (R (R Z5779 u48 48) u96 96) u112 112) u120 120),Z1784,Z1784⟩,⟨(R u49 Z2590 49),(R Z6992 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3321,(R Z7764 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨Z1276,(R Z5157 u78 78),Z1276,Z1276⟩,⟨Z2000,Z6204,Z2000,Z2000⟩,⟨Z2842,Z7281,Z2842,Z2842⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨(R Z1410 u92 92),(R Z5349 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2228 107),(R Z6562 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),(R Z7512 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4496 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1583,(R (R Z5653 u93 93) u96 96),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6803,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3200,(R Z7691 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z941,(R Z5013 u96 96),Z941,Z941⟩,⟨Z1856,(R (R Z5830 u48 48) u112 112),Z1856,Z1856⟩,⟨Z2640,Z7026,Z2640,Z2640⟩,⟨Z3376,Z7784,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z149,Z3639,Z149,Z149⟩,⟨Z1312,(R (R (R Z5184 u48 48) u78 78) u112 112),Z1312,Z1312⟩,⟨Z2047,Z6330,Z2047,Z2047⟩,⟨(R u49 Z2902 49),Z7414,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3863,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1427,(R (R (R Z5392 u48 48) u84 84) u112 112),Z1427,Z1427⟩,⟨(R u43 Z2250 43),Z6600,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3073,Z7533,Z3073,Z3073⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4674 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5699 u48 48) u112 112),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2514 113),(R Z6846 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3241,Z7721,Z3241,Z3241⟩⟩,⟨⟨Z997,(R (R Z5059 u78 78) u87 87),Z997,Z997⟩,⟨Z1880,Z5954,Z1880,Z1880⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7128 u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3439,Z7818,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7850,(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1124 86) 88),(R (R Z5108 u78 78) u87 87),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨Z1949,Z6026,Z1949,Z1949⟩,⟨Z2748,Z7197,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1340,(R (R Z5258 u93 93) u96 96),Z1340,Z1340⟩,⟨Z2169,Z6422,Z2169,Z2169⟩,⟨Z2968,(R Z7452 u92 92),Z2968,Z2968⟩⟩,⟨⟨Z478,(R (R Z4102 u48 48) u112 112),Z478,Z478⟩,⟨Z1490,(R (R (R Z5547 u87 87) u96 96) u120 120),Z1490,Z1490⟩,⟨(R u109 Z2316 109),Z6688,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3108 45),(R Z7578 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4913 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1768,(R (R (R Z5756 u48 48) u96 96) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z6916,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3277,(R Z7747 u92 92),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1165,(R (R Z5142 u78 78) u93 93),Z1165,Z1165⟩,⟨Z1981,Z6092,Z1981,Z1981⟩,⟨Z2796,(R Z7253 u92 92),Z2796,Z2796⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3765,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1381,(R (R (R Z5303 u48 48) u112 112) u120 120),Z1381,Z1381⟩,⟨Z2206,Z6528,Z2206,Z2206⟩,⟨Z2991,Z7478,Z2991,Z2991⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4294 u48 48) u84 84) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z5605 u93 93),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2336 45),Z6784,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3180,Z7611,Z3180,Z3180⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4986 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1802 43),(R (R Z5785 u96 96) u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),(R Z6997 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3337,Z7769,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1284,(R Z5163 u78 78),Z1284,Z1284⟩,⟨Z2021,Z6218,Z2021,Z2021⟩,⟨Z2848,Z7291,Z2848,Z2848⟩⟩,⟨⟨(R u72 Z330 72),Z3828,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1415,(R Z5360 u84 84),Z1415,Z1415⟩,⟨(R u107 Z2233 107),Z6570,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),Z7520,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z565,(R (R (R Z4536 u48 48) u93 93) u112 112),Z565,Z565⟩,⟨Z1587,(R Z5662 u93 93),Z1587,Z1587⟩,⟨(R u49 Z2495 49),Z6812,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3206,(R Z7695 u92 92),Z3206,Z3206⟩⟩,⟨⟨Z957,(R (R Z5017 u96 96) u120 120),Z957,Z957⟩,⟨Z1863,(R (R Z5846 u48 48) u112 112),Z1863,Z1863⟩,⟨Z2648,Z7036,Z2648,Z2648⟩,⟨Z3384,Z7788,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3654,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1316,(R (R Z5194 u84 84) u87 87),Z1316,Z1316⟩,⟨Z2052,Z6344,Z2052,Z2052⟩,⟨(R u113 Z2934 113),Z7435,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3874,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1431,(R (R (R (R Z5408 u48 48) u84 84) u112 112) u120 120),Z1431,Z1431⟩,⟨(R u107 Z2271 107),Z6620,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3077,Z7538,Z3077,Z3077⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4695 u48 48) u112 112) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u16 Z1637 16),(R (R Z5708 u93 93) u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2518 113),Z6850,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3250,Z7726,Z3250,Z3250⟩⟩,⟨⟨Z1004,(R (R Z5063 u78 78) u96 96),Z1004,Z1004⟩,⟨Z1886,Z5972,Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z7137,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3460,Z7825,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,Z7833,(R u1 Z4 1)⟩,⟨(R Z1014 u24 24),(R (R Z5076 u78 78) u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u45 Z1892 45),Z5994,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z7144,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3672,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1321,(R (R Z5204 u84 84) u120 120),Z1321,Z1321⟩,⟨(R u72 Z2082 72),Z6374,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2952,Z7440,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,(R (R (R Z5516 u48 48) u87 87) u112 112),Z1467,Z1467⟩,⟨(R Z2294 u112 112),Z6634,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3089,Z7551,Z3089,Z3089⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4700 u48 48) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5715 u93 93) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),Z6858,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3261,(R Z7734 u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1135 86) 88),(R (R Z5117 u78 78) u96 96),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R u86 Z2769 86),(R Z7217 u92 92),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1352,(R Z5270 u96 96),Z1352,Z1352⟩,⟨Z2180,Z6440,Z2180,Z2180⟩,⟨Z2976,Z7459,Z2976,Z2976⟩⟩,⟨⟨Z489,(R (R Z4146 u78 78) u93 93),Z489,Z489⟩,⟨Z1525,(R (R (R Z5567 u48 48) u87 87) u112 112),Z1525,Z1525⟩,⟨(R u109 Z2321 109),(R Z6721 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3134 109),(R Z7592 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4932 u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1774,(R (R Z5764 u96 96) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R Z6949 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7754 u92 92),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R (R Z5150 u78 78) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1990,Z6168,Z1990,Z1990⟩,⟨Z2830,Z7260,Z2830,Z2830⟩⟩,⟨⟨(R u86 Z283 86),Z3799,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1398,(R (R (R Z5330 u84 84) u87 87) u96 96),Z1398,Z1398⟩,⟨(R u43 Z2216 43),(R Z6540 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2997,Z7485,Z2997,Z2997⟩⟩,⟨⟨(R u43 Z532 43),(R Z4392 u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1576,(R (R Z5627 u48 48) u112 112),Z1576,Z1576⟩,⟨(R u109 Z2361 109),Z6792,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3186,Z7626,Z3186,Z3186⟩⟩,⟨⟨(R Z906 u22 22),Z4999,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1827 107),(R (R Z5802 u48 48) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),Z7004,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3353,Z7775,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1305 u93 93),(R (R Z5174 u78 78) u120 120),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2034,Z6306,Z2034,Z2034⟩,⟨Z2861,Z7403,Z2861,Z2861⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3847,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1420,(R (R Z5375 u84 84) u96 96),Z1420,Z1420⟩,⟨(R u107 Z2238 107),Z6582,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3052,(R Z7526 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z589,(R (R (R Z4571 u48 48) u96 96) u112 112),Z589,Z589⟩,⟨Z1592,(R Z5671 u96 96),Z1592,Z1592⟩,⟨(R u113 Z2507 113),(R Z6839 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z7703,Z3211,Z3211⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5031 u48 48) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1873,(R (R (R Z5863 u48 48) u112 112) u120 120),Z1873,Z1873⟩,⟨Z2654,Z7081,Z2654,Z2654⟩,⟨Z3410,Z7793,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7841,(R u1 Z18 1)⟩,⟨(R Z1064 u22 22),(R (R (R (R Z5083 u48 48) u78 78) u84 84) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u109 Z1924 109),Z6002,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),Z7169,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3680,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1325,(R (R (R Z5230 u48 48) u87 87) u112 112),Z1325,Z1325⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6390,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2959,(R Z7444 u92 92),Z2959,Z2959⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1474,(R (R (R Z5527 u48 48) u87 87) u112 112),Z1474,Z1474⟩,⟨(R u45 Z2306 45),Z6654,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3099,Z7557,Z3099,Z3099⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4708 u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5738 u48 48) u93 93) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3265,(R Z7738 u92 92),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨(R u86 Z1146 86),(R (R Z5128 u78 78) u96 96),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1964,Z6070,Z1964,Z1964⟩,⟨(R u86 Z2779 86),Z7246,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z244,Z3733,Z244,Z244⟩,⟨(R Z1356 u92 92),(R Z5276 u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2198,(R Z6496 u92 92),Z2198,Z2198⟩,⟨Z2984,Z7466,Z2984,Z2984⟩⟩,⟨⟨Z501,(R (R (R Z4171 u48 48) u78 78) u112 112),Z501,Z501⟩,⟨Z1532,(R (R (R Z5579 u48 48) u87 87) u112 112),Z1532,Z1532⟩,⟨(R u109 Z2325 109),Z6739,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),(R Z7596 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R Z4942 u84 84) u96 96),(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1780,(R (R (R Z5774 u48 48) u96 96) u112 112),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z6982 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7759 u92 92),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1266,(R (R Z5154 u78 78) u96 96),Z1266,Z1266⟩,⟨Z1994,Z6190,Z1994,Z1994⟩,⟨(R (R Z2837 u87 87) u120 120),Z7274,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R Z1407 u92 92),(R (R Z5339 u84 84) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6550 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),Z7493,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4452 u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1580,(R (R Z5644 u48 48) u112 112),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6798,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3195,(R Z7688 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u86 Z927 86),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1849,(R (R Z5823 u48 48) u112 112),Z1849,Z1849⟩,⟨Z2635,Z7017,Z2635,Z2635⟩,⟨Z3372,Z7781,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1309,(R Z5180 u78 78),Z1309,Z1309⟩,⟨Z2043,Z6318,Z2043,Z2043⟩,⟨(R Z2865 u24 24),Z7410,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3860,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1424,(R (R Z5380 u84 84) u96 96),Z1424,Z1424⟩,⟨(R u43 Z2244 43),Z6592,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3067,(R Z7530 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4604 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1621 u93 93) u96 96),Z5685,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2511 113),(R Z6843 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3236,Z7711,Z3236,Z3236⟩⟩,⟨⟨Z991,(R (R Z5048 u48 48) u112 112),Z991,Z991⟩,⟨Z1877,(R (R Z5867 u48 48) u112 112),Z1877,Z1877⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7118 u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3433,Z7807,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7847,(R u65 Z22 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5103 u78 78) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1936 109),Z6014,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2734,Z7193,Z2734,Z2734⟩⟩,⟨⟨(R Z191 u84 84),Z3686,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1330,(R Z5248 u96 96),Z1330,Z1330⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6414,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2963,(R Z7449 u92 92),Z2963,Z2963⟩⟩,⟨⟨Z475,(R Z4051 u78 78),Z475,Z475⟩,⟨Z1487,(R (R Z5543 u87 87) u96 96),Z1487,Z1487⟩,⟨(R u109 Z2313 109),Z6674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3103 u92 92),Z7563,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4909 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1746,(R (R (R Z5745 u48 48) u93 93) u112 112),Z1746,Z1746⟩,⟨(R u49 Z2532 49),Z6882,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3271,(R Z7743 u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1162,(R Z5135 u78 78),Z1162,Z1162⟩,⟨Z1970,Z6082,Z1970,Z1970⟩,⟨Z2790,(R Z7250 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3741,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1362,(R (R Z5298 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2203,Z6506,Z2203,Z2203⟩,⟨Z2988,Z7474,Z2988,Z2988⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4234 u48 48) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1544 u22 22),(R (R Z5593 u48 48) u112 112),(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨Z2329,Z6779,Z2329,Z2329⟩,⟨Z3173,Z7601,Z3173,Z3173⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4974 u48 48) u87 87) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R (R (R Z5780 u48 48) u96 96) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R Z6994 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3322,(R Z7765 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z1278,(R Z5159 u78 78),Z1278,Z1278⟩,⟨Z2006,Z6206,Z2006,Z2006⟩,⟨Z2843,Z7284,Z2843,Z2843⟩⟩,⟨⟨(R Z322 u8 8),Z3825,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1411 u92 92),(R (R Z5352 u84 84) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2229 107),(R Z6564 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3031 107),Z7513,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4514 u93 93) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1584,(R Z5655 u93 93),Z1584,Z1584⟩,⟨(R u49 Z2490 49),Z6805,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,(R Z7692 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z945,(R Z5014 u96 96),Z945,Z945⟩,⟨Z1858,(R (R Z5838 u48 48) u112 112),Z1858,Z1858⟩,⟨Z2645,Z7030,Z2645,Z2645⟩,⟨Z3378,Z7785,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z151,Z3641,Z151,Z151⟩,⟨Z1313,(R (R (R Z5185 u48 48) u78 78) u112 112),Z1313,Z1313⟩,⟨Z2048,Z6332,Z2048,Z2048⟩,⟨(R u113 Z2921 113),Z7421,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3866,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1428,(R (R Z5399 u84 84) u120 120),Z1428,Z1428⟩,⟨(R u43 Z2251 43),Z6602,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3074,Z7534,Z3074,Z3074⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4676 u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1626,(R (R Z5700 u48 48) u112 112),Z1626,Z1626⟩,⟨(R u113 Z2515 113),(R Z6847 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3242,Z7723,Z3242,Z3242⟩⟩,⟨⟨Z998,(R Z5060 u78 78),Z998,Z998⟩,⟨Z1882,Z5956,Z1882,Z1882⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7130 u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3451,Z7820,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z7851,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1125 86) 88),(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z1950,Z6028,Z1950,Z1950⟩,⟨(R Z2756 u22 22),Z7200,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1341,(R Z5262 u93 93),Z1341,Z1341⟩,⟨Z2175,Z6426,Z2175,Z2175⟩,⟨Z2970,Z7455,Z2970,Z2970⟩⟩,⟨⟨Z480,(R (R Z4103 u48 48) u112 112),Z480,Z480⟩,⟨Z1519,(R (R Z5550 u87 87) u96 96),Z1519,Z1519⟩,⟨(R u109 Z2317 109),Z6694,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3115 45),Z7579,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4914 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1769,(R (R Z5757 u96 96) u120 120),Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z6935,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3279,(R Z7748 u92 92),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z1167,Z1167⟩,⟨Z1982,Z6094,Z1982,Z1982⟩,⟨Z2797,(R Z7254 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R Z272 u22 22),Z3769,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1382,(R (R Z5304 u48 48) u112 112),Z1382,Z1382⟩,⟨(R u43 Z2210 43),Z6532,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2993,Z7480,Z2993,Z2993⟩⟩,⟨⟨Z512,(R (R (R Z4296 u48 48) u84 84) u112 112),Z512,Z512⟩,⟨Z1572,(R Z5611 u96 96),Z1572,Z1572⟩,⟨(R u45 Z2337 45),Z6785,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3181,Z7617,Z3181,Z3181⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4988,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,(R Z5786 u96 96),Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z6999 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3339,Z7770,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3601,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1290,(R (R (R Z5167 u48 48) u78 78) u112 112),Z1290,Z1290⟩,⟨Z2022,Z6222,Z2022,Z2022⟩,⟨Z2851,Z7292,Z2851,Z2851⟩⟩,⟨⟨(R u72 Z331 72),Z3829,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1416,(R (R (R Z5363 u84 84) u93 93) u96 96),Z1416,Z1416⟩,⟨(R u107 Z2234 107),Z6572,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),(R Z7522 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4546 u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1588,(R Z5664 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2496 49),(R Z6829 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3207,(R Z7696 u92 92),Z3207,Z3207⟩⟩,⟨⟨Z958,(R Z5018 u96 96),Z958,Z958⟩,⟨Z1864,(R (R (R Z5853 u48 48) u112 112) u120 120),Z1864,Z1864⟩,⟨Z2650,(R Z7043 u92 92),Z2650,Z2650⟩,⟨Z3388,Z7789,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3656,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1317,(R Z5196 u84 84),Z1317,Z1317⟩,⟨Z2055,Z6348,Z2055,Z2055⟩,⟨(R u113 Z2937 113),Z7436,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3875,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1432,(R (R (R Z5409 u48 48) u84 84) u112 112),Z1432,Z1432⟩,⟨(R u107 Z2272 107),Z6624,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3078,Z7541,Z3078,Z3078⟩⟩,⟨⟨(R u45 Z637 45),(R (R (R Z4696 u48 48) u112 112) u120 120),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1638,(R (R Z5709 u93 93) u96 96),Z1638,Z1638⟩,⟨(R u113 Z2519 113),Z6851,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3252,Z7728,Z3252,Z3252⟩⟩,⟨⟨Z1005,(R Z5066 u78 78),Z1005,Z1005⟩,⟨Z1887,Z5974,Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z7139,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3462,Z7826,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,Z7834,(R u1 Z5 1)⟩,⟨Z1042,(R (R (R Z5077 u78 78) u84 84) u93 93),Z1042,Z1042⟩,⟨(R u45 Z1898 45),Z5996,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2714 113),Z7157,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3674,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1322,(R Z5223 u87 87),Z1322,Z1322⟩,⟨(R u72 Z2088 72),Z6378,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2956,Z7441,Z2956,Z2956⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R (R Z5521 u87 87) u93 93),Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z6638,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3090,Z7552,Z3090,Z3090⟩⟩,⟨⟨Z679,(R (R Z4702 u48 48) u112 112),Z679,Z679⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5716 u93 93) u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),Z6863,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3262,(R Z7735 u92 92),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1136 86) 88),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z1961,Z6058,Z1961,Z1961⟩,⟨(R u86 Z2770 86),(R Z7238 u92 92),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R Z5271 u96 96),Z1353,Z1353⟩,⟨Z2195,Z6442,Z2195,Z2195⟩,⟨Z2978,Z7460,Z2978,Z2978⟩⟩,⟨⟨Z495,(R (R Z4150 u78 78) u96 96),Z495,Z495⟩,⟨Z1526,(R (R (R Z5572 u48 48) u87 87) u112 112),Z1526,Z1526⟩,⟨(R u109 Z2322 109),Z6722,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3137 109),(R Z7593 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4939 u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1775,(R Z5766 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z6950,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7755 u92 92),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R (R Z5151 u78 78) u96 96),Z1254,Z1254⟩,⟨Z1991,Z6174,Z1991,Z1991⟩,⟨(R Z2834 u120 120),Z7261,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3800,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1400,(R (R Z5333 u84 84) u87 87),Z1400,Z1400⟩,⟨(R u43 Z2222 43),(R Z6541 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2998,Z7487,Z2998,Z2998⟩⟩,⟨⟨(R u107 Z542 107),(R Z4400 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1577,Z5630,Z1577,Z1577⟩,⟨(R u109 Z2363 109),Z6795,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3188,Z7629,Z3188,Z3188⟩⟩,⟨⟨Z907,(R Z5003 u93 93),Z907,Z907⟩,⟨(R u107 Z1828 107),(R (R (R Z5807 u48 48) u112 112) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z7005,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3355,Z7776,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1306 u93 93),(R Z5177 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2035,Z6308,Z2035,Z2035⟩,⟨(R Z2862 u24 24),Z7405,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u72 Z383 72),Z3854,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1421,(R (R (R (R Z5377 u48 48) u84 84) u96 96) u112 112),Z1421,Z1421⟩,⟨(R u107 Z2239 107),Z6586,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3056,(R Z7527 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z593,(R (R (R Z4572 u48 48) u96 96) u112 112),Z593,Z593⟩,⟨Z1617,(R (R Z5675 u48 48) u112 112),Z1617,Z1617⟩,⟨(R u113 Z2508 113),(R Z6840 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3232,Z7704,Z3232,Z3232⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5037 u48 48) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1874,(R (R (R Z5864 u48 48) u112 112) u120 120),Z1874,Z1874⟩,⟨Z2662,Z7086,Z2662,Z2662⟩,⟨Z3412,Z7795,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7844,(R u65 Z19 65)⟩,⟨(R Z1065 u22 22),(R (R (R Z5084 u78 78) u84 84) u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z1925 109),Z6006,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),Z7171,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3682,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1326,(R Z5234 u87 87),Z1326,Z1326⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6394,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2960,(R Z7445 u92 92),Z2960,Z2960⟩⟩,⟨⟨Z466,Z3884,Z466,Z466⟩,⟨Z1475,(R (R (R Z5532 u87 87) u93 93) u96 96),Z1475,Z1475⟩,⟨(R u45 Z2309 45),Z6658,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3100 u92 92),Z7558,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z688,(R (R Z4905 u78 78) u84 84),Z688,Z688⟩,⟨Z1731,(R Z5741 u93 93),Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z6875,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3266,(R Z7739 u92 92),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1159,(R Z5129 u78 78),Z1159,Z1159⟩,⟨Z1966,Z6072,Z1966,Z1966⟩,⟨(R u86 Z2780 86),Z7247,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨(R Z1357 u92 92),(R (R Z5280 u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2199,Z6498,Z2199,Z2199⟩,⟨Z2985,Z7467,Z2985,Z2985⟩⟩,⟨⟨Z505,(R (R (R Z4172 u48 48) u78 78) u112 112),Z505,Z505⟩,⟨Z1535,(R (R (R Z5580 u48 48) u87 87) u112 112),Z1535,Z1535⟩,⟨(R u109 Z2326 109),(R Z6754 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3153 u93 93),Z7597,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4947 u48 48) u84 84) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R Z5776 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z6990,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3317,(R Z7760 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1267,(R (R Z5155 u78 78) u96 96),Z1267,Z1267⟩,⟨Z1995,(R Z6194 u92 92),Z1995,Z1995⟩,⟨(R (R Z2838 u87 87) u120 120),Z7278,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z316,Z3816,Z316,Z316⟩,⟨(R Z1408 u92 92),(R (R Z5342 u84 84) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2226 107),(R Z6552 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3018 43),Z7496,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4474 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1581,(R (R Z5645 u48 48) u112 112),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6800,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3197,(R Z7689 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R Z933 u84 84),(R Z5009 u93 93),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,(R (R (R Z5828 u48 48) u112 112) u120 120),Z1850,Z1850⟩,⟨Z2637,Z7021,Z2637,Z2637⟩,⟨Z3373,Z7782,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨Z1310,(R Z5181 u78 78),Z1310,Z1310⟩,⟨Z2044,Z6320,Z2044,Z2044⟩,⟨(R Z2866 u24 24),Z7412,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3861,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1425,(R (R Z5381 u84 84) u96 96),Z1425,Z1425⟩,⟨(R u43 Z2245 43),Z6594,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3068,Z7531,Z3068,Z3068⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4630 u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z5693 u48 48) u112 112),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2512 113),(R Z6844 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,Z7713,Z3237,Z3237⟩⟩,⟨⟨Z992,(R (R Z5049 u48 48) u112 112),Z992,Z992⟩,⟨Z1878,(R (R Z5868 u48 48) u112 112),Z1878,Z1878⟩,⟨(R (R Z2677 u84 84) u120 120),Z7119,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3434,Z7808,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7848,(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1122 86) 88),(R (R (R Z5104 u78 78) u87 87) u93 93),(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z1939,Z6018,Z1939,Z1939⟩,⟨Z2736,Z7194,Z2736,Z2736⟩⟩,⟨⟨Z194,Z3688,Z194,Z194⟩,⟨Z1333,(R (R Z5253 u48 48) u112 112),Z1333,Z1333⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6418,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,(R Z7450 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z476,(R Z4083 u96 96),Z476,Z476⟩,⟨Z1488,(R (R Z5544 u87 87) u96 96),Z1488,Z1488⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3104 u92 92),Z7565,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z750,(R (R Z4911 u78 78) u96 96),Z750,Z750⟩,⟨Z1754,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6907 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3273,(R Z7745 u92 92),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3543,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1163,(R (R (R Z5138 u78 78) u93 93) u96 96),Z1163,Z1163⟩,⟨Z1975,Z6086,Z1975,Z1975⟩,⟨Z2791,(R Z7251 u92 92),Z2791,Z2791⟩⟩,⟨⟨(R Z269 u8 8),Z3756,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1364,Z5300,Z1364,Z1364⟩,⟨Z2204,Z6518,Z2204,Z2204⟩,⟨Z2989,Z7475,Z2989,Z2989⟩⟩,⟨⟨Z509,(R (R Z4236 u48 48) u112 112),Z509,Z509⟩,⟨(R Z1545 u22 22),Z5595,(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨(R u45 Z2334 45),Z6782,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3176,Z7602,Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4980 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1792 43),(R (R (R Z5781 u48 48) u96 96) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R Z6995 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3325,(R Z7767 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1279,(R (R (R Z5160 u48 48) u78 78) u112 112),Z1279,Z1279⟩,⟨Z2017,Z6210,Z2017,Z2017⟩,⟨Z2845,Z7285,Z2845,Z2845⟩⟩,⟨⟨(R Z323 u8 8),Z3826,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1412,(R (R Z5353 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R Z6565 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3033 107),Z7514,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4533 u48 48) u93 93) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1585,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1585,Z1585⟩,⟨(R u49 Z2491 49),(R Z6808 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3203,(R Z7693 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z953,(R Z5015 u96 96),Z953,Z953⟩,⟨Z1861,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1861,Z1861⟩,⟨Z2646,Z7033,Z2646,Z2646⟩,⟨Z3380,Z7786,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z155,Z3649,Z155,Z155⟩,⟨Z1314,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1314,Z1314⟩,⟨Z2049,Z6338,Z2049,Z2049⟩,⟨(R u113 Z2924 113),Z7422,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3868,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1429,(R Z5402 u84 84),Z1429,Z1429⟩,⟨(R u43 Z2252 43),Z6612,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3075,Z7535,Z3075,Z3075⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4693 u48 48) u112 112) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u16 Z1628 16),(R (R Z5701 u48 48) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2516 113),Z6848,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3244,Z7724,Z3244,Z3244⟩⟩,⟨⟨Z999,(R Z5061 u78 78),Z999,Z999⟩,⟨Z1884,Z5962,Z1884,Z1884⟩,⟨Z2681,(R Z7132 u92 92),Z2681,Z2681⟩,⟨Z3452,Z7822,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7852,(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1132 86) 88),(R (R Z5112 u78 78) u87 87),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z1953,Z6034,Z1953,Z1953⟩,⟨(R Z2757 u22 22),Z7201,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3712,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1342,Z1342⟩,⟨Z2176,Z6430,Z2176,Z2176⟩,⟨Z2971,Z7456,Z2971,Z2971⟩⟩,⟨⟨Z484,(R (R Z4104 u48 48) u112 112),Z484,Z484⟩,⟨Z1520,(R (R (R Z5554 u48 48) u87 87) u112 112),Z1520,Z1520⟩,⟨(R u109 Z2318 109),Z6698,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 Z3121 45),Z7586,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4916 u48 48) u78 78) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1770,(R Z5758 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z6937,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3282,(R Z7749 u92 92),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1168,(R (R Z5145 u78 78) u93 93),Z1168,Z1168⟩,⟨Z1985,Z6100,Z1985,Z1985⟩,⟨Z2807,(R Z7255 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3773,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1383,(R (R Z5305 u48 48) u112 112),Z1383,Z1383⟩,⟨(R u43 Z2212 43),(R Z6534 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2994,Z7481,Z2994,Z2994⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4300 u84 84) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1573,(R (R (R Z5612 u48 48) u96 96) u112 112),Z1573,Z1573⟩,⟨(R u45 Z2338 45),Z6787,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3182,Z7618,Z3182,Z3182⟩⟩,⟨⟨Z883,(R Z4991 u93 93),Z883,Z883⟩,⟨(R u107 Z1815 107),(R (R Z5791 u48 48) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R Z7000 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3340,Z7771,Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z113,Z3603,Z113,Z113⟩,⟨(R Z1301 u93 93),(R (R Z5168 u78 78) u120 120),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2023,Z6226,Z2023,Z2023⟩,⟨Z2852,Z7400,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z333 72),Z3830,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1417,(R (R (R (R Z5368 u48 48) u84 84) u93 93) u112 112),Z1417,Z1417⟩,⟨(R u107 Z2235 107),Z6574,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3042 107),(R Z7523 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4563 u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1589,(R Z5665 u96 96),Z1589,Z1589⟩,⟨(R u49 Z2499 49),Z6833,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3208,Z7697,Z3208,Z3208⟩⟩,⟨⟨Z959,(R Z5019 u96 96),Z959,Z959⟩,⟨Z1866,(R (R Z5854 u48 48) u112 112),Z1866,Z1866⟩,⟨Z2651,Z7071,Z2651,Z2651⟩,⟨Z3390,Z7790,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3658,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1318,(R (R Z5198 u84 84) u96 96),Z1318,Z1318⟩,⟨Z2061,Z6350,Z2061,Z2061⟩,⟨Z2942,Z7437,Z2942,Z2942⟩⟩,⟨⟨Z429,Z3876,Z429,Z429⟩,⟨Z1433,(R (R (R Z5410 u48 48) u84 84) u112 112),Z1433,Z1433⟩,⟨(R u107 Z2276 107),Z6626,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3079,Z7542,Z3079,Z3079⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4697 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u16 Z1641 16),(R (R Z5710 u93 93) u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2520 113),Z6852,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3255,Z7730,Z3255,Z3255⟩⟩,⟨⟨Z1009,(R Z5067 u78 78),Z1009,Z1009⟩,⟨Z1888,Z5978,Z1888,Z1888⟩,⟨(R u49 Z2700 49),Z7140,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3463,Z7827,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7836,(R u1 Z9 1)⟩,⟨Z1056,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1056,Z1056⟩,⟨Z1913,Z5998,Z1913,Z1913⟩,⟨(R u113 Z2718 113),Z7162,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3675,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1323,(R (R Z5224 u87 87) u93 93),Z1323,Z1323⟩,⟨(R (R Z2096 u112 112) u120 120),Z6382,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2957,Z7442,Z2957,Z2957⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5522 u87 87) u96 96),Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z6646,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3092,Z7554,Z3092,Z3092⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4704 u48 48) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5723 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3263,(R Z7736 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1137 86) 88),(R Z5124 u78 78),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨Z1962,(R Z6062 u92 92),Z1962,Z1962⟩,⟨Z2777,Z7239,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z5272 u48 48) u96 96) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2196,Z6446,Z2196,Z2196⟩,⟨Z2979,Z7463,Z2979,Z2979⟩⟩,⟨⟨Z499,(R (R (R Z4169 u48 48) u78 78) u112 112),Z499,Z499⟩,⟨Z1529,(R (R (R (R Z5577 u48 48) u87 87) u112 112) u120 120),Z1529,Z1529⟩,⟨(R u109 Z2323 109),Z6725,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3139 109),(R Z7594 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4940 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1778,(R (R (R Z5769 u48 48) u96 96) u112 112),Z1778,Z1778⟩,⟨(R u113 Z2558 113),Z6951,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7757 u92 92),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1255,(R (R (R (R Z5152 u48 48) u78 78) u96 96) u112 112),Z1255,Z1255⟩,⟨Z1992,Z6178,Z1992,Z1992⟩,⟨(R (R Z2835 u87 87) u120 120),Z7263,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z3810,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1403,(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),Z1403,Z1403⟩,⟨(R u43 Z2223 43),(R Z6542 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,Z7488,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4402 u48 48) u87 87) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1578,(R (R Z5638 u48 48) u112 112),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3189,Z7631,Z3189,Z3189⟩⟩,⟨⟨(R Z908 u22 22),(R Z5004 u93 93),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1833,(R (R Z5808 u48 48) u112 112),Z1833,Z1833⟩,⟨Z2626,Z7006,Z2626,Z2626⟩,⟨Z3357,Z7777,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1307,Z1307⟩,⟨Z2038,(R Z6310 u92 92),Z2038,Z2038⟩,⟨(R Z2863 u24 24),Z7406,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3858,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1422,(R (R (R Z5378 u84 84) u96 96) u120 120),Z1422,Z1422⟩,⟨(R u107 Z2240 107),Z6588,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3063,(R Z7528 u92 92),Z3063,Z3063⟩⟩,⟨⟨Z606,(R Z4582 u96 96),Z606,Z606⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z5678,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2509 113),(R Z6841 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3234,Z7709,Z3234,Z3234⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5042 u48 48) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1875,(R (R (R Z5865 u48 48) u112 112) u120 120),Z1875,Z1875⟩,⟨Z2668,Z7098,Z2668,Z2668⟩,⟨Z3415,Z7796,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7845,(R u65 Z20 65)⟩,⟨(R Z1067 u22 22),(R (R Z5085 u78 78) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1930 109),Z6010,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),Z7191,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z182,Z3683,Z182,Z182⟩,⟨Z1327,(R (R Z5242 u48 48) u112 112),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6406,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2961,(R Z7447 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨Z1477,(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z6662,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3101 u92 92),Z7559,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z696,(R (R Z4907 u78 78) u87 87),Z696,Z696⟩,⟨Z1742,(R (R (R (R Z5743 u48 48) u93 93) u112 112) u120 120),Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z6876,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3268,(R Z7740 u92 92),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,(R Z5130 u78 78),Z1160,Z1160⟩,⟨Z1967,Z6074,Z1967,Z1967⟩,⟨(R Z2781 u120 120),(R Z7248 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z256,Z3737,Z256,Z256⟩,⟨(R Z1359 u92 92),(R (R Z5287 u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2201,Z6502,Z2201,Z2201⟩,⟨Z2986,Z7469,Z2986,Z2986⟩⟩,⟨⟨(R Z506 u78 78),(R Z4182 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1538,(R (R Z5583 u87 87) u120 120),Z1538,Z1538⟩,⟨(R u109 Z2327 109),Z6755,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3158,Z7599,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4949 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R Z5777 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z6991,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3318,(R Z7762 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1275,(R (R Z5156 u78 78) u96 96),Z1275,Z1275⟩,⟨Z1996,Z6198,Z1996,Z1996⟩,⟨Z2841,Z7279,Z2841,Z2841⟩⟩,⟨⟨Z319,Z3817,Z319,Z319⟩,⟨(R Z1409 u92 92),(R (R (R Z5347 u48 48) u84 84) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2227 107),(R Z6554 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3019 43),Z7500,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4494 u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,(R (R Z5646 u48 48) u112 112),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6801,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3199,(R Z7690 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z936,(R Z5010 u93 93),Z936,Z936⟩,⟨Z1853,(R (R Z5829 u48 48) u112 112),Z1853,Z1853⟩,⟨Z2639,Z7022,Z2639,Z2639⟩,⟨Z3375,Z7783,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨Z1311,(R (R (R (R Z5183 u48 48) u78 78) u112 112) u120 120),Z1311,Z1311⟩,⟨Z2046,Z6326,Z2046,Z2046⟩,⟨Z2893,(R Z7413 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z392 72),Z3862,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1426,(R (R (R Z5385 u48 48) u84 84) u112 112),Z1426,Z1426⟩,⟨(R u43 Z2246 43),Z6598,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3070,Z7532,Z3070,Z3070⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4656 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (R Z5698 u48 48) u112 112) u120 120),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2513 113),(R Z6845 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3239,Z7716,Z3239,Z3239⟩⟩,⟨⟨Z993,(R (R Z5050 u48 48) u112 112),Z993,Z993⟩,⟨Z1879,Z5903,Z1879,Z1879⟩,⟨(R Z2678 u84 84),Z7126,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3437,Z7816,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7849,(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1123 86) 88),(R (R (R Z5105 u78 78) u87 87) u96 96),(R u88 (R u86 Z1123 86) 88),(R u88 (R u86 Z1123 86) 88)⟩,⟨Z1943,Z6022,Z1943,Z1943⟩,⟨Z2745,Z7196,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1339,Z5257,Z1339,Z1339⟩,⟨Z2155,Z6420,Z2155,Z2155⟩,⟨Z2966,(R Z7451 u92 92),Z2966,Z2966⟩⟩,⟨⟨Z477,(R (R Z4101 u48 48) u112 112),Z477,Z477⟩,⟨Z1489,(R (R (R (R Z5546 u48 48) u87 87) u96 96) u112 112),Z1489,Z1489⟩,⟨(R u109 Z2315 109),Z6682,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7566,Z3105,Z3105⟩⟩,⟨⟨Z767,(R Z4912 u78 78),Z767,Z767⟩,⟨Z1756,(R Z5753 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6908,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3275,(R Z7746 u92 92),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1164,(R (R Z5140 u78 78) u93 93),Z1164,Z1164⟩,⟨Z1980,Z6090,Z1980,Z1980⟩,⟨Z2795,(R Z7252 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3763,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1365,Z5301,Z1365,Z1365⟩,⟨Z2205,Z6526,Z2205,Z2205⟩,⟨Z2990,Z7477,Z2990,Z2990⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4274 u84 84) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u86 Z1563 86),(R (R (R Z5603 u48 48) u93 93) u112 112),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 Z2335 45),(R Z6783 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3179,Z7604,Z3179,Z3179⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4981 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1793 43),(R (R (R Z5782 u48 48) u96 96) u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),(R Z6996 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3328,(R Z7768 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1283,(R (R Z5161 u78 78) u120 120),Z1283,Z1283⟩,⟨Z2020,Z6214,Z2020,Z2020⟩,⟨Z2846,Z7286,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z328 72),Z3827,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1414,(R (R (R Z5358 u48 48) u84 84) u112 112),Z1414,Z1414⟩,⟨(R u107 Z2232 107),(R Z6568 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3035 107),Z7517,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z559,(R (R (R Z4534 u48 48) u93 93) u112 112),Z559,Z559⟩,⟨Z1586,(R Z5661 u93 93),Z1586,Z1586⟩,⟨(R u49 Z2493 49),Z6809,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3205,(R Z7694 u92 92),Z3205,Z3205⟩⟩,⟨⟨Z954,(R (R (R Z5016 u48 48) u96 96) u112 112),Z954,Z954⟩,⟨Z1862,(R (R Z5844 u48 48) u112 112),Z1862,Z1862⟩,⟨Z2647,Z7035,Z2647,Z2647⟩,⟨Z3382,Z7787,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3653,Z161,Z161⟩,⟨Z1315,(R (R Z5189 u78 78) u120 120),Z1315,Z1315⟩,⟨Z2050,Z6342,Z2050,Z2050⟩,⟨(R u113 Z2928 113),(R Z7434 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R (R (R Z5403 u48 48) u84 84) u112 112),Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z6616,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3076,Z7536,Z3076,Z3076⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4694 u48 48) u112 112) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u16 Z1631 16),Z5705,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2517 113),Z6849,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3246,Z7725,Z3246,Z3246⟩⟩,⟨⟨Z1003,(R (R Z5062 u78 78) u93 93),Z1003,Z1003⟩,⟨Z1885,Z5970,Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R Z7135 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3454,Z7823,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1133 86) 88),(R (R Z5114 u78 78) u87 87),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z1955,Z6042,Z1955,Z1955⟩,⟨(R Z2759 u22 22),(R Z7205 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3713,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z5265 u93 93),Z1343,Z1343⟩,⟨Z2177,Z6434,Z2177,Z2177⟩,⟨Z2973,Z7457,Z2973,Z2973⟩⟩,⟨⟨Z485,(R (R Z4126 u78 78) u84 84),Z485,Z485⟩,⟨Z1522,(R (R (R Z5561 u48 48) u87 87) u112 112),Z1522,Z1522⟩,⟨(R u109 Z2319 109),Z6700,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3124 45),Z7587,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4917 u78 78) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1771,(R Z5759 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z6944,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3291,(R Z7750 u92 92),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1170 u24 24),(R (R Z5146 u78 78) u93 93),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1987,Z6118,Z1987,Z1987⟩,⟨Z2810,(R Z7256 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z3774,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1385,(R (R Z5306 u48 48) u112 112),Z1385,Z1385⟩,⟨(R u43 Z2213 43),(R Z6536 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2995,Z7482,Z2995,Z2995⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4382 u87 87) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1574,(R Z5614 u96 96),Z1574,Z1574⟩,⟨(R u45 Z2339 45),Z6788,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3184,Z7620,Z3184,Z3184⟩⟩,⟨⟨(R Z904 u22 22),(R Z4992 u96 96),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1818 107),Z5793,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z7002,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3351,Z7772,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1302 u93 93),(R Z5170 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2028,Z6294,Z2028,Z2028⟩,⟨Z2854,(R Z7401 u92 92),Z2854,Z2854⟩⟩,⟨⟨(R u72 Z335 72),Z3831,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1418,(R (R Z5373 u84 84) u96 96),Z1418,Z1418⟩,⟨(R u107 Z2236 107),Z6578,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3044 107),(R Z7524 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z579,(R (R (R Z4569 u48 48) u96 96) u112 112),Z579,Z579⟩,⟨Z1590,(R (R (R Z5667 u48 48) u96 96) u112 112),Z1590,Z1590⟩,⟨(R u49 Z2505 49),Z6834,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,Z7701,Z3209,Z3209⟩⟩,⟨⟨Z960,(R (R Z5024 u48 48) u112 112),Z960,Z960⟩,⟨Z1867,(R (R Z5855 u48 48) u112 112),Z1867,Z1867⟩,⟨Z2652,(R Z7072 u92 92),Z2652,Z2652⟩,⟨Z3403,Z7791,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z165,Z3665,Z165,Z165⟩,⟨Z1319,(R Z5201 u84 84),Z1319,Z1319⟩,⟨Z2076,Z6366,Z2076,Z2076⟩,⟨Z2946,Z7438,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1434,(R (R (R Z5411 u48 48) u84 84) u112 112),Z1434,Z1434⟩,⟨(R u107 Z2277 107),Z6628,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3080,Z7544,Z3080,Z3080⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4698 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u16 Z1644 16),(R (R Z5711 u93 93) u96 96),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2521 113),Z6853,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3258,Z7732,Z3258,Z3258⟩⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z5068 u48 48) u78 78) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1889,(R Z5990 u92 92),Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z7141,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3464,Z7829,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32241 ok32241)
