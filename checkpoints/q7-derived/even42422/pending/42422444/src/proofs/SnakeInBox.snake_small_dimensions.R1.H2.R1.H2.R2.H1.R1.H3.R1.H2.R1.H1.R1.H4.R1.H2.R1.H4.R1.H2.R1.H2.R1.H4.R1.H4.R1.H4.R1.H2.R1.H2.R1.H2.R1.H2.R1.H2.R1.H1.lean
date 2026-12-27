import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s39387 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 7896125293534955274286) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 1157533966891794468) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 882790193923571734) (lf 6375989279) (lf 6375989279))) (node (node (lf 918820095555379338) (lf 7600869289869380583448) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 95119232770189) (lf 9150485882748046737466) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982156300426) (lf 1044946175029739594) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104396091565) (lf 882790197279359002) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 9150404802561591132190) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879653521) (lf 9372062998708729348180) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 6272532573176966791180) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528306077753) (lf 8707755008982864412714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 9298239969427482083368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 141296640376844) (lf 4094074909) (lf 4094074909)) (node (lf 122060287959238) (lf 90169483231246) (lf 122060287959238) (lf 122060287959238)) (lf 3490073))) (node (node (node (lf 39585103085577) (lf 6346436645261274316816) (lf 39585103085577) (lf 39585103085577)) (node (lf 128104447402149) (lf 9297978767246163886132) (lf 128104447402149) (lf 128104447402149)) (node (lf 117661570236615) (lf 1157536166049300518) (lf 117661570236615) (lf 117661570236615)) (node (lf 761937) (lf 909820588183601174) (lf 761937) (lf 761937))) (node (node (lf 87420906365063) (lf 8043492070646436053020) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 9372026955618059157562) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 5682227753418909384712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69276682272814) (lf 111061680865316) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 3691241495) (lf 8043744273325080887326) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508519) (lf 88520082333708) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436465169) (lf 8707556834106585333772) (lf 5436465169) (lf 5436465169)) (node (lf 2072701) (lf 13154287684) (lf 2072701) (lf 2072701))) (node (node (lf 52228882882575) (lf 7822230229749414133804) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341815) (lf 1157552657113350158) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 108861181181966) (lf 14564368585) (lf 14564368585)) (lf 3506473))) (node (node (node (lf 900812294652559497) (lf 9371765723749927010320) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8560118009301034107016) (lf 9372080995515052818484) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135164195684672269221896) (lf 141298653626410) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777825) (lf 1062977062656868374) (lf 1777825) (lf 1777825))) (node (node (lf 7600842271574581174406) (lf 9371864809538799108124) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904807) (lf 9298140907827865796680) (lf 105015105904807) (lf 105015105904807)) (node (lf 130305886822541) (lf 7231817306008113594376) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991730552880) (lf 8781415882289246978086) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269787) (lf 9150368779262130241576) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 17248092168) (lf 3825541145) (lf 3825541145)) (node (lf 16174948497) (lf 7305676342096147333132) (lf 16174948497) (lf 16174948497)) (node (lf 115457138711701987074490430) (lf 15570223208) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270365) (lf 9298077842039919706156) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 1318934) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 909805197973864462) (lf 122610245001371) (lf 122610245001371)) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 8043483061248158040088) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 9371873831031705026614) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 2105462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355549880520) (lf 8560054946807259938842) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 7674566190327676371080) (lf 6862963501421172195358) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288719401) (lf 9150539936938691559502) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534031) (lf 107761266884616) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727329169461) (lf 8781559997477323096102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407060603019) (lf 7896107275837910876200) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341803) (lf 1157509776025010188) (lf 4228341803) (lf 4228341803)) (node (lf 14832804037) (lf 6272559595874242691086) (lf 14832804037) (lf 14832804037)) (lf 3482023)) (node (node (lf 12081004709) (lf 8043600166933097791534) (lf 12081004709) (lf 12081004709)) (node (lf 1548465) (lf 17248239642) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 765693308298412052) (lf 16980353243) (lf 16980353243)) (lf 3375457)))) (node (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 9150512897748741242926) (lf 31338833174537) (lf 31338833174537)) (node (lf 14228717765) (lf 1157555957124677668) (lf 14228717765) (lf 14228717765)) (node (lf 17114587355) (lf 84670180179990) (lf 17114587355) (lf 17114587355))) (node (node (lf 1171471) (lf 9371765728147973521432) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 8855355991966666555450) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1157555959674814538) (lf 1679437) (lf 1679437)) (node (lf 138554573168812) (lf 8781713113267584204826) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 117110136348821) (lf 9150422816960100646942) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325524299813) (lf 9298276023513268551766) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405532684431) (lf 8707502790911056789516) (lf 131405532684431) (lf 131405532684431)) (node (lf 140754200363192) (lf 909820591002435626) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 121506572230797) (lf 9372080988917983051816) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 1157515273717448718) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 91268994875406) (lf 8120901719) (lf 8120901719)) (lf 3440925))) (node (node (node (lf 110510650499207) (lf 6862963493724590800912) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402121) (lf 9150485879449511854132) (lf 128104447402121) (lf 128104447402121)) (node (lf 117661570228358) (lf 141298385190950) (lf 117661570228358) (lf 117661570228358)) (node (lf 106390194915959185433296928) (lf 13288128534) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124972175) (lf 9371720694350722990108) (lf 113810124972175) (lf 113810124972175)) (node (lf 25841409253391) (lf 8855355999663247949896) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 5682236760618164142088) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773255855) (lf 11006804004) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 9371927861033094037534) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 141303082745889) (lf 65424633159703) (lf 65424633159703)) (node (lf 7583965257) (lf 8707601870102859120652) (lf 7583965257) (lf 7583965257)) (node (lf 68727329366109) (lf 129755660517446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550765582) (lf 9150395803058917769260) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309039) (lf 141296774594574) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 130851414065166) (lf 14564270233) (lf 14564270233)) (lf 3359023))) (node (node (node (lf 13624254603) (lf 7600959357463881646096) (lf 13624254603) (lf 13624254603)) (node (lf 3087368235) (lf 9150422830154240180278) (lf 3087368235) (lf 3087368235)) (node (lf 119310502125765) (lf 13154394180) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 90170288537626) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 9298140883638609985564) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 9298276015816687157320) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 7231862342004387381256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107185) (lf 111061815083046) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3959660571) (lf 7896026211044618059816) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 909815644542287880) (lf 12416639145) (lf 12416639145)) (node (lf 1794263) (lf 107761535320076) (lf 1794263) (lf 1794263)) (node (lf 1153061708313116862) (lf 15972860014) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1319069) (lf 9371873825534146887724) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 111061479538710) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 9932292116) (lf 6241869909) (lf 6241869909)) (lf 3457357))) (node (node (node (lf 41784394874893) (lf 7526983234382605828120) (lf 41784394874893) (lf 41784394874893)) (node (lf 59926403964965) (lf 9298122883533751631926) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 1157554859760517188) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621220008) (lf 108861986488346) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 188437) (lf 7379481342685233922078) (lf 188437) (lf 188437)) (node (lf 3288702993) (lf 8855419053356566134862) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330831) (lf 129751499767816) (lf 61029271330831) (lf 61029271330831)) (node (lf 68177573347380) (lf 107763548586026) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 120409073868939) (lf 9298059825442386935848) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 1157518572118163468) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510330671253) (lf 9529638926) (lf 121510330671253) (lf 121510330671253)) (lf 3408145)) (node (node (lf 3624206375) (lf 7379535394676855488558) (lf 3624206375) (lf 3624206375)) (node (lf 1515681) (lf 909811795781828634) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 127553281785876) (lf 14832803997) (lf 14832803997)) (lf 3490145)))) (node (node (node (node (lf 891803995215036551) (lf 3359103) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 31338833158153) (lf 9150548926545760272430) (lf 31338833158153) (lf 31338833158153)) (node (lf 47284235075655) (lf 1157518573862993958) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038111) (lf 1044925280483049494) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863667727) (lf 9371864807339775852568) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 9298086856935755857978) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688581) (lf 1157555961688080488) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 7231871364596804927524) (lf 1957999) (lf 1957999))) (node (node (lf 116560313385109) (lf 8043681222930297585694) (lf 116560313385109) (lf 116560313385109)) (node (lf 101716973625493) (lf 9372026973210245202010) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781587041621250719886) (lf 7453151215494289850380) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523849819) (lf 1071950177588068394) (lf 8523849819) (lf 8523849819))) (node (node (lf 8117414157133615939732) (lf 8855220876281263800364) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 10805690382) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 8781397854696597929998) (lf 5973385241) (lf 5973385241)) (lf 3359007))) (node (node (node (lf 92919001391241) (lf 7379481334988652527632) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160357) (lf 8855364995867386429492) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 1157532867782803498) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 15972810774) (lf 2105567) (lf 2105567))) (node (node (lf 96217938911367) (lf 9297969746852769595420) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 8855365006862502707272) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629963) (lf 8559928836122088685576) (lf 130306960629963) (lf 130306960629963)) (node (lf 1144046262788145326) (lf 882795694837497892) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 84628054252200188107194376) (lf 6420241649148895789096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12349530278) (lf 1157506477221642248) (lf 12349530278) (lf 12349530278)) (node (lf 14027448521) (lf 7231871351402665394188) (lf 14027448521) (lf 14027448521)) (node (lf 140754468831420) (lf 127556905664586) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 122608365592719) (lf 7379535393577343860780) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 1157554856539291668) (lf 8523341855) (lf 8523341855)) (node (lf 6376087627) (lf 8707745986390446866446) (lf 6376087627) (lf 6376087627)) (lf 3408193))) (node (node (node (lf 11476885643) (lf 9298077826646756917264) (lf 11476885643) (lf 11476885643)) (node (lf 96218878664843) (lf 9371846809433940754486) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107668906183) (lf 13557309514) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 91269800181786) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907356971112272592904) (lf 9372080982320913285148) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 131404458745999) (lf 9298086866831360507980) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 7231871349203642138632) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014928) (lf 11141021734) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6107160603) (lf 7379535391378320605224) (lf 6107160603) (lf 6107160603)) (node (lf 12416622745) (lf 1157554855733985288) (lf 12416622745) (lf 12416622745)) (node (lf 64327672045637) (lf 129751768203276) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056889) (lf 8560199085085080240196) (lf 1056889) (lf 1056889))) (node (node (lf 29140078370853) (lf 9372026947921477763116) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056817) (lf 141303082745878) (lf 1056817) (lf 1056817)) (node (lf 6241820749) (lf 90169885884436) (lf 6241820749) (lf 6241820749)) (lf 3457359))) (node (node (node (lf 95118293049483) (lf 6715371531134182948888) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 9150666024534118629430) (lf 59926403915789) (lf 59926403915789)) (node (lf 5235114059) (lf 909835987185123398) (lf 5235114059) (lf 5235114059)) (node (lf 68727060930605) (lf 130852219371546) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 6715425577628246376478) (lf 1220629) (lf 1220629)) (node (lf 7583703057) (lf 9298239990318203011150) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 8560172030501967134728) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826975031351) (lf 129753781469226) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983818403978) (lf 8855364989270316662824) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 855787295844155546) (lf 882794047046451212) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 65426915254295) (lf 7231817309306648477710) (lf 65426915254295) (lf 65426915254295)) (lf 3522833)) (node (node (lf 100616656707719) (lf 9371783754641110941742) (lf 100616656707719) (lf 100616656707719)) (node (lf 2105505) (lf 1157554856941944858) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 9933078548) (lf 1826911) (lf 1826911)) (lf 3408241)))) (node (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 89464347826477860678565896) (lf 9372026949020989390894) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393167559) (lf 882796795087323174) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 11140382742) (lf 778333) (lf 778333))) (node (node (lf 42884040736783) (lf 9372080980121890029592) (lf 42884040736783) (lf 42884040736783)) (node (lf 8707655931444491223180) (lf 9298140900131284402234) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 141303082811500) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 93469494558756) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691192343) (lf 9371864810638310735902) (lf 3691192343) (lf 3691192343)) (node (lf 101167217803412) (lf 9298276037806919712880) (lf 101167217803412) (lf 101167217803412)) (node (lf 1712209) (lf 6051225687487578062860) (lf 1712209) (lf 1712209)) (node (lf 8456732762) (lf 111063828348996) (lf 8456732762) (lf 8456732762))) (node (node (lf 17044242358287) (lf 6862999537914772619308) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 1157532865903755278) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 8707628892800135020558) (lf 14564384981) (lf 14564384981)) (lf 3490079))) (node (node (node (lf 756688309946753158) (lf 9297969740255699828752) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8560118009301034123428) (lf 9371900851529957670964) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57730333745221) (lf 1157536166317735978) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105565) (lf 1062957271447273494) (lf 2105565) (lf 2105565))) (node (node (lf 6420178585566483398790) (lf 9297996768450533867548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221931) (lf 8855401035659521736776) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 9126985736) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695729) (lf 1062939679932645412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 828750302635262088) (lf 7379481348182792060968) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825655833) (lf 1157509775756574728) (lf 3825655833) (lf 3825655833)) (node (lf 16174948557) (lf 8781397853597086302220) (lf 16174948557) (lf 16174948557)) (node (lf 8523800687) (lf 13556957258) (lf 8523800687) (lf 8523800687))) (node (node (lf 8191210140627843104910) (lf 9371783753541599313964) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 141298250317846) (lf 17114325179) (lf 17114325179)) (node (lf 14832853147) (lf 8707754993589701623822) (lf 14832853147) (lf 14832853147)) (lf 3522881))) (node (node (node (lf 1155085) (lf 9298239956233342550032) (lf 1155085) (lf 1155085)) (node (lf 95669055742090) (lf 8043708257722201391158) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912455598217) (lf 17248911468) (lf 114912455598217) (lf 114912455598217)) (node (lf 65977744687144) (lf 8781397861293667696666) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 79724190736521) (lf 7895963155152276619294) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715651726) (lf 9372026965513663807564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534087) (lf 7305676339897124077576) (lf 52232104534087) (lf 52232104534087)) (node (lf 9445818463007429755056) (lf 882796794349125670) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 87421711769739) (lf 9297996775047603634216) (lf 87421711769739) (lf 87421711769739)) (node (lf 16711622809) (lf 1157503178955145228) (lf 16711622809) (lf 16711622809)) (node (lf 12544308438262711230484) (lf 882782500563746828) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2105593) (lf 1071964471239229508) (lf 2105593) (lf 2105593))) (node (node (lf 99517413531813) (lf 7600869301964008489006) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 1157515274522755098) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 91269397528596) (lf 6241755165) (lf 6241755165)) (lf 3359063))) (node (node (node (lf 112710479126669) (lf 7822194189957278826520) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 9372080996614564446262) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455051) (lf 1157554859894734918) (lf 113813212455051) (lf 113813212455051)) (node (lf 68177238007852) (lf 8560172040397571784730) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 5704687637) (lf 7527091324072197799966) (lf 5704687637) (lf 5704687637)) (node (lf 16174686383) (lf 9372081009808703979598) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 8707773004689676255240) (lf 122609439695047) (lf 122609439695047)) (node (lf 69277219209270) (lf 7453367404769078444074) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 51129237069845) (lf 9150548923247225389096) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124085) (lf 1157552656979132428) (lf 4094124085) (lf 4094124085)) (node (lf 12617996333166656798742) (lf 8707556835206096961550) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3375385)) (node (node (lf 95668787273862) (lf 9150485876150976970798) (lf 95668787273862) (lf 95668787273862)) (node (lf 46184589230149) (lf 1157516374705487908) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376054863) (lf 738675003700232214) (lf 6376054863) (lf 6376054863)) (lf 3506545))))) (node (node (node (node (node (lf 1130630) (lf 3449251) (lf 1130630) (lf 1130630)) (node (lf 31338833174565) (lf 9298077843139431333934) (lf 31338833174565) (lf 31338833174565)) (node (lf 116561924391109) (lf 1157536165915082788) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 1044919782924828694) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891648401546) (lf 7896017195049270280216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125925) (lf 9298059835337991585850) (lf 130303739125925) (lf 130303739125925)) (node (lf 113263389532298) (lf 1157552661139882058) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507057627309) (lf 8781541976481743814682) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339658901) (lf 9371765731446508404766) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686377) (lf 9372081013107238862932) (lf 16174686377) (lf 16174686377)) (node (lf 131405532717199) (lf 78074720927756) (lf 131405532717199) (lf 131405532717199)) (node (lf 113643749955258445145505848) (lf 8560199070791429079082) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736230924) (lf 9372026945722454507560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107765) (lf 1157506477624295438) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 7231862345302922264590) (lf 1777753) (lf 1777753)) (lf 3522841))) (node (node (node (lf 39585103151113) (lf 7379454313390888255504) (lf 39585103151113) (lf 39585103151113)) (node (lf 128104984289447) (lf 9371765743541136310324) (lf 128104984289447) (lf 128104984289447)) (node (lf 963883583378350214) (lf 1157552658723962918) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1056861) (lf 1062942977795899414) (lf 1056861) (lf 1056861))) (node (node (lf 96216999387271) (lf 9371657643955939688476) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349415) (lf 9298276008120105762874) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 6272523563778688778248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735759) (lf 127554355527716) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838725143) (lf 8855419026968287068190) (lf 5838725143) (lf 5838725143)) (node (lf 65424767508503) (lf 141296773898254) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448841) (lf 6125057699778824273932) (lf 5436448841) (lf 5436448841)) (node (lf 8389566573) (lf 13154304068) (lf 8389566573) (lf 8389566573))) (node (node (lf 52231030431767) (lf 7896017206044386557996) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341807) (lf 1157554856136638478) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 111060204470286) (lf 16711885013) (lf 16711885013)) (lf 3522857))) (node (node (node (lf 9597722763) (lf 7527109330774125920272) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 7379535399074901999670) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 141298653642794) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 127551268519958) (lf 2105553) (lf 2105553))) (node (node (lf 7600842271574514024582) (lf 9371873816738053865500) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 96218744414351) (lf 9371927884122838220872) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629901) (lf 8707556831907562078216) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279994892218925104) (lf 765703204037279782) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 2080612379) (lf 9371729708147047514152) (lf 2080612379) (lf 2080612379)) (node (lf 8120639529) (lf 1157532865501102088) (lf 8120639529) (lf 8120639529)) (node (lf 14698602709) (lf 7453250294686092181516) (lf 14698602709) (lf 14698602709)) (node (lf 140203773386943) (lf 130857722298476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 270361) (lf 9371864818334892130348) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 1056790) (lf 17114325167) (lf 17114325167)) (node (lf 14698504347) (lf 8707908115977032499214) (lf 14698504347) (lf 14698504347)) (lf 3490121))) (node (node (node (lf 24191134990349) (lf 9297861658262689251352) (lf 24191134990349) (lf 24191134990349)) (node (lf 59926672416811) (lf 9371900852629469298742) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 1157533969039278148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549880488) (lf 8707628899397204787226) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 7674638256168252850316) (lf 7600833264370896437278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288719377) (lf 9298113889528636407886) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556239) (lf 108860778528776) (lf 61028197556239) (lf 61028197556239)) (node (lf 68177774944340) (lf 8707908129171172032550) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 120409073885339) (lf 8043681228427855724584) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341787) (lf 738678858970333196) (lf 4228341787) (lf 4228341787)) (node (lf 14832803989) (lf 81373390077966) (lf 14832803989) (lf 14832803989)) (lf 3514795)) (node (node (lf 1368103) (lf 9150404811357684154414) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 1157532866709061658) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 107762072190996) (lf 14832853149) (lf 14832853149)) (lf 3408225)))) (node (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 9298086850338686091310) (lf 57727112241161) (lf 57727112241161)) (node (lf 14228750533) (lf 141298250973220) (lf 14228750533) (lf 14228750533)) (node (lf 14967070879) (lf 11006148630) (lf 14967070879) (lf 14967070879))) (node (node (lf 25840603766799) (lf 8043618169236979400728) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577765) (lf 9298077849736501100602) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 141300801110090) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957301805228) (lf 1062934182374506522) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 98966516727957) (lf 9297996769550045495326) (lf 98966516727957) (lf 98966516727957)) (node (lf 64324987297813) (lf 9372062999808240975958) (lf 64324987297813) (lf 64324987297813)) (node (lf 131406606491791) (lf 5682263784414951669772) (lf 131406606491791) (lf 131406606491791)) (node (lf 140754200232120) (lf 909820591136653354) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 103914386137229) (lf 6641611587432091074604) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107381) (lf 1157516373229092878) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 7231871352502177021966) (lf 5973401625) (lf 5973401625)) (lf 3473693))) (node (node (node (lf 92919001325703) (lf 7527046280379342618640) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121808009) (lf 9371846808334429126708) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 141298385207334) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 13556596758) (lf 1827037) (lf 1827037))) (node (node (lf 113811198713999) (lf 6862999529118679597084) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026049810471) (lf 9150503904843137646664) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849541) (lf 78074452492296) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654084813006) (lf 11006820388) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 13745439023113) (lf 9372026940224896368670) (lf 13745439023113) (lf 13745439023113)) (node (lf 104465954168998) (lf 17247928353) (lf 104465954168998) (lf 104465954168998)) (node (lf 5436416017) (lf 738667312621846540) (lf 5436416017) (lf 5436416017)) (node (lf 68727329366077) (lf 130855172161606) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014032031887) (lf 9297969755648862617644) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 141297176461332) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 9530408974) (lf 16711884953) (lf 16711884953)) (lf 3391797))) (node (node (node (lf 10403045515) (lf 9150485859658302554128) (lf 10403045515) (lf 10403045515)) (node (lf 3892674603) (lf 9297996782744185028662) (lf 3892674603) (lf 3892674603)) (node (lf 128106595147973) (lf 17248583748) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 7231862351899992031258) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175837705) (lf 9371927859933582409756) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015105872015) (lf 9372062992111659581512) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 738665113598590984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074449) (lf 127554489745446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6107144219) (lf 8855256902879259574312) (lf 6107144219) (lf 6107144219)) (node (lf 12416639129) (lf 1157536164036034568) (lf 12416639129) (lf 12416639129)) (node (lf 14631485652) (lf 108861046964236) (lf 14631485652) (lf 14631485652)) (node (lf 2105473) (lf 15972876398) (lf 2105473) (lf 2105473))) (node (node (lf 1319065) (lf 9150539918246993887276) (lf 1319065) (lf 1319065)) (node (lf 499761) (lf 141300800765974) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 6051225691885624573972) (lf 6241869901) (lf 6241869901)) (lf 3490125))) (node (node (node (lf 86321394720907) (lf 7600770210677578252312) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964941) (lf 9371909859828724056118) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 1157555959272161348) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621220008) (lf 111061009776666) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 221205) (lf 7600842271570151194654) (lf 221205) (lf 221205)) (node (lf 7583703085) (lf 9298140911126400680014) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 130851011411976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69827109511255) (lf 108863060230186) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 837756402579759242) (lf 9371846801737359360040) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 855787295844155546) (lf 9395511308) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990910679573102740) (lf 1044913185855029262) (lf 990910679573102740) (lf 990910679573102740)) (lf 3440913)) (node (node (lf 3624255527) (lf 7600896323561772761134) (lf 3624255527) (lf 3624255527)) (node (lf 2105529) (lf 1157536165243994138) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 129752305074196) (lf 16980353229) (lf 16980353229)) (lf 3514795)))) (node (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 9371909855430677545006) (lf 57728185999397) (lf 57728185999397)) (node (lf 5235081287) (lf 11141390374) (lf 5235081287) (lf 5235081287)) (node (lf 17114587343) (lf 1062939679260966934) (lf 17114587343) (lf 17114587343))) (node (node (lf 25290780835855) (lf 9371873814539030609944) (lf 25290780835855) (lf 25290780835855)) (node (lf 130304812884109) (lf 9371873833230728282170) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 141302814376040) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 7305658340891777351716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 116560313417877) (lf 9150485867354883948574) (lf 116560313417877) (lf 116560313417877)) (node (lf 103915996881045) (lf 9298276025712291807322) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092566125297806) (lf 738667307118805004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523849787) (lf 1071950177722286122) (lf 8523849787) (lf 8523849787))) (node (node (lf 8117414157133615939724) (lf 9297942734051098345516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 9530515470) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 93468018163726) (lf 8120901705) (lf 8120901705)) (lf 3408159))) (node (node (node (lf 110511187435657) (lf 8855220860888101011472) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447385737) (lf 9150512901047276126260) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 891806193365336106) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 950294) (lf 1826977) (lf 1826977))) (node (node (lf 113810124955783) (lf 9371765730346996776988) (lf 113810124955783) (lf 113810124955783)) (node (lf 61027123585039) (lf 9150512912042392404040) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793849485) (lf 81372987424776) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654017433774) (lf 7453376408669798318116) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 101715094446217) (lf 6641602578033813061672) (lf 101715094446217) (lf 101715094446217)) (node (lf 104465954168998) (lf 88519813021704) (lf 104465954168998) (lf 104465954168998)) (node (lf 16174948559) (lf 7305658327697637818380) (lf 16174948559) (lf 16174948559)) (node (lf 140754468700348) (lf 129755928952906) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 855771900802187406) (lf 7527109346167288709164) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819325111) (lf 1157555956050935828) (lf 12819325111) (lf 12819325111)) (node (lf 6107521051) (lf 882783600209592334) (lf 6107521051) (lf 6107521051)) (lf 3440961))) (node (node (node (lf 13624369291) (lf 9371864802941729341456) (lf 13624369291) (lf 13624369291)) (node (lf 102815948431499) (lf 9298077847537477845046) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502125705) (lf 13557047370) (lf 119310502125705) (lf 119310502125705)) (node (lf 65978214719560) (lf 7231871359099246788634) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 82209907429036952849072140) (lf 6346436652957855711262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010555477762724118670) (lf 9371900864724097204300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 8781397851398063046664) (lf 44535523139655) (lf 44535523139655)) (node (lf 9445818464107210014896) (lf 11141038118) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738740763) (lf 8043618178033072422952) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 1157555955245629448) (lf 16711622837) (lf 16711622837)) (node (lf 51132995510293) (lf 130851279847436) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056881) (lf 909834884653596740) (lf 1056881) (lf 1056881))) (node (node (lf 2953117733) (lf 9298276000423524368428) (lf 2953117733) (lf 2953117733)) (node (lf 96718788214909369626001440) (lf 141303216979990) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 7305649324896429572116) (lf 8389369941) (lf 8389369941)) (lf 3391829))) (node (node (node (lf 112710479093899) (lf 7379454317788934766616) (lf 112710479093899) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 9372026953419035902006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6040420427) (lf 1157536168196784198) (lf 6040420427) (lf 6040420427)) (node (lf 62129722466349) (lf 10335715354) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3556974613) (lf 6862999530218191224862) (lf 3556974613) (lf 3556974613)) (node (lf 11879702701) (lf 9372026966613175435342) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 8707745983091911983112) (lf 114912858300559) (lf 114912858300559)) (node (lf 69277286588502) (lf 130853293113386) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 981886983952621706) (lf 9150512894450206359592) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103366643761306) (lf 882782501436162060) (lf 103366643761306) (lf 103366643761306)) (node (lf 65427317907527) (lf 7305604285601620901902) (lf 65427317907527) (lf 65427317907527)) (lf 3358995)) (node (node (lf 100617059360903) (lf 7527172397661583638574) (lf 100617059360903) (lf 100617059360903)) (node (lf 9445588753034933305504) (lf 1157555956453589018) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 8781532965983954173972) (lf 6376087639) (lf 6376087639)) (lf 3441009)))) (node (node (node (node (lf 40134926082057) (lf 9371648630159615164432) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 9372062977818008420398) (lf 97318121824421) (lf 97318121824421)) (node (lf 113812943986823) (lf 1157532867514368038) (lf 113812943986823) (lf 113812943986823)) (node (lf 778321) (lf 882796790993436694) (lf 778321) (lf 778321))) (node (node (lf 87420906365067) (lf 6346391615862070296604) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486540) (lf 9371927876426256826426) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 141303082827884) (lf 59928551661581) (lf 59928551661581)) (node (lf 69276749652046) (lf 7305676355290286866468) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 30238650343447) (lf 8043708244528061857822) (lf 30238650343447) (lf 30238650343447)) (node (lf 103366241058964) (lf 9372063014101892137072) (lf 103366241058964) (lf 103366241058964)) (node (lf 5436465229) (lf 6272586616372495335436) (lf 5436465229) (lf 5436465229)) (node (lf 8456732730) (lf 127556503011396) (lf 8456732730) (lf 8456732730))) (node (node (lf 34636696870927) (lf 7379508371979579588652) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091053) (lf 1157533965415399438) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 8781415869095107444750) (lf 14564384969) (lf 14564384969)) (lf 3522847))) (node (node (node (lf 900803498022609030) (lf 7527091316375616405520) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8560081976655523119240) (lf 9150548929844295155764) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 48933166948361) (lf 1157552658992398378) (lf 48933166948361) (lf 48933166948361)) (node (lf 1810593) (lf 107759924707350) (lf 1810593) (lf 1810593))) (node (node (lf 7600770206283894702214) (lf 9371783744745506291740) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 9150548940839411433544) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 882780298318888968) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991999184976) (lf 93469628776486) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 972878685320454292) (lf 7600842277067709333544) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8120639543) (lf 1157515273314795528) (lf 8120639543) (lf 8120639543)) (node (lf 14027432081) (lf 747674511876603916) (lf 14027432081) (lf 14027432081)) (node (lf 8523800671) (lf 129757942218856) (lf 8523800671) (lf 8523800671))) (node (node (lf 999903581619609742) (lf 7527172396562072010796) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819292335) (lf 141298384551958) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 8781541969884674048014) (lf 121510733373595) (lf 121510733373595)) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 9372026932528314974224) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266125508746) (lf 8855364996966898057270) (lf 102266125508746) (lf 102266125508746)) (node (lf 128107668906181) (lf 17248927854) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 93468823470106) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059469) (lf 8043537107742221467678) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959783715618958) (lf 9298276018015710412876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556295) (lf 7453250292487068925960) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 7453376409769309945894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 9371783751342576058408) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 666609719321985036) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400518164) (lf 8707754992490189996044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105585) (lf 1071967769908330570) (lf 2105585) (lf 2105585))) (node (node (lf 98967590600869) (lf 6863008546213539004462) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564833) (lf 10335035418) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 93468420816916) (lf 8389369885) (lf 8389369885)) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 7379481339386699038744) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 7896107285733515526202) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221707) (lf 1157555959406379078) (lf 120410282221707) (lf 120410282221707)) (node (lf 61579966644268) (lf 8707745992987516633114) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 29139004497941) (lf 7896026205547059920926) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686313) (lf 9371909876321398472788) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717255) (lf 8781559980984648679432) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 8707746001783609655338) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 9150566937645734903848) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124077) (lf 1157554856002420748) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215052822) (lf 8781343811501069385742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3408153)) (node (node (lf 100066833784966) (lf 9298059828740921819182) (lf 100066833784966) (lf 100066833784966)) (node (lf 5100863557) (lf 1157518573728776228) (lf 5100863557) (lf 5100863557)) (node (lf 8523604055) (lf 747682203089190934) (lf 8523604055) (lf 8523604055)) (lf 3539313))))) (node (node (node (node (node (lf 9597689991) (lf 3473785) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 8043708253324154880046) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391109) (lf 1157552658589745188) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070935) (lf 1062934181702746134) (lf 14967070935) (lf 14967070935))) (node (node (lf 918828892453707914) (lf 7527091320773662916632) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304812884139) (lf 9371846811632964010042) (lf 130304812884139) (lf 130304812884139)) (node (lf 119860459298954) (lf 1157554860163170378) (lf 119860459298954) (lf 119860459298954)) (node (lf 139104127393965) (lf 8781695098869074690074) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 7379535385880762466334) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686353) (lf 9150666042126304673878) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491847) (lf 7231763265011608305676) (lf 131406606491847) (lf 131406606491847)) (node (lf 113643749955257345633878072) (lf 8707773023381373927466) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86322065875085) (lf 9298275998224501112872) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 141296773808142) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 8707601871202370748430) (lf 5973401685) (lf 5973401685)) (lf 3375389))) (node (node (node (lf 84122371432583) (lf 7895963147455695224848) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168335497) (lf 8043618184630142189620) (lf 101716168335497) (lf 101716168335497)) (node (lf 113263121064070) (lf 1157554857747251238) (lf 113263121064070) (lf 113263121064070)) (node (lf 729169) (lf 93466273333270) (lf 729169) (lf 729169))) (node (node (lf 113809185431687) (lf 7379454319987958022172) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026184060971) (lf 9372062984415078187066) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912724082885) (lf 76974940848136) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735727) (lf 129753378816036) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838921751) (lf 9150566932148176764958) (lf 5838921751) (lf 5838921751)) (node (lf 65425170161703) (lf 141298653020193) (lf 65425170161703) (lf 65425170161703)) (node (lf 7583965261) (lf 90169349013516) (lf 7583965261) (lf 7583965261)) (node (lf 8389566557) (lf 111063962566726) (lf 8389566557) (lf 8389566557))) (node (node (lf 86441664369572614550798358) (lf 8043591158634331406380) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 1157555955648282638) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 127552879132686) (lf 14564368537) (lf 14564368537)) (lf 3391789))) (node (node (node (lf 10403029131) (lf 8043618164838932889616) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 7896044233139708969014) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485861384) (lf 13153894433) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 129750291808278) (lf 1712289) (lf 1712289))) (node (node (lf 1187857) (lf 8855419025868775440412) (lf 1187857) (lf 1187857)) (node (lf 131403384971431) (lf 9298239987019668127816) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 8781343808202534502408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107241) (lf 107763280150566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673631771) (lf 7379517376979811090472) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 891801246032773128) (lf 8120639513) (lf 8120639513)) (node (lf 1761493) (lf 8781415867995595816972) (lf 1761493) (lf 1761493)) (node (lf 140754603065566) (lf 15838642284) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 270353) (lf 8855364991469339918380) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 2105366) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253801626) (lf 1044913186795225102) (lf 999920078253801626) (lf 999920078253801626)) (lf 3539273))) (node (node (node (lf 41783321034765) (lf 6198817661073102192664) (lf 41783321034765) (lf 41783321034765)) (node (lf 33538124898341) (lf 8855401025763917086774) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560226109437932765320) (lf 1157536168062566468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957033337000) (lf 8781415875692177211418) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 7674638256168252850312) (lf 8043555122140730982430) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7583703087) (lf 9150548944137946316878) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330887) (lf 111059801817096) (lf 61029271330887) (lf 61029271330887)) (node (lf 68177774944308) (lf 8781713119864653971494) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 120407194820747) (lf 8855337967672552390696) (lf 120407194820747) (lf 120407194820747)) (node (lf 3959775259) (lf 1157515273583230988) (lf 3959775259) (lf 3959775259)) (node (lf 14295802005) (lf 693632409685639182) (lf 14295802005) (lf 14295802005)) (lf 3547567)) (node (node (lf 30239724216359) (lf 9297978763947629002798) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 891797397272313882) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 108861583835156) (lf 14832804045) (lf 14832804045)) (lf 3440993)))) (node (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 26940786647049) (lf 9371873826633658515502) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 141298250989604) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 882795691481792534) (lf 14967038159) (lf 14967038159))) (node (node (lf 43432789811215) (lf 9371846792941266337816) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 8043708259921224646714) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162635) (lf 141300801126474) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554371571884) (lf 84670315135002) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 116558702772373) (lf 9371783745845017919518) (lf 116558702772373) (lf 116558702772373)) (node (lf 11363716799950966136868) (lf 9372081014206750490710) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781650092566125297862) (lf 6272559594774731063308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058409375531192) (lf 8781713122063677227050) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 121506572181645) (lf 7527055302971760164908) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107373) (lf 1157518572252381198) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 7305658328797149446158) (lf 5973385289) (lf 5973385289)) (lf 3490077))) (node (node (node (lf 110511187370119) (lf 9297933711458680799248) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289445) (lf 9371864822732938641460) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453701) (lf 11408850977) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 15570108438) (lf 1827033) (lf 1827033))) (node (node (lf 113810124955787) (lf 8043591149838238384156) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585067) (lf 9298077857433082495048) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886871749) (lf 7231763262812585050120) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654084812974) (lf 7305793448880598712356) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 84628054252200188107210772) (lf 9372062969021915398174) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 104465954168998) (lf 1157502079175065608) (lf 104465954168998) (lf 104465954168998)) (node (lf 7583965201) (lf 6272640659568023879692) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792886373586534460) (lf 13288505414) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606218076303) (lf 9371756731943835041836) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 10805739540) (lf 4228243487) (lf 4228243487)) (node (lf 1794139) (lf 9530425358) (lf 1794139) (lf 1794139)) (lf 3424565))) (node (node (node (lf 11476787339) (lf 9371846788543219826704) (lf 11476787339) (lf 11476787339)) (node (lf 3892690987) (lf 8855337975369133785142) (lf 3892690987) (lf 3892690987)) (node (lf 110514274869385) (lf 17248600134) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 8707601877799440515098) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 9372026939125384740892) (lf 44531361882121) (lf 44531361882121)) (node (lf 131404458746023) (lf 9372081006510169096264) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 6272640657369000624136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 129753513033766) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738724379) (lf 9150404808059149271080) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 1044923633363648520) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 111060070252556) (lf 1744981) (lf 1744981)) (node (lf 1056895) (lf 966772) (lf 1056895) (lf 1056895))) (node (node (lf 1319057) (lf 9298113870836938735660) (lf 1319057) (lf 1319057)) (node (lf 499745) (lf 127554154201110) (lf 499745) (lf 499745)) (node (lf 8389369947) (lf 6125012668180596998164) (lf 8389369947) (lf 8389369947)) (lf 3539277))) (node (node (node (lf 95117487743115) (lf 8043492068447412797464) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416805) (lf 9150566945342316298294) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 141300398456900) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 127553684439066) (lf 1941613) (lf 1941613))) (node (node (lf 221207) (lf 8043564129339985739806) (lf 221207) (lf 221207)) (node (lf 3288670225) (lf 9371927887421373104206) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 9127755784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69827109511223) (lf 111062083518506) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981871590655615114) (lf 9371864816135868874792) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 104466222637226) (lf 10805673996) (lf 104466222637226) (lf 104466222637226)) (node (lf 1761367) (lf 6272586617472006963214) (lf 1761367) (lf 1761367)) (lf 3457297)) (node (node (lf 100617059377319) (lf 8855274920576303972398) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 1044923634571608090) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 130851816718356) (lf 14832738461) (lf 14832738461)) (lf 3539297)))) (node (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 9150666020136072118318) (lf 57727112224777) (lf 57727112224777)) (node (lf 5771952199) (lf 17248337958) (lf 5771952199) (lf 5771952199)) (node (lf 14966972575) (lf 1071946878649925654) (lf 14966972575) (lf 14966972575))) (node (node (lf 42882966880271) (lf 9372026936926361485336) (lf 42882966880271) (lf 42882966880271)) (node (lf 6936768500368374268044) (lf 8855419042361449857082) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 141302814392424) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 8560036937906308562980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519273109) (lf 9371846796239801221150) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103366442524836) (lf 9372063002007264231514) (lf 103366442524836) (lf 103366442524836)) (node (lf 8781650092566125265038) (lf 747674506507763724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389353531) (lf 93466408157226) (lf 8389353531) (lf 8389353531))) (node (node (lf 8117414157133615890572) (lf 9371729710346070769708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 17248141326) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 7231889366900686536718) (lf 5973286937) (lf 5973286937)) (lf 3440927))) (node (node (node (lf 110512261177481) (lf 9371729694952907980816) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160329) (lf 9298086853637220974644) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 1157533967294447658) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810649) (lf 966678) (lf 1810649) (lf 1810649))) (node (node (lf 113811198697607) (lf 7527109337371195686940) (lf 113811198697607) (lf 113811198697607)) (node (lf 91277957943850287122137102) (lf 9371873840927309676616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871693) (lf 693629111150755848) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 8707755005684329529380) (lf 1974385) (lf 1974385))) (node (node (lf 119307280490633) (lf 9150359772062875484200) (lf 119307280490633) (lf 119307280490633)) (node (lf 12752183462) (lf 141296371154952) (lf 12752183462) (lf 12752183462)) (node (lf 14027448465) (lf 8560036924712169029644) (lf 14027448465) (lf 14027448465)) (node (lf 1153060608667254972) (lf 130855440597066) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 999887088878043278) (lf 8043618180232095678508) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819325103) (lf 141297177231380) (lf 12819325103) (lf 12819325103)) (node (lf 12765570287955624935450) (lf 7453376396575170412558) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3473729))) (node (node (node (lf 13624500363) (lf 9371873810140984098832) (lf 13624500363) (lf 13624500363)) (node (lf 837765199746654346) (lf 9371864823832450269238) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147913) (lf 17248632906) (lf 128106595147913) (lf 128106595147913)) (node (lf 65978214719528) (lf 8560036932408750424090) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 82209907429036952849072136) (lf 6715371534432717832222) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8781505959783715651750) (lf 9298122895628379537484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523139599) (lf 93467615510536) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464107209818288) (lf 8707745999584586399782) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6107389979) (lf 8855274917277769089064) (lf 6107389979) (lf 6107389979)) (node (lf 12416524441) (lf 141296371925000) (lf 12416524441) (lf 12416524441)) (node (lf 64327135043605) (lf 9396191244) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105599) (lf 1044942873609175108) (lf 2105599) (lf 2105599))) (node (node (lf 3489988645) (lf 9372062976718496792620) (lf 3489988645) (lf 3489988645)) (node (lf 1564861) (lf 17247928342) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 738671710668357652) (lf 6241820701) (lf 6241820701)) (lf 3424597))) (node (node (node (lf 112711552835723) (lf 7895963151853741735960) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 9298276005921082507318) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6040436811) (lf 1044943976006484038) (lf 6040436811) (lf 6040436811)) (node (lf 68726792233005) (lf 10335731738) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3557007381) (lf 7896017198347805163550) (lf 3557007381) (lf 3557007381)) (node (lf 11879702697) (lf 9298276019115222040654) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 7453376393276635529224) (lf 131405666967751) (lf 131405666967751)) (node (lf 69277286588470) (lf 11409457194) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 1286173) (lf 9371873823335123632168) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 1157532865769537548) (lf 104466155389082) (lf 104466155389082)) (node (lf 65427317907479) (lf 7453178238191565750286) (lf 65427317907479) (lf 65427317907479)) (lf 3391763)) (node (node (lf 819750800968704134) (lf 7600959373956556062766) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1613893) (lf 141297579884570) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 882786898744475668) (lf 6376087631) (lf 6376087631)) (lf 3457393)))) (node (node (node (node (lf 21991843299337) (lf 7379409277394614468624) (lf 21991843299337) (lf 21991843299337)) (node (lf 101716168335525) (lf 9372080992216517935150) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 1157533967026012198) (lf 118210990497927) (lf 118210990497927)) (node (lf 1056863) (lf 1062940778772611094) (lf 1056863) (lf 1056863))) (node (node (lf 96216999387275) (lf 6641539521041959993372) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 9150666026733141884986) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 141303217029230) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69276749652014) (lf 107763145932836) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 47830836387863) (lf 9371873817837565493278) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163456660) (lf 9372081028500401651824) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436465225) (lf 84671790792716) (lf 5436465225) (lf 5436465225)) (node (lf 8322236474) (lf 129755526299716) (lf 8322236474) (lf 8322236474))) (node (node (lf 52228882915343) (lf 7527082324569524437036) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091037) (lf 909815644944941070) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 765690009897746446) (lf 16711885015) (lf 16711885015)) (lf 3424553))) (node (node (node (lf 900812294115631238) (lf 7896026197850478526480) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8560118005452542083208) (lf 9372026952319524274228) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 1157554858015686698) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 107760058925078) (lf 1777873) (lf 1777873))) (node (node (lf 7600842263877932630150) (lf 9371846795140289593372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 9371909869724328706120) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 6272586614173472079880) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991999184944) (lf 7231889380094826070054) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 972878685320454280) (lf 7895990182247599030312) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825639465) (lf 1157516372826439688) (lf 3825639465) (lf 3825639465)) (node (lf 16174948553) (lf 93467883945996) (lf 16174948553) (lf 16174948553)) (node (lf 8523800639) (lf 130857453863016) (lf 8523800639) (lf 8523800639))) (node (node (lf 1318945) (lf 7600977387255553949740) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 141298653020182) (lf 12819292319) (lf 12819292319)) (node (lf 14967070923) (lf 891790799464349710) (lf 14967070923) (lf 14967070923)) (lf 3408201))) (node (node (node (lf 42333143965709) (lf 9372062961325334003728) (lf 42333143965709) (lf 42333143965709)) (node (lf 102266259726474) (lf 9150512902146787754038) (lf 102266259726474) (lf 102266259726474)) (node (lf 119310502109321) (lf 950305) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803241) (lf 7231889373497756303386) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697043081) (lf 6420241643651337650206) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 9372062994310682837068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 765686711228645384) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 8707755006783841157158) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 7527172394363048755240) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124075) (lf 1157506477490077708) (lf 4094124075) (lf 4094124075)) (node (lf 14564368581) (lf 909804098328018956) (lf 14564368581) (lf 14564368581)) (lf 3416479)) (node (node (lf 11544101029) (lf 7600878309163263246382) (lf 11544101029) (lf 11544101029)) (node (lf 2105535) (lf 10805788698) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 8707628896098669903892) (lf 14832853205) (lf 14832853205)) (lf 3359067))) (node (node (node (lf 112711552966797) (lf 7600842268271616311320) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 8043681238323460374586) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416439435) (lf 141300532674630) (lf 120410416439435) (lf 120410416439435)) (node (lf 68177036410924) (lf 8781532969282489057306) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 46731190542357) (lf 8043600158137004769310) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 9371927890719907987540) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 5682236762817187397644) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393833) (lf 8781532978078582079530) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85835946946058649289785356) (lf 9298140890235679752232) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 1157555955514064908) (lf 4094124061) (lf 4094124061)) (node (lf 14564384967) (lf 6125057700878335901710) (lf 14564384967) (lf 14564384967)) (lf 3424537)) (node (node (lf 100067236438150) (lf 9371846805035894243374) (lf 100067236438150) (lf 100067236438150)) (node (lf 5637734469) (lf 17248321572) (lf 5637734469) (lf 5637734469)) (node (lf 6376054815) (lf 765696601867108374) (lf 6376054815) (lf 6376054815)) (lf 3375481))))) (node (node (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 8855364992568851546158) (lf 57727112241189) (lf 57727112241189)) (node (lf 13691846853) (lf 1157554857613033508) (lf 13691846853) (lf 13691846853)) (node (lf 14967070927) (lf 1071941381091704854) (lf 14967070927) (lf 14967070927))) (node (node (lf 918828892453732493) (lf 8855256894083166552088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130303739125901) (lf 8043699252721969889338) (lf 130303739125901) (lf 130303739125901)) (node (lf 119860593516682) (lf 1071967772794011722) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554573168844) (lf 1044919783864991770) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 117110136316053) (lf 8043618172535514284062) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 9372026971011221946454) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 7305550241306580729868) (lf 122609439662223) (lf 122609439662223)) (node (lf 140754200363224) (lf 8781559999676346351658) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 121506572230805) (lf 9372062974519473537064) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107757) (lf 1157509776159227918) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 738668412133474318) (lf 5973401673) (lf 5973401673)) (lf 3391773))) (node (node (node (lf 92918464454791) (lf 6641602564839673528336) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160359) (lf 7527172400960118521908) (lf 128105521160359) (lf 128105521160359)) (node (lf 117661167575174) (lf 1157555957258895398) (lf 117661167575174) (lf 117661167575174)) (node (lf 1056857) (lf 13153894422) (lf 1056857) (lf 1056857))) (node (node (lf 96217938927759) (lf 6641602571436743295004) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770743847) (lf 9372080998813587701818) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323595) (lf 8707493781512778776584) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507191861423) (lf 130852890460196) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447049751) (lf 9298140884738121613342) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161687) (lf 141302814277665) (lf 65425170161687) (lf 65425170161687)) (node (lf 5436448785) (lf 7305649320498383061004) (lf 5436448785) (lf 5436448785)) (node (lf 8389566525) (lf 127556637229126) (lf 8389566525) (lf 8389566525))) (node (node (lf 86441664369572614550798350) (lf 8855247897879028072492) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341883) (lf 141296774578190) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 129751902421006) (lf 16711885001) (lf 16711885001)) (lf 3506477))) (node (node (node (lf 11476770955) (lf 9297996761853464100880) (lf 11476770955) (lf 11476770955)) (node (lf 31888924573739) (lf 8043618185729653817398) (lf 31888924573739) (lf 31888924573739)) (node (lf 114912455614661) (lf 13154656324) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 6272631660065350516762) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9346855575561) (lf 9150566931048665137180) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458746027) (lf 9372026963314640552008) (lf 131404458746027) (lf 131404458746027)) (node (lf 8117504253868195217548) (lf 90169080578056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107217) (lf 108862791794726) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50029859676187) (lf 7600878305864728363048) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639157) (lf 1157533965012746248) (lf 12416639157) (lf 12416639157)) (node (lf 1794261) (lf 765688910386118668) (lf 1794261) (lf 1794261)) (node (lf 140754602934462) (lf 15838658668) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1319071) (lf 9298086849239174463532) (lf 1319071) (lf 1319071)) (node (lf 9371806279240076607646) (lf 141300532297750) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810525) (lf 747678904554274836) (lf 1810525) (lf 1810525)) (lf 3391821))) (node (node (node (lf 41784394776589) (lf 6641539518842936737816) (lf 41784394776589) (lf 41784394776589)) (node (lf 24741897609229) (lf 9150548930943806783542) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 1157552660737228868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136355079848104) (lf 107762474844186) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 7674638256168252833928) (lf 6715398556030482104350) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288703017) (lf 9371909873022863589454) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 127552476479496) (lf 61028197523471) (lf 61028197523471)) (node (lf 65978550091828) (lf 1062940779444273190) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 120409073901723) (lf 9150485872852442087464) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 1157516373094875148) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311307415701) (lf 738668406630432782) (lf 119311307415701) (lf 119311307415701)) (lf 3383707)) (node (node (lf 3087335463) (lf 9371765740242601426990) (lf 3087335463) (lf 3087335463)) (node (lf 1515697) (lf 1157533966220705818) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 111060607123476) (lf 16980353237) (lf 16980353237)) (lf 3473761)))) (node (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 8855401021365870575662) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 765703206922960934) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 891802890870751254) (lf 17114587351) (lf 17114587351))) (node (node (lf 43433863553039) (lf 9298077831044803428376) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304812884133) (lf 8855364999165921312826) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921869) (lf 1157554862176436328) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399170220) (lf 91270471270436) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 954862087519273109) (lf 7600959365160463040542) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 93091568025198314593222676) (lf 9298239996915272777818) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191291231262545068174) (lf 81373255860236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153058409375531192) (lf 1062942978467528746) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8117288054694580748428) (lf 7600842279266732589100) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 9529729038) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 7453232281387094294542) (lf 8120901717) (lf 8120901717)) (lf 3522845))) (node (node (node (lf 110512261111943) (lf 9371720687753653223440) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168319113) (lf 7822347327737772490804) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 17248370730) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 15838576662) (lf 1827025) (lf 1827025))) (node (node (lf 113811198697611) (lf 9150395794262824747036) (lf 113811198697611) (lf 113811198697611)) (node (lf 61026049810447) (lf 9371864833728054919240) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 7453124191697502322696) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436039342) (lf 8560172045895129923620) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 84628054252200188107210760) (lf 9372080983420424912926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12752191671) (lf 1157503178686709768) (lf 12752191671) (lf 12752191671)) (node (lf 14027448525) (lf 91268860657676) (lf 14027448525) (lf 14027448525)) (node (lf 140754468831452) (lf 13288521798) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 122608365592731) (lf 9371765739143089799212) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341871) (lf 1157552657516003348) (lf 8523341871) (lf 8523341871)) (node (lf 6241869899) (lf 8560172033800502018062) (lf 6241869899) (lf 6241869899)) (lf 3375425))) (node (node (node (lf 13624270987) (lf 7896125277042280857616) (lf 13624270987) (lf 13624270987)) (node (lf 102816082665643) (lf 9150485880549023481910) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035271) (lf 13556596769) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 6272640667264605274138) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82208726765350394861289480) (lf 9372062967922403770396) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 131403384938639) (lf 8855365009061525962828) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 91268592222216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057856721) (lf 130853024677926) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959676955) (lf 9371765736944066543656) (lf 3959676955) (lf 3959676955)) (node (lf 12416622761) (lf 1157552656710696968) (lf 12416622761) (lf 12416622761)) (node (lf 64327403610181) (lf 127552744914956) (lf 64327403610181) (lf 64327403610181)) (node (lf 1056893) (lf 8560181070686570725444) (lf 1056893) (lf 1056893))) (node (node (lf 1351717) (lf 9298140892434703007788) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 141302814277654) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 84672327663636) (lf 6241869853) (lf 6241869853)) (lf 3359055))) (node (node (node (lf 112709673787531) (lf 6346436649659320827928) (lf 112709673787531) (lf 112709673787531)) (node (lf 59927477723173) (lf 9298140897932261146678) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033081294923) (lf 141300398473284) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 129752707727386) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 150634838016020) (lf 8855220868584682405918) (lf 150634838016020) (lf 150634838016020)) (node (lf 7583703081) (lf 9150666037728258162766) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 9127772168) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440148023) (lf 127554758180906) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952629915) (lf 7896134297435675148328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104466222637210) (lf 9396297740) (lf 104466222637210) (lf 104466222637210)) (node (lf 65426915254343) (lf 84671925010446) (lf 65426915254343) (lf 65426915254343)) (lf 3490065)) (node (node (lf 96218610196615) (lf 9150422825756193669166) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105521) (lf 1157552657918656538) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 9933062164) (lf 16980353181) (lf 16980353181)) (lf 3375473)))) (node (node (node (node (lf 40133852274697) (lf 3473791) (lf 40133852274697) (lf 40133852274697)) (node (lf 89464347826477860678582280) (lf 9298239972726016966702) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5772001351) (lf 882796790993436705) (lf 5772001351) (lf 5772001351)) (node (lf 17114587295) (lf 90167872618518) (lf 17114587295) (lf 17114587295))) (node (node (lf 42884040622095) (lf 9372062965723380514840) (lf 42884040622095) (lf 42884040622095)) (node (lf 8707709976289488486564) (lf 9150566947541339553850) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625469003) (lf 1157555961956515948) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856700463) (lf 8707610890496253411364) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2080579607) (lf 8043699237328807100446) (lf 2080579607) (lf 2080579607)) (node (lf 103366442524820) (lf 9372081016405773746266) (lf 103366442524820) (lf 103366442524820)) (node (lf 8781650092016033906830) (lf 9395421196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523571259) (lf 108864805060676) (lf 8523571259) (lf 8523571259))) (node (node (lf 1302559) (lf 6715425585324827770924) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 882794047180668942) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 7305676343195658960910) (lf 8120901657) (lf 8120901657)) (lf 3473695))) (node (node (node (lf 110512261243017) (lf 9150395787665754980368) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 9371873829932193398836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 909820594022334506) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810641) (lf 1044942872669356054) (lf 1810641) (lf 1810641))) (node (node (lf 113811198828687) (lf 8043618171436002656284) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510375) (lf 9371900862525073948744) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 738665108095549448) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946281) (lf 1044925281423130660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007061) (lf 9297933724652820332584) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655849) (lf 725164211529007112) (lf 3825655849) (lf 3825655849)) (node (lf 14027432137) (lf 8707610877302113878028) (lf 14027432137) (lf 14027432137)) (node (lf 2089087) (lf 13556940874) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619609754) (lf 9297996777246626889772) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325087) (lf 141297177247764) (lf 12819325087) (lf 12819325087)) (node (lf 14832853195) (lf 8560181040999756775438) (lf 14832853195) (lf 14832853195)) (lf 3506497))) (node (node (node (lf 7453250302387237781643) (lf 9371900831738748370960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102266259734699) (lf 7896134305132256542774) (lf 102266259734699) (lf 102266259734699)) (node (lf 128107132035269) (lf 17248878696) (lf 128107132035269) (lf 128107132035269)) (node (lf 61579698176040) (lf 8707610884998695272474) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 82209907429036952849055752) (lf 7379454321087469649950) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8781442908838841073806) (lf 9298239989218691383372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 7231889363602151653384) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464106941382832) (lf 8781532975879558823974) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 405355854314045467) (lf 9150422822457658785832) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 16711622825) (lf 141296371941384) (lf 16711622825) (lf 16711622825)) (node (lf 12544200349672429617172) (lf 9396207628) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2105597) (lf 1062957272118689860) (lf 2105597) (lf 2105597))) (node (node (lf 3490021413) (lf 9372080991117006307372) (lf 3490021413) (lf 3490021413)) (node (lf 1564857) (lf 17247944726) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 6272640663966070390804) (lf 8389369933) (lf 8389369933)) (lf 3539285))) (node (node (node (lf 95118293082253) (lf 6641602569237720039448) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 9372062982216054931510) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410416455883) (lf 1157552660871446598) (lf 120410416455883) (lf 120410416455883)) (node (lf 68177238007884) (lf 7305793443383040573466) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 5704491029) (lf 8043591150937750011934) (lf 5704491029) (lf 5704491029)) (node (lf 11879702673) (lf 9372062995410194464846) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 8560199052099731406856) (lf 114912858267791) (lf 114912858267791)) (node (lf 65978684325942) (lf 11409473578) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 15944730714125) (lf 8855401018067335692328) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1157533965281181708) (lf 1548349) (lf 1548349)) (node (lf 65426780905495) (lf 8559982882616152113166) (lf 65426780905495) (lf 65426780905495)) (lf 3522835)) (node (node (lf 100067236446375) (lf 8855337970971087274030) (lf 100067236446375) (lf 100067236446375)) (node (lf 46734412161093) (lf 141297579900954) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 81371780251668) (lf 6376087583) (lf 6376087583)) (lf 3482023)))) (node (node (node (node (lf 39584029343753) (lf 8043492064049366286352) (lf 39584029343753) (lf 39584029343753)) (node (lf 92919941079177) (lf 7896026217641687826484) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393151111) (lf 909818394999078950) (lf 118211393151111) (lf 118211393151111)) (node (lf 761945) (lf 11408850966) (lf 761945) (lf 761945))) (node (node (lf 113809185431691) (lf 6862900449926877265948) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709976289488437388) (lf 9298239979323086733370) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 141303217045614) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61580100878382) (lf 108862657576996) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 47832447000599) (lf 8043735266125826129950) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 9372081032898448162936) (lf 1499191) (lf 1499191)) (node (lf 7583965263) (lf 7231817308207136849932) (lf 7583965263) (lf 7583965263)) (node (lf 8456454202) (lf 130855037943876) (lf 8456454202) (lf 8456454202))) (node (node (lf 34636696838159) (lf 7600869300864496861228) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 1157536164438687758) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 107761669537806) (lf 14564384921) (lf 14564384921)) (lf 3457321))) (node (node (node (lf 900812294652502150) (lf 9150404794865009737744) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8560118009301034123400) (lf 9372062981116543303732) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877828) (lf 1157555957527330858) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105561) (lf 1071967769371164694) (lf 2105561) (lf 2105561))) (node (node (lf 7600842271574581174410) (lf 8043699236229295472668) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403519221903) (lf 9150566955237920948296) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 84671522357256) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991998988336) (lf 8707628905994274553894) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7969822190145161560200) (lf 8855220874082240544808) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8120639541) (lf 1157518571849728008) (lf 8120639541) (lf 8120639541)) (node (lf 14027399313) (lf 7231889365801174908940) (lf 14027399313) (lf 14027399313)) (node (lf 8523735135) (lf 15570206824) (lf 8523735135) (lf 8523735135))) (node (node (lf 270367) (lf 8043699245025388494892) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 270358) (lf 17114325175) (lf 17114325175)) (node (lf 14967070875) (lf 8707773007988211138574) (lf 14967070875) (lf 14967070875)) (lf 3424585))) (node (node (node (lf 42334217707533) (lf 9372080975723843518480) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 9298086854736732602422) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 2105460) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 7305676349792728727578) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6493974569610265067656) (lf 6641602572536254922782) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288719405) (lf 9372081008709192351820) (lf 3288719405) (lf 3288719405)) (node (lf 61029271330891) (lf 765686711362863112) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528305913909) (lf 8781541983078813581350) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102814874558603) (lf 7600959370658021179432) (lf 102814874558603) (lf 102814874558603)) (node (lf 34638576050203) (lf 141296639590412) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368533) (lf 909804098462236684) (lf 14564368533) (lf 14564368533)) (lf 3449251)) (node (node (lf 12080971941) (lf 7896026214343152943150) (lf 12080971941) (lf 12080971941)) (node (lf 1548473) (lf 10335821850) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 8781415872393642328084) (lf 14832853197) (lf 14832853197)) (lf 3539291))) (node (node (node (lf 774704907479523466) (lf 6715425574329711493144) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915460059301) (lf 8855337977568157040698) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860593524939) (lf 141300532691014) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091597) (lf 882790197145141274) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801155093) (lf 8855256897381701435422) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 9372026969911710318676) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491851) (lf 6051171644292049518604) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528306077785) (lf 882798993238163498) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280084) (lf 9371927866530652176424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 141296640360460) (lf 8389107771) (lf 8389107771)) (node (lf 14967038151) (lf 6272631653468280750094) (lf 14967038151) (lf 14967038151)) (lf 3473689)) (node (node (lf 1384489) (lf 7600977388355065577518) (lf 1384489) (lf 1384489)) (node (lf 5637767237) (lf 1157532867380150308) (lf 5637767237) (lf 5637767237)) (node (lf 8523604047) (lf 10334978070) (lf 8523604047) (lf 8523604047)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p39387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70c02c80d70ed21dac3b6875d0ebe1d843c3877d0f6a1f9c09781a31166418e039800283471d5c3aa8a790e9618c41f883dd0bb60e24314818107a6068c0a081b712051af67ee87550eb629cc3ab8a790c8618e435e86710cde26bc52a907320ce4194267805900f601f442088b3038a0bc42ed838920be1da43ae878720c6060a839c7550eb229dc31f83eb068a41ac838cfb9111141be03a8002a0cf1d543ac8a7714c61d5c53c86db20ce2d52836c1d90cc5419e3aa875914ee298c2c7875714f21b6c3a5870510021d7c3b5875b14e61af43378a550ce226bc7ee86430c7241a482f84cf08be324a82fc05900f621040e2905e8d7b3f743aa875914ee1d6c539875714f21d2c5a88c8f08aa117c83486bd0fe61d7c400906b20ce298c36d858f0e09419e3aa875914ee3f745a8906b191e115463c842b20ce162420a506b86860d144a780371111419e7ee8b51191e115422f87550eb629cc83486bd0fe61d7c400877d16521d6453b875714f21d2c31f86390e0a1c0c36e90670ad6288c097810711111af67ee87550eb629cc3a586430c7218c436186bd0a4a147c296869114aa298442084cf01b21452834c2ef05e2253c01a8840a0cf3f743aa863f0c62323c22a8c790b0215dc53550659fba1d543ad8a730eae29e42008a550cde2d4422f8c8ea0c718fc31c906181e215aa82fc52d01ad4176178852d0d85416e1c1872ca0af22cc03e8194a0a30e242ed87050e5a413e3ff9047901620227eec75b0eae1a1c34490510cda1d543ac8a7714e629e43a5863907e20f94827894f06860bbc7ee80f120ae416c38287ff10021d743af88090fe61b0c310852d0e5a21041c4807b208d416e7ee80f10eaa1d6453b863f07e20fac2cb813b1111415e7ee80f10eae1d543ac8a7714f20fac1f286dd062e288a7eec7550eb229dc827894f06861d5c8288a790e963f7482b50598c860fc41f7807b01cd3f7636d858f0ba61c142ac8fdd0ffd415e827875b0eae1a1c24490510eaa298c82a8baf0aca0ffc63350558eb21d6c33150538dba1984649504f8eb61d5c34487550eb229dc53c83eb209d41463aa875914ee1d5c53c875b14e619344a783eb0d12413e7e58a23209b1b7462f504b8d7e022434882d8a0931d5c3aa8a790eb229dc53186db18bd1e0e3b28782a08f06544595045805e000a5dbcbb70dfa2eba821ca610c02240a820c5db0305301e61e8b7b04ce301a81fc75b0eae1a2281ec63f07e20fac09d503b80a2000a81cc3e507ba0dba81bc671193140d60258172a0671d6c3aa86aaa0630114001502f892a099c063882aa05b0fbc1ee800f001a0b4a815c04b000540a618581d6a04f1d6c3ab8686a04b1d5430986468e1f1974387502385f6076411b50218b121d4419d83a90dde407e1e987031fd61eca808c537202140767f481829feb18c43aa8ff4a0370f7431881b882bf057c0015019808a020a804c1c90bc6402280bc7ab061d40560e4838f07660fca7f6c3bb1fd929ee521812714f5404e179829aa023100423150098c0e191a7fcc5310c0e40247fc864708ee403e2d0840a8db31d6c29e86d896e32dc45ba83f2a01b10042f284c6a0171d6c36c50098bba177c205500788ee143a802c7b107a5400e35b869e9ff314c47fc8646a00317142a54fff9ffe023c04688e89fff243c04589f49ffb07f411b4ffb83b209027fcc4490a1d3fde20d80029feb1ab428a4ff3808a01fa7f8c5891fd13fbe3b287ec9fdb07b41954feb8ebe20027f4c6290f0e202c3f14fe79f8a05f27f2c80b0f493f8e0e485ed00fa064a7f0c6291fbf155c3f18fdd90161f4a3f4c7630fd218a27edc3870f4d3f66316850e9faf106c00847a78bae19d413b84a30f4e1f2e3f587ca9023204c4084fd590161eaa7e9c23f001e11a25b1c2fb072607645b28b6307e53f4617d839303b20a527e7c1cb1f7218fc1f94fcd83060c3c3c488030f593f2e0ec8fc987260c5209cc1cb027106ce0e381b29f8f10042354fc58f1a0f4c3b187b6981f303c60883f29f870ecc1b54fc1801e000a7dfc311043a077a7dec5a51f713eee0e585a902793ee60e5813c9f670e247d94fb788de127a3a0c74d0bfe1d027dac74d0e813ece3a785db07a6060c3d88fb190161e1a7d7c7530d823eb61e987f50fee1ed27d5c74f0ea619e27d4c80b0fe13e9e22584208fdf000421447cf8fde204c3e74fa58eb61d5c3aa8af90d2a2bc24abc2ab05622e324aac64307e20fbc03d80e292a31d6c3ac895712a2192c4aa4fa3854209327d0c2a904993e5e3ad87591f2d3e7e0ff820703ba30327cec75b0eb23e6e330842b08253e662158431080e31ba538c75b0eb2193c3288a709f2f193c3288b049f2b1d6c3ab8f8a9f2712bc2054f8f8eb61d5c7c74f918d321a5452d4f8f85061a227c6c44b0cc13e2e25686869f13081c0ea4f87856207aa7c2cc9f09b631fa7c1c49908e53e062b281129eff00a40724f7d81b2001402180bc9ef71bc450d4a178dde2bda4c9c75b0eae285c4c94f7997fe081c6334f7780863dd600680029ee707fc0f34a178eb61d5c3398675142d264e4c9866f13213dc619481e89edf010c7b6c00500053dae02180029ed3124c1ff4f6797a60aac5de4f658eb61d5416286ac9ec70aac1264f6198760aac6484f5f87de0fac0f682389ebb190c31f841908c1) (ReplayFast.packedGroup 6 0x68e0d180590eaa067444484a114a2190c1f883ef0026005c073884083471d543ad8a7309422944294875914ee192c3ab8a790d7a26bc338874b05d61b0c3fa87610fce1ed43f9875f0efa1fc43ae87a50f0e3f7464c86dd14460e1c0ce8889068a070c824859307d60f9413b81cf063a03c4084812d034622ca35ec755033a2224824875b14e61d6453b84a114a2192c7ee875714f2190c1f883ef07d60f9435e86dd144629ac52a866f191e410c18e8297053e0424023901700060204009801b01ca253c0059022a0871d6c3ac81d90cd5405e7ee87550eb629cc3ab8a790cde2d443ac8a77094229443258c8f0bae067444483452092164c294874b07de0f7402c90170d861aec17282ef05e21a444f3894f108208a406c82daa02f070c31f86390fe21fcc3ae875f0f8e1df425181311ebb0fd48304a6b8eaa1d6453b819d11120d140e184a114a2164c3ad8a730a5229ac7ae805900fa01ec459884105e2417c3b4876b0eda1d743af87610f0e1df43da87e7034604ba7aeca6b0eaa1d6453b875714f21af436e8a23033a22241a2875b14e61284528864b0b2614a47ee86430c720fbc1f284cf053e0fd40e781d9088a253c3e282ef04321d943d146bd8eaa1d6453b819d11120d143ad8a730942294432585930a523f743ab8a790e96190c31c8c990e0a19bc4028a550ec21f0453584450d7a0fd42674a6b8eaa067444484a114a2004c00b90591081067682487550eb629cc3ac8a770942294432585931fba1d5c53c874b07de0f945358f5d207a03c40838105144622cc1c1833f0e0a06743ff829f0eba073c80b4f5da0921d543ac8a770eae29e436e8a61144529ae82487550eb629cc3ac8a77094229443258fdd0eae29e431f83f107d60f944d78671191e326436e8a23020e0c7409f8a6384660772530c10720791af602c87550eb629cc3ac8a770942294432585930a521d2c1a2870510021d7c0ce81c30ed622cc03b884105e2035a0cec0590eaa1d6c539875914ee1284528864b0b261d5c53c874b20a20674337884100f6295226fc75b0eb21982250cfdd0eaa1d6453b875b14e61d5c53c84df14aa19bc2508a630db63262250c7550eb629cc26f8a550a4a1d5c53c866f0bae12840098fdd0eb229dc3a586430c7e18e41f883e51eba0fd435e84690c9229ac530884105e21b0c3f8875d0f8e128c02c805d116606540848a230dba3262530c7550eb629cc3ab8a7909be295433784a100263f7432183f107de039405180a513ce29843588697192d29ae32184a1002618fc35e84690c923d741fa87550eb629cc26f8a550a4a1d5c53c866f0bae1d2c1f883ef20ca016425187c70eba1fc436182f110823dac072490383b20c7235ecf5d07ea3f743aa875b14e61d5c53c84df14aa19bc59485250bae1284009875914ee1d2c1f783eb07ba112c5358c8f0c9a253c120823f03fa419402c890309461af43e3875d0ed21f8c3f886292086210404182f101a60a0482550438eaa190c1f883ef01ca02ac0539042a0cb1d5426f8a550942004c32183f107de41927aec75509be295425080130c8618fc1f883ef08c629ac7ae906581ce41dc4204f5d9eba240e3aa875b14e61d5c53c84df14aa19bc7ee83f1008a010c80d8bf11746240c0cc8bd09ebb1284009863f0c86118c0018a6b8eaa1d6c539875714f2137c52a866f0942004c7ee863107e20fbc1f583e507ba003420e81bb1f9e2f445358903023a222226fc4a100261d6c3ac86430c7e137c7ae84010cc611aa7aec7550eb629cc26f894f0942004c3ab8a790c7e0fac7ae8671135e4164420801520e13d763ab875514f21d6453b8a630db63f7464c44df89be3f747ae8c98a0af04ac5e84f5d8942004c7ee87550eb229dc3ab8a790c8618fc31c83f107de0fac36d86dd14c6288c20090110ad6042426284cf0092000c006800f01ca408c03f44df8942004c7ee87550eb229dc3ad8a730eae29e4321863f0c720fac3389073135e416442084df098a133c23584630092016403e864911661af40ce86dd14463f0481146bd8eaa1d6453b858914d61074001419d8eae1d5453c83890bb61d6c539852d05e207143ac8a770e960fc438287ff10021d743af87870ed61f940c080d30c5205040ce80892036240a26fc7550eb629cc3ab8a790ce226bc83984a100261d6453b874b0c7e18e41f883eb07ca0fd42008a630db6163c2e984df0c921c143ff875d0fa6156c078813f111203f482b44df8eae1d5453c840114c61d6453b86db0eb629cc25080130ce226bc7ee86430c7e0fbc1f583e508d208fc00781fd19261adc64e82c520de0a6a250cfdd0eaa1d6453b875b14e61d5c53c83ef07d61af4324864d129e12845a882410ce226bc0ec8a230dba2d52250c7550eb629cc3ac8a770d7a19344a786491fba1d5c53c874b20d241ac01b802f006a222442081c30b2e14b48328a550bae19bc83b805901ae1da43b5876d0ede1d743af87610ec61f1c3be87e70ff2128c250812f0c521afc1fa84df14c23d745358575193541de3aa875b14e61d5c53c866f1fba18e41f883ef07ca2dec02e805f116626bc0c9903b053541963aa875b14e61d6453b86bd0c9a253c01a8841006e2224017906b20d23f74321863920ca133c2009048a0eb064c833c053000541963aa875b14e614b43ac8a770b2e)) (q (ReplayFast.packedGroup 6 0xfd42e9874b0c8618c47ef80ad20be18a2056d027095a0f342a6840920c21d643aa875b0c8618c40568b1502ca24b43008af70a1a143c0258003016a1ab20b2c63f07d605940ae8003021a41960168fb8815b1d643aa86430c6217d42fb8af7125a143c05980ad000541863ac87550c7218c483085c5162941863ac87550c620fc41ee85f7036e24b282fc51f0a5a203457b885d0a1e027c0014fdf8ba603c47ef480d8eaa1d643ad8b1b0c8618c428f852d15ee2174052850e879b409c25683f50912174c078874b0db6163c2ad87d30faa1d743af87e3101a1cb41e6874b18fa322c23884d309b218a282bc0550005414e3ab87551606190c31f8c6907ee2b3423084630eae1d5464c8759163e2c0c36f8a4107d60f9418a823303ba1d6c3ac906ca09b04c452a8182a097011480d4f5d80da000a56ec841087a2b72557c75b0eae1d545578f5d163941260248002935f26bc00150418ca2260a81bcc6f092632325d8c64d12d52236321863f08d61d6c3ac8755112a225c5d8888ca02f00645a74fd58eae1d54321863f0c620fc41f783eb07ba3f54006800f01ca06ec7dc885f125e22647ee84df1fae107457c8b0d011a04745c24fdd8eae1d543ac8b1f0eb62c74321863f08d62b343258017169d3f563ab87550eb22c7c3ad8b1d0c8618fc23184df17622b327e6c5811f531d643ab8755163e1bbc5864f5d8ce6275a605c239005e1982557c75b0eaa2aba5d9c3ef07d60f941ee80071f9d2ec6325884118ce2b762198c7695b31d6c3ac863f0c86118c33587551596225c4c3801b10812b4e3ad87590cd61d5458d889513062b1c328801b169d2abe337867513a128b63ad87590c8618fc23186608fff1c143d5880b0ffd066e3aa875715be066c3ac8add07d60f9418a904d145929ce22f840693871d6c3ac82290cc525b60cd90270eaa1d5c56f875b15b20fbc1f2829f138619c462c4919809a3db2460c7650ee12246195819c90a700545a7430d800e000a13bc1991741066e3ac875515ba1d6c56c819b12da1934813875715be09dc1868723191d0c363ac875b0336198a13bc7590eaa2b743ad8ad9033625b432686631925066e5398059039e1d543ac8add0eae2b7c3ad8ad90e96066c55785290c9609dc4e181d920a628b213bc2eb0ce20e1c13b86c31f521e920cdca7300b2073c3aa875715be1d6c56c819b002600d442981c505e214b406b87690eba1e941868a2d03b2270c338838704ed0c363aa819b006e224401a88530eb22b743ab8adf0dba0c320cdca73204e1d543ac8add0eae2b7c3ad8ad90c7e0fc41f5819b0dba1b6c5168ad303b2270c3388b511182042448c48c18c860fc41f78087010a010c072419b94e601640e787590eaa2b743ab8adf0c8618fc1f883ef07d6066c42980e500862ec446080850bb60e240ec8a2d067e2ecc07880fb1eb92ece0e08fcc976329cc81387550eae2b7c3ad8ad900ee3f7248cc13f1762415c448419ba04e1d543ab8adf0eb62b640cd81d91fb9066e3ad875515b214b417881c514e601640e7875915ba1d5c56f874b0c7e0fc41f58a2d07060cfc1868891027e03c418787ab0f5a1d743af87690f621e2406983d303364104460419b81121d541f88185203624640cd8bf4861b1d643aa8add067e1d5c56f838314e6073c31c83f107ca165c5d980f101f623040c8804518161d743d5830c98171d643aa8add067e1d2c3ff87050c923f4c0014bb38eb21d5456e8597067e1d5c56f83830eb62b6429682f1038a29cc02c81cf0e9618c41f883dd061e1eac3ae87690ef61ec4069812d07a602240cf81bb123129ce0e790270eb21d5456e875715be1d6c56c863f0c720fc41f783eb07ca29cc324864b0c9a2abc4b68a7710a6302c0e29017053607645168383206e06544608fd5047e04fc4488f6501f62ecc35b8bb09fab0cfc00980371122165c07d8131061e3f543bd50378eb21d5456e833f0eae2b7c1c1875b15b219344b6864b155e409c078830f0f561d743bd9037002600dc44890438b2e04c281bc64907de0fac11f8c990d6e3d9464e4fd38c8618fc1f783eb005e3f4a810c00f047d405e60587550eb62b64813875715be3f7681b89c298171d543ac8add0eb62b64539864b155e19344b68a7710a6409c3ab8adf0c720fc41f286dd0db628b456981d91386253c4608109032929de32183f107de00d40734a73a04e1d643aa8add0eae2b7c3ad8ad90c720fc41f28a77145a29cc0ec8c0b1386230433881951932042436d8ad294e741545394f5d827e2242605c75514ee28b453990270eae2b7c3ad8ad90c860fc41f781d90466270c073894f10a52d0e3ad87590442198a53bc7590eaa2b743ab8adf0dba2cac1c18a730eb62b6432183f107de198c33081ff0466088421580e71852214c0f381e905e20fec8108c6d082a112c63e4a73a04e1d543ab8adf191e1c8c6494a6b8016000a52ac78710161dea528c7610fe9288e0528002935f0fbc1f2829f008e0a5a4a7c17504be19c402d808716f522ce3ad87591926302c119866a91130ca459a4841968e2d0c2188b4e8d7b1fdc3e044a1804e000a0d1c3ef07d63db411f419d8eb61d643ab87550e9618fc31c8a7914e629dc2508a510a52164c3259049033a22240e183450d7a26bc17586710d861fcc3af877d0f7e068c0988f5d0889) (q (ReplayFast.packedGroup 6 0x14005901109be2ec257ec7550eb601c444a8b2b001a002c59f8afc97cf2bfc0848a3c9763190c31f83ef07d608fc2348ad2967f1d6c3aa863f0c620fac1ee858106662c1c08f819c967316cc5884b2b8eaa1d6c31883dd07e206ec4958071112a2cac583811d15f92cae318863f0eaa1d6c038889507ba0fc40dd892b0b022c063ad87550c860fc41f7841f0012107457980e5158e216c00b808d165d2bf607887550eb21d6c58d8071112a0d142cb81c300b21d5c58e8bd5025a1b6c36e877b15fe28f43ae81090f0e21044664ab78eaa1d6c32183ef07e2039442d863f0c621484295852715e62b1c0cd850f095e118a3d8c7570eaa1d6c58e875916361b6c36e8aff020e28f2082c2af184d01c61f783eb07ca0f747e780590eb61d543ab8b1d0eb22c6c31f83f107d604ec0788071000600ac0169061004a00144c1866b101a24ac42d8343164e2f3c5d082ed033e06647d98bef030a2332038c3f107d618fc09d80f10eae1d543ad8b1d0eb22c6c31883dd008606ec49587b1119a0414039807115fe066c34789d10db619d464c47b1837e011402380590eae1d543ad8b1d0eb22c6c3a583e50bb60e2442087870eba1ec457e89d1156e260c1a182e707a60eac1d2819d1f862a8255bc7550eb600dc0188ac710b60ba455b4afd8eae1d543ad8b1d0bb606fc02c88410f0e1d743b48043008e004c1f783e507ba01b403a885b0336149c06b82e305da28644c182d3043e409c14b4ab78eb61d5429581c10ed218fc1f580d70026005c7dc889494571fac3c0491585ca1b0a45ec84d0b9a10c47b08c228b9b307461a82ab18f502b63ad87590c8618fc2e684630cc202b2446c2ab167d21366188c6b0556306a056c63f0c86173423180ad01e21d6c3ac875507e20fbc0ae8ac715962adc57e8b2719261b745158109020e22f44468345160225ac17783cd109a039c072805900863ecc00180a1014624541d689fc960317340ae863f0c86118c3aa875915962bf464986dd14561d6c3ab87df0d112bf631c85cd0c7e1d54321846302ba1d64565875b0eae0fbc1f5880d048208fc57e86870d1241643ef8291109a28ac26386dd16fe031c5d38a6b809e29aa57ec7590eaa2b2c5aa86fd16ad1736321863f0b9a11a457dc56508112b76327901695b31d6c3aa82cf0d5928e605780b50005275663b8c8309b632422e6c75b0eb21984056875b0eb21d5c3aa863f0b9a2c048088686925b1b7419f88970c3e1c1242bc4890d0d21061c481828b9b02b4324875b0eb21d5c3aa874b0c7e198c34386892022416457f88570a5a0bc436187f10fe61d743af8809100217344208afa8b9b1d543a583eb0a922bf47e585cd1472225e36e905a90831d543a583eb0b123f2c51c86dd067e1c120aecadd1082318c21b8c66815b057436d80ad204e122444b8c9318da31f4467c43107f5225e2448c6d0eb61d64330885d88560fea429c661005e198a406c75b0eaa20343259040901b1d6c3aa8bb1158d1f7e1f783eb1ff50f36326885282bb02b481385d30a9a1d6c3ac875516360f343ef88970b22233c0868111101a057402c84b500fa01e40c289d510ba0bac56c87590eaa1d2c321863107e2406c287892d15ee1804046862901a641a43f3415d901a00043ac87550e96190c31c83f107de0f94263819302822b6459580e3090e2bdc42e815d02c624b45528601011a0e9431481a702ca1f82595c7550eb21d6c58d874b0c8618c41f883dd08ee2c54595885d05e2145434886bf0fea1d843f386290bee06ec4964ad98eb61d5c1f5800500162b6481186889657190c1f883ef165520363aa87590eb62c6c32183f107de147c296880d15ee217425a8b2b814a038a467d027119e15343218639098e28fe31c83f107ca41d408648cfa04e418c2a6810c8fbf0f343ac8755015a409c2e980f10c8618e41f88a3f119e0e243ef8003165624b45f38b39098e01d40378ff30086406a5f3c0f10c8618e431883f107ba004c83581b700a6131a595c7590eaa190c31c83f107de2f9c009906b098e014c5958479009e2e1c57b80e3011a2172835c7550eb21d6c58d805900ea01bc0c189d510ba1e2c175852d01ae41a63b0876c97cf1d543ac875b16361d2c321863f0c7218c42318acb0b1a14a459c84c700b2010c80e850f0c022bda59cc7590eaa18fc32184631596014c5958be317ce10cc59c47df87de0fac1f283dd1f9e1d543ac9061125a000446786430c6200148348af70a1e11dc25a816d0fbd418631f863107e20fac1ee8fb9000a06ea3efc6430c72131c23687590eaa4184496906b15ee11dc58a81470bee05fc3c785b50eca1f7a835c3ef07d60f941ee8fcf20d31d543ac875b16360094002802d0056217456589870cd602343278ba0a0c318c41f883dd036d2cae0a087590eaa0fc423d804f162a406c0a3892c947f1d643aa86430c720fc41f28103147e1b84595800300e6131c0298192965731f463686430c7e2cac016846296571d6c3ac8755159610cc2188b55192600ac33543cd8eb21d540e081c3119e225c0818b2b0dc228fa056d0270a9a1d643aa864307e20fbc2608409079a02b40e181c5112e217401980e69fbf1e440d340ad8eaa0f343ac80ad0b0a3f7c585505f89b62bda7efc63f0c6216020b2c8130f2102b63ac8755079a1d6c58d9027095a) (ReplayFast.packedGroup 6 0x16c4e847ff8eaa1d6c32183ef07e201c4073885b0eae2c742ed81c10c72210402e896d099e100456385650f671d543ad864307de0fc403880e710b618fc1f5813f1662005c44a479f8eaa1d6c32183ef07e201c4073885b10121f4c3c38757163a0e242ed81c10eb22c6c3a586390db6163c396866d0f3e21042ad805d07ea133c4b6479f8eb61d5431f83f107d603c407e879e8f4f1d543ad864307de0fc403880e710b61d5c58e83890bb6070431f83eb03062cb407880170f3f04fc44a449f8eaa1d6c32183ef07e201c4073885b0ef61d743e387870eae2c741c485db038218e4318879f07ea10040cd805d0a4e060424f814108da171459c479f8eaa1d6c32183ef07e201c4073885b0ef61d744048757163a176c3ac8b1b0e9618e43318b5f00b601744e8896d03b2133c51e866d112d1dee3ab87550eb62c741c481c100e21d6458d86430c7e18e41f883ef0ef61e7c51e87b3112a165c1a2812f025a004c07880fd01ce2bfc42d8015002e260c56387ff039e07644e8805b0ad60ba41fa84010336149c3d347ff87d60f9418e47b38c7e0fc41f5813b0f622f523cfc7570eaa1d6c58e875916361b745ea4791828a2a823b0cbb71769186e3bf87f70f3d174e0e1904c87970fac1f28316879340c41b543ab90061df21d4c7b307a50dfe1f88043209501c603880030eae1d543ad8b1d0c7218c41f283dd008e011402483710353171455087151621033e3ad87550d59028e3ad875507de0f7404482a905a62862038c7550eb601c444a8001019e06a4006800b0146029450c8af30d620dfc5e38bbb17a63d9c26d8bcb04b201ec241437f8eaa1d6c0678071112a06a4006800b167d06a63aa87590eb62c6c32183f107de039400480070052009c406866b167e2f3a067c75b0eb20dfc067802f0cc21d6c3aa80cf000e0fbc1ee800510b6004c1bf802f158e14ac1f5823903520b4c50c80090c863fd40ad87ff117906a60e787550eb601c444a81c300b21d5c58e8243050227441c382e904e6035c3d2880b0ed1056e3ad87550c863fd435840cf86fe1d543ad885b00e2225432183ef07d6174c0678ac70a56056c26f823f02ba07bc7fa87fe82b700043ad8759001619840d140cf86fe056c3aa875b10b60f2c3ac8b1b00e222541a2859703861d5c58e874b0c720fc41f583e51fa6192440380890016033c579852103522864058892b0c020ea41e482e913a2408c51e86dd01f61c1446687fd03221d9c0a08fde87531d543ad8071112a070c02c83eb07ba034c3b083ab112106a63aa875b00e222540e1805907d60f7417180d30ec20ea444840cf900e002c044837f1fa619243aa875b00e2225442d85d302b61d6458d83450b2e070c02c8757163a1d2c31f80b3016a24ac50c83ad05c61d8406980cf0c36149c095819b035240443c88aff0ece1b6c3fe87048ec31d543ac875b16360d142cb81c30eae2c743a583eb0ed61db43af876110021ed438283d30dba0e1c51e902313a1201e3aa875b00e2225442d837f0ba618fc3218463000218c41f783eb07ba2adc3ff850f1fea12bc0f782d301060a0411b47ff86fe1d543ad885b0eb22c6c03888950b2e070c02c8757163a1d2c579879d14321ac404782e3174a2e6c06984e509b61db45cf8761095e1f9c0cd85d70c511e763ad875507de0f740f786ab05b5174e000875b0eaa1d6431883f107de0fac1ee800d001e06ec11f892b160219845838ff7023a2bcc0468b8486ff1d543ad885b000201c444a81c300b2260c00a82ed06fe2b4c2e9875f0ed6035c067852101122bcc7fb8ab68ba70bb400a87550eb21d6c58d83450b2e070c321863f0efa1e7409785d308d2192410b81e3167d174e000875b0eaa18c41f883dd1fee00345798b2f03760234495437f8eaa1d6c42d898305da01c444a80150eb22c6c1a28597038601640028009000e01041bf80d70ed61d7c3be8b3f025d0dfe3aa875b0eb2190c31f86310a4e14840cd8af30a1e12bc331846082b71d543ad885b07960004038889502b60dfc29385210a56066c5798ac71fee1ffc4c180151662001c2e947ff8eb61d540008ff70c8618fc318802f156e118c05a84af0d5a14320adc3cb0eaa1d6c038889505c60bb41748a19130627440f7815b166200242e9cb3f17550dfe3aa875b10b60f2c0008759163601c444a83450b2e01643ab8b1d0c7e18e45d88017158e056c0418bb50db62bfc200856a82b7004c1f583ef0eaa1d6c00a898306fe08dc0e78017158e3f4c324875916360d142cb8757163a1d2c0ad9023147a1b743ff830e86ff1d6c3aa863107e20f7400581ef170606ec50c808b1255056e3ab87550eb62c7431c83f107d60f941c4838306fe233451e8aa10322408c0ad800b03de24ac5c1808b14310f2e3aa87590eb62c6c0388895068a165c02c8757163a0fac1f280f10ba60f2c1c48383070e233451e89d1030a04247f180770336216c2938bb10026005c00a8ac713063f4c811840b001e28b22e9c0f10eaa1d643ad8b1b00e222541a2859700b21d5c58e874b07e22bf431085db0ba6175c4668aff03360614084807d00f228f44e8885b0dba0ba4595901b1256201c38286491762005c00a8ac71fa6260a5d8c1c30262035c3be88030ed5201e0e18801100e1d7c3b1876b0f661e0406983d3033e04b2595c63f001a)))) (q (q (ReplayFast.packedGroup 6 0x1e323cdc44d007d1e4608f8bd687970f2c46588bb02a6228a1e5c3cb121a051c54d478796f22fbc0bb8bae8ecb13f424347638802133a3afcbe106ca30ba3aec7650f35026e3ad875703361a3c557809a8af33eb4361455b80e21d643aa8aa50c9a256a1e5c14d028a24a208ac3650495026e3aa83ef07ca2dec14d809b10360184417409b80ba017c454407198be0f94038863907e21d543ad809b119a06543ab8b1d0eb22c6c36d86dd17cd028e0258f74813701c43ab87550eb62c743ac8b1b0c860fc41f783eb07ca0f7405180e71f9e216c44a809b03360174596801513062dfc36e8a3d022a06a63478aaf16f504561f783e503b2409c14f409b8eaa1d643ad8b1b07de0f741f283eb01463f3c44a83450b2e190c1f8807101ce216c2bc8757163a0e242ed809b0db61b7457f8a3d035240345638ad3002e2cb4187805b01e2240c4e8409b8c8601c42bc8639099619b43aa87590eb62c6c1f783dd07ca0fac04d80a31f9e22541a2859707e2039c42d81750eae2c743a58b5520a22dfc0958017002a192402d8bb5158e260c4e8900d0fbe0452051c7550eb6004c2ad8aff014622543ab8b1d0bb60e240d487591636165c1a2830f01f628f407883ca8e5b2fac24c8b60861f07043ae40a3835215e43ab87550eb62c741c485db038201c43ac8b1b0e96190c31f863907e20fbc1f583e502761ec408380f1147a05fc3c4878d0ebe1d8c3d6880f061e1cb40e7866d053e028a2adc5790eaa1d6c31c863107e20f742ad8141036e24ac0a385c51621156e3aa87590eb62c6c2c78757163a1b6c2bc83890bb60704038874b0c8618fc31c83f107d61dec44a813b01e205fc3c4878d0ebe1d8c3ea880f0ab61cb41fa84c70336126c5bf477b8b1e07041a280fd0ebb04c452a817e8af31d6c3aa85790eba170c588475d8b5a1d723b3c2950d111d762bc805302ea18c41f883dd090e05b40dd80b3000502b633680ac8af31d543ad863f07e20fac0d48579112a04ec3d88bf48af3026c3aa875b07ba18c41f881b7022e24aa24fc3e507de0a543ad875703361a3c5578c06835303b404dc7570eaa1d6c58e83890bb60704038875916361d2c1f783eb07ca1dec3ae87871012026c24f87a50cda225c3968a3d0db60c7457f80f10f6205fc44a81410b2e0d1409687790efa1d9c3af87d90fca1e444e882950352000c3d587b308ee150c5798b070bf218a42bc85210a3a103442d8ac7005202b23d9c49f0eae1d543ad8b1d07121dec3ae88090bb61d2c3d2866d07d6026c3ac8b1b112e28f41f2872d063a1b6c57f81c10f0e03c40bf87ab02821e444e883ef00e20a540d4800307e22c442438147125602cc80d47ab80e2190c31c8565098d06a63ab87550eb62c7431c863100aa094c0d447918eae1d543ad8b1d0bb607043bd875d0f0e0fac04d874b0eb22c6c40487a50cda225c51e83e5063a03c4420849f00e2190c1f883ef04be016c42d80e301ce00143c847a580e22d7c5e887550eb601c41f283ef01360a7c4e882711771127e04d80710eb61d541f783e50336409c14f89d1155e01845bd409b8eae1d6c24f86870eb61d543ab8b1d0eb22c6c1c4877b0eba20242ed874b093e19b439686db15fe026c3c381c10c7e18e41f283dd080215ac7c780f106da05fc55083651779127e04d877b0eba1f4c3ab87550eb62c742ed80710eb22c6c321863f0c720fc41f5849f099e0fd42008aff0db6163c2ad80f101fa04ec44a449f893e026c0cd807116be01c43ad87550c860fc41f783e500ba018442d89d101c600a414d879f809a000a04dc77b0eba20243ab87550eb62c741c485db00e21d6458d874b0c8618e4563809b15fe1b6c396866d0812133c0cd83f718d909ce33686430c720fbc1f2805100a60a6c051c4cb155e066a04dc7550eb6026c0788273014628f407d903d112909ce3ad87550eb22c6c406866b179d028e04d80f1093e073c3bd875d0f4a1d543ad81d9043e08cc4e8827301451e463c8800284e718fc31c856b080e1e440d140a38eae1d543ad8b1d071201c432183f107de038c42d805b05d22d9c1398b590486028a3c8c7570eb601c43218639009e1a24265409b893e073c3bd875d0f561e1c3ab87550eb62c741c485db038201c43ac8b1b0c860fc41f783e507ba21040bf8141061e28f43cf885b01c600143d9821f0466068c026809b06d61e4449547b38eb61d6401f880d0cd6041c5d747a7809e000a3cfc75b0eaa031402d879f13a10c3e36e833f061d1e7e0ec8a610081127e3bd875d0f0e1d5c3aa875b163a176c0e080710eb22c6c32183f107de039c42d879f15fe1ffc36e8a3d0f4e210402d89d103b2127c5638ad3020e1eca24fc0710eaa1d6c32183ef07e2039c42d8757163a176c0e0877b0eba1e1c3ff875916361b7451e87a7108201744b6879f15fe18fc24f8fc68f4f1d6c3aa879f15fe190c1f783f100e2039c42d87c70f0e1d5c58e85db0c7e18e41f580f10f4e04fc2b5889507ea10040cd805d0a4e200425147ff8eb61d543bd875d0f3e2bfc32183ef07e201c4073885b10121e1c3ab8b1d0712176c3a5863f07d61cb433687ff01e204fc44a80fb147a1e9c24f846b0802066c02e8801955e2cb40ec801513051e9e3aa875b07e20fac31f80f1027e225407d8a3d0c860fbc03880e710b62b1c56987a703b2) (ReplayFast.packedGroup 6 0x2e845a780c716f128fe3ad87590c7e26be2318acd0cc20572451cb5d1662031c5c147d3805e1d5c3aa83f10c620f7445187d3125d228e01790490eae1d5432183ef07e201ac072885f0eb618c42878af9011a2e7c5cd84db0d562e92403c5970a5a0bc40e2864b002e035c22287710f761f123e9d031037105ee1f8863907ca03c4403406b805e1d5c3aa8759163e01c41f886430c7e18e41f2801300d61924325864d159a26241778461006e00d444c885f03860d142cb852d0fa6035c5d8876f0ee21db407887eb0f761fdc3db87ed0efe04bc0bd8807112b03c43ab875507d60f9446880fd01f62c0c5208401063a0764043417b8eae1d5431883dd07e206ec49780f10e9618e41f28b59032a067c0d088d107a605ec31447d38eaa1d5c0388759163e01ac3258acd0c9a262401a885f006e2264321863f0c9211841778013005e0fc431c83e500b21f4c10f89d10d221eac078819511a2016c07d89d703b229023d5c05900e214b43ab87550eb22c7c44c8597068a070c3a581310f021fac3fc86bf103623443d5805d13ae2b7c0ec84011482044458186df1769206e1f8863907ca064c13980028fa7016403887550eae1d6458f806b0c962b343268989006a217c29680371132165c1a281c30c8618fc324846105de004c01783f10c7218c41f2806d02621df4401876b01aa202440d8003021a28fc0c9850f02b21f4c57c481b80b21d5c3aa83f10c720fbc1f2840115be017402f88d113ae064c81d829490131d5c3aa87590ec22c7a036c7570eaa0fc431c83eb07ca03c40ca831d11a203ec520406b8eae1d543ac8b1f1146202445182ef112a117c31087550eae01ac42f81c5002601b43f5876f01aa035c40d87f50fee20143c08759163e1d2c5578989006e08cc44c859702621c1407889ae9037016403887570eaa1d2c32186390d821b0c550866d1036318a557c1ff20a901b63aa875700d6217c451889508be188417780130eb22c7c038874b0f421fe4360869113a2078c11489890686085a035c8a3112a117c009802f0eae1d543ac8b1f07e2190c1f780e3006a00cc4c4889906862104035806d1eba275a036c7550eae2b7c038875b04be19cc347905280d71d543ab884115be1d6458f859700b218fc31c856b01e2000c035806d11a2275c2ec83850ba5189607e85d50ba5188600987570eaa1d6458f807107e2190c31f863907de1894310852d0a4a217c56f80e3006a00cc03d807900b2262444c89d711a20d0c1c285d301fa2aba55bcbaf063a0c2c52042ef80e21d5c3aa82ef05e2262401a885e95431d5c3aa86430c621a44273851515f129563ab87550c7e18e41fa855515412746321863107de0f7452a49af8eae1d543ac8b1f0c7e18e41f583e5063a15ac481ca410dbe2c0a451c7570eaa0fc431883dd037624bc481889909be228c5e749038eae1d5431883dd07e206ec49781bf00e22b342948013005e1d6c3ac874b112a19ac11482330062217c1788003120603543b787eb0ff224ac336905c92572e2401787570eaa000c4d789d7174609c41348b59008e2e32481c7570eaa190c31883ef07ba02340458af9143a143c02a82d2912b1d5c3aa863107ba0fc40dd892f005e190c5d08c77179e06645f7800300a624aa017c7570eaa1d6458f80710e960fc4321863f0c620f740178acd0a52192c2c989d1001206ec4978903174231dc5e788a311320094015885f13120bc4046834315f2145434886c10fea1fdc40288950e05228e3ab87550c7e18c44514aaf81e22a862b58b0294ab145416d88cc912b15dc44a49d180e21d5c3aa8759163e00bc566864b07e2190c31f83ef07d6039442f813d1132005c26f8b4e93070b6c50e492b9906143c26e8af8920700bc26f48cd8eae1d5457c8071143a1a5c4c1402f8eb61d5c3aa86430c6224ac42f890309a2106c287802f13a23fd2017c903119a1a4420d80710eaa1d5c495885f0a5a0bc40e28759163e1d2c1f8863f0c620f74009802f005a06ec4c48899125e19341a185970d821fd43fb877f114604ba4e8c92b0eb61d64321863f07de0fac1ee846908c6198c0f7823705a6274452a8f9d14c32d1c0638b7694ab00041408a3d895e020a4e8cf9d1735260e3ab875515f21d6c50e86b1011e2e92481c7570eaa2be44c189031256217c3ad83f10c7e18c41f583dd027a06ec44c892f011a2cbc5d280150d621e744c44983920601c428f87550eae24ac42f82f1038a1d6458f874b07e218c41ee8013005e06ec4c4892f0c9a023436080d512db1fe44adc7eb0edd24ae1f8864307de3dfa481c7570eaa01c431f863107de0f743488697143a0b6c5d981f3001e2264448c89114f12336321863108361452465c75b0eb20fc432183ef01ca00a4013866a91770bc429680d2915306ec0d0892e9147047444ac581161922462c08790908301bc001482f8b963eda1e6c85f06ff0f344c4412b82562f3a13bc7570eaa0dfc0228043125e09dc5f7481b8936133c56f480f80b6275a404c343068a262401b8898900f40c40c848018f2229e23ffc75b0eb2190c318850f083619823e9c08d125d1ece03887570eaa190c31f83ef07d6090423489890f632b7456647ad84d230120d4c75b0eae06a40cd47ab80e21d5c3aa867100b623423d2c44d080d1e463ab87551f521e44586478d8fd6)) (q (ReplayFast.packedGroup 6 0x5ec03587570eaa1d6c1f886430c7218c41f783e507ba1134019885f03762f3c4978199011a2fbc57c8ff704ee01440298273052a131c3478c8e833f01ac0d08013089a18840cf41a182f61d5c3aa8759163e01c41f8864307de0fac07282410799067e3ab87550eb22c7c1a2817b180a2c9c215806b00e21d2c5a7813105de11343c08c670fd61e843fc86c30d821a4424f81e3042e0fec33981d2820705ec035840d0eae1d543ac8b1f00e22b34294864b0b260dfc22187c10fee1dfc26f8b270aa603c40818899068a04c2081c7550eae067c520817b00e21d6458f8acd0c960dfc26f8553164e14a42c9806b081a110c3df88030fca1d2c1f8863107ba041c08181bb179e2c0c468892f03421754314419f86fe01c43ab87550eb22c7c566864b09be05ec5938c93180a14a42c9806b081a110c3e187eb0f6e00bc3a583f10c8618c41f783dd067e0c2400181bb179e09dc497819f01c60f4c178885e8aa7324c60287570eaa0fac1f28ab686ff1d5c3aa8acd07e2190c31f83ef07d6004c072885f002e04f444c4219974e2e8437e8ba882f70dfc3aa87570c860fbc1f8821901ca217c0e2817b01e201ac206863f0c620fac1ee813d037622644978017002a2b344c4855308322be4466808d170a046c7f68a788aa71d5c3aa8759163e165c1a283eb07ba2c3408e85fd17aa04b43bc88130fb215ec37e8fa9179e29e45a1833286ff08643ab87550eb22c7c1f8863f07d604f444c8597068a01c43aa87570c860fbc1f8821901ca217c29682f1038a05ec078802f0eb22c7c1ee812902622ec43c087eb0ff20dfc324864b0c9a3f7456689890f561a4435b8b510aa63e3c16c45538d221d543ab864307de0fc4072885f0c6223347ca851286ff01c43aa87570c860fbc1f8821901ca217c29682f100d600bc3a58b4f0d86137c2258770843305ec07881cf0eae1d543ac8b1f00e2004c1bf82ef0aa600d40198989113219341a182190386165c30d81308aa70dfc035844d0c420bbc009817b01e200bc3ab87550eb22c7c038874b07de0f7442f81c50ec219344c48037043e22643be8c29068a165c0988bb1174e1e043b887eb0ff2154c35f477d8eaa1d5c1bf8759163e01c43b0864d131200dc44c821f10be0714035844d0c420bbc009817b01e200bc3a583ef07ba1c0437f813117621e043be87eb10061fe43b580d50ee21afc34882db143a0ac41578c251f1e30423b8c0590eae1d5432186390cda206c26788d100ba2b7a3b0c7550eae217c0e2837f00d6113431082ef002605ec07881cf0eb22c7c038874b0ec21a4436087f50ff61fdc3dd877f0f4608644c4803711320d148214219868608623b0c06b06fe11545d0802f0eae1d541f8863107de0f7424f821f03f20b640dd8bcf125e066481d8bee893f32445d087570eaa0fbc1ee849f18450dfe009806b081a00bc3ab87550eb22c7c038874b07de0f7456685290c96164c22187c30fd61fe426f8ba106fe217c01e82f1043e1b0461185538d22127e158898286ff0fc432183ef01c6137c03887570eaa1d6458f8acd0c9600bc0018277179d05ee0e7806b005e1d5c3aa8759163e01c41f8864307de05ec42f80e501c6127c566864b11660dfc4208406893f1d5c3aa8759163e01c42268455006a0dfc4c4864d192505ee03587570eaa1d6458f807107e218fc31c83e502f6127c0ca88d10aa6113422a856b06fe2c0c6498bb516fe0404326805b148226240ec89d68aa71d5c3aa83e50c720fc40bd849f032a234400980710a5a0314035840d005e1d6458f874b159a00f4325859304661e1c22187c300061fac13987f920b9127e00980710a5a0bc40e2806b081a1d5c3aa8759163e016406b87710eda1eec3fb87ed0f8a1dfc24f8acd0c96164c221449f802601ac3ab87550eb22c7c038874b07e218fc31c863107ba113422a856b1606163c3b0837f174e324c636864d0aa62624314803711320d14454812e86ff1d5c3aa8759163e18fc31c856b16060fac1f2837e82f701ac3ab87550eb22c7c31f863907d60f9424f80590f622b340bd8bb51012112c2b58b0306ff1b7c18b8a4082f71d5c3aa80590f622b341f883eb0c7e04fc44c80c500d600bc3ac8b1f00e218e40bd88d101fa2c0c2b5844b112a0dfa3d8c7550eae0fc41f5863f027e22643ac8b1f00e2005c4038b5514aa2cc224fc7550eae0fc41f5863f027e22640e780710c720f940ca88a311a203f407d8b03148215ac24f805b00ba275c56f81d90802262482a87b0893f0fd43ab87550eb22c7c03883eb07ba2cb44038015159a26242008b63035101ae3aa87570c860fbc1f8806b01ca217c3ad875913a21ecc3e9849f0cc11f4e4e883ef07ba1d543ab864307e201ac072885f0c62145446682d915f200bc3ad800304a201440dc8689125e0234495449f8eb61d543ab864307de0fc403580e510be27443d98759155e198c32487d300e214b41788b1f0e9618fc31883e50d22056c7b286c103da0a543fa8a7913ae1fdc19d849f100a4044581858f1f9a1c0a557c7550eae190c1f783f100d6039442f87b30eb61d641f58aa1846e198a4e8c7550eae190c1f783f100d6039442f802f0eb618fc31883dd154211a45a189d102b60b4c35590570a1d2a863e987550eae190c1f783f100d6039442f8759163e01c4566864b09be) (q (ReplayFast.packedGroup 6 0x27c44f789ed13b61bb43498c9e92970ca45e3492f8eb61d644978a71149a1934527494598c20ca45e2492f8eb61d644a5894d0c962512495ca651292193453349038eae1d545068a0b11df1c4423a48d192e225cc325895e919b1d643aa880d130d22d639c86a08ee31d643aa877091671d6c3ac8a09140e192c4fa47718ee222cc37686eb13bd22ce3aa87590ee206743778a129153097c34448a38c9625e244cc56d082d225658c89810ca22b12448c757033a291c3888a4a90bf1c5c38a802e90832104576871315d5216e64b84db18f1210e244847290831d5c3aa8a8d15261c4454848358eae066c5458711150d20ce2498be290371a4c419808d11dd203e4c88693131d20265b3826b18491fd63aa89c90c8611b431c84cb0eb626f44e2898f0d2a20023ecc711136d09de236863907ca0fc40c982770c86132c3ad87570c620f741b885c50fea20243ec872d108622d4544894f15151cb623685b30e591f663ad87570fb120263fa864308da18e42658757048a20243898a028feb11b431c86310b8a1d5c3fa872d0b661f4a3fac46d0c7218c42e2864309961fd2404c46d06ca1cb2403cb7d04d6325a400cb7d0932325a3fac9b30e2e26fa3ecca95116e2a644a788448e5b1cb45f847d3936a1c4c4e747c18d321a5c03847b38b662fca3d8c36517e51eae613821f16a51e8e046808f11d91e860cd875b0eae2b3c34989bd0ce22b423c8c4c10d0d1e1e4fa8ab50d2a2ac23c0cfff10911df60e080fd068204c23bcc2fd01c51dc64f18f7b14211dbe34e864d0de91db6015813c88cf150418280e488cb119431e84668ecf14bc80347618a6e177c32346c18ea61b02310c1cb0375186e29f80e28bfb0b9435f45538bce1cca0cac1c90329127e1279012879b18ac31784ca86ff166c30685310c8d0c761fb852309450bbe0e0837d029a05fa139c58b023a04b210cc219106a0b9442d421985e20b8c50c41a9838a01742ec8182820707041c2805b030501b61858de480d7167c09d402f805e01ac002810280d700bc036804d000601ac7ea406d80d600bc3ad87590eae1d54321863f00da001400689ae80db01b47b5802e80db18e4321806b0352131c017804f1eda01b20d4c02f00da00143ab875507e218e41f783e515be409c14d89d703520184468902b032504ae64882ab184501b63ab87550eb60fc432183ef07ca039c42f806d02561a1c14d412b8eaa1d5c56f89d700be06a2036c64307de0fc4073806b005e1d5c3ad863f0c720f941ee84c7099e013c036800d09fa02f481982d5084a11ac5a1876680db1d543ab8643147e01ae01780890eae1d54038875b0eb21d2c1f886430c7e18e41f783eb07ca01ac324815900da010c025804d009e064c46881c10432039c42f82f10a5a09dc336905d0ff21fac3b780d51176017456f8273025604fc44c801701fa2b348088b0284e71d543ab8639005e01b402583e507e2010c0c988d10c860fbc3ac875b00d60134027821901ce217c03881c101121d2c32482770cda41743fc87eb0ede22ec02d89d700ba2b7c0ac863f04e6198c8088fd1022509de321863907de0f9414d84cb013509ce26f806a8433117c330412b805e01b40218b5d176a1d5c3aa863900960f941f8819311a2013403581590eb22c7c321863f07de0fac073813f1662217c44c8015002e017402d8989159a2b7c4eb90111fa2240a036c0030eaa1d5c1f883eb005e18fc002813d1132002c03581590c620f74195889080d701ac036812b005e190c31f84090343000c002846880d701b401787570eaa06842b28baf0006001481e806b169d0686036812b0eae1d543ac8b1f00e2190c31f864b0c9a2b344c4904508d101b6095802f01121d5c3aa8759163e01c41f886430c7e18e41f28043009601340c988d10382315c325864d159a2624234803500260bbc01b885f113214b41a2859701aa1db43fb877f026203f407d806d1606290420081d9013505ee161825c825700bc00681038eae1d541f283dd0006012c026836b0ebe2a9a035c12b113100be3ab87550eb22c7c03883ef07d601ac0bd8103005e05645d0864b0c9a2b344c4844d048105663ad87591f1900be081806b0eae1d543ac8b1f07e2190c1f78219005e217c072845509bd00be081817b164601c43a58649005e24ac02c866d117625b482e402f8eae1d540818159125e00bc5ac87711746000c0818b5902f61d5c3aa83f10c8618e41f281a103262e1c468814700ba2c5c56f847b098d06863ad87570c8618e41f783e500a2014c0cfc295098e1a3a0acc10302f600bc3ab875507e218c41f783e507ba06e4818800316b2056402888d1052a203a081c06b07e218fc1f58103033e115409e81a0842f011c00141a18eae1d5444c87550eae190c1f783f100d6040c0cf845501ca217c31883eb07ba06ec497808b011a287457c8419161a04743c88b3514f2005419981ed1311067e081817b00d61d5c3aa8759163e01c431f863907de0fac1f2819f063a154c520864d131209042268037101215ac44c80ff1605067e081817b00d61d5c3aa8759163e01c41f8863107de0fac1ee819f0c9a26241208035006e217c44c81bb125e022c0468a1d15f23d7c20c8800833f03c408187570eaa0fc431f83eb033e22640d0813c833f1d5c3aa8759163e165c0cf41a18206) (ReplayFast.packedGroup 6 0x1cc63ab87308e5f1d5c3974a57808e2a4a233c1cd08cd28b61cc8fe2938701542434901827a30d247dc6b509a21aba3dcc3d30c523fbc3dc48918652382a3d7c7af07a519a61e987bb0f71145e284800d0851144610381e885bb145c317851085af0b5c1ec82dc87e3124c1fd413d912223ec3ad87570eaa0fc4321863107de295c5368515027a2e6c63d8c7f0e7200bc4e1886b01ca31f43918c790d0e3e54260894114c2215209ec3eb07ba0cbc4488a57027a0154318864311f629b428a848307de2d0c48083e507ba28441b7825b053e12bc12e86690f3a000a334c8910eb61d64321863f0cd207ec003846290d7270c516413d87d60f74197889114ae18c432188fb14da14541f8863f07ba16040dd8a79151e243c6468bd7082e261c1f8863f07d6296408f8127138604f44354a798c62190c28a8c9f174a25044874a6d94f2295a52fc90f0f821dc252cc757033a297c3888a588f53204c3d44a5794da0f741f5832d18c2251439c819c92031d6c3ac86430c7e12b433089c308c522464808891173618c432188fb0a2a31ec63b863f18fe295c39c8f8f18022a244a080550906121c25685ad08c220340ff871f03a60d6c12f825a951331dc3ac875515ee1bf463e48919122240460e800b058607e40ff804d04b2097c47d8a571f1e074c600417b809a05ea50bc48702ce030a4f7c3eb07ba0cba4c3c5ad08e9243e50b87590eaa261a480c8fb0c8618c41f283dd14da240402a89ef15120dbc12e82c30a2a121c48786430c7e000c00384691313151c204490f8c6218fc2c0864308c21d544c4890f09ce2ea45cc8a910e7210c455e4989992a2f3c39c85771311243e31883dd07e206e4546873917522fdc5eb8c6f033210c44874a8d8eb21d540388af70c962ad24f7c8910c8618fc1f783eb184630ac39c80710d6e30947c78239101a3e54230490191f629b444886430c6214345468a79151e105c1f583dd065e315c50b8c8d08ea11c44f78489204e1adc4808c9a95270a1c12d4a91975215dc5c24a8f9282136c5cf4a8d8eb21d546118c2b18421ce426d8af70dfa30a2544c05511f6190c3188a1114f214524c4c7550c8618fc0388ae709ce2e844c486b708c23e545d14a7987d60f741978a6f8586002c0fe49518c9e254252ac0710eb61d5c52a48418eae1d544204a55951e1c4c5784891912201440f188fb0c8618c45378a110a2a068c52a8a0294df190c47d86310a1a31345368a6f192a323426d84131f3229c6244847094df1d643aa873918ae317c62a86fd20bd29b647d8c5a912340e4448805504ba0a840f1894503d5224631c86310b8a078c81c83dd07d60cb44a2889094cf01340614a5798f631fc63b8a470e7201c252ac6430c7e0682527c04d04b523ee3aa875b1eca23ec60e8c2b0d5613445228bba91f71d543ad86ab09a223ec7ce8c4c91f7313452786430eaa1d6c35586310d5a0b24287805511f6170c12783f107ba06ec0b94a4f8c861d543ad86ab0c621ab4164850f11f6170c3ad87570d121d5435682a11eca293c52a8c951f3e079a52ac3dd07d60cb43ac875714aa06743758a6d0e2229d252acc590de2287650e8c5e949f1d543ad86ab09a2105a47dc7550eb61aac3568f65054213444a28a4f07ba0fac1968945033a40e43ac875718c223ec375871314e9293e0f58417183929162bb8416936726cc40648fb87ba0fac19687590c7e18c44a28581033a29143758a48907b23ec046883c949b30d461d84311861247648e808b10a9285e3ac8755149a285c0ce4a4d8dd61bc452e4a4b8eb21d5c5648711157d291e63d86b718f124064d785770d6e2f4241fc901011a20fa489c6fd0ded212e489808d109523463ad88d1148e19443268ab0948f1d6c3ac8aef0c9e2aca520c80d0c7e18c41f583dd0b020ccc4d9c9b31145286610581e89423170c2434a0986522f4a4d9c6f1125d24ee3ad8759127628243268a0692eb01c457b864d12e925363af894c930f261c573493f8eb224fa468c75b0eb22342495c75b0eb224aa4bdc759136625424b9c3e507ba0dc24a0ca19142231ea49fc93f12e62504325893892c725ec325896292c31d6c3ab8a070ce2282a082c10505520ac461f4105820a3042451c7591146258251fc26904952876391802e9433138c2738c729297252c60e4a13907a022c47d48cd892611ca451c759119a3e5c4514a1189ba3222507c6310c7e16043ac8c7b192231ac21889af12c3233455d864d12c1280e1ee83eb065a25144978c5693f32a5c326895292ff1d643aa8071162a19344bf48919122217c3ab819d11221c4c53749f58eb61d5c0388b0f0e262a524f7c75b0eae01c43888af093c71c8c38e49db98da275e218841293a3093c34449cf8eb61d543c349bf8e721c7a4decbef190626d62d98474927f1d6c3ac893e9367193454049af993e15dc5e9499195ee282434a8aee93131d643aa80711616192c55e498794ae1bb457249838eb61d6458286ed14c923363ad88cc930313444bcc2a10d6125164a28c1492ef20343ad8759112a1c4c4a88a9d0ca229fa44ac75b0eb21d5c44a48cd92ee3e5c55c480d8eb21d54038880d119a193c565493d8eb61d6449e49738c9a193c4fc493f942a24fc32889f6927b284449e864d141d253e3e0875b0eaa2a3c34a8a92929b1d6c3ac875513d6))))) (q (q (q (ReplayFast.packedGroup 6 0x41b45a9480fa0c6203c4ca50638f821d6c3aa89c50d2a2722446c049096a120a43dc96b10f618fc3218f9508c2033c3ad87570d121a1c12f8489096a223483189cf02ba41b44098b4ea0db001c0fc506b927e1f04468488d87ca04f41f7829504be18fc3218461111a05744e783fb18d5273e3ad8755139e1f044fb869313f92236446906398d631ec4678c90911b087c0ff813d111a30ec611812b03cd223610f81ff111a1f045a7c13d049230c43f683fa92d73e5409e875b0eb21d5c321863f07de0f9433086890d0e198c23184b504660a52474c26703a521ee7ca887b0c62190c0678515009e068c001488d911a24042e68248911b104c409843103ce306a0d1c00b034521ee3188643019e14543d3863f0c86118431880cf0a2a134400580b3000a05744b5887b0826307243dca0f0c7e0fac7dc813d07de0f941ee888d18762f3c09588e903d6046c43d488d927e082c4464a0f96a632441058c2692d718fc32184610eb61d5449c896b12ca1a545074b3da0c62d3c1038b3ca0c7081410a8c228d531aa43a443cf838a1f8c3f09069075603541e78130831f063c0c98395022141862ee85c4a0bf0e6414d505d85f21b5282dc00f03f9416601b8355027d41562d0859908412e6635b867a972f2e5c5cc8646a0a71bf432a505188561992826c2f701cd412e37d86f6a08b0314033504387760cba820c62d08d12f3e5e78bcd07e540f635b86530dd61a6a7cccf99049140e63158580a0470aa47b9501d88161534374501b81ca020a80bc1b7018540461c982f307e5403610f81dca00f1bf432c4fef8dfa1b927b9cf731fdd3fee29c900a9feb113411f4fef83ba3fb612f82489fd312642498d489fcf12642498d309fc7169409d4fdf85fe1b527eec30703bd3f560ff8fd18df6199a7e7cd71086632a27e6cd9f086632aa7e5c25f04953f1e29984249f8708840fc4fb7887a0fc27d9c34f047d3eb629d87789f5315547b44fa5846611543324f9f84d62bf27ccc4710ce61a7a7cbc56d0df13dfe26d8a449ef713745224f758a9a3da27b3c45f08112afe55f84749ec30eec16c4f5f83da2b4a61ac34d0e1530be27a844f08490cd626e8ab286630cd41eb833095672acc2094c118a9a0ffa56ec49315b92fde225840695bb2aec2688adc97eb0fec566847097df0ca46b44be786ae1c2a5f1c2350e152f862cd858097ab0ca42884bd189b611c25e5c5390da92f1e29986d4978b1adc32b443b88763fa25dcc2bd176f088c0fc4bb582da07240c4864697671c2c3354bb18e16198a5d7c00f167d2eae21583f897470d143dc4b9f888e10925c3c44b08492e0e10281d296c70abc1244b6189b6105a5afc4db08212d7623886970cf52d661548b55865207aa576c4d115d92d1e15481ea8fa31f443f14b3f8896109a59cc6650cc20d5c598c59d0e152cb610581e6965708140f34b238552092258ec43708292c5e12f8b1703fe077258dc31f03fe07ea58bc4890ce6101c215865696231bf43734b0f89ba11c2586c1fd03f206ac585c349065d2c1e2688470960b14ec0724b0386260782580c2bd043607e257fc4bf08152bf6063806695cb09a45724af980ce023c2384af38a662baa576c7370d652bae181900a91f723ec33d4ae784d22ae2572c21503a52b7e16781f895bb21742124ad383fa2b3e1508248959b10ac55fc4d108492af615086b50d5d2aee24984709573074c12481ff156f0a840fc46b9871a0a6a131c6b904c619ea55ac26b093219f2559c47108562abe2448406954f01140c28170953b12642384a8f8e6e1bca526c30703ad285e26e84169423061408949838d7e24b652887e284ef090c13b49158382407245ec1c11fcd225e0298a1690371a6440d4813827a22f2405c3491fd9200e3488a8e8c4b1644312477b8baa1dea3fbc75112591fb609e8a4c8fd7014c508477d8b221df22fec7530bf91db61aa876c8fcf260c0384273838609ca18ec5d106391f963a888968b9b04f42e647bb8ea62452056c0ad005d1c3e3ac870e8e0b1d4438247038ea21c0a0c0c1c1030105fe0e0817e82fb07040be41838382060a068c1c501a1035e0e280d681a7071406946bb8ea61aea361c7530d8504c60e18130825b070c096412f838604ba35fc7530d7d1dde3dd87768f1f1eec3c747c38fd61f0a3ccc7eb0f311f463fb87d08f931fdc3e447db90061f6a3eac8030fa91efe40187be8eeb202c3ba47c790161f1a077c81301dd1f7640987dc8c531fb431447e38fce18a23f0c7e50c511ede3f186288f6b1f8431443d38f6e0f4a3b9c7b507a503be3b980ee8eeb1dd407747778eee03ba0d2c1bf0349069e0df81a681ab071406a46218c2218823b3c6070ecd154e3ab85528ef307343bc461b839a186a035c1cb00d5127e1c6849e9177071445d42ef8b9e0bba549c75320b92a462d0901095130d3c8114a6d8a6e4032530c34f1f9529663e08fa481cf073407340e1839a038206fc1cd01bd03960e680e4832307240c840e3839a038a0c7c1c9031d064e0e481928377071c0dd41b7838e06da36bc75b0dad1b563ad86d48da71d6c36946d18eb61b4209fc1cb027d04ee0e5813a8e1b1d64386470b8eb21c2a384c7590e111c1e3ac8706836b071c0da41b9838e06e23a4c7550e911d1e3aa87468e8b1d543a247358eae1cd2399c7570e65) (ReplayFast.packedGroup 6 0x151c3fb8a1305621a545dd880f910e047447f47f7833a1d5c4f2871113c11fce3fb89ea8f8f21047c787c70eae1d6c343880f07ea02b406787f310a91fde3ad87550fee27c23f9c7f30c8618fc43d821f168611aa43dc3dd07d60cb43f883e507ba0db43f5894c90ab0f941ee88411f1e0db43e387570eb61a1c40780cf07d607e4196800300a611e44a648418eae1d6c343880f096a1a241f783e520ae0a5240bc1f906591f1e3ab875b0d0e203c25a876b0d1202b43e38845102e0a0c4f78840902f205c424c9ef20b5211602784fd017a29dc21247c783f2203c3ab875b0d0e12d43b58689015a033c1f583dd065a21147c789450f8d21161f783e507ba0a5402a825d06de1fac27e8b9505623052420d05b0eb61d641f783eb04723ff422a8660902f0fbc1f583e507ba255c3c88c0e901f0fd43ad87570d121a1c3218639100741bc26347f78d2627b23f9c4250fe311e400147df8e7232523e3c19d0eb604147c884fd17291f0e00782368ed7033c62d4445809606da056c0cf015a316a156c9411f3902b6056875b10f6190c06786310a1a04f43ab83ef07ca0ab4222876b16860a5434783cf09122f444808c0104ce2dda3b5c0ad0eb61d6433082ad0cc607fc21587c30826033c056875b0eb2198c0ff82ad10f61f0c32186310a1a1daa3e1c7c109b6079c60e47ab89c6136c5cd4791855e0aac5c5476b8b9a240a222c7590eb602b4331866110f6190c06786310a1a04f43b5879104663df43d58957088a0a923d5c0ad0eb61d6433086630ed61e4432180cf0c6221ec2868f7d027a0fbc1f583e507ba303c5c582af14291e463ad87570c8618fc1f783eb08c608dc26082910d1d1dae3ad80ad0eae1e4443542ad87ca04f443d80ad055a0fbc81f829518e61d643ad86610856190c06786310a1a111461087691006104a3b4c00b1ed511163ac875b0cc60fbc1f581e31f3a08dc7be8802879f1d6c3aa880e855b04f461c87590eb6198c0ff8b431842067e15581e6815b21ec32180cf0c62143409e875b0eae0fbc1f280ad187232240cf868904be0a54156821918420e1e1558248855b31cc64186430c7e2d2c2348437139d0a9e1b2824c833f067c3ad87570f2102b606780ad192204f40cf86430c6221ec28682a700020e1c5d28941055a0f3c818844520da041449d4445819e004c09e84448bfb099c55c4445987e1d6c3ab83ef07ca1a2414a90230f550f3e3ad87570f22015a1c3c2a70002033c0568c9118f604f461f86430c6221ec28687590eae1d2c31c83e501123dac0258b7d03262fcc1c38013088a17f401a803712e61ecc3d885c5108222dc54b8a991116211426c84d30bb605dc2cb83ce8bfb30fc3ad87590c7218c44b987b30f6217144fc8a94888b21ec09e80cf187e1d6c3ac86390c6225cc3d987b10b8a2a5454b864b14f90e1e067804b0002190c318887b0a1a0fbc1ee80e7036e0302153c0cf015a324463d813d187e190c318887b0a1a19b43ad863f00060e1c00281a3001611a45a9893f1482309c50788d1101a10dc153896509a61d042fe8a51102d0e1e0678c91033e190c318887b0a1a04f45d28941055a001c08288b31fa624ea156cba5192231ec321863f07de11a45a980e5080e10dc2608849018e2df2056c0ad0f82136c152ca151201086610f906c815b0e1c321863f019e18c443d850d015a273c234813d0eb21d541528c3b043241b40828b8d000a0ab44ba4219939e1d5431883dd1fa600d401b82ad043202240dd891c84331d6c3aa821914b2004c1f283dd171a3df405e876b00960e8c1b8894e855b29643ad83e507ba1a543888a55088a2ba2152c3870c86033c318887b0a1a296431f80ad139e11a40cf87590eaa0a94836812b11de25d2152c2af054a0ab432180cf0c6221ec2868a5900260fd43368755006a00dc477807110aa1dac2968059098203540cd87690bae1f1c251476b8eb21d543a5863907ca01c457b88551126071429680d5068a165c3b5895b07560f4c098838901e2065446143878c86033c318887b0a1a02b44e7813d070e24ec7e9875714161d5450683e507ba1c4c38889eb140a11161b8816982d2000a1c3c13d070d02b643d8643019e18c4286813d085641ac26d80ad11660e1e50a8c3a815b41ac26d819f07ea190c067863110f6143409e9071187604ac1578ba1001607e4839813d18760a941568b2714b219b43ac87550e9618fc1f585290d2a1eec57b87f90ff61fc43f985930f86411c7f584450fee004c51b80ad0fbe04fc4e48893070e0d14334507387ca0f741b68a54a0e3190c067863110f6143452c906b09b610ac546c8ef151941ae2158643019e18c443d850d18ee41ac546873918fd41ae48087c1142b1d6c3ab9070932b1f043ad87590eaa28543498a1a833f18fc3218461019e18c443d850d132a273c3f6815d0eb61d5c8358f7d033e41c64548248833f18fc3218461019e18c443d850d132a273c3f68639055e067c5cb8431174141ae321887b0eb61d5c409c639098e1a1a0cfc63f0c861184067863110f614344ca8c7720d6273c3f6815d027a0abc4098b9b043e3df40cf499590f6033c6358c8918f63244218899518120fec3ad875709121254347829116f9265606789950eb61d5c45481d2833f1d6c3ab86430c720fbc1f2819e932b081c10a81ff184e)) (q (ReplayFast.packedGroup 6 0x125463449518eae1d644e98755163e02b432186390912132c4548c970d2611c2454c0ad1152230c61e49438c921adc33e84890926126420387570eb2274c6358b75115230c4461c695102522a61f783eb05023d9411c48138eb61d54124898108e90fe626886b0854b076414b41698c9602b43ac87570c8618e40b48c65098a0a9456d83f707f105a60568c8502d2192c21584090a9a0fe63718c8a854b02b464281698e46322a056c75b0eae190c31c80ad118605a421583f9054a320c40986870d120a1c12784c71286203444a89770e262542409c75b0eae1a2412f88c3054a30e456780ac854b0a94454881292af081c0f3489588561d643ab88950c9e192c4c2481382d210ac056903309bf222c21242a5815a0a8415284df12ae40cc1fc81690856230c40989d5081e136c218843718d62d4c20384c107de04f40b4842b0eb61d5c31f863107ca1a2414a821f0b02228a4abc8c312a7190c318850d15b2143a26fc13d015a0fbc1ee895305a90fe60b4842b09bd05a6056875b0eae0fbc1f283dd07f205a40ac813d0d121a1c260829516860b541698a392065255618581d492a740cc454d0270fef1344538416982d2315a347c26720510fe60b480ad07de0f744a983f9187622a481687f709a240cc16c8f6b118602b4150875b0eae190c31c84c71fda1a3a454c16907f21fdc46184d1206627523fbc16912a60fe461d88c30fee320a1fcc953015a0fbc1ee83f910d60b54819902709a212241fd8f9d18c50fe681384890eb21d6c33180ad12a60fe40f6902d0eae0fec61888a915a5254e461875b0eae190c31c903f0d0e253614384c692873e3c09e88c3015a190c31883ef07d608e41208f65058607bc2268513084905a64a181688ab725342ad43f9815a1d6c3aa83ef07ba0b5416985090d5505a60b480ad07f204f481f82511fee000c819888a8ab7156c42f897e929b1d6c3ac8757129a217c3888a9f154619344ac494d8eae27d44a6864d12fa1c4c4a9494d8eb21d5c5898713152d0fe60b48c4307f2310242bc7590eaa2c5442f8aa487f31d6c3aa83f90e7230fc35584d1118630e4409c75b0eae215c23843f98dfa02b43ad875507de0f7437a8659063e07fc1fc86ab09a2204c16985091277104c48048138eaa1d6c35588c3015a190c31882cf03f6106c28743f987de0f7416c82d5001607ea0b4c9551276230c056875b0eb21d5c3aa816907f231946468c390dfa2b2456587131502093c43d868e87f305a44aa893b0c921d643aa83f9186231bc7c786fd15961ce463586591eca3de460d43f982d2255449d894d118602b43ac87550c7218c41fc902d1886204c37e8acb149640c42e243f9927602b43ad87590eae1d541f583e51f1e255c37e8ac915961c4c540824f0d1e0c542448a290dc20fe24abc75b0eae0fec24484950d1e0a1c5c04169929a02b4121902d084a13443fb81689027230c3ad87570c86204a0b4c94d015a40b449d88c30eb21d5c3aa86390c62323437e8ac915961c4c5258a8102d217124aac94d015a255481684270a8a10224aac0ad0eb61d5c4aa80ad0eb61d5c344824f1312255a49dc8c3191624ec620896b1086409a4b5c0ad0eb61d5c4aac9d110be1d5c3aa895492af1d5c3aa8a7d15861c4c5604955950a1c44541494d827a02b43ac87570eaa0f941ee895512ae310c37e8ac915961c4c1b6894c92af255446180ad05421d6c3ac87570eaa24ec64686fd15922b2c38988a9048d255646189551276322a4aac13d18812536150875b0eb21d541f783eb07ca0f745408a8514fe1bb44bd81eb148607b46074943815a0a8450a493b815a0a843ad87570492093412f885f10861a3a48ec75b0eaa0fbc1ee82d505a6140c35548c39f2a230c4b580ad05421d6c3ab86870d12122412f8b4e91ff1bf437948c391fe1d6c3ab86890d0e12d405688b311160a841f783e507ba230c14a890309a213f416d825f13de07ec0ff81d3116a3032481c4290a92270a47fc8b318b5230e05688b311160fbc1ee8f8f05b2013c27e84290a92121a459c75b0eaa13ec355489784be074a449c32f03f5222e1f783dd001a003c16d488796fa1ce45c0487b89120fea42ac2b103cd21360048426909300240014845850e011c12c4841849a1f0423a481b806a0392407c54d0815200e4ca875b0eb21d544c847f78eb61d5c23884750912217c7e5868e8ed71bf439c86f48d2b217c12540ad8ed61fdc3ab875b0d0e02b425687c1091211c462a40ad815a203c007875b0eae1a2434386430c72200c056880f001e07e40ff87f70d2a1dac3ad87570d12097c34386430c7e18e431884b5108a2e5c1578c310506074c5ff480f8fee1a543b5875b0eae1a2434380ad019e190c31f86390c620f941ee880f109a306c14382b1098e2e5c02a84fd001a097444b836e901f1d5c3ad8687095a31543b587570eb61a1c3fb87c114e11fde05688490eb21d543fb8a1b00e21a5405683ef07d6312c0ac8c570c9a192c4a18ff513f91fde3b587c78e72318234ac76b0eb61d5c3448687015a033c321863f0c620fac1ee87c7001a0024007895503763ee41978945172a067440d87f70d2a27742898477083e152a34ac19d0c7e0fac0048fb9001a18c41ee81bb001e1d6c1588f910d2a2eec20f880f14c91fde1ee83eb065e25140ce875b0a8a) (q (ReplayFast.packedGroup 6 0x1dc463f8f9d09a21ac47c247f580160f7412183ef1001144e12183ef07ba144c00587f510030b5405a90328feb144c006875b0eaa1ab432186310a1a0f3c62d45138fea0774121800118aa02b43ad87550c8618e41f783eb0a26003c816800901ca08fc0ac87ff098a1ac41e78083174a0414400898c8feb090c3ad87590fea20842898b89001e40b400487c317f22cec33182a9180a082c49848218eb61d641f783eb0016003400281a1046e198c60247f58eb61d643ab83ef07d61fd4005800d000a068411b8663167a24dc49a897f19251fd6121875b0eb2190c31f863107de0fac1ee8513001e40b400487c31f7206ec0728663167a21bc46988211262022c08b8b848a27090c32186310a1e40cc32186310a1e06840008c55015a0fbc1ee851305b22e94648894111961fd44ddca71010526567b58a7691932a640a288c8932340c45f849898ce61f4a4c2c3ef07d60f941ee898509322dc42498985815a31a424a8b7a9303011c04145138c8618c41f783dd0a260b641e7497f8dba07524bec49508e125ee7f587e092f3300c26d8c0092eb003c0fd4971808a061404247c387de0fac00487c28f5b02b43d68c8e92bb326c1348c0c92a3015412d848506b6253e2d6871c8fb302b43ab83ef07ca0f742428053009201541b8829b0fa6217c3ec490d992a1adc33c407180e219bc017489583fe0a84836488b800a40aa42bc0530b8612123f9c71112191f0602a825a8f4302b41b28bf104d22f623a5c05504b91cae4a787f28e03012425784828d2b19cc3388a8a875f133c24242a5815a190c31c83ef07ca0a6c26587f512c20a945be82af16d10a9624c826b0f4230fa0d0c75b0eaa0ebc3558695054a25d432486430c6213442878a710086190c31f81a1080d1bfe16782188d2b0ebc152831d12ea04f481984d108e212645b480ad11862c5c47743af8d2a0c744ba8169015a190c31c86310a1a1bfc26583af12a212645bb43af827a0fbc1f280ad053619243ad86430c7e1c0426d87a10f820ebc234470187de0f94056829b0eae2df44008c3f04d61c8c4e046ff8c8618c4286869512ea0c740b486490eb61d643ab863f0dfe11a438087c10e561c8c564472b8dfa327a380c0ad0eb61d5c523872315891bfe09e80ad0eb60fbc1ee88950dfe24045238c7b1ede2e6c16c84e311151bfe00983af10ae104a1d7c497091a02b43ad87590eae1d2c1f783e50d6e136c0388aef15e21c0437f86750dba1cac4e28a31052e07644b8900316be0b841d7895d0bf62c943dc4951815a1d6c3ab8a470e462b5a44ac89518f611c42718f6f173522560098bd108e2215e26e88568d2b25d434a86490c8618fc4a8846912ea04f46208c7d054a0c743ad87570c62122424c8b7f112a143464e86b709b62bc433a895d2005225609e8c7d0d220cd45d3804301b2020c12f889492a30a944ba8aaf0d2b1a5463e47c18d6e136c55846958eb61d5423884d109b61aac64e42a592ea0c740b48649015a1d6c321863f0c72131423082a518da124c55486b712a23272152c6430c7202b4262863f0c92118409e82a5092625e461886950f8125e63ad875712f10a96056875b0eb21d5c1f783e515522ab455589770dba19344dd82a5144d25e63398675158925de3ad8757155219c4556495d815a0fbc1f282a120c60a5c14d82191efa1e42152c2a512b925d60b4897509a232340568c850eb61d543558c890d6e194c37e8c8a92eb05a42098c7292d7003c213495985020772468c649102623424a1c105174923be60388ef17f609ac5b248ef84d209c45b44841800e2102445c2af140d215e5d28f6f16a5210610f803e90270fbc1f588408f83124c124847510261f046354841884a0024810416982d201c418e88570e221c8c420888a91530034212488b88e6322a420c42b0912101c420483390662faa420c31d10ae1c8c4204859834a1d7431448578eae1d643ad8169163210ac18e86770912101c81b86fd1083322c2498c6c89bf017c42c431d815a3162175c7110e2602b43ad875511de1344420824d12f2325a0b4c1690856193c325831d111602b44ac8c3d165214a43a584df0912175c42b8c9711860bac35f87f9115231e42038c69087a10e45a887e9001216c455f48a9885602b4218894290af02b432186310d22215c42d850d1519215e34883e507ba22a447784750b5a0db442b44df815a11c43e584d1192e137c42d49598d6e19c439188959882230c64e488b912a1adc337813d12a2327c4458959184e28240f44959801e07f4213831f0ada1bda445c13d0c8618c4150888b084a144c0f382c3184d25465839032912b04f405686430c62225464b84df0a260034213856d1936200e39c86f289bf137c40148a989a2137c4ca4895815a033c7b282a103ce309218ec1690c96193c21580ad0eb21d5c3218639112a22a418e86b70ce62b6c26284090a9a1b8c64e87cb1882033c7b282a103ce30a23e5c75b0eaa11c423984d110be3e8c358431d815a326c215864b02d222544a8805911520bac3ac87570eaa2c7c29480ad0c8618e439c86bf0ff20c7456d84c5081215344ac431d8f9602b418e89598dc632624a8c0ad0eb21d5c321863909962dec4ac8ada9287101c63448a98eb21d5c3aa8b1f0c9202b44e9894312a22b6c64d8739192e22a45bd8959880e) (ReplayFast.packedGroup 6 0x3dac39641a189a21aaa0adc0af027a315432186310a1e40cc0ad81a1034624041568b8c834704f40f183ef07ba0b4c056875b0eae1e447ce8a0b0f8631e20d0cc550f5625045d2415b827a190c318850f034231544ea82a4820b012c0958002815f190c31881050a1e143456c875b0eb2056c33086630c8618c4082850f027a04ac62a80ad07de0fac1f283dd181e26547b58003053602bc025827682b704140d08953184504160d08105184607c40ad81a2854b32440568c8f18760fbc1ee8ba105b20abc41041a3815a06846478c551576319a0adc1f1034602b40d08c8f027a31543ad875707de0f940ad8297138e2714337847083e3068463b8c550eb61d544ea84dd0d620b3c5d0415b827a04ac05683ef07ca0f740f8900d04320a6c7b5815a83e3068463b812b18aa02b4321863f0c7211a4203848909963dac5878ba0834702b40d08c8f027a30ec09583ef07ba097c3d6826b16f240347b581f102b740cc16c4105834630740568c2507ba0fbc09e8c55054a0b4c5c5815b09ba041441042a5834631540568c25054a12645b3812b1ed50a960d18c1d18aa11c426d8512834740cc09e83e507de02b45a182970eb61d64330842b0cc604ac62a81a3054a216c199897904d23d7c1e74333854a02b462a885b0eb61d64330842b1686068c33181ff06650a963ad87590cc210ac5a181a3015a198c0ff82a5192e0cce60482df84d2074a152cc550eb61d64330842b034602b4152841318f10a9643583f508e211d424c848d10be093412582df14b209a47ed41a398aa04f44808c3f033b136c209412b98aa02b43ad875907de0fac1f283dd000204ac0ce81a3027a06844808c3d181e30ec005866316861ffc4658b8d03de0a5c26e815b13760a920d1c19d001e00345c5864307de0024072863107ba06ec3ad875907d60ccc61581a3083e10743308813184605a4468880d125e1bb442541a3833a003c61583eb07ba0ccc0068b8b18aa1d6c3ac81a30cc6173420d890f09c6144e8198c26834706740078c2b07d60f74199800d1716002462a875b0eaa0fbc11f87ff121e1e7427186b1184d067662a80ad0eb61d643aa86430c72068c33186610a2600340ac841b083a232c3ce84c50d6206745d48c9b193e40dc15884e313fd06761f583dd03c60ccc3ad87550d6218c40dd890f0ee2297c5e98ba50652067450945138eb61d640d1866303fe04ac09e8bbd1ee2310a0d1c12b034604f40d08c3a8347078c62a86430c7e18c41f783eb07ba00240068fb90376039411f81a30856106c20e83330a2619345c28b2f1752082c19488d512920474438464d87d60f740f183330c9a24ac3f3820b11122d5a3f3c8d912de0234412464d87d60f740f183330c7e3ee432687e7166a2f5c10586ef0cb11f9e1948127023e2d5c10588648c9b1d6c3ac819d14b6251c3268a5c833b06743ac84e3107e1bac8198c9e8a270fac1ee81e3066618c40dd875907de0f945d08bcf192a243c194819d107a1bac41f41a387de0fac0f18009047e00341ee83330346251449741a383c60fbc1f583e507ba2e845e78c95065207ac0f48f870542033c507412b8eb61d541f783eb07ba090c289812b205a002400681a30f221ac43ff841f1fae08fc19985cd05522e844d98ba88b9b308c4d98c2a83473fb40d1412b8a26090c1f783dd0fce2004289875b0eaa1ab44048c5503421fd43ad87590c8618c4286882102563e6c2e648218eb61d5c3e18a0a9013068462a875b0eb21d5426886b113aa198c0ff8809183a17340f3480989b6316a3fac0ad0eb61d546478c791f3a1344358885a8fcf144c0d1825f04860fbc1ee82d302b61e4412447c388e219bc503451384860f941f780ad03460a5c62a86430c7e003c003800b1686068463b84691742323c26e84710912124c2038c6683e3068463b8c5517421374321863f08d218c4287815b1922273c538840702b9068e05686430c62144c0d187c3001e068428781f103ba2d0c0f78ba1191e056c4a08c91055e25820f8c7c3001e06840d185130eb61d6431f86310f5a198c0f881ef0b02056c32186310a1e202452f8a788f87068c28982430eb61d643aa83ef07d60f7416987c30ada1f9c3fa86630f5a068419988090ee226cc3c8841b0d612026056895c8feb1d6c3ac83ef07d6302c11b47e78f8615b412181a307de0f741698513000202b43ad87550c8618e41f581dd0fce0024072823f066605643ff84c50d62020c3c8877110dd1f0e3fa81a30a261d6c3ac87c30342208442987ac8f87090c1f783dd05a61d6c3aa80090f86208440487910d62107c7eb88a2901324fc20e893c8f23090c3c889428feb090c0d183ef07ba0b4c289800118aa02b43ad87590eaa190c31c83eb03ba1f9c00480e5047e19840ac87ff083a13143588083130a201c40482ab14011f9e0ee824303460fbc1ee82d318aa02b40d0815b0fce08cc5d08c8f18ee04ac4c98b0e8fcf00440d1c51300021d6c3ac863f0c62002c0068005034220840ee81ff03461fd4330842b0b02234c20a83eb07ba0ccc3f380ad0eae31e44a5867114d1234e615894503d120863ad875907de0fac55087ac8feb0fac1ee800b0ada0ccc006800118aa190c31881dd03461fd441088d30a1a17344d782ab14be30aa469c7f5019d21be0568c9b04d62e02410c75b0eaa)))) (q (q (ReplayFast.packedGroup 6 0x18441de84448c8f0efc3a34643895a120a31fc39b0d0a1cd231cc5ab06b204fa318c30501cd173610586588ab716ac09d45138b561c321f9c2c510890fbe260840687d7011c12c83b504b50f9636283dd07861aaa1eec6c50d5d0f3e042808105fa03920c6c635031a0f262b1837f822604341a88fb886eb130c1b9c6c50d1500be0179010866700bc5da431d805e1d8218dc02f06fd0c660178ff8855b00bc804427d805e4052123c02f0c8d07c601783f282bb0d946e7413d86e60f541ba40ad86360f7c18c40718dae1b4417c805f84fa0962017c13d015a310c02f81f1116602b44809033027a0c74038885f09a21d643ab8c410ebe1c8c2e1802f16261bac20b40ad848e04f41f283ef015a017c3ad875503e21ab448e815d16860a5c81985030eb2198433182ad116621ac03887a111de014c51e42478eb61d540f88acf0d59057618e805f027a1d6c3aa81f10d5a2474150903309a222cc62b8c4d0826092421b825f04d22d048068bfc80e30574038813d0eb61d5c1f283dd06da2a7c3918247188101c63ad875900e21984215875503e21ab4150824d00be07c481984d1116624ea038c07100be07c481984d1116604f4056824718762fec480841308561fb43278407095e23bc0e942478eb61d540f88fa30d5905763ad875503e21ab4150813d015a0572038c13d0eb61d540f886ad054202b4038815d849a30f2038c05f027a1d6c3aa81f10d5a24745a188b30c8618fc038825f0ce219cc1238461079225dc806815c848f017c09e875b0eaa07c4356891d168640cc45986430c7e077480681ef08d21fc4203407180e204f402f80ad0eae0fbc1f283dd06660f3c12385ad0fb212bc14d836d136d0f3e02f83c9129e1f621e4c63f0c86017c09e875b0eaa07c4356891d168622cc23080ad0eae18e41f283dd099e0f240ae836d15050f26003900d043e01ec01e433380e2017c09e875b0eaa07c4356891d16861c44391824700be07c4459903309a231f44ed8c92848f017c123840b0a8e1f62123c05f03e240cc28188b3027a02b43ab83ef07ca0f743b384af05360db43e9407180be04f43ad875503e21ab448e8b43015a0fbc1f283dd005e01c43388247095e0a6c1b689b8848f18fc321805f03e222cc230875b0eaa1ab4150813d07ca0f741b68a85048e1fb2196c48909a2120a0f8c1f10f8e316a0f8c0ad143a316209ec13d00be07c427e800d120507c6196813d03e2017c02a875b0eb20fbc1f583e507ba0b6c12e836f0fd6000c7fb80090cc208fc501432d80be01547e0813c85d7232449342ad8c860fbc40d42a5828e22e213bc4d1116907c6459805e834722fc48b8145150d066e44d88e5029a23820b4c0e902fd05660c0812b91760416834878a815f07fc32c409b8cb22c6c37b405f815a316404d86430c7202b4057805f02b213140388739020901c6038819a820b02bc02f81590eb61d64330842b206e0fec637409b8eb21d6c02f866307de1984057845507d6026c11b831d03fe05640958c6b17fe3d9416f8c3081370c74057805f02b21d6c3ac8661085631545a1810502d2026c02f8c550eb61d64330842b07e1026e3ac875b00be198c0ff8661015e05643ab875518da306c391802f03ce0a840f486b10de21bb404d416980be02bc0ac8c6f0257315402f875b0eb2198421583f1063904161f88c6a819f2944402405f815a316462f805f020a05a439180cf18861bf432c8fef03fe0c1c0ef80ad0eb21d5c1f783e5052e2fec0e889d2819f1c8c01780af020a3154095864307de033c62d86b70e72243412f86770912126481b87a5110e3dac0728980819f05a40578c550eb61d541f583dd1eca033c15086ab09a20cb40d18c2b08e2079c244903704161e945ab41a3805e1d643ab86fd14ea2b24378809b88322c2202fc10518aa068c12185ad10be16cc0b4812b04ee092c02f81f10ab607fc32b809b0ce62f143e58c5a813702b44c8405f834602b43218639099602bc3d282a507de039c12183e5053623bc0f0840b00be026c084819480bf090c1f280ad0c8618e4265885f07ba1c441b680ad0eb61d5c4238a9f00be1a545bd42a584860f9442f85ad07ba0db441a42778346315412180ad0eb61d5c321863907de0f942628277130a0a6c0cd871113822b5c23886930f96201a13bc6430c7202b42628243034616b442f8c550b6604ac0f88835206220cc5f841f1825609da0d1cc55015e04ac0d1847509a2152421441a398aa11cc082812b048631540f8898504ee27d481882ad03461adc2498673118631aa0d1cc55015a0a940d142ad815a1d540388a9b054b0d945f841f184860f941ee836d07de190c05781f109121e9415280e704860f94056829b0eae18e44fa840b0aca065404d898906390a960f8824302561d5c13b89f520621d7c54c866f063909de1f283dd079107c62398c5483470bac38e41a189a211d20adc24b0cea1c72082c10509a202b4647875b0eaa324c391802f0fbe1aac6484105815a323c62a812b08e226f424c903116f102be05781e3027a1d6c3aa83ef07ba041416a81a103450416318815b020a04f44b9864303e21a44286875f0e5507c631c863102b604142e2813d12e61d6c62a80ad0eae1d540d184d10d621ecc64b8c3f0f6227d454c866f08e5068e62a815b020a04ac056847108ea) (q (ReplayFast.packedGroup 6 0x294483481cd038e2a340a2881f054a19b431981c907b6034c02d805d0336068c342868305d6231455087f30d221d2213ac1cd038e2a340a18145103e0df4152866d0392149c29681a3118a19fc34182eb0336016c13a4143951a071c0a189068af30bc42968578924714b44968a92918b071c0e488c5028a248a463ca8d118e2a5a175ca8d038e07241754aad8506095a456c1451159231e0e381c9118d2aae024848481371bf404d4aa984ce075a552c6c50d592a8e281848695430bc435f498385e214b44c14a9f8b2e2e8a54dc7390df12a5602484b509092a360e381c902de2f724f7c11b13dd0a960e381c902de0a945ee43a986820ea2545c4e308e124a61a28597203d1fce3f987150e2624a23f9c7f3120d256e078817e914328ac4ad859511412a1e32083e90e1505de1a082ed002a0f4c1d4895b02ed24963208c349143005c295813102ef05dc06b43a9802a0bb41d48130829f053c45042a58c660f6c3a382a4918f231c0a2892490db05142ed892690c3071c0e481cb10da0514430497b8ea20d142cb897b0e051c4632e900a854b071c0e483cb0c760f8c39a8711054a071c48381c9028622da388c1c703921c5c38982ea854b071c0e48711054a242a542c9bd048d2a0e179829e8bc7178c34a4a8188621052031c1c1038a018a53ec351020e169409f4a79858607e253bc2af0d3d299630881b694bf161c2fc862894bb01f44594a5b85fa039a52cc4ad09092956164825c9497109c2988428948f0e6c17982949487121429784869483129c42b4a3d8c42167c1eb813a9473177c2654a378522030426087718d161dc43464a318aca102a426c44d109928a62a68112944f185c3a34a1d8bbe102429b890e943712bc2404a1588ee11f448047d9876607843ec81de942711242044a0f8aba1022506c6430c0e1212505c44b0cc928261108664940b191431d84c51409281e13881d2940b07340e4808094070a8445a4a01858a1aba4ffc42b03fe199a4fcc1cd038e003427e80ba8473002432081cd0c8a072c2308239008127d618586e893e31c8c33e49ef82fe06940b2878484730fa41f68241000e08e21d4c3ab07510ec630183b1034d27b612f81d693d70e8c1e940ff87fa03fc0ea49e581fa0ff24f0c43d08622d124eec34b03f5250e29a894293b70d3c1a381fa93ab10f41fe40c18522078205fc0bf000203024e8c16b0bc606524e7c4550012109214ec6630cca169c1a9870a85330a641f0829c93930d1c0ef49c785e214b436049c586920bd40f6823e9383185c0dd49bd8b42166421349bb801e1714303857f085126e6147828b03e10a26144828d03e126de02784fd090526ce20c890d080e179420449af90b63f1c36b49958db23f1c805499380162b7a4c8c4951a79263628184829313001c10f900d04322c040ef82cd108200ba4c2c5351303181c28a4979896a0a440414977843e001c7e181df201a25ce0fd83bb068e00ba420c00710820d440ef48418072186c420495392a625be4b784e309ce3c924b7cf3509ba3caa4a5c27912952586127882492bb096c12e827f04f2256616081f092a736a46d084db1b45253e110835303bd252e13f8221049e07dc1d981df068e07c24a2c2811289251e299875b04b209e4141900a928b096412d83eb117d250e17b80ab01c525061408283099d24fe31584ce927b18243a3493b87860ee43a5493787760ecc3a546a987861aa2464c055113607840ee825b071623223eec39104b516d63da87dd0b6924d630986469263184c497c3b90e8d24ae02a89010999247635586b305f2402a487c605048e166c2cc8408921b0c6c30684090b32091a480c40b090a101c2d086070bba14c412348ef884a10a4400c6051001239624a83fa91c30a0c34648d38012333a45fc28112b221bc45f81e091a3014412d48cb85420962461c00104b609640ee81e111360e2c46148bf871622fa464c7c104b2230e1da88bf85ea07c2459c5ed0329228e2f48194913707841a781dc911308bc0ef4887887a0fea437c28112b20d3c0f0486b801e109242fc0c70041216e29e86d690a7087c41a484b80160b3c0fe484799ce20fe79384331e3520f62f28246906b0774419c39303bd209611081dc9043003c214475984fe0f841ea825704b601340f081dd05b60e5c1108758899b015424144c9899a18dc264481b88660fea354c6130d511f9e02682c300161f9c0bd481384ba0e3412c480d856e0c0c17f880983f2000412c4807858a0962402c22920d920062cd831c8fff138c23a47df801e07e43ef825c8feb0a1c4c047f18956112412347ed80aa003c3a587e783f21f7e12c83b30fb30d243d947d3877a18440dd47c7808e0a7a3e1c2c50f8e1f0c3e5c3b703751f0e16287c70e5a09741de87c28f8f185430b86b28f8701440dc47b385f60e340f847b18aaa0ff23d6c2210ccd1eae0e681cb000e087c01c47a1839a071c16180b88f3b12241ff479186da05aa3b8c3970cfe154c20547618d121a2c1cb875f8bd61cca286c75b0a661b5c28682dd060a185405c475b8a661a9c17c86d68eb31a343abc6890eab14e436b472d858a097400081fc8e5718440da46ef8d5a1acc57981f882cf0edc3058167036d1b4620a86ef03d11a561cc819084eb176c7d88fe503020d9413a46718c1e191a326c0c1017a) (ReplayFast.packedGroup 6 0x2f4e12f868a979f2e247df81f0977b125469b4bbb8506201a5dac28706e92ea62f08686974f047c0114ba591ee0c5a5d1c2af04992e8624a8472973707fc0a74b978ec207825cac49b07f52e361b28fa0940713445014925884a24942144b8b85562d525c4c27f16052dfe3d58b7e936f0b143ef49258d8213f449289b6970b0a840f34b8185563dca2ddc4a9048e16ec2404b7f90a6086410f900d03f6077c17983bb13b607c24b9cfc30442077c4b981dc96fb276c0174b7b8a120b3c3574b7985861f7a5bbc42b10f52dd6158809896e30e2c18b44c3865237c225dc4bb09852da6134824896cf09a45c147d78f1e1f5a283c50709ee091a5b2c3d9052d2d7e282842892af081c4ab4b279b761adc6db4a8d951a2622326c5170a120b3c425899316ae2c9c3264b578a2e1424167884b1326193401a842496a73f140d44b51890e2d442414a6782ce299a5a8c47710d620044104b4f8c5a06ea5a5c22913252d163d482b4968709ac1254a278aaa289a44cc4d111312d0610388e8967b09c48144b3b8936233a4bbc555061625da59ac413065a233a4abc1d31196255a597c1fd069207e2594c7470ddd2c9e180824183f207f41a48240964b3a8c1058e8e92f708544bd403b90ba00ea590c45d08092c7e21987b0963710cc2094b19878206da00fc0c5003d19ce21881d3119e19cc32b4b15858a07f2261c4c3048d2c4e2b68820961310ac268886a951b003c4e7822920da07ec3188a8c960b10ac2b6896a95ef034c32b4af3840e08146584af1830a0432577c07f160a0212574c393052d2b7e18a83950219297625a8a5d11192b6e1a8859f1f712b660e481cd00fd297e2188a5e91ef0e541c988f707c20e541c980e500fd2b5e1c9838b0f812b2e12f89f091270744372422387b20f9c1118892944b13141e748f7810a14ec03f44b3876607c2254c4a9096523ce2198414915b07f458581f88d2b1a5404148ab87aa0f841ef832f048207ea44ec8ab115a22740a688f6915b054c45648ab915628940a388f2959310cc1f84ac589262f42561c5b308e52b06315862d0ad5287e31b863d0ad523c600381fa90ff287c478811d10fd2afe30581b491eb35d46bd84db1ae5220e003903090cf219c47a811b1105219e093811f10cd2ae64f2856a95630f040dd4aaf89ea1b1c3574a9f839607240854a8d88322a3454f4aa185ee0392515ca2b1b552a7e20c866b0a661a9c36a4a978afa11444b54a939ad203b46b74a8d85f219aa543c5e10e5d29e60b585c494cb0b144094a5f886632c252ec60707e61fd429a851494ab10ac4b54a2b8616358a513c1d507fa19443734a1b858a07e2477c4fb090e23bc2414a0d86ca3d8a4fcc20503d127962ee85e509091db627a8c2f089e1b2c4e7876d1f720d6433549c9809213c4254848293830a8442248cb84be232a4c4c00908aa109a4c1c207086225ee0ea89798dbe19624bbc3ff0dd219d40eb4959881e11d2496c43107f924a66d184931b4d249e15086b2896712cc12349259002121a491cfb91f7624862cf8420923f042c7de8112923709ec15c82588387070c54f49178ea6248a2bcc1c50af124460e28982920f070c49443a9838a0ea2480c3b3065d0cce022833291fb070c4bd48ed8a3a297a420c21f1081236e3d58988917f0ed445f47f1888e1fc23efc7df20b5231e480848284eb14bc13a40d385e2034a0a5c2e5029523161a489c8916f12b450648a1858207e23f6c7ed20b520be28d882e82ef0d5c0bb41438b2e050a11ec00b14f108ee11e83e70475227e22d8a0e90db0a0c46148618092286a40fc04912f10d2e1a5813a8fcf1f9c42547a1809a1e823f9c26b04911e8e16286b28edb072c3b6479b80121e6a3b9c3bd14c91c3e1cc8a5c8da3013452a46c1809e27e235fc3c5144d1a061e289c08c7f1eac4bb451386b2144a318c59d1869156e2a0863089d30d642ad44a3877224f21e5c5eb0c7d0df62d4905886c710c419cc6d10cb10bae0fd81fd043a086c4ac42e980aa1212152c6c50cc509d6298840681a714b4069896d154106f62bb84148347164c325870283371784399417985e60b4a0bbc5a30e1d05561c88732829f0a440ee414b8d2e1b020a1c3450e05040e546810302aa040c546814b151a040c0e381c902a2227a081c1c9020622dc54681c7029d040e546814302ee05e41b1810282f307340e38a8d0286051440f82a503921d4c3a788c5124e19fc3408917010e01745904177839a071c5468143028a207c31983db05c60bc447688c502ee1a943a44177839a071c5468143028a207c17888c5054a0724174819b0d021fcc1754103951a050c43081030b2e2a1c4634103838e2a340a1814510c2040c19c834511fa24944634103839a071c5468143028a207c1be8861054a19b432081bd039219143b9900507a61f245288fb114562284488827502ee241c08187b910da17640bc85d5034604c448f867f00261004462846b0c9215e2081ca8d028605140e388db1222073440f82a50cda19141f6861907961afc462865f0dae040c17587f30d461a943d1891a820707340e38a8d0286051440f8861054a19b40e486810cfe066c48b805b0206279425143cb8112071c5468143028a18cc0e4864507b61a44274891b0a2a106449085fb0e920f2a483c1bd02860df480282750ee6))) (q (ReplayFast.packedGroup 6 0x40c3008c508207040c4758051022e07340e4808116d9045e1f483db065e311c24a8bc1038e072c0e188f9022e22120e1cbc1038e072c090811910d1040e1f183db06da311c47581030b5a18040e18c5117422db2319c1cd039218ca300c1c703921802319c08100762b62300c5c300a605b22edc42b0811173614181dc8af30ac445a447b840a075223bc2690cf9070e02281c288d707240e5856502190fb62568406875b082c5e24371889610221b5c49904d627c2199c4e305ab0abc45a4295844207da129c6fd0b9908e60748bac8387071c0e483e307b61e420bcc6330c76171411c407589ce105a01dc03b00ea11dc0bc87eb17b905e60768bc0807700ec1fa86450c76253426240758076040c1298103038e07240b683e307b60dba01dc0750c7619141fa803b08f6131a03ac81d07da0f8c01d82950c7619141fa84c7106205e4000800b001e0eb4243837107ea1904322846b07d20f8c03a831703be07bc0e18b9080eb07240e5807482f320c401d863b0c8a0fd426383e3103a00040e381c907b605e41b582d506662f3407687eb17d90cce1058c1285ab2ccc07687eb166d070e0e681c7066505e61f183ed00760a6c1f48831103a18ec32283f5098e1a1434186410e1a19b40bc83e907da08fc1fa86410c8a11ac0e681c703920f6c0e586c106e2259443988d7114a25a44b388230386165c2ed82d5016a1a444af8601122105e61f183ed00760a6c14a83e91062207411f81df0c7619141fa84c70d0a1a0c320870d08d6000433683db02f2070c2bc848706e20fd4320864508d60fa40e483e303960c5c0868543084115e600083ad838e07241f183db06d711dc081816d06d5070e0e681c70392072c4b2887311ae22944b48967104624e43a982f1068a176c1c4852d075a070c2bc85f70c02258c23b895e906300ec31d864507ea131c1f183ed05361a0c40e8001052a19044f081d9153e28142318ff70fd620c2502c64107d21c2c33049e1853a077a40ec03b0c7619141fa84c707c6122440e81c703920f6c23d800106da05ac41848eb978203b45ee447b87c60f6c001906708f60dac081487d8552079a40ec1cd0392072c54f810d14c215345d5804080eb151c086403b807601d440e823905220fd450285c310632eb40758bdc903b07240e5810d0a8e08e23c0c7670d550dc64f08b4d086631d2199cfff066620c4048881c866707340e38780807701d4199848907c60fb414b84b50d0600ea199c3f50c8a18ec23684c5098e0a1c03a846d0c66071c0e483e30c760f6c11c836d14f108e63208633038e0f8c32283db02060ccc1b8403b87ea18cc0e3864507b6072c61b8b49179200ec0038009000a08e460f8c7102f22e7428783dd0552321c273887d022e23aa01dc1cd039600ea5a4cc811f822d2440d8c7099032d241f483ed046e0fec215843d0cca3202658c5670ad2091a09bc1370221327e17d823e993b00143d34c9b8b461c2a64cc5a71869325e27386a098f7169463d446188161182180c30101cd32566c78d9109b63632649c3651c9132462cc85e7048d323e1cb8732991b14bc26384c90bd61a2240bc0a7102d31b60b080028ef301dc3bc407980f231b2382d04f0e090c162a08304845709e411581dc99170bec82f4c89872a0652642c6fd087a1732641c20b1ee112ce1a384b298ff1b243b04c7d80460ff4094854d022121fe08581110bd2064a433c86710fd31ee083813a98770b1c61d4a85950a145263cc05512b9285663b8a1520c2102a353c5330d4e417263bc5df08ee1712639c05504b131be3418fde901318d42c043798436202219ec379067907d600581f498db17b40c9433d867a1eba182c30501c5202613c82b7101103fe10280ff004531ae2d3870698d3020429a80a5079d319e3628c658d161a1c2a9c39b0aa517762ee85990c0a091a631c53d0d0d31861db836c98bf0db462dc3b702d9316640084ab0636121a41ec409080e166441e4c57889e3f1c3304c55895e101a626c2a905623bca465c2051706232c0f34bfd830a2bba48bc49b13e116ee02285ba8f57001c3d541c5838a245a488c753122115e63a9857896ff001c5bf476d8c7a1db2420c3e71081287650e840a8297147c0a5491b808e246a3f3c05117f91e863f3800b0f41312e06c8005007924862d489209887114418e4c41830a05aa61fc35106292c2e04c85ad06b6065c0b94a6f8a9a28420bdca6f047a05ec1d98b0a987b1acc4a3c9470d5930ee15c81f0955f003c5bd8993155e2656181899496f3003c3d0804d16f130e633886ee986310f410a885e985713ec2144c298a7a3f7a613c53d0b36118a612c30702520442478c22911e12516023894498473ee431a8192984308cc0ef4c1d80aa0a0c12d868b0d1212c40aa4925809e13f4006892498372f5c59a4c158d8a19825f5c4311ddd2cd62098beb03cd22862188b3490a71c8412f868c8f57214c3d5821f201a09e44504c0f8dee30362158fd0981708840fd4c0983be078410e8288980f3b8c24d8d34980b1d343a7871a914322840f84c038cce0c0c36a4c018a060f725ffc2cf07b9297652e8a9497fb0a141b3825a97f712243464bf98a6a2fce18080e496af183c3a24aaf8a12145c1678b57084a166c557846a97e31b143324beb83fe41425ecc287096a1a2a5ebc6b50d3d) (q (ReplayFast.packedGroup 6 0x14bc4cd8827134e267c325808d034e1e5c528817d938e1a443498749135905a628c839b07220e5c4cc839d114e05143a881c107be0ddc0b4879302ca3ec43da817f0b12165c078857b134505a628c863713320e940a287510382069c0b48fb10f6e164c2c4899b13460c6c29f899f011a209a0b4c999074a05140d2837702d101ae4cc81450ea207041bb89a10b1e1edc3148fb10eba05fc078808b01f500c61cd8391072e26641d2839d114e05143a881c106ee0f8401889a302fa01ac3c28fb102ca069c044808d104e039400986bd1342163c3bd87b710ee1474019899a8d7b0e6c1c883971332177449c89a50c1e1c5c4d6417d872e0e6c01889a3073a229c2ea817d0b322682035c397073600c44d1839113320e74453814507be0ddc0bf80f10d7a01ac07d46bd872e0e6c01884439346177449c89a50c1e110c4d6457b80d621da221c39b07220e5c38b8998827319fc36a403187360e441cb8999074a0e7445381450ea207041ef837707c21624018879302ca1d747d88443030223b43da80591336148428f851b104e269c4ce80e7027219fc2f5876288870f841bb83df072e0e6c1ce88a7072226640a283a500621e543ed858907aa17544d0817d0c5a16942d0887713360474207857b0dd60d2e3a389ac82fb0e6c1cb839d114e173c4d285c70696091a018c5890ea207040d381a50112023408e882710ee038c072803100b2004c01989331336194428e840f08861ef435e8fb10fc605f42ea80f11fc626821a5c39b07220e5c4cc83a5073a229c0a2837707c2181430489a3135a162437587af0e82205440c8fb10f32069c0d28089011a049c08e8827132e21dc071834b00b203c40be47af87360e441cb8999073a229c0a2875103820ddc1f086910d26269c36a86d70cfe19244ce85d90a361ed43db88fd02ca3ec443b895b01151c0e30986a98c0e13a64d683438e2e2692080c145029a237c4d2860b037103261bb87931f62060402c875d02ca0e6c1cb81010a9a03ec07883df07c2032409d41bf87360e5c1f085190a4614a44ce89a7027317ac33f8ffb1ece133a064c63d0b5616a42cf80e71352266c4d180310ea224cc4768343133e1ebc4a182e11315022e4cc83a5028a06fc1ef837707c206940d38089027604e4274806b0c7a160c2d489a91346266c3a88127132e022c413803101c624cc02c83430ca206043c4878d0f1e3fac1e988ed0e060b844cf86eb13161aa44d6408b8ea226641d28145037e0ddc045852b13161edc7d8818101921ee41a1880b126503f629187b71f62060402c805d01c6209a07dc0fb10ee03f44d040fb820203ec43c48d591c63464723826b1c9921d604582e301a90d661ac85ab1f7121c62f28537048d0f6e29d83da90670bfc341829b10660a62432c5ab06b21c2a08dc865023621d409388708237046c08e894890cb2364432811f11a926de5988359021514b629689b697932f345e48f0104e235025e6ceb51a4e09ac74d4bc984d2099c6ad4bc1823a04ba5d6c38b076a07c25d5c00f03f225d40ef81dd00770eec01d48c980a223225cec6c50d552e460078c2f152e091c2bf8b5e96fb190c52c831907d92db62ae824696a30de40f8836912552d361358ab516931c541254b37895e1902599c55d0b521022592c53506012b660758dd0924f139c15880968e3f1c7c1268737124d2a8e2d38531048d2a7e5928205042a3b2a542c207198d29e6670843119c529de41f8ce119c610c4673483f907e296e21b843d1e2d28761038ce6942b13d41234a058afe091a069c2a90556034a3f2c30b1a1d1c166f4830b1e7d0cfe19f87e50dba1c12275c51b08de13aa4f5cf1d092a3cca4f0c3651a39263e1e9878d02fd238e471827104ce398a471cd2104d2346a46ec8e3015202ac46e48e391c6029c4c749b985ca27aa4dbc2f101a926ce1f083e7062d26361a8813892e705b41c7836c92d31adc34e45ef8bde0e740c8496799da0c2c65949658a5e258e22b840692bf002453182331eba257622a8009007925361ef834f10fd00ee01d8b7c929700ec61d483d807620f24a2c03b196124e601d8c90925700ec63c4911807628522eec03b0bb912ce01d84b2921f00ec62c490d80762a1247cc03b188523be01d8c0891d700ec5e744bb807612ea46bc03b12e5232601d89b68b7700ec2dd48c780762512461c03b16a1141e01d8506895300ec25448bf807623ba175c03b05d50a2601d8288914b00ec4ae4885807626e2436c03b10d9200601d880090e700ec50e47d980761f62434c03b136520c601d894a8f6700ec3d948238076243a40ec03b11851fc601d88be8fdb00ec48647df807623223c8c03b12551b0601d87f08d0b00ec3f6464580761f7a320c03b118d00be01d802e863b00ec18e431b80760c6a18cc03b063118ee01d9024848f00ec12341f1807607c2319c03b0c02120c24384010bba1082235c03b0c022e1c7d3800108d5180622384a5080d11ae2ee848687d312b420543e3809e2a8a1edc07b14b508e60ee84070d0619920e6c4e7055e29dc12486b517a5040e02788b6807700ec23581028393136c4da403b80761804475417982aa1a22081c239178100ee31d86450206131c62386330392011c0e6803b1fe605e20e5ca610081071e027898c8387126c13889f0822f099c526410391d6) (ReplayFast.packedGroup 6 0x268420180fb021e0fdc6f9408d87be1c241cd8397006200cc4d6865d1266022c00a899b07360e441cb8999074e0e7445381c107be0ddc598870b10ca268c2c185a310ee03ec2fd89a100360d041d486250262209c02c83ab0ab606fc3f0408b872e0e6c3a689ad00670f543a3403187360e5c00a899b073a229c1c8899906ee0f84315862d025e00c44ce808b00661d344d686170c7618244cf89a502de11bc23f8be88067148c09785f1038203f431480890eba0402018c39707360e444cc839d114e04bc31685f10c5600544cd81c10062209c06588df0066022c04686290a3a04b2046c39707360e444cc839d114e04bc316862b13361d344d6863b0c12183c4cf816f1346103c2108be4811718b41cd839707be164c38589a880670ddc1f0878f0eba06042c880590112038a018c39707360e444cc839d114e04bc00a899b03820f7c2958031006621dc2ca80cd0c5a17c431583a5011602344cf863b0c1a26b44d1874d023a2162045c1a70f2e059483487b507a20352019c377073a0e6c1cb88a7072226640978015133600cc0bf80f107be00c429585f107c2032c46f808b023e1e5c0649069135214b406a89a705da19fc3888932823f14ac31685f10c560704046808b133e059431d860d135a268c3a685870f6900ce2958999114e18b42f8862b03821e3c08f80cb11be02344cf863b0c1a26b44d1874d0b0e18a2018c62d0026005c7dc8876802b0e741cd8397114e0e444cc83df06ee149c0198827002a091c097818302fe0604078805d133a00c4009813f01f61004560403186ee0e5c1cd839113320e7445385270066209c00a8247025e060c0c0805d133a05142f883e1006226b430b863b11be267c1d281a70a421e5c834852d10ea269c4c586a5027100c61bb839707360e444cc839d114e07042938033104e0054123812f0306060402e899d028a17c43a681b30c16181c40088df133e268c1d880310a421e5c0b289a90f6a41a42c5852d10ee269c32d851283670e5c1cd8391068626620a2c145048d060e4cc8247023e051606588df011a04b64cf863b0d51047e3c281651332229c09785f102031644066c8df0197182c30b84e8802b0e5c1cd8033104e149c1ce88a7072226641bb83e107aa18b42c185a70b3616a435e89a9134621dc1a280cb011200542e9813100b201743bf899d20d214b44d3867f2016116c26740cb810a05fc3c483ab04e606ec46f40858282040200ac397073616a443b85a713520d143a8859b13460e7445386bd0b0618b40e0839113320f7c1bb83e107aa022400a80cb019a0214081c10302fd02163c4878d1f620eac1e987b704e60e8c2fc88df131602dc4cf40158b5221dc00a89330026169c4d483450b36268c35e858303061e143c4878b0f520eac834812d1176047c4d389970cbe271411f885b1316078c34883a305c60ad2019c39d07360e5c45381c1072226641bb83e107aa00cc43b80850c5a160c2d3859b0d7a26a44d18751068a051400980e701ca01640c187890f1a1e3c1d5827311be029c054898b133e0e8c4dc85f907a6269c31482e10a3624cc4ce865f0cfe3fea0a2c345061e040e0a08145036e237a042c397073600cc43b8527073a229c1c8837707c2091c042861b01ce0224009803512660d040d980f1020603ea0d9c999114e04bc187817f0b161e144d181650c3d04be0a2814d11be182c4d2410387360e5c1f0808501ce00d4009861b000a149c123803310ee0e441ce83df07aa15ac2008a73089a267438689a90ea2165c3978103025e146c292899f134e027c285850c825f24cc1a080890be2229c0e087b50c5205943c1861f025e268c08f811d132e205c46f40858a4e091c1cb839b006621dc02c8085002600a401a80d912660d04818839b072e0ddc1ce88a70c4a26841c8899907aa04040c0878502ca0cac0d988de865717c41cd8391072e26641d281a5023a110a042c527048e17c41cb839b006621dc1ce88a7072226641ef837707c20f5407280431ed6002c050800d010a0cac46f8a91132e05141d280fb13dd187e2f889990c22181446f889d0b230e940d3403387be00cc7dd4527873a0e6c1cb88a7072226641ef837707c218d42f585e70bc226744d2814d0c3e1e243c58fb1075641a429385910066044c09f4591914e268443b859101ce039402180848b23004c01a877d1265149e453899d0e0626644d2814d13420704043882700ba149c3a0810f10ee342c5ad85910f6e16c442b8d108e833eec009803701ae0bb4499470381e203ec09f837d002600cc499882700ba149c17680d68c3f06040bf805d01e203ec4138033027d03262bd839b072e05a4018899f072226641d2839d114e05140e083770f263ec40c0817f0e06187c4cd86bd048e17ac2f3899d1342017406488268d7b16842d480fa8c3f0ddc2bd839b07220e5c4cc839d114e05143c98fb1030201643ae81690062267c3a881c107c2164c314852b0a4614a4413899d134e038c2f5867f0daa140c265457b87360e5c0b48031133e0e444cc83a5073a229c0a283e10b8e187c2ea85d90b9e26844ce89a50c0e177412389a30b4a168443b899b023a0d140d2879507562f040098017104e039c072806f144505a61cd8391072e26641d2839d114e05141ea862f0c7a05a42ec85cf133a269418e853b0a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ee209832d07f504e60f38437011e104a098c18f021904be1628c39162904b62cf810c82570bf406f408f811e008208fc18518d104763b3840a821f12644f841038d6610a439b8f96820305940d240fd87160ecc1b740fb8336323c1ce811281af147c34b814b0f9e13b2068c3d507c20b62067d01305e60f5416c40cd85ee038a065c36f027a0ed412c40c98e620e6c3ee40a987861d1a053c5610806152c31a862b08321602046c687148e1a2a045c4fb0c0215842ae8633048e00042bf8c2a810b0ecc3d9406b872207c202ec9c712da14b2019c35703e10066181865f10b5005e22d8408802b0e6c1cb839d07be229c00a863d002e00cc1cd8397002a0174413853f1336005c4d0853b133a0fdc2a089a70ea60f7c1ce88a70032175428c81c11fc20e6c1cb801500ba209c29a899f0c5e029a02ec017002a0e5c1cd839d114e0e444cc83df06ee0f54035808b0c3a02344cd85370a6214f44ce899f134e01740d485ff0bf20bc43c589ad134641a459888bb0ce226a40448997067602141d088bc811b0f541bb83df073a0e5c1cd83911332005400b806b0116229c00c89a10baa0234042817f0f121f54054899f0a5e26741fb85568153005431783970736029e1ea85ff069502361ea837707be0e741cb839b0722266400a801700d6022c30e862f0a3218dc45381c1011202344cf85ff0bf217d44d689a3134a2cc433887491352265c348833b0742029c4d385390d4a26740e3898b00ba171417181411179029e178864b1f5d02362978533133a269c02e812b0351022e45380191342175431785190382022c4d387530195022e06288a71342175428c853d0a72266c4ce808707ee017448a840516e501ae1ef88a70c7a00ce078813b01f500664d0858f0b0a26a459889a2802f00541ce839b072e229c0e0839113320f7c1bb8033134e14f42a085391336209c4ce80170c4e164c2c385951352268c43b863102ee3f8c4cb893301e20e84176833716a5005e1ce839b072e229c00a8033134e14e44ce85d90a66267c2a088270a7a266c28c81c106ee005c07881a90f161e3c83480190c5223b42fa808c80330e741cd8397114e005401989a70a7226742a0882700ba14f44cd85190ea20f444d480d702ee00644994017873a0e6c1cb88a7002a00cc4d38539133a17642a0882700ba14cc4cf853d133618f428c839113320f7c1bb83d5002e01ac3e6808b0f8a0fd4220882f081e02364d285431345022e50f801480d71e3c460818101a2022404240178026005c09f887680670e6c1cb8547134a0054035852f133e17d429b899b0a76209c1ce88a70b9e1d4c317851903820f5401989a90b26192c3f487f902f901ae1cd8391072e26641ce88a70a8e26940a685cf002a14641bb83d5133a01ac2f985f50bee268c4cf88df0a6a14c4413899b00ba0bc40c081590f160224834862101ae005c43b406b87360e5c4ce839113320e744538547134a05342e78753002a18f4317851903820f7c1bb83d5006626a40b488df00d60234413805d011606047f889a2811b0e5c1cd839113320e7445380150a321d4c2a389a5029a173c0e0853f0a6a266c4cf859308de16d2045c753038201740c081591f6202243db8a3d0b2e21da035c5cf038203c41778fb10f6e164c2c485971336268c43b90650c4211140014033802a18f41ef870a80631ad46324015872e0e6c1ce88a707be00542ea89a10062326c4d4403187360e441cb8031135a0e7445380150b9e26942ea89a10bba17644ce86230c32171c1bb83e107aa15ec46f860b048e16842d2887700d600cc4d3406b868a266c4d186eb13320e9c32581a3120e1ff417882e51022209c4c58fb5014e1a4416c88d1037100ce33f8a8680630e6c1cb839d114e00542e789a507aa24f200ac39b072e00cc1cd8397011a269c0188015133603f4123806b0b4626a432580a880d700c407e82470b060e6c1cb8015133602344d3852901160e74453839113320ddc1ea80cd1352192c064866d00d617ec4d1859f10ee1cec39f8143019e1aea035c66d03820f841ea87e900d607143fc88270d761eec34886931316267c46e894314ae0b62066c583038216742d589a301f617ec065c6290f1e040a064c39b072e00c41c889990192033412340c98c6a1cba054c39b072e00544cd808d134e14a401885e71272091c4d185a50bf61bac47e8876811b0e6c1cb808d006726b40188032811b0e6c1cb808d133a19fc07e872e811b00c407e824707360e5c04689a9002a266c1ce88a706ee122406486030bfe17ec46f899f134624e42cf89a110ee03ec08783f70152265c37684031be902a63e987730152050441380170ef503261cd8397002a266c291803101fa091c1c88999074e02344d4859301160e7445381c106ee18a43da878f102203243488fb50dd61bb44d189971272167c03580fb11be05fc0a0877281930e741cd8397114e0704018808b002a266c04689a90b26148c3da8811091203f4123839113320e9c1f086d50dae19b432480cb1f6a1bac06440cb87360e441cb8999073a229c0e08031011600544cd85930a461f8c3e487e10f7e1c5c244873911fa032c43b89a30b4a26841fb843f12b2127207ec39b07220e5c4cc80cd8bc20d0a065c39b072e00544cd899d0a46167c43b873f11f903264d189390b3e) (ReplayFast.packedGroup 6 0x39ea291c5231a0a2d0c6ca4523827a1a442c78b430f32148c72e458f9a3e148c6ac446b88d61b04307858e909b02a43a386af07b23fea302c247099e181423f483d81d63a022cbc59712cd20be7748d9f05523b12413c20b0cad208e66a8cab0552333a40cce19102f03b4728465b86a2248a2ccc65b1a0216646bf481189f60f745ce86c5102202a240ac451048d204627d87110c1230ac000848688d7112c23584089017404c14d82ff0d5d11ae27d846a9003086c10e81f08ffb112c3be4631818e249a1a6c631069a0c3c21347f9a00e2c1448947f7892619f236ec6dd145e28cc36d8a348dbb1fdc36e8ae08fef1b7c3708af48dbb1b74571403385f600ca3f8c6130e8d1fa639c89688e771cec3dc47e5887a25ec4ea47e3840e21f23f0c10305422d523eec5730f711f6e68b80ed1a39017e02f81f08ce319c449a8428869715941a547d591d222540df47d3854206fa035c3b500d51f462438a6c80f701ec7d647cf8096030a3e6c3dd0fee0dca1edc4b5038d059e02a83e3038e140c36882c902ce09641ed80be823f047c81847cb808a31023e4c84301011f1637e86f4831f003c212818f084d1f0e2738a448f7f290c24284b1048d1ef628082468f4b11242be842683f707ec0fe81ff05421e9200ac0150e611eee25781c68f6713fc12347af8f5e1ecc4e586e113a51ece36f86dd13991ebe4d589a90db6268230ac72b036a185421447a986aa27723d2d003159a2f12120c1fd165e09041ec832e897f12fc20247999ea63d640dc8efe8f2f16b41f1479594fa26341888fbb081101de17e807720bd1e4e60186608f1f0f9c1ef829f0f1b032c12d478b8b6e091a19cc43704160ce23c4c6cd0cc517862ef83cd0b8909d64f08d3c819b21342268275019a109213ac275173d03ee2f080fa87830f641e0452189f614821bbc34706ed047e022811e8f0b296c53c47718ee2078209bc311026d1e0e30389108c9b002c32646ff8dfe236a294c5c30a511dfe43690568693181c63b4085869202123bec50911510cb62ef832c8b431684438477b8bc205523b9c7a10f851d961bc88ea856f0adc02f40358a7e00d45f9476383e20a243aec22d03b91d4e004905681c314fc07043eb84e22e0a17bc2d705ee0fac16d475181da38ba3a6c0ed1c311d060768d688cb7196c13382691a111cfe306860f0d65166613382711b3106461f08190825b166409647118c1a183c355470d84ce0e1a275c5f509d501b6796806d1d3d1c0e6aa87e51a491bbe6df8db1092a3422275c4eb0b961f42361c3291e99147e28f86c28ddb0bfc36b46bd8bda05a235dc5df0c0a091a354c0eb1c010b5627382d48d4b16fc123467f8f22129425588230fda270a32ec5b90ac6152a32dccff04d63612325c4ad201e0fb231dc4ad0c8622dc31046338a7231ba313c04f001a22fa312c4991731188e35b86768c43102c20385311289187e5398f6708be298c610823300f601041a88c7a8c3b097c53144a18092053c250881e8c37295c3f888448c3303ac6fd4617886e104a301c5a3002d163e317858e8bff003c0fc45fb8b8221822f8c23308be08e22f7c1851fe5178e71885dd81da39c22ecc44b0cc2168c1b844638a6e169c23144ed889613b20e6c4ad0399174e38b86a08b8f03ac68e45b59a1e03a468b40bb81762c6405e45a580d20ffc0ba8a288b2f085438245959c5a164e0768e6c8b230c2c719458f89fe24722c5ccc91d5e082c748457b9d223a542188e928ad7360c1028cac8aaf166c2ce8c148a831294123452d88621ec2295cc6b141e1c1a294c27320cd149e21881bc8217061408545258afe158412345238e460f4a041c0810bc6020a290cc2b0002108443884828a33276c0f8450d881214dc26544ed884e10944b280cc89d314e441e44b38ada12762a6854a88cf0e3c0ca444580922cda221c505142911062f28246815714d4055403b83f6077c0fc803b03b910fe47b831487633efc1d843f78b6623321e9c19912150f461d983bd02d50f065d683c102d50f0e16686ef077e07f21d8c8ef07570c4c0f843a989ce400a1d3c0870d1a40642f743a5911a12d4148881f0a06119c3454377865e0f5418b434b89ba0d16538840a868718f47ec406f845201ba1a0c04f0ec9016e2ea805b070a245219dc38b09650cb6303852f048d0cae3a286090c1e152a187c5a70e150336306883c813b26247b387a5139e16642f2860d12ca091a037d06d000e117c539803d0a760c3404e806f01990bd624d826b0cf90bc626e841285df21145ec875b11190bb62a685da85cb2cfc5c3844b031f18340c7427380021594242827308110b8e2e184af094a12ac02985650aba091c15a82e18c2a1faa15ac17302da0e3c45942738802243c2a541f38b86419c0f98401083a152a0f9c4a5095610242ae82470afe13e421041c58936206a055c0ab154106fe1338248837313ec48141b789c625f20d9c3470e961f0449b802e811f023c0f3403b83e600ea0d4c051034f0a0c2e6825b04b2078444d82f51759069629b84688347226c4a58258831f101c204852f1289060e435896b0a5e21a20c0ca2d0bda000c0f08073072a064a0bec49b07fd05de56f811082d305b43e5817082cb1abc0acc0a90d55053626e89d682970f841f38314828b124c467414389262c3a09fc4db13ad)) (q (ReplayFast.packedGroup 6 0x25ee4bd84728bb3282c7c685d917cd033600480cc934310dc803499f97e22f8c60a405d80ba399a4cece5d0b1e28fa4bdc26912f5266e36282051706079c12f82a106e632341ee405d80ba39d24ccc4db132f0aac12685d308e9017602e8e5092db097c081cbf116ee0dca02ec05d1c92035e4c685111cd9017606b8e4902061924735896d00ba39bc2498b0f1cd101764c6899712ba125473782710cf607ac5ae805d00cd265e7348ac91cdd25b64c68e691bfe26547bf8e7092d312542fac55507fd040e7358103131a27e47378add001232fa081ce6b020626347c381e903d607fc150896d0bc5040e4c68d6f009a00340f582a1108a204c12e825906de097c1db8d1d0172125482240d781ae040c7284363860e31f2081ce49020639b4734820706c5040e2fa898d168e144408145f59cc2081c7b88dfc83cb125446740d79ca239ac06b81e51cb6392473785f51ce507967248e5b03ca25a44cac1eb03d225ce15081ff12db2a9415287370df61bd24b4c99512e621620f2ce6912da39c436289690542079444b87cc92d306fc59a8b2b1a3a137465f8f6f1add035e3248e4912d2035a2fac49304d227c206bc40d1cb626345a381eb1cde124c1348abb119a19ec2fa80d692d339244c68e5b168e07a40f5896903fe081415083dd0a122fc422a8ca8932b09341558e70931b0ca46ff498b892609a4466897b969219f24b9ce7112db0aac26d88b492d307ac15585e2820735dc701800d17162d5474282a10a12040a432d04b10c92596215803e884b0034212842692bf1344490495d9ade32fc7b78d1c929307fc4a440fd955a03f40f0495b858a2566552893507b925262158bf0928722145cb41838306101a49ec22908aa2fc22ffc5ff12ea0a8418f88b515361344589493997e23264152476f83fe17fc4ba82a1063e1dba49bc9f10e46122480e43058c0a1734141865f0ec1027e11989cf12be3e944ae809f060924ce1ef891e924f08843318c270f59248e2158afa90cb10544ff81e88a0f21943958110884b141c212403f807e2194333488986222222490cc15173a1bec547491589c62aea1f4c4d107d1039e22e80e6922312245e8490f9b9603a46fc490b885606f2220c52f0881241e2f68073032523f62a585c3019523de0748e3291db136c4be48eb994e33cc24a8cf891bf25cc0b9474587160db2351c6a30e89130e2618dc88a0f15f428348dd9cb6236e0768e1e91b339d40768e3491a309a41338d50918303b471548bf86ca05741858e72917b396c0758dda91773bc41b28e6e9173097c0ee48a987c20b6a453c0490105227623f87b389e21eca44ac53d07d90e6e7c58a5907361a2a3dec4f30f79196e345868707370e6c0cd44498892196a43cc3ed0da521de0248b7c90eb16dc053847e90e3157459046b98906121427882d28893157422484028cb7180435c82d309f2196a434c7231e65100620485df0a6e100422486a50a9517962f28b6c8bbf177c2f2854a90cf0d6c3a5858e8847002421147358aba0b4a1e5c3cb0e6a0e5c0f048599dd60d94734484d936620561c9829a902315942a547ef9582152a301c6030d911f5e0f0889b16e113be25780530a520ad220cc57d0afe150435c857f0afa150427784190a4a100a35cc60105a611fa17dc2fb0d711e663cc8246897f158425f47998ac22bfa3c5c44708111cae1a98b308d93112c3c940e788b2091a05dc0bb01ce41341ec90168a8312ac2a046bb8e723c7a355c6cf16710c0607383010ab60f9c5d8465b814e091a313c4b708b2101a307c7d702fd181614181e08b431554374458b89ce104a290ca4b102a109a27dc18b0195129e63f8fb2828f044c32d810c8117051c045446b8cbe26520dcc10d018e06e21f4cb2d157a209a0dcc17500c9051e27d814700021fbc212857d085606e4169887b08fd08ee39182f4828f13ec2418489028e18f442e823a828f13ec24385bd09061074169408b89f6022c25381470c020fa423544a789f641542d08001090e16f42a18520828f13ec0a3862f03721094000841d090506e631784fb0c1d051e11d814703720b4c2288e36828f13ec3f58e010c4e152c4e1847f0afe15f4395813d0b1e046c71d82471c721c8c2f685eb121622e40a38a9885a716f43c5423b89f6109421080010afa121c35d8482837310ac27d85bd0b6e091c71e857d08a6208465d8e1b04a638ea045c1b909f6022c2128c2b0b3615fc08d847f0b6e183c123411b89621812045c799011613ec3f58811111a189c000800f0012121c24185bd0b6e2afc25382470afa24840988331109a1acc35586c90d06162c169886d047602b408d458b87aa0f5c2c5484d866202a43a386af07aa0f5c1ec86830b170c5c11f81e10237219c08d85970b151e6627d90550b420004243848313ca16f4302c4a7048d168627d8425185615fc2a185a108fd022e04583e8837313ec0dc860108d711ac0008487090616f42db86c1048e15f4210446b811613ec2128c2b08d6102a0dcc4fb0372120c23f8001009216f42db84251856166c302860f8a7a05920dcc4fb037230ac21080010a6e121c2de88f90a47213448e41b989f615fc2be81b9084a000424386bb083b14e40b241b98afe15f4254862709f61fac395846d083a14dc0dc84cf0bd6148c2c7cee906ca399a291c52301da) (q (ReplayFast.packedGroup 6 0x17f46814b5d89c60abc0df88b51aad2d4e6b480e91ac52d2671a80e91be10c9e76983331b1100fe1218327001200fc7678f3d151b088c4788f61100900fe0049031007e24f42fe8d4e807f00248188ecb1a5e115447481ff007d24f649e8a8c864f0c9c5a48b53001e2d6c6a787d304812d6e00784ec96a73b2c4e3c44b15f62cda193c3271d9e003c59885fd1aa50c9e5a98b5b064e003c4e385fd1949271e4e38e271a923c840748267021e378c5128f1c938f003c5dc80df138e2d7451285fd0b692d76121846d09920a646a8902f1b4d2d6e6c48ccf1a5e3b141338b3896a706245988b53104e3b2a5a9cb911d8a2cdc4c58ecd0d8a047c4d18489182228425a5c0e91bd92d268188189001e3b2c767889f0bb20dc422186cb0a4a3e9a59cc49515f92cde70c80e91bb10c9e6a78ecb037e003c1934a258d8a003c5c881870ac6044c4ed8fc90ec1051e3178a24823f0614632811f028d2cd67168b911c310626022862b031216e40b44b319d9e209e00790308043082c21e8fb7165a008441344f789ee2e7a590cd491ede338258ccd3f1ede335a589c0ed03d92c160758de295ef03ac6874af586723392571c7770c512b866a58f6f19c52b7e7b78cf0959f03ac6f44acd9a9e3dbc6734ac181d232e255fc0e91c4d2af66f28aa181d238a254cca331c552a3e3e580a10bdd29f60cf8e3094f312546a84a71829201a252dcd4d0d1e3cda528c6cd053d292e2448852948f014442449d193a205ca51ecddb01d2387a519c0e91bcd28be26e86c505522cd2514c30f17e1288e6d08d9f019a32aa50fc04712ad285677b8f711c3d283e7778e2d16b23d02505c0eb1bc927fe103885482a30aa404c815108e925b60ff896c93df281c0238d4c93db139c4eec2b1183527561588b2a80672fc40198c1493a703b470549cb88b63152367ce69011639c20c8c6cf0a29034e1e7819101c900860698020938b03ac6b149b981da389a4d4c433027526960768cb8863312bc3808aab0632101a4cec20705bd25ee1558b2a92b703ac0768dc8921303b471648f581da38a23e3c56111391cf602682c904b11cee26d847487f30a8435a873707f11cb61028f708deb011c186419d842a10dc5728021033a23a41788af68cb3097c40345ff801e17fa326c2c504462c54597832f07aa0ecc12e87c704ad1856162895907ba2a94498872c8bff0b14066824085cb003c17245d381d2373a2bac4db1f3107b673a857503da39a46ff8577082a03a42158afb1b9d15d60f680230aea008c73581ed1352003c51880cd0aca000c24488ab120e11c426881468aeb003c17289a88ae30d34408446b80d610e6362868887e71bf410a865886eb002c15d8bb68647003c3be8b7b08d6264a11ec25f159d07b60f68e7483f70abc5d187ff09c6174a0f6c1ed004639ac19183751c9639e473d81fb1cee38042bb823d142e2c7472e8d71198225ec7b784991a3d07ee73c8e4b1cf6008c007899d025e39f40fd8739063e1f1473f43759cd60c8c0f683751cda39a40a28431037a38121bac323138a008a097c00f025e286c58a82c512d611ac33886ac869b16b423943239cce07b4191833f867e39b2193c2a104810c8e1918e6b00462de400789b91ce20fcc4d28bf4864739ac01181ed1c9239b409e800f06ea19345fa848b0922396c007861517be2f6c6ff8e730dfa026c3fc89130f8a07fc1078213024615d42b8873d12ea1ee41a6835d1211026e18f8125064e0c8c569809b11fe099413084390e750dd62ff85e2867f39a42938dfe83db07b4733423d8aee3dfc50b8e7d0f4235c20f6c3751c92008c73a8e6b03da0cfc73486f50926206c1fd8b0f047a0b143d088051f9d08f6735823d198a3dfc65a423d8452201411e82a111ea22d46bd46f58dea3a2416287a1100a35e42c48cc28deb136c45a8b1b05422014661433f9cd6256c003800b1cd2272c19f86f50d8a29144e6c4d11401256e4ad8e691ce2272e26d88b512fa2c6c1508805108a32820f6ce6b03da272c73489d3000e002c4e649d395ce39ba4e5ce5f1cc6124c40d8b0f139632f46b68b4b1cc907b673581ed000e002c73489cd8dea15dc4798cbe8deb32d46b2858989ba2c6a19fce83198a381c122c433037907b63368e5b048a0cfc0f68e70867f19b472d824511e207f456982a104be39c4425837309120934238885909ba3f341fd42458c921ce44e682a103fa07e418f81ff15361bd40ea81d30b1209144df871b0b5e0cfa4e6c8b509b639a24e5c4db116a2c6c150880519790dd673a8e6700460dd44e249c7801e2b724e2ce6b001e270656e8e6e86eb008c00783751382256c2f149c19cd62de44dccd6f09c606dc45a89c11a390dd672480231cd617fc1ba8e5a92ff12241b94375801e39c41ba8ad303db24e40f6895886eb097c1338e711a3a0dd45c845ff9372396c7398a9b0e7217fc2b686f503fe20844bf81d309a21c6c12288b49373003c72d85fd063e416c150824d04ea3dac1998d6e92b7256c58a49ad8982102a4d4cdcf134f03a46ff49a5892a347207fc43301fd268e18389ed0ec1035e15584db183501761548b688047394473a8e4900ba035c01189a308be32fa4d1cafb13463d9c2a68e731b9e0c2c4aa8fd50dcd008e009820513462bec2b2842b004630940ea49a3997e081473989551b9d) (ReplayFast.packedGroup 6 0x7ac150825904be11444fc8e9d1d4a106c754445199da3384223cce90837124c4f841658002032401f841b06523aac0b2844b15f62d220b2c3291e9a3d1c3918cef040a11b47918493140e03a46ab84c3031a111c2be857f083e0592223cad5098a14dc29784208837106c00080c9007e078c198846d01da008c3308a6908a202b4223882714420c2c6f846619e8e1c8c7a6441b807e07a437b81ff0df607ac37c866705421cdc20d86b2888f03a46fb41a18ea239ba08fcdeb013703a4717403f823e068401f809b131e111c283c95b1b9d111e04d88d90a0e111c20085ff9c4e03b47334401801e03343d284008bd303b473a44479f82003c2368add0eda17a400782170bfe03b43a089b50b66236c2688447121117fe7398e6f0cc217ac060814f1ce20c4c16688008bd3015c07e8d508a0f11b40f680ed0e8216cc23a890909a217a446d844786ca1c7a04dc00f013640c42238b490b6a1db42488bab030607fc2159007091738cc0748dee888f026c0c78fc100a2111c7918d9f1dd23c84007866103f60a8478f824916020b3412f8fbf07570eac0f044478136003c8188447001e1d6424a8b7f194a10f401d85071aa9026e007809b1692122c24890310b6a17fc0748e0b1c661a3c2f58e1f119238c22ffcdd11bde19842f582a11bda06fc2ff8dda89232afc6f1448b8eb212542da8883091603a4705894d1c65122e6e88cb30fca37ba04dc18f001e40c404d8f231d3a352479086610bd60a8478f81bf11923ba204dc00f2062026c223c76d1aad026e00790310eb2122c24884951a2e34946aa800f20622dac5b787e50bd632946a98429119215b469e809b122500fe08f81a1007e38b46d280e901da37a47368447031e3c6a223cfc100a23bbc7a0844706663cf2223c00f2062353c24a8b7f05ca21744b5886b0afa110a200cfbf0aca28c47dc81810219063e00787a5019a063c2b28a31088e0b94200476d892a1d662388b0907f5198600781fd03f20c7c0ff87f8823f06847658ed31c3203b47288b37023e3b14229c0cd0eb1047e70c80ed1ca22cdc2298ecd1da21bf408f445395ba3edc469411f8cc2047a214c0090cba10a421384530885047e667843d110e194c24484950d6a047c69747598aca28c41728a130f16100650284008e571d840ff86b520a519860048619a0622fd424a8d2e825f03f409745eb8dfa1ce4401876f0ada295480340fd86f2003c07e8283135e1a2434585eb02aa1d6439945e988da17a446484d1136a07b207ec00f05060b1458a88c901f9141e0ff9006889f113c30c8dc6889f03a40768dcc8343068451288f910760684512809f089e386227ac57d0afe15142288507048e000462b444f966e124c1fa846d01da3624728891505ca3b3c0768e5106622cdc3368ed10e5e1c8c3b684c9098a061422786cb09ea198439584208edb294c092811915aa223c2be857f0eda091a513c09f05ca1cbc46380510992114456a812514a520ee0d08a25107623e659b8ec508962bea41dc1a1144a38641fa8a2501da36247668ed31ca206a475d883b06663b3a41dc09f08da289459b82e51b121b145138a6d1076151c2df88f901f61984332868906b22a240884a6d8002011461784c6944f1b141b98687051e1cca512c00f11ad271e26889b4936f1254561409f8012027c00141a18c920682493c63f124d13ae28d84ea85cb18d417246ab889e1aaa301c63d0c05269e2568c64873712b41cd494d8616289a43cc04517f90f061eb83c08e571cac4db470786aa2532113c2270e0d14962ae852490b7216c43c43cb8bd60f2a277c5c309dd263e07589a6927b12b434646a38c261a8a43ac4ab10e907ce0f98856874b12841d241c18382263a427ce2d1dde1916076903b03d900fe0d0803f109e3b2c2368e2d1b4a3bbc79e8f4101da138c45a81ed05420144322484f834200fc2368ecb1c5a3bbc07688c903d917a60078b150ce21e8a0d0c03f0bd2271c0d044e98bb215fc22584e917ed1b262ec86c9178e0f9c385464d9f4e2fdc28285e506e1068601f85e903423622228c54912790686326803f0bd211b470c8ebb1626014441d85ad0b7e15240c481a1084106262278451031120ee59b8849199e3b1470c833108da24f432e854b0abe110c210844f044634bc0708a6d092a031c41d8125109d24f62be857f02d2061c2218165848e1b2c0b2464d807e17a46c48ebb1d8a3b3c76984e3122a22d44be8ecd0542211469745e9801e13b423685e903da236c326893d0e81193600782c5162a19c4552864c927b16cc07689098ffe38c22f4c5e900a23f022f4ca97001e242449e8c2f172218ac2f48a3c92eb03a46ed49099b26003c7748ef309c640c44be8d3c905716cc1b289be904f385c0748dd48bd30b9412342278e1630d411389748793099c125432798ce152a172c1870791088e0c2816d079e1a045ce84c48313091c2dc854b0bd205a201fc03f1d4636047058e8f01da3924755818906663a9a0c4c00f04463604705824308da24f46178b5b198e039474e8b9103123494063849501d237445128ea509920a64135882a807f11b401f81ed05ca1d0427189b485cb1d34007824312120b9449e8a8c85cb2424193882705ca256a413c5b301da345c5d08e26864f03b47188b35031a256a01fc03f064e003c4138b5d16db)))) (q (q (ReplayFast.packedGroup 6 0x415c8339049001e1004210ce1f0bfa345a200c3cb01da0fae2fe8d1c879703b472d426d84da00747648f351b463ce404e8e2a84db09b400e800f000601441abc8c103d909b6136801d1d42003c00e82ed9a9a17f4776426d801e40c40abc1ed003a2302090ca31031a12e44dd82470afe204204fc5651462114c5168f810f2a043201fc37109d1008e0c78400803b00746b4803f003a008c04f81210e8236b46d48d6f03522e2c6c941238246239a090c03f003a027c3a080e91b5a36a46d38d6f1ac60ca409084531b3d04864668a9b0b5a15b47ba854a813f027c01f801d0e8203a46d68dab1ade358c19489951b4a244c50c856d085232aa04fc03f003a103404f83f506e236b45118c831b49027e00e803f013e36b46cf8da71b5636947b8849307f61c8c3278676813f0074011809f0e8203a46cf8da71ade358c55d83f105ca134421584f5084104660ef8c9f03c102460758e08803b046400e8091007d046600e8023007e04640f181211c4e110c8118e1e8243408c0908e1f1bfe186c56184951a2d048681181a91c3d046600e803f177e2f0c7198e2f1c6a1c8c08c8e27019a0dc465c8e2d0dfa082c37182ed200d046624988cd15763da456183fb0b6216bc26a858d0aaa2b8a00ec01d007e04840ab8023007e007408c415781d200fc00e802304da055c0f1833109d204847c3852b1e963d247a18ded1e7a1c8c51886fd079629d2136c26d0242046608c8c4d03d5046608c81e884db0d5c090c329024209b47a543579f0e07a47a483571e850c960ef8c8b03c10076011803f003a114401f8325003a0fac1948b471dd111468118ef687d703341b8832903c62d545078a191045007601f8023064a078c00e83eb08870a0c4368605019a13b425381dc87d706a42ff43599ee204660ff85cc803b008c01f8325118e0d647918d57019a0dc46778f41018e082c0f4811900390d6646381e306620ca41ac80cd06e20fac1948f7103fe077412f8443143232940878cec88873cfc0878d4e87d733a450c8f3a86b311b42ff84c91e423c7402887231fd203245294325807e008c19283591dee008c811803e86b30ca41ac8b551ee22d640ff814f1a7a077424a825f15f10d665a381e91dea3bc41abc1ff09262b2c0ee432581da008c463803f03c60cc41fa846d064a355c7a68e75092a03a40288df1171221240d481a319de3d1c26480c904f2031c39180df10a10c96074832916aa3dc415081ff064a17341ab800100a227021abc25904be0d5c24988fb15750d5e79d820b109233a2192c8c7064a0a0c362876103b50c961fa846d09920c946e78e731cde2e2424987230e62294a192c05104ba0964409836904be09e40f8826f0b6a37bc0878dea84df0c440ef426d89c62dd211bc0e91c29088e70580e91ba105961948a9b13f214442b68cab131236920abcf231c4e3c7c04ec2b116a902461368e308047059401f80230122088c7188e2d13fe382a011c165007e008c048cdad1b4a3604030c2071ee235a2011c165013a00fc0f1846d00c23aac7058ea31d520ca437e86f703d203b42b680e9153e008c6e88429198d018611b820708da1f8c0f382a103a62854422825f12ae095c028835b03da1f6c56185b300c226d40488156846f078c2368e2d1e820ca44fc8b4701da339c1f58eee82cb00fc0b2826f02ca00fc11b8da91b5a36041948a9b13f215b44c48caa846f00fc111c1e308da03b401182231e96138c1588f8702420262111c329168e3dc47c38ef31d4e0144102884919d5059604e803f08da1b142ec81651c1635a41118cb9001211543c5899e84472cac4cd82a10552211470f4165813a00fc23686c503c603b40118189169205942be857f0d56151412381870226268c755418986522d544b98f7082cb262432e81650a4200040c48bf1182a10841ab823706b2110c0a5855f0221059632e89890d8a176431785bf16be14142a580010842088c3e88c66813b05946b4809d02ca00fc7168e2f1c161f8c1038e1f140e255c0238d16813b02740b2803f04df38c46b4826d9c6a138c2bc409d82ca00fc6b4809d1c5e2f0c7058bbf1c6a38cc3918325064209b41b88e2684db3da43fb8abb119a17242a7826f04da135427087b8813b382c71789f91972002404e8add1c4d059601f84510c8a15ac322845102ca002401f81e90c062d1c6d282071b01180e3018e988c8b114401f875102ca00fc36589890ada115401f86f71faa07a2301c46d03d2081c427445182ca00fc0f1846d01da0fae523802282cb00fc0b283eb08a215ae1948eab1e8236b43f18ef688a31b2c0f4866115e636021f5c165007e11441948eab1e8233bc7a383eb143e355a228c03f02ca078c0f48a9f150a339a0b2c03f02ca180c22884e90ad5180e1948eab1b5a33bc4ea8f4a88a311442768759007d11460b2845109d3112c27486030bb22fdc21085390d9111460008451007d059601f81650c8a0ca46d6864d20762362322c1650ede11b4322478b8c6a18b42be85208edf059401f84ed0ad51d66236845100a22c4a0b2c03f02ca0dc42b5875186521b2a2b5c56b0d9736b4326ceab1e8e017477b43718bb20dc432686cb0a4915ae0f486610ad6364c6d3898b1b0119860f581e316b2208c4fc8e9882cb000401f81650ada193409284508c9b1764365864c88a3) (q (ReplayFast.packedGroup 6 0x3c01188d9102e02ee004800d0a120ca43f0402380120034815802281473b446978dd90d1e3a3a011c12f001e008c19880bb027a09040518e311e7a3d2c7388f4906521bf41b281e9149207fc10585130f3633aa051c0cd1716028a120cecf1da639444158ec8825f387c0078ebb1dee0ca47778ef30e7203f63e28ef481770024006804f09fa18042118341209216f405d4023801e002400680231c32387c8158e31014728346ff4023801e00240118f3d1e3e3d2c76785e31e9232144458cea80470024006902b0046028c1e540cd941a39d2051cb8b11b1008e40b800f825e008c07e800e80470024006850910960b3c33886b2801f04bc011800f013f2d2c7184023801200343d280cd003a008c7bb80a3013d04be004812f048214245ff83228483003c0b2c009001a40ac2f1412f801224940048aaf001e078c79a8f1f025e1db45988d52825f178c007c69102ca03f40074121897a1b22007c12f00120034007902b1bfd003e0b28009001a04bc815800f0242174a113c08d0ebe1a220f9c7390d39066e19781ab02e505960b280a3001100c6018869a82cb04bc00489251cd6399c006876d1ed634720abc00d09ed04be09180ed1c3e38ac4158e34824724940044121801200343d280cd0046048400e809e81fb002400687a5044e112c5d78b8718ae10943c98549097a029a04fc24111560aec165851910fd002604f8009033635ba04fc0090e81003e20c818f08910026004808b001e07cc04f8e71013e003c00484490832063c0f98e7506e2394204fc009001e108c0ab81650fbe027c4ad400f8012048c04580fd0bc6048c14780fd1cea048c14780fd001e04bc6fd8371931a3e1a097c123051e03f4007809d1ca103f6004805502ae170c42b87eb1486231c27c81690bda133c4a0824710da1f9c3e0857d137a23f2007c28f0012048c0ab840d144a04bc07e86cf00aa230c26886850542003c2008e8720063a2a147c12302ae00240458141051e032c141828104be26e40768d171c5e126c3a98afd1971032e02a8c730f820ed445480ca851f0024091808b02ae289407e80ed1c621a14150805511861344076800f0802390c8018e4484db22d47aa90031ead048e0918165033637fa0b2c1230012022c70f84551c61048e0cd85e9081a0024045816503360cc416b828f01da39441368329189a1a0409189de851f00240458b57033610340b2833105ae03b4136ce510d9e0ca4626873913cd066e00481570b86215c029819b0fd6152c27c844102d2157c387889b03c20e5418b419b8012014c42b85c3083d059609781650bd1060e3458687051e066a0b2c157144a0024097808b01da178c73985eb1cd904be00780090116014c136401d8f523ee2004c44d003a0024715403f81d639aa004c01d1e7200240ab803f06e2033400e8165025e3cc46728c831d9105960048157003a3bb40748b591bce008c764403f803a3ce4004801d030600fc0b283291e6a3cdc3b58f3082cb00fc00e815702ca3b2201fc15709da21b401f4183803a129c00e800902ae3b2451281659756060c79881ff0856401c79b400988a6007479c8009084e00740b2843d09d200740ab88c71a9a3cdc1948a25066226540768f3310d239ac519849b144d13a62748f38887b007478c442788a600740b28f35013a3ce20b2c01d02ae00245128ec88013007479c801d1c5610f40b28157003a13d478c8f311e6e321467280090652244c3e2856d0e6e0d645aa8427054208ac36c86ac89eb00740b284e986521412253c329013a129a21ec01d0a420596295801d1d92055c007801d16fe3c647988f3719ca10f480381ff0075055e0b281570a8a022c20c84490846122425784ad031e13a427a8d810b1a2fbc6d6458d95e607a227acd7d09ea36422a2c157089b00746d1415782ae11342a2808b1d56382c1948f871d4d151600e8ea1089b055c0b2854503e6022c22484ad09d2236422484ad011607cc2268e311c5e38b415887e8889b103404e80ed0d9d108e22484190c021134211840909f217922a2c01d1e7205942c683710a8916360ab801d0ad738ac5ea8f308a8b055c00e85219c56027479a41578a4205940ab84190892063c747452b803a3ce2290c16502ae022c20c8449091212bc256818f1d9e13a427acecb1a5e3b341388b98831f25ac41084f90d81055e0ab801d1d92059400e818f1531129e5a38f0682cb00740b2808b1e720594045801d1c56129c7648da3065213d4282cb471dd913d600e81650116129c7648e2b06523a8427a800913f2339227ac1652076022c0ab44a7803a059404584a711923bb40078ea10bfa40c46a644e194b6379a253c01d02ca022c0f6808b1181114e00e8e2a883f15f42bf8a430d7a091a136c5c310ae230c52184f904d910063428a03120509b60b485ed121a091c2be854a82cb09b40b28f1f1c621034076841f0d9d059620084531b0236246b481651b59114e20084531d1e382c04e8eaa88a710041368453094e389c270841f1bfd138615881e7040a283427080091971138682b88da894f0274791809d01da107c73a44539d8a114c70c4455855e0a9a229c0ed1ca2107e83385c310ae12241ff854d0a96107c3f5445184ce0452221c56d0a95100613684011b023a9c007905720ce3a646498ba288530c3c3314401801e) (ReplayFast.packedGroup 6 0x352a07ec0b90c3611b40cd82cf1096114c18f81ed06ea3bdc77789b509a21acc39b80fc86eb0d942e940c38d5a24d435740b98c3600240618e9f1dd602e4167884b12b23ca4134824b08a6216205cc0091dd6002c79580b9002617f457040b980123cbc775882b1cd2002c7b580b90fa6352a061c61b08da002c0cd82cf109625642f5837503da16cc326804308ea134406183bd115919362d985fb1de23e0c69e45fb86ca2344125437586ea066a2f5c61b08da3a943b485eb1a4a07b42bac5b31f05066e30d846d00160b9c0cd81ed0b661cec779836507923dac6a9419b85ce186c005819b1de63d2c7188a4509a215d47b582a1037e354a0cdc4db0e7616b40cd82a1116a1a8477b8717049917a624a8d5286eb0b3c42583750c36002c597804b0bd217ec0614645886623922e9c5b30ba5186e5358ea10c3605ec776461b80161da430d462199ca379c78c8b1f1e6d186e2fe8d4c867f0cfc733461985ce3a7a306c2e71d6518161e188ac8c07227c3cc460189b62a722fdc4d1130e09f22f5c769111616ea2f4c2cf00162c322cbc1d30b2e075a2f2c93d0dda3e2a2ecc6bb1e45174e4e3871e8b930ff449688468b770b3c05c458d86da0e2c49940b9801607f445683bd0171066e00581fd165e24040cd40b98096002c3e780b9164a07e201cc0d9007115fe2bb8c0f037910a621486648afb10c42198cf68aeb002c58687ce8a8b15144fb89fd0d261e1a2a2c2a10f0e1a6434b8ac684fb05cc13e816c8a571a44292c2e70012374c0748e0e85e7001c824422785e6089a05bc0b70569116e02880090a4a116c28f443f8aca10fc7c042e785ce3a9a292c51f08ab170c54a43ad914e0ba2173c2e709b6382c5228eaa85cf11546c084e7075a0b9c74743ad88aa360427381cd1d4201541d68b1b061a331a290c7eb0b86215c52084890a2a1834282cc110a95116e02a87e70fd6170c42b8a41116605b4170851488ab115426d81cd009a0eb47b68b1b16c232dc2bb8cca88ab073402683ad1d423db44d48cc6883312e44b143ad875a136c22a8504875b0eb4750440380aa10621d6ce9d044614a415d428f80aa296445b84ad075a16dc147855d08b6100a28fc5c30fd6215c52185150c560b8430684ef02da133c0c287ee85ef0a1c25a884505ee1fd228cc2e91386290c49f8514819b15dc06645179506144e14f874b07b20dba284c05106190e6e1cd88950a2913d602a83d507c20b6c40942cb899a270c2e08540839b3a9c74c81cd09ea136c28482af059514266b38a451b0d14167068a451d61073627a81cd0a0a002c7b58e9d09b611c424a8d131efe34aa282c9991d1d13d675084f51d560b546c044f5809e3db427a84fd998e382c21981bd1d5513e62e184f795b2243a27ac1cd1d3913b6029830c89d3122440d44a78866162a0e6cea7039a11562258222839b07347504453801640aa225c5651222102a21fcaf106a210fa213c2ab0ae907367538427081a112c74c81cd095a190c52c88b70736225416985150e6a002c201845b00321d6c0fc401d8aca21d4294806f15f6227c7c9845702620b4c139801c8897109c74c8ea50446112c692844d8aca3e4a225c26b16c629ac6c044498e4619e2213cea71d1e3a6422584270c76073602781cd1b01109e74c8449084e3a92225ce99089237442138ea5089603ac724444b895a215a213c2ab141a1fcc7248d251396315421584570b16104c6c084d1084d1126236840d064511062808620887b1c8c13580c71059109e2dd85010bf510962738578884710dc2c543f187e2295a02fc94b00bd107e08d86b8875b01541cd889500e10c8e74f8323075a3a821f8c4b5152a0a1c1f4c77b0d190eb674783f11d463a7421883ad07d236021d6cea313ae13443f58e49171a0eb474c43f187e236041f181c70f76170c2db85bd094a150472485e501d63744599813087e302241f88e49171a3a6402a80eb1ba210662b2800304e621d408e85bd0e0213340988b330a81100643886b887e3170c3f5885709a20b8c221841687d3013c09d43ad80aa228209cc20b02710dee21b83e908250dc624489f08683139c4eb43239d420aec7478e9f1d463a9c1918d8100a6170c1a088a11d390d0664e8a59198e3a9421b83ac8647139c173c2b1059722d475542bb93a63922147c04f0f7a046c2414277832e024a0cdc04b033509563ff84e3055e2c2c5d1424186ce0952104c1d904ad059624d8b9882af0134776412f9fce2ef2007c42b001d048e1348114819b0ca454d40bb81d607b2011c30b0b41003e1948f711faa1bda006c1e913f22872004c009001a1e7c0078e3500120034076902b1ce9003e0118123001202ec715800f0a121df428b87fd085615fc713812107e238ba007c0bb1c3e008c0918e2b001e38645df8bc30c9200240068e310556033439c8e27025e32e456e82ab132e3d8c1c3819f06f60d8417382090d3a19a43fd851e825f09dc4e740bb825e02ec0b2812f17160024006902b079504be007802302460024764812f0a121df428b87fd085615fc762812107e23b32097c023019a003c76281231d92002400680ed0c323942090c3dd01522e72066c009001a1e2c0ab844b167e2e1c292840302421092011c009001a008c0668e1f205600240458e2b0a1237fc1b285b30e3d0336004800d2056))) (q (ReplayFast.packedGroup 6 0x11dc24b848d08ea285c2d685b10ada15dc2b786290a961ddc26bc54d13e910d6670814319d103be26e865901de0b8658d8f1c81df1374236814102860b846228c491e4201d423a858b1e4616bc2d88587086a3dfc3da84d7061603ba32ccce119d22b1467545978b2e005407080330cc2196478c84331c5606f479c465980a6215c244843f08ef3c74790872308ee27c432c8ee88cc333b46728ce900a6215c24487230cfa11dc12f880719a9165e00a80e100661984206859709a21fac4b74597881a165c0288b1b0a3e3c62330c40d19ca1936029851e8b2f2c6c3308ee88b230144042448180a2201c162868304ba1ab450083690fe1005601983350029006e5608cb2802b038401980150a2a3ce47158a33124606f200ac0e10066005400d84810b2218e42cb8f328c7314a435080ad053223442ce45978b2e1a8427d8a988b2f09a414c86390a5215944348597081518e60568a990b3b014c2e18487090a13fc17184ab0a82152c397859d0f5d164679b85290d4237bc6aa8aa901d21642240cef51dda3bc429486a11bb62cf469e401b881a006c26884e712de3d247a18ef300a6170c39184810b2f122423b401b8b2e006c718864d1c5d165e7768e1f01d214a46ed401b81d229146f885291e71005600a80e1006601440958f3710d2006c162825d1c560d6c2cb84d10f461cdc38d4597948a3ce200dcf37006610344b78f3505ba162c215843715f6006a00ac0e119da339429486a102561454056896705323294674827100290e7636283730d121d843af839d126514560298b7c803702b400d44e983fe136c5b0873b17a2104c2b685ad091210ac2a5854d0dce1ba437d86510e42199c3468dc289af137439d8b6108e216b42b684890a96075c0ea82f10a9a097c0ff842b0dce1ba437d86510e4219d4333868d1c8110fe2748856802b005439189aa8257170c294845b05d21dcc27740e1806603846b78bdb17be32fc739812b1cce39d41a2c433082a06f458d8b1f07fa16142b9877509ae15443db412b81c239cc0f68cbf02560d147378695095a28c468e868f1b9d0d1673981ed048619b41348ae50e4639b400e8319015a373c14c830b002a26aa170cf1f02863cd2070c741087e1d040958033081a0b8428a80ed01c2012471381a1111a2a5425a860706ca22847168fcb03210386019812b05c2269428a859701da03847138433068a045412f82671aa621ec1b9434581da0d146188e2c868b0d146aa40e1848604f478e88d11aa20a6445d8433018e26c407088288b2f090c5d184a70b1d0646345837303211456091812a85c304ac17080eb0c72145409586950d02099c0d084ad1462165a34ac87703411a066a88d0f0ce312b4518463981da2b947168515803a256a1a2cd4f079e355a170c11504ce09a4652887719d104ae01982e1197e396c0f6812b068a399a095ce73006607b402a8cbf1ade103420182930a6a03240568dcf1cde34741858723018e09c441c812b13550b863a082e1087f00cc1f9c0ed029638aa1e7c43707e5006e2158f311bce0c2c4aa81ff0036199c31c888085c3236c01989a505c217fc1a2c05513510b86206840312b50a4e02a8b7c81a7034c34a83ce842b01244d44175886e08545e2414b89ba26d2023c95903f900ce0048e9f001205d43408009008e1b040ba82e11e4a338c1a2843f1e2e19c40c2818d0296145443c82930e661af42a68033107e0ff2019c293008a061436286871522151c0198c5b154d14567948185029621e47b48ae914dd10fe7758565135a3ca413484fb069b3bac42c824a868b002402386c102ea0b847928eeb1b423cac4b789b51cd22a2c244897104be1aea170c2f3009238a40768e69056f06142e1817102da0edc2c641758d8200240238eeb1b42352c0ba8f25056e1f5467142b784ce0adc59c8f16856f099c2b282b7081505d600481750012011c7758d4b04ce36840db8857056f122457e41b7801219c20bacce3061a014c3384047801236840ba8f25154237940db80470dea0adc7948e2901da39a40c2843f1e2e124c5458f2b0ee60d340b641b79e4a352c3388051061a338c06381b7058a201c532825d04be0da417083451e2e30c44728f27085600ca1a2c5650816122403342e19a963ca414f8a9d101a27320dbcf251e5625bc1a281b71e2d05d600486c102ea1a74338417580aa0c346718da11a96031c33885c30a521fac42b8a431e2e1a5c2448c311e4e185428a806505c205d40b646c180122af235ecaf1187e284235dcb631e5513ee022843e868b15941a2443f830a10fa1d3c035074d02161628a1b162a201c042825c856f011c15b828714ae21e427d8aee8d5705b417081688d4312bc42b414b87ce052c48f469d94ba012434e4535809212bc3808aab10ae047420187350a6a020a34ec51f10ae170c3b9880700fa05b234cc2710936019a34bc0550b86290c42b851f099e1dcc2f6816c8d2716a4234468589da396a046c6c501191a06441867191ea39a2334ca0b1cd1198678f864d1e391976114893911e1193e24a84931a5119361348b6282af013c0ab461b892a16920cdc5c3197903f66a88f4311da3c7205cc17b0c36002405c80fd1d3e3bac7978f270336338c57088e903fe19344c98f2a8c9b002441585eb911639a20cdc0091d3e002c10a88e91ed6) (q (ReplayFast.packedGroup 6 0x767c588950bc9005600a80471d4200746c08033029a3a8c26e82e70b12331c32e8abb1d49011e00a8033003a034474c804705ce0384751865d100a3a9415087f30255011e0688033002a007474c80e11d46331c21982e7135200040248d2507f62e5424480471d49038617389d71142233c2688053091211fc64985ad0e3d03460198015003a0fd4173840d01fa0aea00ec0151b0200cc00e8e9d00df03bc750401d802a3a740688ea500de3a6400e8cc7000e0bcc83380e11a49007600a8e9d003a3a8c0198437082613443f582ba803b00540688ea500de3a6401982e71d520c6400e8d25053213dc056826b0b3901be019840d0a6a01ba095c2f31a49023624a8d2a808f023402340fd90ae1a74240869681df0d2c11140e199262d0a068c033002a0b9c256864b081615842a3889c810b014c2e185290fd6215c27f84ef095605a40dd83d5032901be019801505ce0a4c02a812b058a299428988068063189c0704015806201bc6c98033002a02146d1800701a207b44418b6c81a307241b285d31b5101be0188033002a01bc6cf80851b46001c54988830b22340c4768da8810b1d042768d6e807b27146b74031802a001c019803d010a220c276803101a2164432e82ed09ba25f44eb8d4e81a300c40198015007a02142768883081a254c07788f1100a0eec28480d081df220c4eb8f311a9e23b479e4031807a0054077865d00660054037803d010a13b40188f1881df00cc00a806f007a02142768f1909ba220c6a480071e3600c42c88f211dd2099c23a824b15a61c5c18f87c51e4502160428033002a00f407780fd03da03b432e8e2b09ba0702042c0ef002a0bcc003808504260fac72d421381de00541798007010a03b421040ef806603bc0f680ed081a254c07e8015000e084c11489650825084e20689530383275c71640ef81fa00f400a803305e6070407788f1100a0eec06840ef8bc60d040778eee84232b3c736420f82963cd2077c0ef1a9d03f603785fe81a3034416c82f9044d03be1338b62807b005400380ef007a3bc42fe8d511106068201ec06f002a00cc07e820f028600f46a6888306ad00f6003849b0d322cec1fd80c51e6210ac114803c841f3c6426e8a9d1a92220c2ff40fd81de01bc019801501fa083c00382690422084c40282a116d1084e17987d51a9d084645080530689083e46d868481fb0bcc77487d51a9103be0378033002a001c0778f1d042e070479984dd13ae3cec1148a1b01f903be00a800701de286c58a822504520f3a077c01500de00cc0e08007042e03bc2068953157635340e18f3681df3c640778d48838301541864123960a399a077c4dd1539021602a808480df00cc00a806f04221034091862701c2083c0f688830a12340c3ea8d9281c303bc0704123802a01bc1088da51726369c0918da3041e07b444185091a0616646c98dab093223a40df8b4303ae2ad459e830904c601a410983a30e520702107c2110e81048e091821105c2083c6b741238422369c0198015000e10340918da312a62a7468188831525048e83390571ade048c6c9420f8d2208446d3801500de36945c78b93000e078c82b82f31b26340c2cc82df1686075c107835f067a2d1412443f3931e141a108c211002a001c01983f31106142419a82ec87e700542768211806608441f981ec879f0f0c1974211802a01bc0038033081a08441e7862701dd0f3e00a800705e6415c1e788e3068a396a1e7c015000e236c468834595ce22ec1254211881a415c108862701c10846824821111c639c45b18e5a842317ec46d420d9456075a077c3ed0c9612b423082d30f8d03861f6864b095a179423085e70e66269c1f0885a802b03840a08033002a2e4c5c78cab01de08347e68d9f1b5636b458d81bd082a0ff458f84d909a61ddc2c285510c5108361a28015195600cc1068dab1b5a0f3c6d286151b260844681847789820d76633840a842323a40df81ff054224e40fb420d802a369c019801519560d1434880ef08ee364c1348b8f1b5627c4224819d05be28fc2468211041a0d741b08fae88ef0054070834501de0144403825f1b56043c68184fb2052358a1a2c0ef08da00cc00a8cab081a254c1a28b1b1b3d0d1607780151b5200cc236840d12a60b746d583450cda104c2158afb1ac628ac814895504be13a21a2cda71b561c8c2098a9d0856340c57d84bf145602b43978a3481df00540778da285c3014c2e18dab0256296431c8d9281df03840198015195603bc21f8d9e81df14a4350812b1b56358c681868f1b250056019801501de0b8426e8345092e2c6c26e89d708ee339a24bc4dd19c2185c78d847788e2285c23a84890ada16b4193434580660b8426e80ef002a0d1458d80319e3e13742388475142e12242d6856d0bb200c42a5434599c233ac26e8cef05aa22d44768cd50542211465242e181de005401980e105c211dc24b843f1e6e314c6278141068a3ce224bcf190b86215c54a84890902352477480c704ce019a23bcce119ca170c3f5885709a213fc244811b13ae339c2ab850485c30384077801500660b8423b843f094e3cd223bc0331e3e3c8c03a84358aee389a170c0e100661034670852119c903be00a80330b2e137421a82e101c20054019859701de050c26e8a9d1a9201140a08f210e46312462284dd1e46) (ReplayFast.packedGroup 6 0x1024244804b08d2166c1f0404b8096005a220c1930aca002422080fd146212dc204869302220c1c0ea8207040a339a07ec193088200cc0b0856500121294204859b01fa11a2252cafb146214dc2524441832600cc0308afb113e115c22082df048e012e26c804b035a16fc46f83d70a0d13662b281138262044c7dd444195f6115c2b2840b113e00cc0b08009079a16042524193806605842b28009111607b45188409091210ac0c9844108bb15b412884150b663aca220c16107c320442d6825188e63a820c9c565081200cc44580091ece10ac518848902c207b41f0856d04a216cc0c943e18aca00cc7b38a310912058440885ad04a311cc2204193882a3c920b0c56510ea14a464e8507089a044e1ef813103260d44089403380c201bc01982510aca102451884ad096e26b400481e30022000c02b83e1080a11a4086859b02c220421f0ca31095a15944d681e3001200440018057081210ac25b82df04c6005c2df854b0ada105426c8eea84a315940198409085628c425689ad05be01bc03080091ece039c03985bf0a9615b420a8d4b1e4e2d0477540738aca015c22e813080670184019825100e618bc31e83e1097228c21f0c1e30aca0024008837f0006015c0b085810a9501ce1288033046e01842b281e3080a04341f080090022000c0398a3087c31594202810d0012078c1f084598022000a1f0c057030e132c51842518aca094422c840884a328c403080330a120f84244825087c315948188af10d7a28440c2802507c22ba47f94251806608dc0f68ac304a114262528009146212f61e68809099512965188a39102111760168002806708dc030803308ba1294518445d8a5221d42b2840502ee044409883e715d20124257901a880b00243498afa806708dc037806100120c6422684051e4e081c01984bd1e5110162b685650bb6105218cc56506322bec408845d05a50c6622c84a5080908de0f1816395f6115c2b28f670816227c00480110006058c1bf85ed00e6132a0b1cafb08ae15947b3840b113e21d418c852905a604c42a58fb915b60f7c4838f8080c31594004823700c201bc48c850905be28c425b84ad08121224234862d0b3616a44089001021a16b40b186d108e61832284c06100de246428383df07ce0f5c00485650c32013416486d104b20dbc35e829e80c308dc28480608a0f15940bb8b331f7101862838009046e018419a8f2f1c522f5479340619b5a01846d245078a0e08dc284c04d1232232c6738cef17aa32e2283c009045208dc220c56b1e7109460048f250aca102c204842b08b2117420a84130ada13442ef8811048e182448e8952846f002412884410c32002412882370aca2bec026842b1ece14142b688cb09ef1054671444195f6115c2b2840b113e0024164839d0bbe204400b832d0c121aca1cec73f0b0108de2b28afb04a208dc750804d0aca3d9c4658ce4846f102c220823684a3002412882290aca102c2448f6703c6004481d8ac303d9098e57d845705be005c2b2840b00121b1438888110ece098a128c009045201bc2b28f6704a213dc4f68da284a3141c57d845705be005c00482290aca3d9c0f18f3500220e7427782510005141e00482290aca102c57d84571ece227c0f182168a0b159420584890ae1085e0048011042e0f34265845f8b02177a13cc2790eb90b2e0089056846f12ac02a863b08be08dc165878f0a033eec09842cb8c5a14041654441895e110438044fb9c5633943968f3889ef33d44ea8db486d33ce41948e2a82670da4085813303e113be1ee8613154913b62108016892f125c77544e98096237a26ccd4b0e1a3caa25fcf771ede11a225ec05d1b4a2d0468144979b260cd4776448d89b62aca240c3351b2511fe8118da288c3408c6d04421896e258a201c2d10e861ab21f5d0231ad10f3e8118da68777122408a83a390a61c7219ec9f1067a2e6479f435f9e562834734402b805621fa192cb811b510bee0f081df064a0bec0b8435d9e5a3cfc7a6833919d90d5e7928f3915ea3cc21a2c1df03ba0c1c12f8936867b3cd47a483098f221f7c391848904be19f217cc94b00a2068c12e82ed84f20da40f840858d420212018c009006104be1fa812e823b002408e4039800a00e2137c841002902e605c8014846308c413742e1801208a2037c06f1b0103e637e8fef01f21b8a0a3c62b028d0b7e25e856908150a4e08d82928533137423a411b89fe1b141528bf10b4e2a8c08d8ba90f7d0a4e4e1812104c718245ce425383ce252409d4237894a12ac00bc945002e091a037c06f044908a62948402838313fc4e1406f80de11b4004801506463aac0e08e8e844f12b41ae408d886e094a037c06f011a08960048e9e8427157c09841c987ba2a9427f80ef92761d1a046ce9d002a07240468eab01de0706705800f8aee003c0de40ef81de002419140ef8286285c75c85771c25023600a81c9011a3aac004832305ce0624705408d83823a6417384dd13ae03bc75b8225011a11c2077c1c11d320b9c004821308da1b14587848906e61a1c14280ee844b1b1452b8287176a05e2109c4dd13ae3dec70841c9802a3a3a0e0c0151d1e3aac4488b46829b15dc58e412b8a5608da07ec62f0b0103be399862b0c6e143c09040e186b628fa068c469112a3192023c60b037500ce6a08a071e01))))) (q (q (q (ReplayFast.packedGroup 6 0x33bc4af8ce681f70184182830300662c6c21988f309a20ff41fd856d0a9a12242a5818301f6156c346825f04920a8405f86bf0d6604a40b1430599aa34f43228eec86070e640f8811919d23294165cb4d1f050466219811883e333545648ef080c300240198061051a021c0d7804f135233546768ce9197e0d9450689e30f2e33aa0d7c5c305c1018600b8033009e06bc00489a9027633543c28b8119ce33ac118830500c106be4d48cd519da33a411d8ca4827304a40f88cd482532c6c21984db11ca354a08ccac911ca354207ec6b30d5e1afc2ad80be803f0614219854707f62bc42448129003e0202019c03302720c0c0198009002e03f46558d9f1b423f344638d03038a23946d3877f1b4503f60f181390066002400b82cb035e046407e831b1e2e338478c8f1b09ba185a18dc017027200cc00488c7063506be16581390012005c0d78f171e320e960a58e66835f04e401988c70012005c1d282830b9a07840ff87610d8a254c0d7847110aa17a21d2c00906370c6c7928e6907ee3ca218dc31b09ba0e666728f33038a353218dc31b08e22c6c55d88ea86373c647928b1b19c90c0e437834c81fb231c14185cd0ec20c0c07e42cb83c600cc00482ca8273078c01980090635023e02880090a3d00ce0af8033001204e404788591f423682047c139011e005c8118da519563f346d5820b070b401c6d64139811e00247758cd51b2604e4777408f8012023c2308033011e005c1c28cab1ade3f341b28b8f172636ac1fe824d16363d8c2a782a109a236a41fd83dd09d6278c6d34385a046023e66a8d9300123bac21982311636134426e84e7011e3bb477981ff1352077441a81610092202a032c00900c90dfe17085ad119a408c18082911b4d00ce00481e3006601960089030806705040f18033001203c401b837f08c201921bfc01706fe408c6818fcd11c90dfe1bf8cd480cb30b46cb8d411866336424a80c708e611c42d785b109aa2bf403288e5070a10ec0bf437f88662c6c26e88e51a0100ce004803286af3c744f18f20814b029443f434d86221c1c0ef402b8056077a195c7610dae1d5431b8c8f11c10bb612e82ed04b10c6e028845880c3327411881e1123e0e640e3850300c201f440543058d8a1d840ec830511090c666d58b8d1ce501860308c00860b046c1f2430185c225c42d6884285c306140228c5f154d0a36189828d03c10afe63f823e84c70a4406086c50ec10296611891e810f021c824888d014a207a128d0231b4908de3618e32842f2b346d241f1970233aa0d8c6c5046628a433141af9e4a368c6a68ce50c623cd20c9c95308e22aec53c41819b26050c77841639dda2e0479a416197e20c3c152415f802e0422089cb2d1e35042677490231b3d03f6383823e81cf2e24115888903e1021e1d2888d103e261454a407985420b4415f81e703e207fc41a406184620b4415f8885075500d61838c2080670044833402d821200d404340178aca00cc00b802d1ede0184039caf10f2a2842030c017005a3dbc2b28aff146212bc204853700c212fc2cd807880c300cc5188565002e00b47b780190f2a043451681dd03fe0c4c18888c7027a078c19884090a6e180c3b1865f0362100c1958b85078d00b60198a31002e12bc4638565081214dc244800900c200b401b807308c2057a016c56520622bc4016840480e700cc5188017095e231c2b2840908561224089803680c300cc00b8a37046d00de23f8eec803328c40f08a2d1f01005e2b28409146214dc2448009006e01cc00b84690b3620442d6847306ad005e0198a310aca102429b8019006e227c180804b002e13642ef80092071005e2b28409146214dc1728017035a16fc27490350a960ed43f680be806f00cc00c804b0aca10245188537091200240f1888b11123274002813d00c2060416f810d01ce00dc19881dd0d06221420181b106560f1c15080fd1e4a2164126815f9586397a07ec033111228c42b284090a6e006464e8061111600140c0810d006e077444281e30662012c09e82df01ce06c4341840306560f1c150825f0856122407e811388e616b4221841481fb092420a8f0b0aee3882025c565081228c4004804d1232069c03984a5079a2f8200cc565081228c429b800903c6012c00c8469080a18d42cd810d026220440088c6c803300cc02581e301fa058c44f82310aca1024518853700120b7c131801706560b5c00c8501035e00441bf833102be0f1a00cc943110a00640ee40fd913e15940198409146214dc025807303c60c1410b40738aca21d42948112809700cc2b28409085628c429b80090096018416f80e701fa01cc2df854b0ada1054230849681fb17340d480370261018600484bd0949012e00480330aca102421588750a520b8418c81310ada00dc0ee825f082a0d32019c565001200cc0b081930096141c0c683df0d7a018403c8a31097210242cd846880f315940048afb1462400425c904080c3064c01981610aca012c28383df0d7a07b40c6800915f6227c205842b06fe122403c806108ba064c01981610aca012c28383df0d7a0634205889f06fe01e403088110b5a1594205848904a1018657d8457113e091c215800900c215b418d8611017e0a840f3820509ed01860b0850509f5012e0c9803302c201842b28009088203f416f8a31096e) (ReplayFast.packedGroup 6 0x8ec14e8ddb1dea3bc408c8ee8857f35346f38f191e6e0464799429d803e08ec14e849505960ffc7a285551bd50a761658f1c8477343c6aa8d511a923fa42fa40b5816a00dc0048eed1dd634f477884810aea222c72d40b5806e007c046801f053a222c54c848b047602d407585751bd50a768118d0308fe029c1b583ce8477353c6a68d511a3a2b0c58b8114810f1284043422d845a1e24366830f0cc9021e043881f029e22347bb8bf8803b12b400e840b0aa61dc2118c6cd045a0a72109c1e10e560772105c8a31166102a0f8c0e91c4906be39180f882131c8c37440fd8b6611cc244811504be1dc2046c5f114c6213461040798466298c6108835109a0c5c1a982a4806f04240048079003e023424880fd035e00f46ed81a3006d00f600f80fd034600f45918fa1117609ac4f041af8a2a0fca07ec04f025203f41f941a380a603f643a85c305f6213464487d702e1023600f8a3d011a03f40afc01f0243408c6b140fd811a03a41f540a7a04636aa046c07902be007c2458a99011a029a05acd1d06d639ba053c5b506d6047a046c01f07e6007c55e848d011a03a46f68b49014e320c6f4408d803e2af47188b49014e023471640a7a056108444f80a7016a0b440588b9d0242182427440a781fa13bc1ce82470b72177c053419381d639ca0c0c0eb1ccd0346256864b044e0fb4068840a82c7140c1f18c01173a1824054415f803e1242094c4ad0c8104662aa817c80f301e400f86c081f704646594079803e01e407d8ca51966339424a85f519d903ee00f80fb00f2007c094815f1bce26dc6e74129838a01e400f812902bf2c7c0abc43311ca3cda094cde71bd6125458788cf17a211c46b18de91bda13441f28b9d0d7e1d1c2df84e880f301e4084411981d632fa084c01f003503ee6878b1f1aa901e603c843f003e26a40279023007901e666a801f087e22f201bc0eb1cb5007e01b8009002e3c5c01b801f00f23dbc463815e80f3005c01b801f00f23c6407d89191712367c790812900a20e9207dc017006e3ba400b8037003e408c6cf888b0bfd01e600b8037003e222464e80fb171201e42ff40fb802e00dc00f8c9d0211039e6818b8d1a3900de00f80e7118e3dbc00481af02ae007c07388c702323dbc07d8163029e07fc11980370302369421883848303408c5f582f082c7007c07388c70232055c7b780370302408c6b783f71b4d055e073801f2062055c0a78291004e17ba0abc01f01ce231c08c828d1ede00dc1bf81808233007c07388c71ede00240d7801f01ce231c004808700923dbc09c816309a204644e48487090616f4169855f026a043403e8a630a45046608c902309ce3bca08cc3251b2503ee18c8ef481cf007c4448009002e055c48c8b8901ce352c79681931cd2068c3bf80fb20ad039e00b801f1112055c48c8b890326039c10581191a0635340a58d1c8233007c08c81a10506173453181e103fe1d8435a88d906b2414c71641199676126c4f8825f14c61652073c01f002e22240ab89191712064c019822b01ce1dfc02a905712762074015811903b206c409d842b08622ecc2ca41b1978e2f2c2664193801206a417c807909921cc44a9819305ba3cdc6a688691e66126c56841a3936e3c920abc1a303e2007c7b68157193a0224444801304162e04109801f0012005c46c85e303620cfc07683650ba638aa109c21304760682109cd511a9a0fdc4ae420b9e6e35544db8e7282af34f472d89b702ad07c60d188dd20462a4a0d1c01f111600240d7801f1116068c01b888903e2082c6c98d03170212546d488cf03623692105d02313222c3a0f8c1a3003e222c01b8181204636ac681823b1b4d068e00f888b0012068c0d7cda120463baa0d1c01f0307222c3f584d10272058e5228ef7204636b209cc3eb1c3d046602a800912961acc35c84ff08be1eca019c135006501e63bf82f9011d00ce31a8212803f00cc00b801f00f23c8402681a700123c5c0018b8902323c644638129834e3c746a48fe9021e2f4412f81a31e3d046678e8f21103a097c4f88489099a0ba442b80b50b5a219c1ab40798066007c02681a70012000c03c8f2d01f73ca440e88c704be245c6a54079803e2e24019804d0006069c03c812901f6231c0d1839904be04642238cec825304a465c8ce51efe33ba094cb1b118e136c1cc40fb9e863cd45648cea80f326a440e88c719da33a412f89171949007e00b801f1c4e338477480fb00f23c640048f1713323c7c79181bd031220fa07dc017003e3c840048f171dd23c7439180791e32109c55a8f1f1a920a3407d8e670b1e16cc4f140fb8e460b8418085ad04be11d438c824907f2112203cc017003e3ba40198b810bfe3c7c030c5c307c5007e004801f1e5a338c7148eeb01da39a40308f2917023cac7978f710312082c793406180123bac39182f51a960a3417081af0b5a2334792401f80c203ec146818d0e66007c0a780c105220c440ff81e303d2079c1508079033e04a46728ceb0f9a0afa094c43317f60fea03cccd51c3e10cc5d388f2803f03ec0c6828d00c200cc094801f19da33a4672841b0926097c5618301197d007e0218b1b086623cc26883fd0ada15342a5801f200218bc3048b810bc61acc48e823100f104a60f88eec81f7018418180fb19ca329409c849511ca233c238842b081e)) (q (ReplayFast.packedGroup 6 0x3a44aa82071c59029e1c38b8319d5027e00d820511d216d204dc01f002e088a04bcf191e2e266478f40798b6a1c3404f40378b6600da01cc01f044500de1b2815b158500d615c846a803f002400f88c7006d007e01c8035003e379201cc213007200d401b801f00f21dfc6f54079807201e401a8037003e025c02a8d0f1bc6126c4f888a104be298c6f44097807201e401b8035003e015465989a91bc501e601a801f1bde00dc02a8129006a007c6f58309006d00e600f8039006a37ba01cc039003e07740ff87d7006e2e1412b4039806e0a0c12f8035003e379c6f5810f1a1d00d601b88c7001200d401c8f2d1e9a003c7194039806a00e401b805500f23cb44508f3e80f300e401b8f210cfe1e4404b8192806b01e401a803704f200e41418c7303c61f041da809b05b60154094801f157e1554053878d07221e7447040a78b86215c05b87ea81371b1460e403580f2029c2aa80351e5205f46a54035806e00e42aa8055006a046404d40359aa226a408480351949029e01b803901e600dc01c8055014e06042e188570242290c4f284ce814f19fc3c887df0912025c12f89f1014d01e603c80390246049c3bf8036824f15546a7817d1e75048e01b803900aa048c0948f1a824700dc01c8f1b06123cea03cc039006e048c03c80370072015400f81a70d22049c0c087910fbe122412f80eb173239ba093c055011e170c42b87eb056a02cc833407980f200e401b81238a5a15546a5877f02fa3ca2090c0eb1cce170c3f588990a95044e2de81c080f300dc01c807901e7015478b87910fbe04a4244825f13e23ca203cc03900f200dc02a846d1e3e1e443ef81290912097c19e8f42812f170c171854a80f300dc01c801f01d203ac03c8491193a02146ff407980aa01e4094828319c231cc150811280f3059c03c809706f6338204bc7910fbe122412f809715fa27c4674409793e2369a03ccd490612354201cc037118e00dc01c807903263cdc6aa8f21092a00247968051012e0a0c12c88ed161e3d241648daa812f3cdc6aa8f2100123cb47a28abb02ae137407e888b1b5501e603c8097007e06a401b40978072025c00f85c712d2048a04bc037035201e603c8039003e0afa03cc01f007208ec03c8fa9092101e64f585f51e3900e601c88f680c71f5c5274039806e007c01c82830b9a1f5c0ff8b85155900e601b800900723c946a58f291f06043c2d9825f1cd2207481d403980721534204840b085614dc20a84cb0ada177a01cc09b006e007c084830703c2097c13f820b0e62042439189f1060e03cc07a848903be218c1be8406806f002401b8039003e376a01cc0371dd601e401b8063010e3bc477a87230242025c2d0852d0071048601b80631dea335458f8097888a3ba201cc30718423bba01bc097003e018c01c8087006e3274090409780c600e40438078807300e400f8deb024e025c0048de4812f018c04b801f2046358c0248de31352327465941278072007c6f58063088a025e00f90231ac600dc687888b02ba2d0a01ec0971f2500e6004803d00c600e47948f2d0e4617d42d0848920460c1c6d081df038e07fc0cf8f2a8073018c03c804900b200f481180eb007226a4093895d00120124445851e824f33ac6768ce9033e15540ff8fdd021100e6031804907ea007c4d488a1027603e40c18d6f007239b207cccbf00c23f32053c0eb1cdd01e603c8036807b018c01e80a72046367c71380f907c63c7c5c58f2281f316b42e1858f06ad029e2228062812f15743508875095e1ef4430873501b6229a01ec01f092200f4031408d829e0a4426083a707dd018e031829c807308cc610883500720d4418b406380c6023203bc299142e13745878097013212240628153024e40646ff406380ee0024031801f014e03e4060814f052208bc1198317072a009c7b78461003e04e412890230862358c3d88daa8273367c2c78fa0804f40c40138ff281f3029c00f90231ede367c6b18dab1f52369a053d023146e187c0098059003e3dbc10b80a71ac6369c39180f91b5901de0318077029e03041a781e3003e26cc11f826303fe04e40cf8dec827303a453e40b599c626646754077816a002400f80771bd237946e4800f1be101de004807701fa04e47948f2d1f523c5a09cc0e91c4e2b2458f8f4481fb33a46768fa919c101de0048aa1016a018c2469023003e03a471684190c0635a40218e3107e6142c2df81ad11be05cc0b683b50fae01dc05f40b58012007c05a80fd1bd637946598ac91bc503f6004801f1bca32cc246837b1bd902d63248009016a0b4419c835d035e33a205ac0091541018e14e8063011b007c54c40638012018a03cc01f01d20fcc445813880c72e0401b8063003e02346f480791bd9023605a80370596018c046801f204603f424a85f50915023600f808d20463694445821080c702d4165803700c6007c811815f1bca07946f1415f82be3cb44b48f1682bf079407ec1811116367a031c01f00c6057c44580fd1b9d018e16882f900c6084e00f848a80c71bf407c82130e9e1c9c392825f0496092403183610e261c5415187c50de611cc19085730ade123c3dc42f988c203f42f542d1803e2d22165c037003e352c6aa82cb1a9e01e45c08d528597007c68790231a0614b44458d4901fa347214ec01f147902d605a801f057e) (q (ReplayFast.packedGroup 6 0x57e518856505ca143205bc015016e3622039c56500e5057602a80491a01023621984371b5d00b604680c1029e0fbc2608291005a26b20adc2210b99055e2e180530a52296435081a282a70a3417041519f7e0fca0a4c163064504e600f8ea0818f362c0638d308253367c1788f18824f0d441aa81de8133133c04c412180aa0b1453281210e9624ec1b740ef822603ba072c1671392246c25780e50759048e1668fc30785048605c8807058a097441889470f45046610e8fbf03ee04161bb81de81f3231c05c40f5843e1eac0ef826f068e0b0c0fa406b86f201545dd828318e61f044b080f500d6087419581da81eb0a0c3ab88e081df015407a8807058a1d2c41880ef01f1040e639875b0d11017e32d82e8806b01540e48035046a0a4a01ac2c700aa017c14280350f81022e04582ef111a12d414384ff032103fe44f854114e503f63f585c310ae13c40b48187099d03ee55283b9016903e602a8c3c81eb1e8400a40e184420382079c08b01a1039e400888516050386152894f02c1036e5f88c15133e08cc11a85a30b5605da018c4ad14e600c206cc221104a03640ef883504620a6a06cc22104720a944a7830e81ab10e43af8372816b13bc3a38aa4815f13fc02985c1090d02ae75d82a71ca1029e05781de813f0b2436881670a060f8c0028a66813312144c0848280f309c4312406180aa190c45b828f0735017642284b5111a1fd417b80d90155010e1ee8a510d5d0086004800d8086008403c80611a9600341af85c3152a3ca402e82691b422e0c570400d8086003403c8099008601846a580790042090c04f8da100fe21647d0409f9a960f6c5708b671e510266796801f00da37947c481d712ee17d4793825f12fe3ca2030c0790042010c133870d1646045479586cf00c23682010c0431e4a02640218d4b00f20034121898b1e5200846d082a916461f8c7d081e704be3c9c42c81ff008a09540818f2a8043010c03c800d13163ca4570897b17062cac0108f2b04be0a843e68f268133010c792800d003e125456181ed00f2099c02188e9164608146d0888b19c501e600f80431d3d01de1b28e7080cf183c2ac4043801a036c021806700ee035403c807f15263e845a38365131a39d203fc049030a170c35540798092090c64e8cb901da0adc65f407781b60034021807700f209a412f80670092047c44684b5152a228430388570322084203bc067009201dc4d48f6f01f501de02485c31ede26a454a8ced196625dc674406780ce01dc03f80e704ce2c8c08a8d6e80ff014c03f826703ae0c1c42b84890b4901fe68182a916461f8c4688d4f04a627b46a94077809e02241fa8f6d1352329413380a7022a03e409d4067803e019c03c826700ed01e6591820c80ef3554687870312aa14b42aa87b10dce07fc6068d4e80cf027c009808900ce01dc13383c9117e075a03bcd0f01d62572033c5c307c601e2021c00d01b601dc033809900fe368c0218f6d01aa339203fcb8d1cd6011403f4099801a036c00f80b503da038404c8ac3131616cc1b2811509120e8c6d340b5801a036c03b806701aa0164022807f0132262c4cc8da71b5235a46d681890a4e085a04cc00d01b601dc03380d500b23dbc65c80b519da262c6748099031233ba04cc3f5042e260c2e4409792f23e22033c0671a9a099c5918b83022a368c672888b1cd5019e07882430132019c681898b1aa2355c04b8d1d04ea16cc1dd8ac2812f222c65282051ee2345a03bc00d01b6090c00f81e3015a025c03b8de71e6e25dc4aa87b1163e14b41858f3303fe10ac6728f3117e2312c4a98f3505ba0b5c15589d880ef003406d809701e62d4c1548b231f422d1c12f807681e7003406d805901123dbc07989f901fe130a079c00d01b60fd405a896719663e240eb81d501e603f204bc4e1012e02661548b2309ba0a641788b0f1f422d1c43e81bf04ca098404c85cb0bee10bc21683a1066e2dbc5b587b8812f03d404b806681eb027c00983f5003e08ec38189991f12075c0ea8d5301e725b410b40e189ba054206dc01f001a0aec037888b09f901fe0c282a916463e8412f835b00fe1f2c062827681af028406d86a502d90356102843306c611ea033c26711d225f424a806700d22e841e48b8303ae080426980d50292173c1c0810502fd025e133849500d203d40eb400d8486007c0f1800d00de035c6cf882f012e017478e824316460934133858f08aa352204bc00d01ae367c00f806f1e2e3c6402e8f1d0fc63c6c517809681af035c00b8abc81af038400f800d00de035c02e80f3095a215c00b801f01c2003403780d700ba03cc43b84ad0fc60844539809e81e7005c08f40e1801a035c070801f00de046415480170486078c05680f305ae0b744a989d882330aa459181d103cd03ce3f18b2304ce03cc23b83351e6103ce6a68a2f1a9d038600f806f00ba0cd479940d7801a02de00b8b52813712bc0248400801b007c0068f231d3a026c59082051ee2389a04dc01f1d3a090c13383c91706163c4458ce0801b005c0068c9d013600f400b809e8137007c00b861909f20f8a006c017003e026c006888b1ede07b42288af6801b026c00b809f002e026c0068abd0832180c05b8a99169211dc06b800f1c6102de021801707e62d240d685bf001e05cc0708e2e801b005c006835d0986) (ReplayFast.packedGroup 6 0x3be76981f31d9d016e76886e11d9e3b4c39c871a804f01ac0b0877f00aa3b44044825f01c612241ff83fb0962096c004802702aa15ec344805b0d6a074436f86551d95038e07782e8804f015412d84b1004e05e202dc25f00aa096c1ad8c0504b20fc439e8113083e0ae431a863d0b06038c0aa81030d1a270c3f584890b5a151c2a4878d07f60ffc2fa871d07be2b5c1c786db0e121b7441b88af147617e428e805a81df01541f4825a811301ac0b08ec480d702e403580ef01720de40d88089024202c40ad4089801202e407c80f506f202240bd81b100aa037c0b980c91b5636940c18db91a0e2c9c391867909be19da0c1cda70e8233f46bd8ca9038a1adc21b8d710cae045e0ff8344811302e40448173022d02c610e80b08303301c4eb8d3309363b720bfc00310ea09cc2b285290b7a04c45998541146100f6226803c82a30544176417380121932073c0e719290186004806082e30f9c116416d803e38620a8c05102a10576027815c82d7007c76440a38042028a0adcb5106ce24aa0a9c01f1d31054613f8240828f38640108e1e8267002471441178266045c2ff8009043a231c02a80f50242051c0018b89103a298405241338266077a0a3c0550cd222841084133826601ac463805506f2051c0a981511149054e24f81f6828f0cec0d9413380aa1e3456b81da82430de402a815b024206c441282210cc620c44a788a4822f1e4433f818f011208a41f9410b84ce045c30d40c5906a0312006c01f001a3a62083c0010016274402381bb0c560652082cf271a963c5c792878511c9037610d81dc81af088450484630cc5031600581df05b20f5c18b40bf8442041414a40b79e5a3cbc5888f268163253c33140a188a60fca01bc0371e85024e70c80091d8e02046ec85650812242c769408181d2386203fc0b91bb101ee0108eec80e31cb479740659e561ce4797402980423b1a013c53900e100960c28045206200942e1807f154e05b444583b70b1a02cc4e14025a062061405085630abe00940138ff300f62a9c1c682e1008a061481880a10ac6157c0128027010200a40d682470a7206ac05880b30012222c548800b0aca1abc3a48065199e3b3c2a28ec708663b12032c025030a40c405085630abe009c7f98565008a0204140848904be153402c806480f7151c050406580120ffc03282e71d5901965c18b20805301140c290310142158c2af8025004e02047f9888b0f9605b419680bf049e0ed42c64027808a035a012d031030a011403280dd00de009c12f802901020094526810a805302840228065030a158c2b280270abe037403d802901260a1c262862f02e5024e049838d18c1024e0c28045154e011c2df83d507b212ec14b40298abe061402287cb02da0e342df831d0976051c13d8133020e072a013c0dd00de011403280b70142157c2b185650a9a40c400481850bde25c40b8816b004e031401484890216131412385bf154e05b41c58197062a0b841a988450cce0a8404981e707fe081c7a88f4f161e36ba049c0931b110376032818501ba009c0ee40dd816e007c764804500ca02842af8563030a0a040a985ad0b7e091c06e87c880cb02dc0324147871a2d941b640b7808a00541868147016e0a441ec8878828f011418680a10aca06140a381738a8e05a20b5c5ef0a7625c2050c0a102e605aa050c8c714222bc41a89031030a01140c0897102e2028424487cb02da1d141c585ad07b21af4577801f001605fa0c0ca1115e20d44818825f0302002c0b9801f051206ac3e5835b04963aea0c0ca1115e20d440c28045030200540ec828907a20f040fb418180ca28441c982e10b7e16b45789031030a01141868f6f004a04d40408489097605dc1ec8297003e05fe2398ec882ef0db402340a1830a01142f7817101422bbc7dc83d9169d05ce5088af106a240c435e8fc907162a3a0b8c0450bde0094001416b808a1af40c28a1107aa0e2c02341678b7e06b481a4127824e3ee20b1c3351b11058625688570ce2113a053c54d081210ac18386df014d011e0b8804702d5039e0738edb09c63b7a073c4e709ba3b82068c2e71d25023631e870b0f5900b600a8b7f1956030c068802d002a039c046841309a205843f58a9282c3030c206802d12a5039e00e80e681a3030c016801501a2235c0008b7d01cf36a46d1844b16a5034665580c3005a36a46cf8b1b1526134426d87eb1b45030e0048da0805b2d4c00a80b7001200547df83d9059a00b40ee81f703f20efc1de83b300021acc35685330d062a4c0b5827d10ae0d0c156402d859a0f5401680151f7e00245bf81ff0442034414881d9123e02946d5818701861ccc35a86870d5a1abc2978767098e0ee41e2847902e5034600a822103fe00b40048b7f03c21d846d586b50187030c82986571b7a297c6d940c39b6e36bc6b58dc514be06f2016c015016e00b457d40b79f7e221407381dc805b00540048b7f01a200b405b800105be0f5439980c302c212dc63140c3859a07740fb80c30d0628c20b0c2cd002a3efc7dd842b1b5607fc11084690ace0d0c20581310d6612241dc83c502e616b46d2900708e6370205bc01516fe03447df803b11ae039c16681fd01860efc36386b30aca0d0c234840880e701cc0048da119562b246cf4073952602dc0b0807316a50586236866d16a6)))) (q (q (ReplayFast.packedGroup 6 0x3346d6405d804e008c02e8017006a024478f8e31007e1772048c0270046017400b803500ea3e1c1588c970bb21bc401f88d880e332e40768cbe807f1fac42b85c309a2122420b84b307fd008e03880231e66009c01f8f31040e27bc4ab403f804e00d479c800f1c55008e0138071007e00d479b8023040e10c404b892c804700d4038803f1e6e008c6f38f311e7202440de8e2a81233ce4013842b0866339406d89191e6a10946d14023804640a452585f4807f009c0388f371e32005c6f3803f2052014412f825905420da40f540718272009a01ac0091e4a002401a80851e5602446718e29004e00240384091804e002402a8f6d018638a404e8f2e810b009c00f8224806b009c00f8009013e01bc0488085006a3ca478b8f2d12ee070c6f280251a9500d6013801f013e01bc02a88cb004e007c04f806f00aa0024671803512ae3c9a048c691001223d43674061812201840138f4b065238c2030c091004e018407781eb05423d2412c825f2051024600480610922024402e8f25004e03bc79788cb015a2b844a985791b4102b624a85f51e590246013805d01223ce40668e2a81230184248802701de136c09f8b1b12fa024410b84251e81024601384db163625f4056809101f236aa056c41308560c2c2aa90290dce255412f86fb03fe096433582a117ad02460818cec80c3009c00f852480bb03bc013801f025602b401380e703c6017402a80610fd6215c2e182b50166415a030c0ad00c203bc080825f004e31cc07182a1091207ac04886a9065220f2048c3ff0aaa032c5aa8090819703ac74640ad815a032c004845b0cd1032e056802701de007c09589250196327467140cb80aa0292056c0fd015a009c00f82e700aa03bc46580cb0202047c0978b21024225dc7b78ce8825f03ac1388e6e824335244bb8d50823f3d14676827102073dbc6aa40cb81de009c00f82e703c6032c12f8101a052064a07ec0ad004e007c173805508b61fac42b85c309a213cc2448957082e104c465856d0856152c2ef854d1572168c26783ff0f262b7a056c027003e0b9c07780ad11ee032659e811e815b009c00f80ad00aa032407782e701fa0c2c0eb825f023e1f04391810912a203dc25784ab08ce22c207ec0ef01d635543508e7281df00240778de481f3136c4ee40ef804e37b46f880cd1b91039e22d83f2814b232c013409586761f62015c53d0da9009e01580a5004e2a62015c009014a2af405283f300a2000c05280950056002c4368b53023e050c19a849081a333ec67a8caf19ee0ea467c40c79c5633947988f39029a3c92052c095118e00ac05287650129029606380010056025400383d507ae0b04068815101490346063800100560b0412c809503b2031c000802b058209741d981f6818f000c0288095005600ec1a68b890eca2dfc17580a505820ecc1044095817200aa046c095044210a4614808d1fbd026631e870a812b02c44a78c290f5901ae0398da680c734bc012807e80570024763802b00c63b12015c02b004e3b240b182c90da22cdc2b284090856104c20a84d10ada1acc251881080c700ac0138ec900c63624368873d06b6097c04a843316360fec1fe846f092a01ac0eb8ed10dc21c7204ac0631b120134047cf6d199d01ae0138ec9092601ac6918283025d01ae14082871d2d012e26e8abb0095018e0138ec90056050c59b804b89ba11c414c8a1713ae122424a85ad0ada16cc2a5804b18ce395c012812e809734d40128e5480573b44015804b004e2cdc3a6802503d9012e0138ec91d9e136c59b844b16c21cec238856d0b5a12247f3854b1d9a319435a869b0e723b4a015c0271d9200ac463806b1dae058c69c80271d9201340258063034e097c0878ee480d7231c01580271d92136c035808f1db2291470d408f809a009c76484db0096018c0d3825f011e043c5b08d150aee34ea047cee7148a3872035c06b118e00ac0138ec91b120cd40138ec91b12136c60c8c1719a23b6469880c7136a291426d8b61116a0a6423885f30ade0acc2d7848f0f6a040404a406b918e00ac00480271d922464073806b1a6211c44da84991ca606a476a406b92323624013805f866a3b22015c009004e3b244638d2f092a26dc4728bd108e239642198cd301ce01447b6402780d62cdc02a80d102fe01ac762802b01a20024013806b00b734bc7668ec7038a333a015c0d100aa009c0358f6d00b6023c065825f00aa009c0358f6d011e13d4068805b0006145c115802b111206c40ec80d100aa05fc0358ec500d6015401380d1013200240bf8f6d011e1464169805f09121334268853117660602047c055004e034404c81130d72023c29c84f101de056412c40ef804e01ac02a80d101321ae4244825f00bd023e004845f048d016e02a8f6d02fe023c02d80fc81333db40bf80090c6a18f4316803301fa0262068c02500d62062044c055022612a435c405f9da227c4766405b8c5618bc2e083ae804f0224013800900d6015476388a11d95009e013806b01121dfc06881d303fe03d402f86b500b60ba42d680ef06b63b4c4df8ece81df01ac3a582a101dd016e013806b00aa02240eb84890d060ffc12d835b00b5017e02f848920a20fea07ac05505250346004846d00de0524068402784be038c0358055004e12c412c825b0542055434484390d6a) (q (ReplayFast.packedGroup 6 0x2e400e8b7f1e4633840708f1b029a389a02fc00500c63bb402f84d10fd6237202fc00500623a64004800d1d76007402f8ee880c7001400e8ee9006200240068ebb1d32017c00280311d3200240068ebb09a2136c26e8ef3005a264c42582cf1dea088418f86b31dee3bbc39b87c480bf2c6c4eb8cd50c7e3bba018c01d000a00c40108ee91dea3bdc02f8eef040e10c4803405f806200840028ef7039e02e40078146806300c40e780b9003a00140048ec500be3b240318d8901163b140e780811a5e042c05140819ede009404140638172052c5878e51092a0204031405f803a073c05c80311d8a017c0028ed3011e362416a803f1d9e394405581150542097c05a83d501a9023e0e780b9010b013c4d4808e80bf00740e780b91d963b14467848900be02940788084814b073c05c809f800a018c045405f803a073c05c8ec5006207941338ec9022a215c7284031839e02e40028eba803b001404f80b31d76027c059801d00be00c476480a5039e0cd46c48f6f111634bc22881ec81670084052801700be00c400e81cf000a01ec6ed83351b26222c05d405f8166027c00e8005005202b40b0805f1b1102ce04f801d000a02940568ccf1d760584764819d1d96001404f8147003a3aec0e780ed01d22cdc728806305be13b41e4835b02cd02b600b80211bb6335477a820512a90296014809f803a025e0e780b8803b007404b8b7f0171007604b809f017200740528097017228dc00288d704422094030829503be0a2c06283110159029604b80b9146e00144629043014a088441280bf015b10a44198a30814b025c04f80b9003b28dc004801d012202942b28a3105be0d2c20484b7005a1a4c005902b0261029604b809f0172007404883f308a60cd4016409f813e025c00480a51d3d0076079801c814b00240528f250ce22af2052c00919c604cc51b8d4b000a3bac0528f2b06ea2af4734856514623efc229840909123eec0dc802c814b00240028eeb03f603b406184531cd1027e04b8b7f0449025e049800500120032048c009018d022e40b814681133cbc7938f2d020a1e145cd9006810b3b447628dd90a5a3b2a041ced11d8a37647638b1f199d01c64aa8d6080db18cc06b40659dfa108c66b4061800a036202ec295047a209202ac19912090146024800502ae12bc2268875080e034c29f853101062182026c08d1049010e012815e808321d42b28019089a1e54098403993ae233c0a284dd005a1bba01ac005002e3782019c1cf017200a6002800900523baa013c0ed028d008e46d8005800a00cc7194005804e007c011846d007207b40028035006616cc14c8d69009a02947b68cb8807301040128005007200d401980231a2e23b44be8495038638c426883fb119e38bc71a842b081e2484716404180720fd40288005006637248148977129a17d412f8e2f1c5a12241b98060807301040288005004e00d40198023007237244aa820519723db419a8d688083009c00b80398066389a01ac133006701040138033000a008c236801f001203b407481ed01de014400b8035007225f423d8953111602446714041804e00cc002802308da007c00480ed03da01440eb825f0e7a096415081eb16aa04947978a171b5900e6013800901de00946a98d4b019a355a019c0270046002401c8033065204947978b611e9500ce013801f004611b407681ed01d200e40778025000a0c1c0198035001207a40e880430082355c4768f4a808315dc02040438c36352a020c027000a27e400486f900ca008c236800916c22914675888b12a500e601380e9001200e455e8b49098607ac2bb8a4505422bb437c4039804e001400f802308da03b40f68051006600d44ab80a50012009401c8329024a3cbc6778a17111636b201cc307004e007c0f481eb03a20a8412e82591026010401c89310085010630d8d4e80732a9452886ac806b009c00280091e463c5c1948511001e3c6a019c027000a002400b80e9003e01b45a484c30aee2f544328704800b0014013801f1d3a005c01c8026800b009c00f806f010a0b9c16486d1000a03ec42280231a4a07947514005804e007c03780051ede331c013801f010a008c5648ea4800b009c00f80850046193c002881b00650016013801f00de0214173873d009a0b24409829f05fa008c3278005160e02f2019c027003e331a011c027003e00d4011803300de027c173403380460154013805d022600cc00b804100e203fc11380a519d233b46598b3d194901c6013801700aa02944ab8ce71bd23cfc6a780310191010601380170d42025a019c027015a00cc7918b551c4d00ce0118055014a00d401f8071004e008c02a805d013e00cc01a803f034204ec21580ad03d6022c0ff823712ee070c26187db139202242af8135021a01040c587790f1902b601380350046017408980330116080c1008055054231cc3a5881304be24bc35986ad09a21ad420b84130b0e027401f842d03ae0dbc1cf81a11f5619e433d83830bae1c8c62e87dd1e99027679084491e39022e01381e70542225c639403380ba008c013803301ea07240ff8b8480670174011809f01160154089841f004e00d4052895719ce3c6c01f80330421025e04d80e480bb008c02a803500ba024601380a519de33ac0668cb880bb008c02a8027006a3db402e8da91ad2) (ReplayFast.packedGroup 6 0x4c01a8037003201440248019002a2dfc0328041800a02440ab804107e5019600e833500d501466cf82af09ce09b200cc04900a21da4005801d001202e40018a6b08a62dfc0328a310032159418985e1120e10242a5812d03490196050804880a3004c00e8f1d00921da401b80350026007478d8d490d6e09ac04e40498026012476280930093008401a4037806a01240288065017200d400e80051e862d0c01b8da9066a3cd40ab8076806f00742298a6b1ce200dc79a405180ca02e46a987691b520cd479a82f300a101960098f1e806b00740028065006a073400f806700da01a47898d9d1d863c3c3b48a6b1a8e18047854069800a019c01a81cd00ca0074036801f00e23c3475f8d9914d601a2038c00500ce00d40e6806500da007c0388ec11b361da42298a6b1a8a39942ba8f0680e3001435b807100ea194c03986fd09b63c245358daa80eb1adc002842b086e101c2448b9904be077480681ff20a63372039d03d082101c635b801f1da2045c829406d803e007400280711d7e3b040368ec280e3007400280711e263c5478784e70c2e337c10f834480e3007400280711e1a1f0c7114071800a01b478886fd0e463fbc05386e280db139c2c580750d6e1a6c21586eb080e195424481ff11722e62032c005006a073400f80670026007477d8efd1d7a1adc0368d9509ce019434f8007043e2ada036c0051dfa001400f8ebd0ed234fc005801d1df618043d38ef8806b004c0338097006901a67828f7f1c4500d600280691da23ba400281f1006901a600e800500da01a40388ebd1b123afc35b80730e46162c32888930cf101ce00289550b16248c6eb4071800a081c42a8071002e3652038c85500e101b677e8ec1040e005c4aa8dde80d3007400280691df63af41038175140e2c62034c01d000a01a403980831d7e01e47648c9d00d9020e1038017003a00144aa8a071bb901ce6968207002e255468640699ede007400280691d7e01b60ba8ccc80d300140564067800a3bba009c067002638b40748de9004a164a033c01300d2353a009c06700d20fd400e8005001210c4009806d01722dfc2328145119e12240398083010a1adc6a94085800a194c042885713c204f453f40859abe1bf46ae40838da60bfc06e40739a8a328c6a1858b02ba26a2036c0051a7a34bc00f899d05cd01260108ece8027019c00982e7028a02e403680491d9101b610386728027019c0368083002602140a18072810b01b404180850092019c002800912a63bb46d182af200502160248e3f029a3d6a041c06700da020c0a1813f1b51020e033808300da0074002800916fe02140248cdb195e0abc0684085809233ea041c06d003e36240a1816b00930124450406d803e1da47b78e19199e05347694067803a3cec034806700be00746a88f430ed20d046d3405f803e017a033c01d0172019c766406980d202e403480330046007479d8e6f1e8601b40298b7f135233a2036c13f1e6501a6019801d1d9a00cc033c01d000a00847784033801e09ac24d89f10065018e0108e50801f00cc24d802300b2001400785ad00d2018c0e1806d0b86019c727406d82a63b22034c49b08e5018e05c800f0936008c00288cf038a018c31f819b19b5019e00e8005003e23544f8400f80ce152c2b6849b119e00cc00280311dee3bbc479800f0386335475d863f1d31019e24d8c10806700cc0028ef480c7001478185c31cc100ce24d826b00d205f401182f50712126c1fd842f01ee17540334023804600cc24d826b14e2092a02fc01d1d9900ce0a0801d034100c60028e1e805b1da400a401d806200a40188009003a00cc74f401d800a00c40048eeb005a018c018801d0012021c148888300bd00b6018800901060214036802c810b114c031408396fe338a036c0310012018c00e8f170026020c79280530fd6215c24488871e4e088408d806d1049020e797846d066604140708f2a80c700c40db405f904a0222018c031003a0014004800d00be018c7478ec51da6020c76480851b120b5401f8ecf1ca2045412f81dd172e07fc35a86c501563b2a041c0310012001400680631da60074762808b1b12020c6678433037a051a045c0310012001400680631da60074762805f05aa137414c8a17161e3b3c4eb85ad0ada12241938eca81073dbc4458d2f136e3942031c083011603b471880a50116018c02f80b916fe0384047825f0229023e05c81dd172e07fc35a8375011e29ac01680ab1a9e339c219885e815710c432b40a581721da4016814f03fe0a4441280870116018c02f808316fe2e5c35a820f06ea023e2be86571e61022e05c808b0ed200b4148889b0182021c0318b7f011e01140128ba4811f32fc2c48e6a811702e4041801d0012022c7388e7501c20cfa045c0630172020c5bf808b19d6354c21988e5007e3cd2045c0b916fe03842dd806301722dfc00e802d007e02442c4803919cd020e05c8b7f0106018c02f808b19ca136c5e889b5092a32fc6528769008a0954016408b80be020c67782d514d600b2041c06300be10cc1fd8b1b094e0ff428d84db09ca00b42a685d1082a15b42c2854b0b5a02046278c531e6e3ce44df87b7163e06f41b287748103013c4d44063803a02e402f806300ba0c7c05c82211e4615fc7134063803a3c6c0318f211e46176421a88fe80c7))) (q (ReplayFast.packedGroup 6 0x4c3dd8f6f000200140a3802900060084774808119a9000e00080291da6333c1228ec48003004c05c8001044218fc4c980030032002c00e80050012352c7758ce31e52030c78b849b1f3d0066001801301720004110899302e200740028009106a077c01681330e62006414a8f2d1e52030c1d88025012a1c8c1de8e6910b20f4a001c0b90002088400e8003104a077c016825f00320c4414a802508520c7c35a88d9034215fc33c87231c65000e001800b000a00747748f1d1e423524135824b13e2043c2c7848910ae3c62005c001017201840094003800610cc0058d57037a345a005c43307ea007401980231cde0fec01f89ea800f00740028d3d00663bc2001c0b9000218fc00e8ca5006633a2000c0b916fe004c00e8001059e002c3024001817200740008009000604cc7978f2d1e523c9c37e872301d2379437286e3060e15342a581110b3e049a001c0b90002000c048800719de3d0430b84d10fd62362003c01b000e33b40a68e32803700247168ce7037a010441f4007803a1bf40038cb91c5e2c74391856d093a1b8a003c009037a01043c24003803a0024236806514ee04a4178892907f5000600e85ad0002000c00580070122006c14c806a803716b400080030016001c048801b001204cc0768e6901d200946f2401b803a0014004801b00563baa00dc01d00ca009a001c00100260014001802f006e006c01a8057059e22b201bc035005e000c00085ad0172004c00e800500122dfc45680c7059e015c0218105004f11cc14c8026805f004c05c8b01000200748188b7f005e06342e2862f0c0e182480586b1059a0ec2017c0b9005e00d4400803a806b004c00e83c2805f006405c83d511dd009e7f486ee800302e45bf80010a8621cc2b685c30b7a00242328a6b14ee06d420a8005027a004c348800910b204cc06180550d9d000600285c3027a16dc2de801314d602e40048027054208640178001007206d426887830f6629dc23283f30abe04dc01a83d9006e191c2098859026629ec482403980260074241841d0a45009e2e185bd002629ac00e80b9150e2dfc2a38027005e000408c803507b200dc01c86af1ff6120a01cc005027a0074004811d06921a8c2328a7713ee27ec4f489f30cde22ea01bc013003a1acc35684f1201500d6009801d0e8e0cbc35986ad03ee13c4575402f8172004c00e81231651009e01681ef004d00b600982bd059a02e400e800503ba20d40ef901307620062013c5c30b7a004c054854701722dfc2db801d0006412423e891d0c7a049c09883f2803702e481880130dfe114c818801b003a001400480271dd63c94015cf2d1e520dac6a54027803202e40ef81ff00ca3cc46728f3913423cda00dc005017240c400e80131602006c14d83d504be22b4150802a803702e40f0801987e6009c00980b916fe002401680c706ee212c4d98307005e00d418b83d507260e5c1ca838b008e011406f8019101e006a00cc01d0012006408280391b4a050c79d4035804e004c05c8b7f001200b4063837710960d3c44d81f704be0a84360806500570924015402f805a009c0098377109602e44d9801d000a3fec017831707ae276c44d8745020e000403e8046805f004c425801d00120f541ca838b008e000402281fd079a2ac4054878102dd00b60098377109602e41f9885700a602bc2e18169072a1c3c44d8316805700140048eef1dd6376c774852d1de9009e00983770172007414a8825059a00bc05886a7004e1fac1f940278172004c1bb8295059a20940178353000a097c150800910962dfc013854d0056249c2a585ad0d82188412482991b2500ae00980b906ee2094013854d08160e4c4258c0b0002001414a82cd1366007440a807d02ee0fca013c0b906ee0c1c02e801d000a3bc40848ef4803700240638065016d006600e80051dd2338478e8d491e4210f46cf4013806e009c00c8013006a0074002801b11e23b34767802d039a298c12f802a805b00d400980270032006c4788ecf003a3b3401b8269005700ac76280331a5e3dbc5b18d88805729cc1b88ed0803700d4013801d003600ac0168ec91d9a024c5648ec48037009c00c8013003a001466780b9052a302c412800b019e32e4076801b004a32fa015c027006a0074004802b007a085402d403d806a006400980b9181600044d4402b806e009c00c801300563b1478f80b918162094005825f16c6367a015c013003a00ac01b8027006a00740028ecd1d9e3b443918ed30e720b5438d8d8906ca00f4027806302fe068c0514037804e004c00e800500563aea013c00503c600840248037009a00940138e5a809b008402480051dd20024006801d1de2376c4bb8ef4809300240098005001a00740108ef1002e3bd40568ddb0e46135c7b3401980320cc201bc035001f00740028ef11dd2003c69e4035805200b6009801d0057013405c40198026007405c8221011a03740ed83470852006404c86d4803310a401586668027007400980091e5200240098f2b002600a4004801300323c9c35b80091e5a00b43918449162e188a016c0091e5a1adc00e8005005a2f2422440198026006401a803700123cac3b480c30012001455e802510b22e8a01bc019002600740048f291e2e352c7958f2704d6059201ac013005100660098009002b00147754013803a) (q (ReplayFast.packedGroup 4 0x240028003000e3ba400b8ef52052376a001c00b001200440008b83000a003466a80130006026c7748031007e0f2a001c003001a002c000800f000a01ec0a183351dd100460068031000a004400683ca8023003c0048271001a001469e8031004a25d2001c005000600346c94001800200a2007c01d000a3bc4006c0210017000400e8ecd002a002c0008ed1002200340128001001e00240118a3e802b000400d8ec48023003c00482692051003600481cf00fd0026000800300de007c0048dd901d205b2004c001000601bc00f8093003e00040068ec90002000c6c4801300123b140258ec6801b0064000801f000600540028009028e00347628ec71da615dc01290491502008c008824b0c3a3b2a011c3651ca10066000805e802b007c007c00500023aea001c0030046006400f80051d31000e0078015004600640028e5b000603ac00b8dda801f0064002800f111602b2007c0150007008c001800e802b002400a802380420066000801d1d9a006400dc00101250036000800c80330004001800d9d8a002e0008d2f006600a2001c001000a3dbc005801f028e024c001400b80b2000400e800500163aec7668e8f04d23b44814809e8017002c7b7800d00020074002807b005200847788cd515923ba2006cf6f000a0024056800c8017) (ReplayFast.packedGroup 0 0x44006800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39387 : (runProg 6 (evenMask 217) (s39387,get4 s39387 0) p39387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h53 h61 h66 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u89 := (R u121 (R u113 (R u105 Z2939 105) 113) 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s39387 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z5553,Z990,Z990⟩,⟨Z1749,Z6368,Z1749,Z1749⟩,⟨(R u48 Z2410 48),(R Z7297 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z295 u66 66),Z4983,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1127,Z5714,Z1127,Z1127⟩,⟨(R Z1919 u97 97),Z6606,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2775,(R Z7451 u123 123),Z2775,Z2775⟩⟩,⟨⟨Z478,Z5255,Z478,Z478⟩,⟨(R u96 Z1244 96),Z5851,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,Z6889,Z2018,Z2018⟩,⟨Z3067,Z7655,Z3067,Z3067⟩⟩,⟨⟨Z695,Z5413,Z695,Z695⟩,⟨(R u32 Z1531 32),(R Z6096 u123 123),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2240 u75 75) u123 123),(R (R Z7084 u25 25) u89 89),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,Z3437⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4784,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1019,Z5596,Z1019,Z1019⟩,⟨(R (R Z1812 u97 97) u115 115),Z6420,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2462 48),(R Z7335 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z331,Z5068,Z331,Z331⟩,⟨Z1148,Z5749,Z1148,Z1148⟩,⟨Z1948,Z6716,Z1948,Z1948⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7514 u25 25) u89 89),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u9 Z524 9),Z5298,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1369,Z5879,Z1369,Z1369⟩,⟨(R u48 Z2039 48),Z6941,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3158,(R (R (R Z7694 u25 25) u89 89) u122 122),Z3158,Z3158⟩⟩,⟨⟨Z742,Z5436,Z742,Z742⟩,⟨(R u32 Z1573 32),Z6148,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),(R (R Z7119 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3514⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4848,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1041,Z5652,Z1041,Z1041⟩,⟨Z1840,(R Z6484 u122 122),Z1840,Z1840⟩,⟨(R u112 Z2483 112),(R Z7383 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z351,Z5164,Z351,Z351⟩,⟨Z1185,Z5781,Z1185,Z1185⟩,⟨Z1969,Z6783,Z1969,Z1969⟩,⟨Z2865,Z7574,Z2865,Z2865⟩⟩,⟨⟨Z618,Z5337,Z618,Z618⟩,⟨(R u32 Z1430 32),(R (R Z5988 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2076 112),Z6973,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3236,(R (R (R Z7721 u25 25) u89 89) u123 123),Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5479,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,(R Z7150 u123 123),Z2336,Z2336⟩,Z3656⟩⟩,⟨⟨⟨Z267,Z4916,Z267,Z267⟩,⟨Z1096,Z5686,Z1096,Z1096⟩,⟨Z1865,(R (R (R Z6528 u25 25) u89 89) u123 123),Z1865,Z1865⟩,⟨(R (R Z2675 u114 114) u115 115),Z7428,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z401,Z5211,Z401,Z401⟩,⟨(R u32 Z1206 32),Z5820,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1992,(R (R Z6829 u25 25) u89 89),Z1992,Z1992⟩,⟨Z2965,Z7608,Z2965,Z2965⟩⟩,⟨⟨Z653,Z5376,Z653,Z653⟩,⟨(R u61 Z1481 61),Z6044,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R u105 Z2167 105),Z7041,(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3335⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5527,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),(R (R Z6308 u25 25) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R Z7235 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,Z5563,Z997,Z997⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6388,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2430 112),(R (R Z7304 u75 75) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z300,Z5001,Z300,Z300⟩,⟨Z1133,Z5721,Z1133,Z1133⟩,⟨Z1924,Z6616,Z1924,Z1924⟩,⟨(R (R Z2782 u114 114) u117 117),Z7479,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z504,Z5265,Z504,Z504⟩,⟨Z1325,Z5860,Z1325,Z1325⟩,⟨Z2022,Z6896,Z2022,Z2022⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7664 u122 122),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z706,Z5417,Z706,Z706⟩,⟨(R u32 Z1535 32),Z6116,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),(R (R Z7096 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3454⟩⟩,⟨⟨⟨Z174,Z4802,Z174,Z174⟩,⟨Z1025,Z5614,Z1025,Z1025⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6440 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R (R (R Z7344 u25 25) u75 75) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z335,Z5101,Z335,Z335⟩,⟨Z1160,Z5757,Z1160,Z1160⟩,⟨Z1954,Z6733,Z1954,Z1954⟩,⟨Z2833,(R (R (R Z7519 u25 25) u89 89) u122 122),Z2833,Z2833⟩⟩,⟨⟨Z565,Z5306,Z565,Z565⟩,⟨Z1380,Z5934,Z1380,Z1380⟩,⟨(R u48 Z2047 48),Z6954,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3175,(R (R Z7700 u25 25) u89 89),Z3175,Z3175⟩⟩,⟨⟨Z749,Z5440,Z749,Z749⟩,⟨(R u32 Z1577 32),(R Z6164 u123 123),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),(R (R Z7124 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5660,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1846,(R (R Z6495 u25 25) u89 89),Z1846,Z1846⟩,⟨Z2628,(R (R Z7400 u25 25) u89 89),Z2628,Z2628⟩⟩,⟨⟨Z356,Z5185,Z356,Z356⟩,⟨Z1190,Z5786,Z1190,Z1190⟩,⟨Z1973,Z6796,Z1973,Z1973⟩,⟨Z2870,(R (R Z7580 u25 25) u89 89),Z2870,Z2870⟩⟩,⟨⟨(R u9 Z624 9),Z5357,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1444 96),Z5998,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u121 (R u105 Z2121 105) 121),(R (R Z6982 u25 25) u89 89),(R u121 (R u105 Z2121 105) 121),(R u121 (R u105 Z2121 105) 121)⟩,⟨(R Z3261 u125 125),(R (R (R Z7727 u25 25) u89 89) u122 122),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5487,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),(R Z6262 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3675⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4928,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1102,Z5696,Z1102,Z1102⟩,⟨Z1869,Z6552,Z1869,Z1869⟩,⟨(R Z2679 u115 115),(R (R Z7435 u25 25) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5225,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1215 32),Z5828,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1997,(R (R Z6834 u25 25) u89 89),Z1997,Z1997⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7633 u25 25) u89 89),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z664,Z5380,Z664,Z664⟩,⟨Z1506,Z6056,Z1506,Z1506⟩,⟨Z2180,(R (R (R Z7057 u25 25) u75 75) u89 89),Z2180,Z2180⟩,Z3393⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5532,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1653 96),Z6319,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),(R (R Z7242 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3880,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1003,Z5574,Z1003,Z1003⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6404,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),(R Z7314 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z320,Z5028,Z320,Z320⟩,⟨Z1140,Z5730,Z1140,Z1140⟩,⟨Z1929,Z6660,Z1929,Z1929⟩,⟨Z2787,Z7491,Z2787,Z2787⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5272,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1347,Z5865,Z1347,Z1347⟩,⟨Z2026,Z6909,Z2026,Z2026⟩,⟨(R u61 Z3108 61),(R Z7682 u122 122),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z720,Z5427,Z720,Z720⟩,⟨(R u96 Z1549 96),(R (R Z6126 u25 25) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z7103,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3460⟩⟩,⟨⟨⟨Z184,Z4816,Z184,Z184⟩,⟨Z1030,Z5628,Z1030,Z1030⟩,⟨Z1821,Z6456,Z1821,Z1821⟩,⟨(R u112 Z2475 112),(R (R (R Z7349 u25 25) u75 75) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z343,Z5125,Z343,Z343⟩,⟨Z1167,Z5764,Z1167,Z1167⟩,⟨Z1958,Z6742,Z1958,Z1958⟩,⟨(R Z2838 u115 115),(R Z7529 u123 123),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z591,Z5313,Z591,Z591⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),Z5964,(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩,⟨(R u112 Z2061 112),Z6961,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3206 u122 122) u125 125),(R (R Z7706 u25 25) u89 89),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z770,Z5454,Z770,Z770⟩,⟨(R u32 Z1582 32),Z6216,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u61 Z2309 61),Z7132,(R u61 Z2309 61),(R u61 Z2309 61)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1071,Z5671,Z1071,Z1071⟩,⟨Z1852,(R (R Z6502 u25 25) u89 89),Z1852,Z1852⟩,⟨Z2648,(R (R Z7412 u25 25) u89 89),Z2648,Z2648⟩⟩,⟨⟨Z375,Z5192,Z375,Z375⟩,⟨Z1194,Z5794,Z1194,Z1194⟩,⟨Z1977,Z6808,Z1977,Z1977⟩,⟨Z2887,(R (R (R Z7585 u25 25) u89 89) u122 122),Z2887,Z2887⟩⟩,⟨⟨(R u9 Z631 9),Z5363,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1451 96),Z6012,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2153,(R (R Z6987 u25 25) u89 89),Z2153,Z2153⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7742,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z894,Z5505,Z894,Z894⟩,⟨(R u32 Z1640 32),(R Z6276 u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2359 48),(R (R Z7204 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3684⟩⟩,⟨⟨⟨Z281,Z4940,Z281,Z281⟩,⟨Z1114,Z5702,Z1114,Z1114⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6570,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2749,(R (R Z7440 u25 25) u89 89),Z2749,Z2749⟩⟩,⟨⟨Z459,Z5235,Z459,Z459⟩,⟨(R u32 Z1221 32),Z5833,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,Z6842,Z2006,Z2006⟩,⟨Z3018,(R (R Z7638 u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R Z669 u73 73),Z5393,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1516 u125 125),Z6062,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2199,Z7072,Z2199,Z2199⟩,Z3399⟩,⟨⟨Z970,Z5541,Z970,Z970⟩,⟨(R u96 Z1657 96),Z6332,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,(R (R (R Z7246 u25 25) u89 89) u123 123),Z2401,Z2401⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨Z1015,Z5583,Z1015,Z1015⟩,⟨Z1796,Z6411,Z1796,Z1796⟩,⟨(R u48 Z2456 48),(R (R (R Z7321 u25 25) u75 75) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5056,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1144,Z5745,Z1144,Z1144⟩,⟨Z1934,(R Z6680 u122 122),Z1934,Z1934⟩,⟨Z2807,(R (R Z7501 u25 25) u89 89),Z2807,Z2807⟩⟩,⟨⟨(R u9 Z515 9),Z5284,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R (R Z1357 u89 89) u122 122),Z5869,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2030,Z6932,Z2030,Z2030⟩,⟨(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R (R Z7689 u25 25) u89 89),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z735,Z5432,Z735,Z735⟩,⟨(R u96 Z1559 96),Z6132,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z7113,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3465⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4836,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1037,Z5637,Z1037,Z1037⟩,⟨Z1832,Z6464,Z1832,Z1832⟩,⟨(R u112 Z2479 112),(R Z7357 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z347,Z5146,Z347,Z347⟩,⟨Z1178,Z5775,Z1178,Z1178⟩,⟨Z1963,(R (R (R Z6768 u25 25) u75 75) u89 89),Z1963,Z1963⟩,⟨Z2853,(R Z7559 u123 123),Z2853,Z2853⟩⟩,⟨⟨(R Z612 u75 75),Z5330,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1419 32),Z5972,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2070 112),Z6967,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u61 Z3222 61),(R (R (R Z7710 u25 25) u89 89) u123 123),(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨Z774,Z5463,Z774,Z774⟩,⟨(R u96 Z1602 96),(R Z6240 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u105 Z2328 105),Z7140,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3619⟩⟩,⟨⟨⟨Z247,Z4899,Z247,Z247⟩,⟨(R (R Z1091 u81 81) u117 117),Z5682,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1857,(R (R Z6516 u25 25) u89 89),Z1857,Z1857⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7419,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z380,Z5202,Z380,Z380⟩,⟨Z1198,Z5813,Z1198,Z1198⟩,⟨Z1988,Z6820,Z1988,Z1988⟩,⟨Z2892,(R Z7595 u123 123),Z2892,Z2892⟩⟩,⟨⟨Z646,Z5371,Z646,Z646⟩,⟨(R u96 Z1458 96),Z6032,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2159 u41 41),(R Z6998 u122 122),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7763 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z920,Z5513,Z920,Z920⟩,⟨(R u96 Z1645 96),Z6296,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R (R Z7216 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3716⟩⟩,⟨⟨⟨Z288,Z4959,Z288,Z288⟩,⟨Z1122,Z5707,Z1122,Z1122⟩,⟨Z1901,Z6584,Z1901,Z1901⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7447,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 Z469 9),Z5249,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1236 96),Z5837,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2014,Z6858,Z2014,Z2014⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7644,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z678,Z5405,Z678,Z678⟩,⟨(R u32 Z1520 32),Z6080,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2211 u41 41),Z7077,(R Z2211 u41 41),(R Z2211 u41 41)⟩,Z3432⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5548,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6352,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2406 48),(R Z7293 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3861,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z991,Z5557,Z991,Z991⟩,⟨(R (R Z1759 u97 97) u114 114),Z6372,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2411 48),(R Z7301 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z296 u66 66),Z4985,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1128,Z5715,Z1128,Z1128⟩,⟨(R (R Z1920 u97 97) u117 117),Z6608,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2776,Z7457,Z2776,Z2776⟩⟩,⟨⟨Z497,Z5257,Z497,Z497⟩,⟨(R u96 Z1245 96),Z5852,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2019,(R (R Z6890 u25 25) u89 89),Z2019,Z2019⟩,⟨Z3077,Z7661,Z3077,Z3077⟩⟩,⟨⟨Z697,Z5414,Z697,Z697⟩,⟨(R u32 Z1532 32),Z6104,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,Z7085,Z2242,Z2242⟩,Z3439⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4789,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1022,Z5597,Z1022,Z1022⟩,⟨(R Z1813 u97 97),Z6428,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2463 48),(R Z7338 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z332,Z5072,Z332,Z332⟩,⟨Z1149,Z5750,Z1149,Z1149⟩,⟨Z1950,Z6719,Z1950,Z1950⟩,⟨Z2821,(R (R Z7516 u25 25) u89 89),Z2821,Z2821⟩⟩,⟨⟨(R u9 Z525 9),Z5303,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1370,Z5882,Z1370,Z1370⟩,⟨(R u48 Z2041 48),Z6946,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u61 Z3163 61),(R (R (R Z7695 u25 25) u89 89) u123 123),(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨Z743,Z5437,Z743,Z743⟩,⟨(R u32 Z1574 32),Z6152,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),(R (R Z7120 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4850,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,Z5653,Z1042,Z1042⟩,⟨Z1843,(R Z6488 u123 123),Z1843,Z1843⟩,⟨(R u112 Z2484 112),(R (R Z7386 u75 75) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z352,Z5171,Z352,Z352⟩,⟨Z1186,Z5782,Z1186,Z1186⟩,⟨Z1970,Z6788,Z1970,Z1970⟩,⟨Z2866,(R Z7576 u123 123),Z2866,Z2866⟩⟩,⟨⟨(R u9 Z619 9),Z5339,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1431 32),Z5992,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2110 105),Z6974,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3257,(R (R Z7723 u25 25) u89 89),Z3257,Z3257⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5480,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),(R (R (R Z6251 u25 25) u75 75) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u105 Z2339 105),Z7158,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3658⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4919,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1099,Z5692,Z1099,Z1099⟩,⟨Z1866,Z6536,Z1866,Z1866⟩,⟨(R (R Z2676 u114 114) u115 115),Z7429,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z403,Z5214,Z403,Z403⟩,⟨(R u32 Z1209 32),Z5821,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1993,(R (R Z6830 u25 25) u89 89),Z1993,Z1993⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7618,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z654,Z5377,Z654,Z654⟩,⟨(R u61 Z1482 61),Z6046,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u105 Z2169 105),(R (R Z7042 u25 25) u89 89),(R u105 Z2169 105),(R u105 Z2169 105)⟩,Z3337⟩,⟨⟨Z936,Z5529,Z936,Z936⟩,⟨(R u96 Z1650 96),Z6312,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),(R (R Z7238 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5564,Z999,Z999⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6392 u122 122),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2431 112),(R (R (R Z7309 u25 25) u75 75) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z308,Z5007,Z308,Z308⟩,⟨Z1134,Z5723,Z1134,Z1134⟩,⟨Z1925,(R Z6620 u122 122),Z1925,Z1925⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7481 u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5266,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1327,Z5861,Z1327,Z1327⟩,⟨Z2023,Z6902,Z2023,Z2023⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7665 u123 123),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z714,Z5418,Z714,Z714⟩,⟨(R u96 Z1546 96),Z6120,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),Z7097,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3455⟩⟩,⟨⟨⟨Z175,Z4804,Z175,Z175⟩,⟨Z1027,Z5616,Z1027,Z1027⟩,⟨Z1818,(R Z6444 u123 123),Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R (R (R Z7345 u25 25) u75 75) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z336,Z5116,Z336,Z336⟩,⟨Z1161,Z5758,Z1161,Z1161⟩,⟨Z1955,(R (R Z6737 u25 25) u89 89),Z1955,Z1955⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z7520 u25 25) u89 89) u123 123),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z567,Z5309,Z567,Z567⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z5942 u122 122),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2048 48),(R Z6957 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3176,(R (R Z7701 u25 25) u89 89),Z3176,Z3176⟩⟩,⟨⟨Z764,Z5441,Z764,Z764⟩,⟨(R u32 Z1578 32),(R Z6172 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7125 u25 25) u89 89) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4865,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5661,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1847,(R (R Z6496 u25 25) u89 89),Z1847,Z1847⟩,⟨Z2645,Z7401,Z2645,Z2645⟩⟩,⟨⟨Z365,Z5186,Z365,Z365⟩,⟨Z1191,Z5787,Z1191,Z1191⟩,⟨Z1974,(R Z6804 u123 123),Z1974,Z1974⟩,⟨Z2872,(R (R Z7582 u25 25) u89 89),Z2872,Z2872⟩⟩,⟨⟨(R u9 Z625 9),Z5359,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1445 96),Z6000,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R (R Z6983 u25 25) u89 89),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z3264,(R (R (R Z7728 u25 25) u89 89) u123 123),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5491,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1633 32),(R Z6264 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),Z7188,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3677⟩⟩,⟨⟨⟨Z275,Z4929,Z275,Z275⟩,⟨Z1105,Z5697,Z1105,Z1105⟩,⟨Z1870,Z6556,Z1870,Z1870⟩,⟨(R Z2680 u114 114),(R (R Z7436 u25 25) u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5227,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1216 32),Z5830,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2001,(R (R Z6835 u25 25) u89 89),Z2001,Z2001⟩,⟨Z3005,(R (R Z7634 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z665 u73 73),Z5381,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1513 u89 89),(R (R Z6057 u25 25) u89 89),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R Z2188 u122 122),(R Z7062 u75 75),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3394⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5534,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1654 96),Z6320,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),(R (R Z7243 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1004,Z5576,Z1004,Z1004⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z6406 u25 25) u89 89),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),(R Z7315 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5035,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1141,Z5731,Z1141,Z1141⟩,⟨Z1930,(R Z6664 u122 122),Z1930,Z1930⟩,⟨Z2795,Z7492,Z2795,Z2795⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5274,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1350,Z5866,Z1350,Z1350⟩,⟨Z2027,(R Z6918 u75 75),Z2027,Z2027⟩,⟨(R u61 Z3109 61),(R Z7683 u123 123),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z721,Z5429,Z721,Z721⟩,⟨(R u96 Z1556 96),(R (R Z6127 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R (R Z7107 u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3462⟩⟩,⟨⟨⟨Z185,Z4822,Z185,Z185⟩,⟨Z1031,Z5629,Z1031,Z1031⟩,⟨Z1822,Z6459,Z1822,Z1822⟩,⟨(R u112 Z2476 112),(R (R (R (R Z7350 u25 25) u75 75) u89 89) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z344,Z5137,Z344,Z344⟩,⟨Z1168,Z5765,Z1168,Z1168⟩,⟨Z1959,(R (R Z6753 u25 25) u89 89),Z1959,Z1959⟩,⟨(R (R Z2839 u115 115) u117 117),Z7531,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z605,Z5314,Z605,Z605⟩,⟨(R (R Z1411 u75 75) u123 123),(R Z5966 u75 75),(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u112 Z2064 112),Z6962,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3207 u122 122) u125 125),(R (R Z7707 u25 25) u89 89),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R Z771 u75 75),Z5455,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1599 96),Z6220,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u61 Z2315 61),(R Z7135 u123 123),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,Z5678,Z1076,Z1076⟩,⟨Z1853,(R (R Z6503 u25 25) u89 89),Z1853,Z1853⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7413,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z377,Z5193,Z377,Z377⟩,⟨Z1195,Z5801,Z1195,Z1195⟩,⟨Z1978,Z6814,Z1978,Z1978⟩,⟨Z2888,(R (R (R Z7586 u25 25) u89 89) u123 123),Z2888,Z2888⟩⟩,⟨⟨Z634,Z5368,Z634,Z634⟩,⟨(R u96 Z1452 96),Z6016,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2154,(R (R Z6988 u25 25) u89 89),Z2154,Z2154⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7745 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5506,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1642 32),(R Z6280 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z7206,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3708⟩⟩,⟨⟨⟨Z282,Z4942,Z282,Z282⟩,⟨Z1116,Z5704,Z1116,Z1116⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6572,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2750,(R (R (R Z7441 u25 25) u89 89) u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u9 Z462 9),Z5236,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u96 Z1229 96),Z5834,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,Z6843,Z2007,Z2007⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7639 u25 25) u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z670 u73 73),Z5394,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1517 u89 89) u125 125),Z6063,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨Z2206,Z7073,Z2206,Z2206⟩,Z3401⟩,⟨⟨Z979,Z5542,Z979,Z979⟩,⟨(R u96 Z1658 96),Z6336,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),Z7253,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨Z161,Z4767,Z161,Z161⟩,⟨Z1016,Z5585,Z1016,Z1016⟩,⟨Z1798,Z6412,Z1798,Z1798⟩,⟨(R u48 Z2458 48),(R Z7322 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z328,Z5058,Z328,Z328⟩,⟨Z1145,Z5746,Z1145,Z1145⟩,⟨Z1943,(R Z6684 u123 123),Z1943,Z1943⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7503,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z518,Z5287,Z518,Z518⟩,⟨(R (R Z1358 u89 89) u122 122),Z5870,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u48 Z2032 48),Z6934,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R (R Z7691 u25 25) u89 89),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z738,Z5433,Z738,Z738⟩,⟨(R u96 Z1560 96),Z6136,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),Z7114,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3467⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4840,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1038,Z5640,Z1038,Z1038⟩,⟨Z1833,Z6472,Z1833,Z1833⟩,⟨(R u112 Z2480 112),(R (R Z7359 u75 75) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z348,Z5147,Z348,Z348⟩,⟨Z1180,Z5776,Z1180,Z1180⟩,⟨Z1966,(R Z6769 u75 75),Z1966,Z1966⟩,⟨Z2861,(R (R Z7567 u25 25) u89 89),Z2861,Z2861⟩⟩,⟨⟨(R Z614 u75 75),Z5332,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1420 32),Z5976,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2071 112),(R Z6969 u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u61 Z3223 61),(R (R Z7718 u25 25) u89 89),(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨(R Z775 u75 75),Z5464,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1603 96),(R Z6244 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2330,Z7141,Z2330,Z2330⟩,Z3620⟩⟩,⟨⟨⟨Z261,Z4900,Z261,Z261⟩,⟨(R (R Z1093 u81 81) u117 117),Z5683,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1858,(R (R Z6520 u25 25) u89 89),Z1858,Z1858⟩,⟨Z2671,(R (R Z7423 u25 25) u89 89),Z2671,Z2671⟩⟩,⟨⟨Z383,Z5203,Z383,Z383⟩,⟨Z1199,Z5814,Z1199,Z1199⟩,⟨Z1989,Z6821,Z1989,Z1989⟩,⟨Z2958,Z7597,Z2958,Z2958⟩⟩,⟨⟨Z647,Z5372,Z647,Z647⟩,⟨Z1466,Z6035,Z1466,Z1466⟩,⟨Z2162,Z7004,Z2162,Z2162⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7813 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5521,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),(R (R Z6305 u25 25) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R (R Z7227 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3719⟩⟩,⟨⟨⟨Z289,Z4969,Z289,Z289⟩,⟨Z1124,Z5711,Z1124,Z1124⟩,⟨Z1906,Z6588,Z1906,Z1906⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7448,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z471,Z5252,Z471,Z471⟩,⟨(R u96 Z1238 96),Z5842,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2015,Z6859,Z2015,Z2015⟩,⟨Z3052,Z7647,Z3052,Z3052⟩⟩,⟨⟨Z690,Z5409,Z690,Z690⟩,⟨(R u32 Z1521 32),Z6084,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2214,Z7078,Z2214,Z2214⟩,Z3433⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5549,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6356,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),(R Z7294 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3862,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z5561,Z992,Z992⟩,⟨(R (R Z1760 u66 66) u97 97),Z6380,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R Z7302 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z298 u66 66),Z4993,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1130,Z5716,Z1130,Z1130⟩,⟨(R (R Z1922 u97 97) u117 117),Z6612,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2780,Z7475,Z2780,Z2780⟩⟩,⟨⟨Z498,Z5258,Z498,Z498⟩,⟨(R u96 Z1247 96),Z5857,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2020,Z6891,Z2020,Z2020⟩,⟨Z3078,Z7662,Z3078,Z3078⟩⟩,⟨⟨Z702,Z5415,Z702,Z702⟩,⟨(R u32 Z1533 32),(R Z6108 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),Z7090,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3451⟩⟩,⟨⟨⟨Z172,Z4793,Z172,Z172⟩,⟨Z1023,Z5603,Z1023,Z1023⟩,⟨(R (R Z1814 u97 97) u115 115),Z6432,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u48 Z2465 48),(R (R Z7340 u75 75) u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z333,Z5078,Z333,Z333⟩,⟨Z1152,Z5751,Z1152,Z1152⟩,⟨Z1951,(R (R Z6720 u25 25) u89 89),Z1951,Z1951⟩,⟨Z2822,(R (R Z7517 u25 25) u89 89),Z2822,Z2822⟩⟩,⟨⟨(R u9 Z528 9),Z5304,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1378,Z5906,Z1378,Z1378⟩,⟨(R u48 Z2044 48),(R (R Z6948 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u61 Z3164 61),(R (R Z7697 u25 25) u89 89),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨Z747,Z5438,Z747,Z747⟩,⟨(R u32 Z1575 32),Z6156,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),(R (R Z7122 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1044,Z5657,Z1044,Z1044⟩,⟨Z1844,(R (R Z6493 u25 25) u89 89),Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R (R Z7390 u75 75) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨Z1187,Z5784,Z1187,Z1187⟩,⟨Z1971,Z6789,Z1971,Z1971⟩,⟨Z2867,(R (R Z7578 u25 25) u89 89),Z2867,Z2867⟩⟩,⟨⟨Z621,Z5353,Z621,Z621⟩,⟨(R u32 Z1432 32),Z5994,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u121 (R u105 Z2112 105) 121),Z6978,(R u121 (R u105 Z2112 105) 121),(R u121 (R u105 Z2112 105) 121)⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R (R Z7724 u25 25) u89 89) u122 122),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5484,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2345 u125 125),(R Z7161 u123 123),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3660⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4921,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1100,Z5694,Z1100,Z1100⟩,⟨Z1867,Z6540,Z1867,Z1867⟩,⟨(R (R Z2677 u114 114) u115 115),Z7430,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z404,Z5217,Z404,Z404⟩,⟨(R u32 Z1210 32),Z5825,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1994,(R (R Z6831 u25 25) u89 89),Z1994,Z1994⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7623,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z659,Z5378,Z659,Z659⟩,⟨(R u61 Z1486 61),Z6048,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u105 Z2171 105),(R Z7053 u75 75),(R u105 Z2171 105),(R u105 Z2171 105)⟩,Z3339⟩,⟨⟨Z941,Z5530,Z941,Z941⟩,⟨(R u96 Z1651 96),Z6315,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),(R (R Z7239 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1001,Z5565,Z1001,Z1001⟩,⟨Z1765,(R Z6396 u123 123),Z1765,Z1765⟩,⟨(R u112 Z2432 112),(R Z7310 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z309,Z5020,Z309,Z309⟩,⟨Z1138,Z5727,Z1138,Z1138⟩,⟨Z1927,(R Z6624 u123 123),Z1927,Z1927⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7486 u122 122) u123 123),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5267,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1329 u25 25),Z5862,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2024,Z6905,Z2024,Z2024⟩,⟨(R Z3103 u123 123),Z7678,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z715,Z5422,Z715,Z715⟩,⟨(R u96 Z1547 96),Z6124,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),Z7098,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3456⟩⟩,⟨⟨⟨Z176,Z4811,Z176,Z176⟩,⟨Z1028,Z5624,Z1028,Z1028⟩,⟨Z1819,(R (R Z6449 u25 25) u89 89),Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R (R (R Z7347 u25 25) u75 75) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z341,Z5122,Z341,Z341⟩,⟨Z1163,Z5759,Z1163,Z1163⟩,⟨Z1956,Z6738,Z1956,Z1956⟩,⟨(R (R Z2835 u115 115) u117 117),Z7522,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z588,Z5311,Z588,Z588⟩,⟨(R (R Z1408 u89 89) u123 123),Z5956,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2050 48),Z6959,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3184,(R (R (R Z7702 u25 25) u89 89) u122 122),Z3184,Z3184⟩⟩,⟨⟨Z765,Z5442,Z765,Z765⟩,⟨(R u32 Z1580 32),(R (R Z6190 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2295,(R (R (R Z7126 u25 25) u89 89) u123 123),Z2295,Z2295⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4867,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5668,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1848,(R (R Z6500 u25 25) u89 89),Z1848,Z1848⟩,⟨Z2646,Z7406,Z2646,Z2646⟩⟩,⟨⟨Z366,Z5189,Z366,Z366⟩,⟨Z1192,Z5788,Z1192,Z1192⟩,⟨Z1975,Z6806,Z1975,Z1975⟩,⟨Z2873,(R (R Z7583 u25 25) u89 89),Z2873,Z2873⟩⟩,⟨⟨Z628,Z5360,Z628,Z628⟩,⟨(R u96 Z1446 96),Z6006,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2136,(R (R Z6984 u25 25) u89 89),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R (R Z7730 u25 25) u89 89) u122 122) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5492,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1634 32),(R Z6270 u75 75),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2351 48),Z7189,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3679⟩⟩,⟨⟨⟨Z276,Z4932,Z276,Z276⟩,⟨Z1108,Z5699,Z1108,Z1108⟩,⟨Z1871,(R Z6560 u122 122),Z1871,Z1871⟩,⟨Z2734,(R (R Z7438 u25 25) u89 89),Z2734,Z2734⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5230,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1218 32),Z5831,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2002,(R (R (R Z6836 u25 25) u89 89) u122 122),Z2002,Z2002⟩,⟨Z3006,(R (R Z7635 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R Z666 u73 73),Z5389,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1514 u89 89) u125 125),(R (R Z6058 u25 25) u89 89),(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨Z2189,Z7070,Z2189,Z2189⟩,Z3395⟩,⟨⟨Z967,Z5538,Z967,Z967⟩,⟨(R u96 Z1655 96),Z6326,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),(R (R Z7244 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨Z1005,Z5581,Z1005,Z1005⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z6408 u25 25) u89 89),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),(R Z7316 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5053,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1142,Z5743,Z1142,Z1142⟩,⟨Z1931,(R Z6668 u123 123),Z1931,Z1931⟩,⟨Z2796,Z7495,Z2796,Z2796⟩⟩,⟨⟨(R Z511 u66 66),Z5276,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5867,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2028,(R Z6919 u75 75),Z2028,Z2028⟩,⟨(R u61 Z3115 61),(R (R Z7685 u122 122) u123 123),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z723,Z5430,Z723,Z723⟩,⟨(R u96 Z1557 96),(R (R Z6128 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z7108,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3463⟩⟩,⟨⟨⟨Z186,Z4825,Z186,Z186⟩,⟨Z1035,Z5630,Z1035,Z1035⟩,⟨Z1825,Z6460,Z1825,Z1825⟩,⟨(R u112 Z2477 112),(R (R (R (R Z7351 u25 25) u75 75) u89 89) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z345,Z5139,Z345,Z345⟩,⟨Z1173,Z5767,Z1173,Z1173⟩,⟨Z1960,(R Z6764 u75 75),Z1960,Z1960⟩,⟨Z2840,Z7534,Z2840,Z2840⟩⟩,⟨⟨Z606,Z5324,Z606,Z606⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),(R Z5968 u75 75),(R (R (R Z1412 u75 75) u89 89) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩,⟨(R u112 Z2065 112),Z6965,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3208 u125 125),(R (R Z7708 u25 25) u89 89),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z772 u75 75),Z5459,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1600 96),(R Z6224 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2317 u41 41),Z7137,(R Z2317 u41 41),(R Z2317 u41 41)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1089 u81 81),Z5679,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1854,(R (R Z6504 u25 25) u89 89),Z1854,Z1854⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7417,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z378,Z5196,Z378,Z378⟩,⟨Z1196,Z5805,Z1196,Z1196⟩,⟨Z1981,(R (R Z6818 u25 25) u89 89),Z1981,Z1981⟩,⟨Z2890,Z7592,Z2890,Z2890⟩⟩,⟨⟨(R u9 Z637 9),Z5369,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1456 96),(R Z6020 u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2156,(R (R (R Z6989 u25 25) u89 89) u122 122),Z2156,Z2156⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7757 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5507,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),(R (R Z6284 u75 75) u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R Z7213 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3710⟩⟩,⟨⟨⟨Z283,Z4946,Z283,Z283⟩,⟨Z1119,Z5705,Z1119,Z1119⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6578,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2754,(R (R (R Z7442 u25 25) u89 89) u123 123),Z2754,Z2754⟩⟩,⟨⟨(R u9 Z465 9),Z5241,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1232 96),Z5835,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2009,Z6848,Z2009,Z2009⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z7640 u25 25) u89 89) u122 122),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z671,Z5396,Z671,Z671⟩,⟨(R (R Z1518 u89 89) u125 125),Z6064,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨Z2208,Z7074,Z2208,Z2208⟩,Z3403⟩,⟨⟨(R Z983 u81 81),Z5543,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1712,(R Z6340 u122 122),Z1712,Z1712⟩,⟨(R u48 Z2403 48),(R Z7255 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4774,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1017,Z5586,Z1017,Z1017⟩,⟨Z1800,Z6416,Z1800,Z1800⟩,⟨(R u48 Z2459 48),(R Z7327 u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z329,Z5060,Z329,Z329⟩,⟨Z1146,Z5747,Z1146,Z1146⟩,⟨Z1945,(R Z6692 u122 122),Z1945,Z1945⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7512 u25 25) u89 89),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z519,Z5291,Z519,Z519⟩,⟨(R Z1359 u122 122),Z5871,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u48 Z2035 48),(R (R Z6935 u25 25) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R (R Z7692 u25 25) u89 89),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z739,Z5434,Z739,Z739⟩,⟨(R u96 Z1561 96),Z6138,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),(R Z7116 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3510⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4843,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1039,Z5649,Z1039,Z1039⟩,⟨Z1834,Z6476,Z1834,Z1834⟩,⟨(R u112 Z2481 112),(R (R Z7360 u75 75) u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z349,Z5156,Z349,Z349⟩,⟨Z1181,Z5778,Z1181,Z1181⟩,⟨Z1967,Z6781,Z1967,Z1967⟩,⟨Z2862,Z7568,Z2862,Z2862⟩⟩,⟨⟨(R Z616 u75 75),Z5334,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1424 32),Z5980,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2073 112),(R (R Z6971 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u61 Z3224 61),(R (R Z7719 u25 25) u89 89),(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩,⟨⟨Z777,Z5473,Z777,Z777⟩,⟨(R u96 Z1604 96),(R Z6248 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2332 105),(R Z7143 u123 123),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3653⟩⟩,⟨⟨⟨Z262,Z4902,Z262,Z262⟩,⟨(R (R Z1094 u81 81) u117 117),Z5684,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1859,(R (R (R Z6521 u25 25) u89 89) u122 122),Z1859,Z1859⟩,⟨Z2672,Z7424,Z2672,Z2672⟩⟩,⟨⟨Z392,Z5208,Z392,Z392⟩,⟨Z1200,Z5815,Z1200,Z1200⟩,⟨Z1990,(R Z6826 u122 122),Z1990,Z1990⟩,⟨Z2959,Z7600,Z2959,Z2959⟩⟩,⟨⟨Z648,Z5373,Z648,Z648⟩,⟨(R u61 Z1475 61),Z6036,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨(R u105 Z2164 105),(R Z7013 u122 122),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3331⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5524,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),(R (R Z6306 u25 25) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),Z7233,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3733⟩⟩,⟨⟨⟨Z293,Z4971,Z293,Z293⟩,⟨Z1125,Z5712,Z1125,Z1125⟩,⟨Z1912,(R Z6592 u122 122),Z1912,Z1912⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7449,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z472,Z5253,Z472,Z472⟩,⟨(R u96 Z1241 96),Z5846,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z6886,Z2016,Z2016⟩,⟨Z3054,Z7648,Z3054,Z3054⟩⟩,⟨⟨Z692,Z5410,Z692,Z692⟩,⟨(R u32 Z1522 32),Z6088,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2217 105),Z7082,(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3434⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5550,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6360 u25 25) u89 89),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),(R Z7295 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z5562,Z993,Z993⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6384,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2429 112),(R Z7303 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z299 u66 66),Z4998,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1131,Z5720,Z1131,Z1131⟩,⟨(R (R Z1923 u97 97) u117 117),Z6614,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7477 u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z501,Z5263,Z501,Z501⟩,⟨Z1307,Z5859,Z1307,Z1307⟩,⟨Z2021,Z6892,Z2021,Z2021⟩,⟨(R (R Z3099 u122 122) u123 123),Z7663,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z704,Z5416,Z704,Z704⟩,⟨(R u32 Z1534 32),Z6112,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),(R Z7093 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3452⟩⟩,⟨⟨⟨Z173,Z4800,Z173,Z173⟩,⟨Z1024,Z5608,Z1024,Z1024⟩,⟨(R (R Z1815 u97 97) u115 115),Z6436,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u48 Z2466 48),(R (R (R Z7343 u25 25) u75 75) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z334,Z5089,Z334,Z334⟩,⟨Z1159,Z5752,Z1159,Z1159⟩,⟨Z1953,Z6726,Z1953,Z1953⟩,⟨Z2823,(R (R Z7518 u25 25) u89 89),Z2823,Z2823⟩⟩,⟨⟨Z531,Z5305,Z531,Z531⟩,⟨Z1379,Z5930,Z1379,Z1379⟩,⟨(R u48 Z2045 48),Z6950,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u61 Z3165 61),(R (R Z7699 u25 25) u89 89),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z748,Z5439,Z748,Z748⟩,⟨(R u32 Z1576 32),(R Z6160 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),(R (R Z7123 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4857,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5658,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1845,(R (R Z6494 u25 25) u89 89),Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z7399,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z354,Z5184,Z354,Z354⟩,⟨Z1189,Z5785,Z1189,Z1189⟩,⟨Z1972,(R (R Z6795 u25 25) u89 89),Z1972,Z1972⟩,⟨Z2869,(R (R Z7579 u25 25) u89 89),Z2869,Z2869⟩⟩,⟨⟨Z622,Z5355,Z622,Z622⟩,⟨(R u96 Z1440 96),Z5996,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u121 (R u105 Z2115 105) 121),(R Z6980 u123 123),(R u121 (R u105 Z2115 105) 121),(R u121 (R u105 Z2115 105) 121)⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R (R Z7725 u25 25) u89 89) u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5486,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1624,(R Z6260 u75 75),Z1624,Z1624⟩,⟨Z2348,(R Z7175 u75 75),Z2348,Z2348⟩,Z3672⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4924,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1101,Z5695,Z1101,Z1101⟩,⟨Z1868,Z6548,Z1868,Z1868⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7434 u25 25) u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z405,Z5223,Z405,Z405⟩,⟨(R u32 Z1212 32),Z5827,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,(R (R Z6833 u25 25) u89 89),Z1996,Z1996⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7625 u123 123),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z660,Z5379,Z660,Z660⟩,⟨Z1500,Z6052,Z1500,Z1500⟩,⟨Z2177,(R Z7054 u75 75),Z2177,Z2177⟩,Z3341⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5531,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1652 96),Z6316,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),(R (R Z7240 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z5573,Z1002,Z1002⟩,⟨Z1770,Z6402,Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R Z7311 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z310,Z5027,Z310,Z310⟩,⟨Z1139,Z5728,Z1139,Z1139⟩,⟨Z1928,Z6656,Z1928,Z1928⟩,⟨(R Z2786 u114 114),(R (R Z7490 u25 25) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z508 u73 73),Z5269,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1333,Z5864,Z1333,Z1333⟩,⟨Z2025,(R (R Z6906 u25 25) u89 89),Z2025,Z2025⟩,⟨(R Z3104 u122 122),(R Z7680 u123 123),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z719,Z5423,Z719,Z719⟩,⟨(R u96 Z1548 96),(R (R Z6125 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z7099,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3458⟩⟩,⟨⟨⟨Z177,Z4812,Z177,Z177⟩,⟨Z1029,Z5625,Z1029,Z1029⟩,⟨Z1820,(R (R Z6452 u25 25) u89 89),Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R (R (R Z7348 u25 25) u75 75) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z342,Z5124,Z342,Z342⟩,⟨Z1164,Z5760,Z1164,Z1164⟩,⟨Z1957,Z6740,Z1957,Z1957⟩,⟨(R (R Z2836 u115 115) u117 117),Z7525,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z590,Z5312,Z590,Z590⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),Z5960,(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨(R u112 Z2058 112),(R (R Z6960 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3205 u122 122) u125 125),(R (R (R Z7703 u25 25) u89 89) u123 123),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z766,Z5453,Z766,Z766⟩,⟨(R u32 Z1581 32),Z6212,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u61 Z2303 61),Z7131,(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4870,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1070,Z5669,Z1070,Z1070⟩,⟨Z1850,(R (R Z6501 u25 25) u89 89),Z1850,Z1850⟩,⟨Z2647,Z7411,Z2647,Z2647⟩⟩,⟨⟨Z374,Z5191,Z374,Z374⟩,⟨Z1193,Z5792,Z1193,Z1193⟩,⟨Z1976,(R (R Z6807 u25 25) u89 89),Z1976,Z1976⟩,⟨Z2878,(R (R Z7584 u25 25) u89 89),Z2878,Z2878⟩⟩,⟨⟨(R u9 Z630 9),Z5362,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1450 96),Z6008,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2150,(R (R Z6986 u25 25) u89 89),Z2150,Z2150⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7735,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z883,Z5501,Z883,Z883⟩,⟨(R u32 Z1636 32),(R Z6272 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),(R (R Z7191 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3680⟩⟩,⟨⟨⟨Z277,Z4937,Z277,Z277⟩,⟨Z1113,Z5700,Z1113,Z1113⟩,⟨Z1873,(R Z6564 u123 123),Z1873,Z1873⟩,⟨Z2748,(R (R Z7439 u25 25) u89 89),Z2748,Z2748⟩⟩,⟨⟨(R (R (R u9 Z429 9) u25 25) u41 41),Z5231,(R (R (R u9 Z429 9) u25 25) u41 41),(R (R (R u9 Z429 9) u25 25) u41 41)⟩,⟨(R u32 Z1219 32),Z5832,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,(R (R (R Z6837 u25 25) u89 89) u123 123),Z2004,Z2004⟩,⟨Z3009,(R (R Z7637 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z667 u73 73),Z5391,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1515 u89 89) u125 125),(R (R Z6059 u25 25) u89 89),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2197,(R (R Z7071 u25 25) u89 89),Z2197,Z2197⟩,Z3397⟩,⟨⟨Z968,Z5539,Z968,Z968⟩,⟨(R u96 Z1656 96),Z6328,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7245 u25 25) u89 89) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨Z159,Z3884,Z159,Z159⟩,⟨Z1014,Z5582,Z1014,Z1014⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6409,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),(R (R Z7318 u75 75) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5055,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1143,Z5744,Z1143,Z1143⟩,⟨Z1932,Z6676,Z1932,Z1932⟩,⟨Z2797,Z7496,Z2797,Z2797⟩⟩,⟨⟨(R u9 Z513 9),Z5280,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R (R Z1356 u89 89) u122 122),Z5868,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2029,(R (R (R Z6921 u25 25) u75 75) u89 89),Z2029,Z2029⟩,⟨(R u61 Z3121 61),(R (R Z7688 u25 25) u89 89),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z724,Z5431,Z724,Z724⟩,⟨(R u96 Z1558 96),Z6130,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z7109,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3464⟩⟩,⟨⟨⟨Z187,Z4835,Z187,Z187⟩,⟨Z1036,Z5631,Z1036,Z1036⟩,⟨Z1828,Z6462,Z1828,Z1828⟩,⟨(R u112 Z2478 112),(R Z7356 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z346,Z5143,Z346,Z346⟩,⟨Z1175,Z5773,Z1175,Z1175⟩,⟨Z1962,(R Z6765 u75 75),Z1962,Z1962⟩,⟨Z2841,(R Z7555 u123 123),Z2841,Z2841⟩⟩,⟨⟨Z607,Z5325,Z607,Z607⟩,⟨(R u32 Z1418 32),Z5970,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2067 112),Z6966,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3211,(R (R (R Z7709 u25 25) u89 89) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R Z773 u75 75),Z5462,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1601 96),(R Z6228 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2326 105),Z7139,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3618⟩⟩,⟨⟨⟨Z244,Z4888,Z244,Z244⟩,⟨(R (R Z1090 u81 81) u117 117),Z5681,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1856,(R (R Z6512 u25 25) u89 89),Z1856,Z1856⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7418,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z379,Z5198,Z379,Z379⟩,⟨Z1197,Z5812,Z1197,Z1197⟩,⟨Z1984,Z6819,Z1984,Z1984⟩,⟨Z2891,Z7593,Z2891,Z2891⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z5370,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u96 Z1457 96),(R Z6024 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2158 u41 41),(R (R (R Z6990 u25 25) u89 89) u123 123),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7761 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5508,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),(R (R Z6288 u75 75) u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z7215,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3715⟩⟩,⟨⟨⟨Z287,Z4953,Z287,Z287⟩,⟨Z1121,Z5706,Z1121,Z1121⟩,⟨Z1899,Z6580,Z1899,Z1899⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7444,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 Z466 9),Z5242,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1235 96),Z5836,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z6857,Z2010,Z2010⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z7641 u25 25) u89 89) u123 123),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z676,Z5404,Z676,Z676⟩,⟨Z1519,Z6068,Z1519,Z1519⟩,⟨Z2209,Z7076,Z2209,Z2209⟩,Z3410⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5547,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1723,(R Z6344 u123 123),Z1723,Z1723⟩,⟨(R u48 Z2405 48),(R (R Z7290 u122 122) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4779,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1018,Z5592,Z1018,Z1018⟩,⟨Z1809,Z6418,Z1809,Z1809⟩,⟨(R u48 Z2461 48),(R (R (R Z7332 u25 25) u75 75) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z330,Z5062,Z330,Z330⟩,⟨Z1147,Z5748,Z1147,Z1147⟩,⟨Z1946,(R Z6696 u123 123),Z1946,Z1946⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7513 u25 25) u89 89),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z522,Z5293,Z522,Z522⟩,⟨Z1360,Z5872,Z1360,Z1360⟩,⟨(R u48 Z2038 48),Z6936,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),(R (R Z7693 u25 25) u89 89),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z741,Z5435,Z741,Z741⟩,⟨Z1572,Z6140,Z1572,Z1572⟩,⟨(R u112 Z2275 112),(R (R Z7118 u25 25) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3512⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4846,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1040,Z5651,Z1040,Z1040⟩,⟨Z1839,Z6480,Z1839,Z1839⟩,⟨(R u112 Z2482 112),(R Z7373 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z350,Z5160,Z350,Z350⟩,⟨Z1184,Z5780,Z1184,Z1184⟩,⟨Z1968,(R (R Z6782 u25 25) u89 89),Z1968,Z1968⟩,⟨Z2864,Z7573,Z2864,Z2864⟩⟩,⟨⟨Z617,Z5336,Z617,Z617⟩,⟨(R u32 Z1426 32),Z5984,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2074 112),Z6972,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u61 Z3225 61),(R (R (R Z7720 u25 25) u89 89) u122 122),(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5476,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),(R (R (R Z6249 u25 25) u75 75) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2334 105),Z7147,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3654⟩⟩,⟨⟨⟨Z263,Z4903,Z263,Z263⟩,⟨Z1095,Z5685,Z1095,Z1095⟩,⟨Z1860,(R (R (R Z6524 u25 25) u89 89) u122 122),Z1860,Z1860⟩,⟨Z2673,Z7425,Z2673,Z2673⟩⟩,⟨⟨Z400,Z5209,Z400,Z400⟩,⟨(R u32 Z1203 32),Z5816,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1991,(R Z6827 u123 123),Z1991,Z1991⟩,⟨Z2962,Z7601,Z2962,Z2962⟩⟩,⟨⟨Z652,Z5374,Z652,Z652⟩,⟨Z1480,(R Z6040 u75 75),Z1480,Z1480⟩,⟨(R u105 Z2166 105),(R Z7014 u123 123),(R u105 Z2166 105),(R u105 Z2166 105)⟩,Z3333⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5526,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1648 96),(R (R Z6307 u25 25) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z7234,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3741⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4979,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1126,Z5713,Z1126,Z1126⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6596 u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2774,(R Z7450 u122 122),Z2774,Z2774⟩⟩,⟨⟨Z475,Z5254,Z475,Z475⟩,⟨(R u96 Z1242 96),Z5849,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2017,Z6887,Z2017,Z2017⟩,⟨Z3066,(R Z7649 u122 122),Z3066,Z3066⟩⟩,⟨⟨Z694,Z5411,Z694,Z694⟩,⟨(R u32 Z1523 32),(R Z6092 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2226 105),Z7083,(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3436⟩,⟨⟨Z989,Z5551,Z989,Z989⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6364,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2409 48),(R (R (R Z7296 u25 25) u75 75) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39387 ok39387)
