import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s43458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105593) (lf 7453376411968333201450) (lf 57349)) (node (lf 1324087979945549830) (lf 981874339568369694) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 12819325103) (lf 7896107275837910876200) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 5239505895649074839560) (lf 14832738461) (lf 14832738461))) (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 900822190994817082) (lf 12684992677) (lf 12684992677)) (node (lf 14027399367) (lf 9150512902146787754038) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 1126034056389017608) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854093) (lf 3375457) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213615283) (lf 6862873421732043227152) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 909815644810723340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194289) (lf 1125990076326559758) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877001) (lf 963859940119330832) (lf 14563877001) (lf 14563877001)) (node (lf 12416622745) (lf 7895981166252251250712) (lf 12416622745) (lf 12416622745)) (node (lf 16577716439) (lf 891803996489564198) (lf 16577716439) (lf 16577716439)) (node (lf 9445854497302812229816) (lf 1107983375874834482) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 106501) (lf 3547567) (lf 1108019660161204266) (lf 106501)) (node (lf 101716168335525) (lf 1080956280485314600) (lf 101716168335525) (lf 101716168335525)) (node (lf 466977) (lf 9372026945722454507560) (lf 466977) (lf 466977)) (node (lf 14967070879) (lf 7748272096877392019464) (lf 14967070879) (lf 14967070879))) (node (node (lf 42333143965709) (lf 3350935) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 981896882039767116) (lf 131403519221903) (lf 131403519221903)) (node (lf 120410416455883) (lf 9298239987019668127816) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549610152) (lf 945846091097194508) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 114910844559501) (lf 3457393) (lf 114910844559501) (lf 114910844559501)) (node (lf 16443154611) (lf 7600770206279531741200) (lf 16443154611) (lf 16443154611)) (node (lf 14027432081) (lf 1157518572252381198) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 9076563774274997141518) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020239958028) (lf 878297595049787416) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138001394393267) (lf 9371702679952213475356) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384921) (lf 1157533967294447658) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857179) (lf 1126015366570393682) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 1126034059207589938) (lf 11208302727)) (node (lf 1400875) (lf 900815593925050414) (lf 1400875) (lf 1400875)) (node (lf 2105521) (lf 9371846805035894243374) (lf 2105521) (lf 2105521)) (node (lf 663585) (lf 6567788562548890320904) (lf 663585) (lf 663585))) (node (node (lf 918820095555379332) (lf 3293511) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8781505959233624260750) (lf 981901277938794580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738445) (lf 9372081016405773746266) (lf 14832738445) (lf 14832738445)) (node (lf 138554573144268) (lf 7453250294686092181516) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 14295474309) (lf 3219847) (lf 14295474309) (lf 14295474309)) (node (lf 12416639155) (lf 7896044212248988041232) (lf 12416639155) (lf 12416639155)) (node (lf 981902380739748034) (lf 1125988427059118094) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528440148023) (lf 9224281842053018107918) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1564831) (lf 756694358065217564) (lf 1564831) (lf 1564831)) (node (lf 4094124085) (lf 7896161312436369653788) (lf 4094124085) (lf 4094124085)) (node (lf 14832853203) (lf 1157533967831318578) (lf 14832853203) (lf 14832853203)) (node (lf 139105067245757) (lf 7453286337776762372134) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 79791760605869319544422404) (lf 3440927) (lf 1126034060818202698) (lf 79791760605869319544422404)) (node (lf 33538124898317) (lf 981883685752750132) (lf 33538124898317) (lf 33538124898317)) (node (lf 1459212463857270788) (lf 9371927869829187059758) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 9445732885817342951584) (lf 7748434226463977652232) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81605370723245044522893318) (lf 3195219) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879686313) (lf 1144034163059310682) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967695) (lf 909815644542287880) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452463) (lf 9224281840953506480140) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905055) (lf 3506559) (lf 14429905055) (lf 14429905055)) (node (lf 1515577) (lf 5829873772398985314328) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 111061681315914) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372063017957968363702) (lf 134151560003622) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351843) (lf 1080971123422527516) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 9150512888952648220702) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1157562556476244038) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824383) (lf 8781596026274342125606) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 9076689890457726533674) (lf 155655)) (node (lf 127005875314855) (lf 1144003926154002462) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292319) (lf 7896134297435675148328) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 6567671468958578475016) (lf 6376087639) (lf 6376087639))) (node (node (lf 7379454317793767399556) (lf 3195187) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433647) (lf 963872585778118714) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 9298122883533751631926) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 6567680478356856487948) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 3490145) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620322978) (lf 9371630615761105649680) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965263) (lf 1157555955514064908) (lf 7583965263) (lf 7583965263)) (node (lf 1974449) (lf 7453232281387094294542) (lf 1974449) (lf 1974449))) (node (node (lf 12550660253) (lf 1116982327450206224) (lf 12550660253) (lf 12550660253)) (node (lf 16711622809) (lf 9372062965723380514840) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 1157540564095877158) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 1071965573972082758) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 1155205) (lf 3293449) (lf 8781541989675883348018) (lf 1155205)) (node (lf 11879653543) (lf 783720904101576748) (lf 11879653543) (lf 11879653543)) (node (lf 1564857) (lf 9371765739143089799212) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 9224011622776840503304) (lf 17114587343) (lf 17114587343))) (node (node (lf 81000833945388945089052676) (lf 3473729) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 1144026466477916236) (lf 105015105904783) (lf 105015105904783)) (node (lf 1053955576194228418) (lf 9371909873022863589454) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1925291) (lf 1125990076192342028) (lf 1925291) (lf 1925291))) (node (node (lf 7674638256168252850316) (lf 3211639) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058213) (lf 8855193839290336739344) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 1157533965415399438) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 7748434229762512535566) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1810589) (lf 878304192119652376) (lf 1810589) (lf 1810589)) (node (lf 105015911276715) (lf 9371729701549977747484) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 945849385739436065) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 135256306122870) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 13355835527) (lf 3391763) (lf 1099009164250562630) (lf 13355835527)) (node (lf 1342097980676988938) (lf 954858789453594670) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1663171) (lf 8043708253324154880046) (lf 1663171) (lf 1663171)) (node (lf 1827025) (lf 8781397851398063046664) (lf 1827025) (lf 1827025))) (node (node (lf 1171471) (lf 3539273) (lf 1171471) (lf 1171471)) (node (lf 3288719377) (lf 1144030864524427348) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 141303216980001) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554572898476) (lf 9224137725765430362124) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 116558702772356) (lf 3342715) (lf 116558702772356) (lf 116558702772356)) (node (lf 16577405111) (lf 7896125277042280857616) (lf 16577405111) (lf 16577405111)) (node (lf 1744981) (lf 141298385584166) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 9224317870850037137422) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14966841503) (lf 819744752848519196) (lf 14966841503) (lf 14966841503)) (node (lf 4094074925) (lf 9372062967922403770396) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 141303620190258) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345000124) (lf 9076599816266155704358) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110512261111943) (lf 3162407) (lf 1126034061355073618) (lf 110512261111943)) (node (lf 97318390292621) (lf 1144013272338382900) (lf 97318390292621) (lf 97318390292621)) (node (lf 1468216364308684806) (lf 9372080992216517935150) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1892515) (lf 7453376393276635529224) (lf 1892515) (lf 1892515))) (node (node (lf 113810124972175) (lf 3342675) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 1135039060579942512) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491851) (lf 1157560353292206088) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762366017710) (lf 1099009160358248460) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117659959279768) (lf 734172510832263184) (lf 117659959279768) (lf 117659959279768)) (node (lf 8120639543) (lf 8855139800492854706200) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856315822150) (lf 141303217422446) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372058511608756486326) (lf 891806195714146346) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413531813) (lf 756694358199435294) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 9372080983420424912926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820701) (lf 1157560357721391178) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106334) (lf 9076870032243798425638) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1098989371161919530) (lf 1335429)) (node (lf 8486322024707295297670) (lf 819747502097350696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325151) (lf 7896161319033439420456) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 1098955284019249160) (lf 8523604055) (lf 8523604055))) (node (node (lf 2885804043) (lf 3326259) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743823) (lf 1144016570873266234) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435877294091) (lf 9298276005921082507318) (lf 43435877294091) (lf 43435877294091)) (node (lf 16711999657) (lf 1098956383799328780) (lf 16711999657) (lf 16711999657))) (node (node (lf 79724190736521) (lf 3244399) (lf 79724190736521) (lf 79724190736521)) (node (lf 169328817668149) (lf 7600761199080276983824) (lf 169328817668149) (lf 169328817668149)) (node (lf 5436416017) (lf 1157562552583929868) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 9076545759876487626766) (lf 16846332147) (lf 16846332147))) (node (node (lf 12483543196) (lf 734172511369134104) (lf 12483543196) (lf 12483543196)) (node (lf 67624059232299) (lf 7600770212876601507868) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385289) (lf 141303620091942) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122097210) (lf 945866983428735050) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1098989371698790450) (lf 1006706695)) (node (lf 97318121808009) (lf 927836092177694764) (lf 97318121808009) (lf 97318121808009)) (node (lf 1548473) (lf 7896026214343152943150) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 891802895300214792) (lf 778333) (lf 778333))) (node (node (lf 95117487743109) (lf 3178821) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 981897981551394894) (lf 131404458746023) (lf 131404458746023)) (node (lf 6241755211) (lf 9298239993616737894484) (lf 6241755211) (lf 6241755211)) (node (lf 16846250187) (lf 7453232280287582666764) (lf 16846250187) (lf 16846250187))) (node (node (lf 150638596341779) (lf 3342711) (lf 150638596341779) (lf 150638596341779)) (node (lf 9002857885867424759972) (lf 6862972500923845558288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1522266157846528083) (lf 1157540562485264398) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863572) (lf 7748524301755060109326) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14832345229) (lf 954852741401444376) (lf 14832345229) (lf 14832345229)) (node (lf 138001528610987) (lf 8855256896282189807644) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 1071950180607967274) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 7305676356389798494246) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1122313) (lf 3490073) (lf 8781596046065551425610) (lf 1122313)) (node (lf 129205167038635) (lf 1116988376039227438) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167980549) (lf 9298113871936450363438) (lf 5167980549) (lf 5167980549)) (node (lf 1810641) (lf 7305676339897124077576) (lf 1810641) (lf 1810641))) (node (node (lf 43433863553039) (lf 3260747) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703085) (lf 1117010366271782998) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 90170759118856) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1098976175008923660) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671562887) (lf 3441021) (lf 10671562887) (lf 10671562887)) (node (lf 12282388647) (lf 9371873810140984098832) (lf 12282388647) (lf 12282388647)) (node (lf 134705007206611) (lf 97867541135393) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 1126034056791670798) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270367) (lf 918823944650850332) (lf 270367) (lf 270367)) (node (lf 8389107757) (lf 7600815249972386922526) (lf 8389107757) (lf 8389107757)) (node (lf 16846151899) (lf 1157536168196784198) (lf 16846151899) (lf 16846151899)) (node (lf 69827243663423) (lf 8781541983078813581350) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 92919001325701) (lf 3309863) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611234469) (lf 954863187500105782) (lf 11611234469) (lf 11611234469)) (node (lf 113812943986823) (lf 9372080995515052818484) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 9224263824355973709832) (lf 1990851) (lf 1990851))) (node (node (lf 113811198828687) (lf 3408215) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 1144050655733727352) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 90170759151628) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372022478413690945710) (lf 765702106136264718) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261056276323049480) (lf 783715955024183312) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 3825541145) (lf 6641539518842936737816) (lf 3825541145) (lf 3825541145)) (node (lf 16577667287) (lf 141303754293366) (lf 16577667287) (lf 16577667287)) (node (lf 1693423836756377656) (lf 134151828439082) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 810742502202319010) (lf 819744752982736926) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8523341883) (lf 9297942731852075089960) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 1157560358258262098) (lf 14832853205) (lf 14832853205)) (node (lf 9445881518900173848766) (lf 9224480013630762303526) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 106663500628100) (lf 3416479) (lf 9076743933653255077930) (lf 106663500628100)) (node (lf 10920724719606218145800) (lf 927833893154439208) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 516145) (lf 8855401018067335692328) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 6272532570977943535624) (lf 8523603999) (lf 8523603999))) (node (node (lf 15944059559947) (lf 3424567) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318524510351) (lf 1080973872671359048) (lf 97318524510351) (lf 97318524510351)) (node (lf 12175256455500821782538) (lf 9298122885732774887482) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136355549855944) (lf 765702106002046988) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 114908697059465) (lf 3342703) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058227) (lf 6198817656675055681552) (lf 12685058227) (lf 12685058227)) (node (lf 16174948559) (lf 747686058359308302) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 7453250295785603809294) (lf 16577880275) (lf 16577880275))) (node (node (lf 14631256222) (lf 756694357796782104) (lf 14631256222) (lf 14631256222)) (node (lf 11585104751533025091634) (lf 6715371533333206204444) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901657) (lf 801734202965245994) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140411) (lf 1126010968523882570) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 4764852231) (lf 3211535) (lf 1098993769745367090) (lf 4764852231)) (node (lf 11342749833) (lf 1144008874291871788) (lf 11342749833) (lf 11342749833)) (node (lf 1515697) (lf 8855274920576303972398) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 134151425556488) (lf 761945) (lf 761945))) (node (node (lf 112711552868493) (lf 3162439) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 1135020368882270286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 9371927891819419615318) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517069) (lf 9076545758776975998988) (lf 16980517069) (lf 16980517069))) (node (node (lf 12147957893) (lf 3473785) (lf 12147957893) (lf 12147957893)) (node (lf 65424633258023) (lf 9297942718657935556624) (lf 65424633258023) (lf 65424633258023)) (node (lf 1522266157846519826) (lf 134151224279054) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1135043461982617780) (lf 9224263827654508593166) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1288081174635479071) (lf 1116982327987077144) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 16845856947) (lf 7896107269240841109532) (lf 16845856947) (lf 16845856947)) (node (lf 12765696389844770185298) (lf 1107978974740693025) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14020102025499227422780) (lf 1098971778707177510) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40134926082057) (lf 3473693) (lf 1099009164518998090) (lf 40134926082057)) (node (lf 1053944578930204834) (lf 918833290969448500) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 696397) (lf 9298122879135705120814) (lf 696397) (lf 696397)) (node (lf 2105561) (lf 1098971776693911560) (lf 2105561) (lf 2105561))) (node (node (lf 81604190059559036492267526) (lf 3391821) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 1080983768276009050) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967755) (lf 765686706262515720) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 1098987170125365260) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659271) (lf 3383707) (lf 14429659271) (lf 14429659271)) (node (lf 135802505322663) (lf 9298239956233342550032) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482325) (lf 108862658322502) (lf 16443482325) (lf 16443482325)) (node (lf 140204310323415) (lf 891803996690890790) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1319071) (lf 963859940924637212) (lf 1319071) (lf 1319071)) (node (lf 12685107357) (lf 9297915704756752678942) (lf 12685107357) (lf 12685107357)) (node (lf 16846119115) (lf 1071965573770756166) (lf 16846119115) (lf 16846119115)) (node (lf 115457138711701987074490430) (lf 8781559997477323096102) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110511187435657) (lf 3522857) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 1116992774085738550) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 7822347328837284118582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 9224281838754483224584) (lf 1958119) (lf 1958119))) (node (node (lf 927837191354318991) (lf 3391835) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1378133375302656018) (lf 5829855753602429288464) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8191291231262545068174) (lf 765688905285771276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 945846091231412238) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1253513) (lf 900809545336029200) (lf 1253513) (lf 1253513)) (node (lf 12416639145) (lf 9297870665461944008728) (lf 12416639145) (lf 12416639145)) (node (lf 14430134471) (lf 765703206922960934) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 909824992270172210) (lf 16712130745) (lf 16712130745))) (node (node (lf 1368103) (lf 918823944785068062) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 8855256902879259574312) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1157562559160598638) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 8781451913285289263146) (lf 1056889) (lf 1056889)))))) (node (node (node (node (node (lf 90117) (lf 2105585) (lf 7748524317148222898218) (lf 90117)) (node (lf 1324087980348203014) (lf 1080953531370700830) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819325087) (lf 8855337967672552390696) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 738667313829609480) (lf 16980353181) (lf 16980353181))) (node (node (lf 7379454313395251101828) (lf 3326251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611185293) (lf 918836589504331834) (lf 11611185293) (lf 11611185293)) (node (lf 14564270279) (lf 9298086854736732602422) (lf 14564270279) (lf 14564270279)) (node (lf 16040911047) (lf 738668413609689100) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 3408225) (lf 44531361898509) (lf 44531361898509)) (node (lf 837769598330101922) (lf 7600743184681767469072) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 1712209) (lf 945844441829752844) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 6272640660667535507470) (lf 16175194321) (lf 16175194321))) (node (node (lf 14564139161) (lf 963877532305375248) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 7600842268271616311320) (lf 16711622837) (lf 16711622837)) (node (lf 16577650887) (lf 1157533967026012198) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 1125997774384349234) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 1126034058670719018) (lf 9463472261)) (node (lf 92919941079177) (lf 1116985077504344104) (lf 92919941079177) (lf 92919941079177)) (node (lf 401441) (lf 9372062974519473537064) (lf 401441) (lf 401441)) (node (lf 14967038159) (lf 8781289765007005958152) (lf 14967038159) (lf 14967038159))) (node (node (lf 42334217707533) (lf 3375425) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904807) (lf 1080976071694614604) (lf 105015105904807) (lf 105015105904807)) (node (lf 129207314784459) (lf 9372026963314640552008) (lf 129207314784459) (lf 129207314784459)) (node (lf 1958123) (lf 1071946880663797772) (lf 1958123) (lf 1958123))) (node (node (lf 114910844559497) (lf 3482023) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622757) (lf 7895918111459421437968) (lf 12416622757) (lf 12416622757)) (node (lf 16174948553) (lf 801729253887852558) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 9224137726864941989902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020239958028) (lf 810737553325326360) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107371) (lf 7600842270470639566876) (lf 12685107371) (lf 12685107371)) (node (lf 14564368585) (lf 909820588183601185) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791611) (lf 134156391841902) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 1098989373040967750) (lf 13355786375)) (node (lf 32438747504683) (lf 918829992434565166) (lf 32438747504683) (lf 32438747504683)) (node (lf 2105505) (lf 9371864819434403758126) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 7305658325498614562824) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828891648401540) (lf 3342663) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 1080980469741125716) (lf 1450033) (lf 1450033)) (node (lf 990906280989769868) (lf 9372063014101892137072) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 138554573144236) (lf 7748398199865981878284) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 14295670941) (lf 3244411) (lf 14295670941) (lf 14295670941)) (node (lf 135802102669491) (lf 7527172381168909221904) (lf 135802102669491) (lf 135802102669491)) (node (lf 1089988771796639938) (lf 1157562552718147598) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 69826975031351) (lf 8781596013080202592270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1826975) (lf 774708756574732316) (lf 1826975) (lf 1826975)) (node (lf 4094124077) (lf 9371900838335818137628) (lf 4094124077) (lf 4094124077)) (node (lf 14832853195) (lf 909824992068845618) (lf 14832853195) (lf 14832853195)) (node (lf 16980598973) (lf 7748434242956652068902) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 84122371432583) (lf 3473695) (lf 9224480033421971603530) (lf 84122371432583)) (node (lf 1351112876781576234) (lf 1080962877555081268) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 1630279) (lf 9298239972726016966702) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8781451894593591590920) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 3227987) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686289) (lf 1144034165206794330) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 945844441561317384) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 8781596011980690964492) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14429905031) (lf 3539327) (lf 14429905031) (lf 14429905031)) (node (lf 3825655861) (lf 6198808653873847435288) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 141300801503306) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968232630) (lf 1107976778805067814) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368227) (lf 1116982328255512604) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 9371873817837565493278) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 945866983227408458) (lf 8389369947) (lf 8389369947)) (node (lf 140204578693311) (lf 1098993768940060710) (lf 140204578693311) (lf 140204578693311))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 9224263843047671382058) (lf 155659)) (node (lf 6715398561535624495238) (lf 774711505823563816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325175) (lf 8855364989270316662824) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 7305541231908302716936) (lf 6376087631) (lf 6376087631))) (node (node (lf 1006739467) (lf 3227955) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 981886984287633466) (lf 26941189349391) (lf 26941189349391)) (node (lf 972891882211819656) (lf 9150666024534118629430) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15503777959) (lf 7305550241306580729868) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072140) (lf 3514795) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 5829873768000938803216) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 141303619878924) (lf 5436465169) (lf 5436465169)) (node (lf 16174948529) (lf 7748380186566983991310) (lf 16174948529) (lf 16174948529))) (node (node (lf 14698143901) (lf 1134996725959720976) (lf 14698143901) (lf 14698143901)) (node (lf 1531963) (lf 9372080980121890029592) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 1071947978161569825) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 134153707487302) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 1098987172675502130) (lf 11074117765)) (node (lf 101716168335497) (lf 810742501865848876) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564849) (lf 9371756733043346669614) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 747687707224096776) (lf 14966972575) (lf 14966972575))) (node (node (lf 81000834017446539126980612) (lf 3506497) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746027) (lf 963883580894396494) (lf 131404458746027) (lf 131404458746027)) (node (lf 1053962173263995074) (lf 9298239990318203011150) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16846282987) (lf 6272640659568023879692) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702859460773) (lf 6420241635954756255760) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033618231379) (lf 909815644944941070) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 8781451897892126474254) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12684861581) (lf 900809545872900120) (lf 12684861581) (lf 12684861581)) (node (lf 12819325107) (lf 7379517370382741323804) (lf 12819325107) (lf 12819325107)) (node (lf 14564270233) (lf 945849391041364010) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 137455329378426) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 1368199) (lf 3375385) (lf 9076870049835984470086) (lf 1368199)) (node (lf 1342104577746755594) (lf 963865988708352046) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 1098969577670623240) (lf 2105567) (lf 2105567))) (node (node (lf 25839664226315) (lf 3162443) (lf 25839664226315) (lf 25839664226315)) (node (lf 7583703087) (lf 981902379597906006) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 725156514947497992) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 7305712370893166362636) (lf 1957999) (lf 1957999))) (node (node (lf 116560313417880) (lf 3375485) (lf 116560313417880) (lf 116560313417880)) (node (lf 105015642841255) (lf 7896134284241535614992) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531274456747122770) (lf 93469494558753) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537855774774) (lf 1099009160492466190) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14966579343) (lf 837759151358033948) (lf 14966579343) (lf 14966579343)) (node (lf 4094074909) (lf 9372080982320913285148) (lf 4094074909) (lf 4094074909)) (node (lf 14967070931) (lf 1157560356110778418) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 9224173768856100552742) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432581) (lf 3211559) (lf 1108019664724607086) (lf 84122371432581)) (node (lf 11879686315) (lf 900819991971561526) (lf 11879686315) (lf 11879686315)) (node (lf 1468220762355195910) (lf 9371765743541136310324) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1990891) (lf 7748524298456525225992) (lf 1990891) (lf 1990891))) (node (node (lf 113811198713999) (lf 3391829) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 1144046257687216240) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 1157562552315494408) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855513644349823500462) (lf 9076870017950147264524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117659959230598) (lf 734173610343907344) (lf 117659959230598) (lf 117659959230598)) (node (lf 3825639465) (lf 9371648634557661675544) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 16375906337) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 909820594223661098) (lf 2039929) (lf 2039929))) (node (node (lf 95119098552453) (lf 774708756708950046) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 6715398561528040243240) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1157562556744679498) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106302) (lf 9224443984833743274022) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 9076707904856236048426) (lf 1597573)) (node (lf 1384489) (lf 837761900606865448) (lf 1384489) (lf 1384489)) (node (lf 9371806279240076607646) (lf 8855392010868080934952) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054815) (lf 9224002615577585745928) (lf 6376054815) (lf 6376054815))) (node (node (lf 5033287691) (lf 3391797) (lf 5033287691) (lf 5033287691)) (node (lf 61026049810447) (lf 927851485340483656) (lf 61026049810447) (lf 61026049810447)) (node (lf 50032947060747) (lf 9372062982216054931510) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712081609) (lf 9076437672385918910476) (lf 16712081609) (lf 16712081609))) (node (node (lf 97316511015053) (lf 3260783) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973740197) (lf 7895909104260166680592) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965201) (lf 90170759168014) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 9224119712466432475150) (lf 16443662547) (lf 16443662547))) (node (node (lf 14631026844) (lf 878287699444989976) (lf 14631026844) (lf 14631026844)) (node (lf 34638576115755) (lf 7895918118056491204636) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 1157560355305472038) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 1071967772995338314) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 9076707909254282559538) (lf 2617319431)) (node (lf 11879653541) (lf 963864889196724268) (lf 11879653541) (lf 11879653541)) (node (lf 1548465) (lf 9150404811357684154414) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 909817293809729544) (lf 778329) (lf 778329))) (node (node (lf 112709673787525) (lf 3195205) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 1080977171206242382) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996941) (lf 9372026969911710318676) (lf 5167996941) (lf 5167996941)) (node (lf 16846250155) (lf 7748380185467472363532) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537345157) (lf 3408249) (lf 10537345157) (lf 10537345157)) (node (lf 1499191) (lf 7527055287578597376016) (lf 1499191) (lf 1499191)) (node (lf 12470404365078758055954) (lf 1071934784021995534) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1135043461982863540) (lf 8781541969884674048014) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14832607389) (lf 963859940656201752) (lf 14832607389) (lf 14832607389)) (node (lf 16845889723) (lf 9371765730346996776988) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978123) (lf 1157555957527330858) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372076526007534436538) (lf 7453250308979743342630) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 22541666230281) (lf 3375389) (lf 1098993771355979850) (lf 22541666230281)) (node (lf 837765199746654370) (lf 1135002774548742190) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 696393) (lf 9371900848231422787630) (lf 696393) (lf 696393)) (node (lf 2105565) (lf 7453250292487068925960) (lf 2105565) (lf 2105565))) (node (node (lf 25840603750411) (lf 3293515) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288670225) (lf 1135024764781297750) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 141298251137032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 9076599801972504543244) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282224793) (lf 3473789) (lf 12282224793) (lf 12282224793)) (node (lf 135801968418983) (lf 9298122862643030704144) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804051) (lf 97867542044722) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672183) (lf 9224480000436622770190) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270365) (lf 927831143905607708) (lf 270365) (lf 270365)) (node (lf 8389107741) (lf 7822176178857304195102) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 945864784204152902) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634747966) (lf 1098987171870195750) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 110511187370117) (lf 3326247) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460059277) (lf 963870386754863158) (lf 103915460059277) (lf 103915460059277)) (node (lf 127007486173319) (lf 9371783759039157452854) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990819) (lf 7748542312855034740744) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908614) (lf 3424599) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 32439284424723) (lf 1144052854756982908) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532684431) (lf 141298251169804) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 801730903155294222) (lf 1974385) (lf 1974385))) (node (node (lf 1261056277933719577) (lf 810737552788455440) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8120639529) (lf 6862900447727854010392) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 137449960644730) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130805) (lf 1107978977828323370) (lf 16712130805) (lf 16712130805))) (node (node (lf 774711505958748292) (lf 837759151492251678) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4228309039) (lf 9371729708147047514152) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1157562557281550418) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 7305712387385840779306) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 9224317886243199926314) (lf 1089541)) (node (lf 10920724719606218145800) (lf 954855490918711336) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 516129) (lf 9298122875837170237480) (lf 516129) (lf 516129)) (node (lf 14967070935) (lf 6567680476157833232392) (lf 14967070935) (lf 14967070935))) (node (node (lf 42332338626571) (lf 3391803) (lf 42332338626571) (lf 42332338626571)) (node (lf 131403519221931) (lf 1135017068199903304) (lf 131403519221931) (lf 131403519221931)) (node (lf 1486230763086635018) (lf 9371909862027747311674) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 136355549855912) (lf 801730903021076492) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 114910844559503) (lf 3375473) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702859460787) (lf 6346391609265000529936) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448465) (lf 1157516373229092878) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 7748398200965493506062) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 774708756306296856) (lf 1286173) (lf 1286173)) (node (lf 11585104751533025091626) (lf 7600815248872875294748) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384981) (lf 1157522972178006058) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229371) (lf 1071972171041849426) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 1099009162908385330) (lf 4765048839)) (node (lf 11879653513) (lf 810743601377476654) (lf 11879653513) (lf 11879653513)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 761889) (lf 1107975677414391816) (lf 761889) (lf 761889))) (node (node (lf 112711552835717) (lf 3211591) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781442908838841073806) (lf 1144027565989544014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832738507) (lf 9298239994716249522262) (lf 14832738507) (lf 14832738507)) (node (lf 16980517037) (lf 9224119711366920847372) (lf 16980517037) (lf 16980517037))) (node (node (lf 14295441541) (lf 3506553) (lf 14295441541) (lf 14295441541)) (node (lf 11437260579666835947558) (lf 9371729694952907980816) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 120410953392339) (lf 141303619895310) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 8781559984283183562766) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613844549646) (lf 1134996726496591896) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16845856939) (lf 9371846795140289593372) (lf 16845856939) (lf 16845856939)) (node (lf 12765696389844770185290) (lf 1157560355573907498) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1711438235534327868) (lf 9076563787469136674854) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 9076870052035007725642) (lf 79790579942186610048679940)) (node (lf 1053944579064422562) (lf 927840490224205876) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5704884229) (lf 9371909855430677545006) (lf 5704884229) (lf 5704884229)) (node (lf 1777825) (lf 9076563770976462258184) (lf 1777825) (lf 1777825))) (node (node (lf 81605370651179753903570950) (lf 3457357) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702697) (lf 1080983770423492698) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 765700456466169864) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 9076689873965052117004) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429905049) (lf 3408255) (lf 14429905049) (lf 14429905049)) (node (lf 16577454263) (lf 9372026932528314974224) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 141300533067846) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 909818395200405542) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319069) (lf 963877533110681628) (lf 1319069) (lf 1319069)) (node (lf 16980091067) (lf 7895990176750040891422) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1157555959406379078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889967) (lf 1098989370893484070) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 110512261177481) (lf 3195179) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686309) (lf 1135007172595253302) (lf 11879686309) (lf 11879686309)) (node (lf 1646665) (lf 7896134305132256542774) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 1098993766926794760) (lf 2023655) (lf 2023655))) (node (node (lf 927837191354310790) (lf 3440987) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1378133375436873746) (lf 6198790635077291409424) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8781587041621250719886) (lf 765700456734605324) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1657395039200477232) (lf 1071946880798015502) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1515673) (lf 918823943845543952) (lf 1515673) (lf 1515673)) (node (lf 12416639129) (lf 9371657641756916432920) (lf 12416639129) (lf 12416639129)) (node (lf 16577650899) (lf 1157518573862993958) (lf 16577650899) (lf 16577650899)) (node (lf 16712114393) (lf 945853789289201714) (lf 16712114393) (lf 16712114393))) (node (node (lf 30239724216359) (lf 927831144039825438) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341871) (lf 9297978760649094119464) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 141303754948726) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 1098976177022189610) (lf 1056881) (lf 1056881)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8781541985277836836906) (lf 155653)) (node (lf 100617059377319) (lf 1116982328389730334) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325179) (lf 9298059825442386935848) (lf 17114325179) (lf 17114325179)) (node (lf 9298154428528259072156) (lf 6124949611188743929864) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 7379454317793297612932) (lf 3391789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992653) (lf 927843788759089210) (lf 12684992653) (lf 12684992653)) (node (lf 13490512009) (lf 9371873831031705026614) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 6124958620587021942796) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 3440993) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177462849698) (lf 8043465042451602014224) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 5436465229) (lf 1157540562351046668) (lf 5436465229) (lf 5436465229)) (node (lf 16175194289) (lf 6567788565847425204238) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393353) (lf 981874338628845584) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 9371765728147973521432) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 909818394999078950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979483) (lf 909835987386449990) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1122437) (lf 3211529) (lf 7453376416366379712562) (lf 1122437)) (node (lf 11342766245) (lf 1134999476013858856) (lf 11342766245) (lf 11342766245)) (node (lf 96718788214909369626001440) (lf 9372080988917983051816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 1098956383530893320) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3408193) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 1117004868713644108) (lf 96218744414351) (lf 96218744414351)) (node (lf 129207314800843) (lf 8855401038958056620110) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056427) (lf 134151425589260) (lf 2056427) (lf 2056427))) (node (node (lf 6493974569610265067656) (lf 3506545) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702591025317) (lf 7379454313390888255504) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 1157522970298957838) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028083) (lf 7305712371992677990414) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1286285) (lf 819744752580083736) (lf 1286285) (lf 1286285)) (node (lf 138001394393259) (lf 7822203199355556839452) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885013) (lf 909820594022334506) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 1108016361223667822) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1171591) (lf 3490065) (lf 9076707920249398837318) (lf 1171591)) (node (lf 32438747488267) (lf 927837191689322542) (lf 32438747488267) (lf 32438747488267)) (node (lf 9445588753034933305504) (lf 7822347324439237607470) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 7453232278088559411208) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453732493) (lf 3424585) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719405) (lf 1117009266760155220) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 131957100478636) (lf 1098971776962347020) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 14295670917) (lf 3277179) (lf 14295670917) (lf 14295670917)) (node (lf 12416639143) (lf 9298059812248247402512) (lf 12416639143) (lf 12416639143)) (node (lf 1089990970819895490) (lf 91270471270433) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1684415537923154006) (lf 1098993767329447950) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 12819095695) (lf 783715955829489692) (lf 12819095695) (lf 12819095695)) (node (lf 4094124061) (lf 8855401011470265925660) (lf 4094124061) (lf 4094124061)) (node (lf 16846135515) (lf 945853789087875122) (lf 16846135515) (lf 16846135515)) (node (lf 16980549853) (lf 8781451911086266007590) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 92918464454791) (lf 3490079) (lf 1099009165055869010) (lf 92918464454791)) (node (lf 1351112876781576204) (lf 1116991674574110772) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 47834058006599) (lf 9372026949020989390894) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1098976174740488200) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431687) (lf 3277139) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686381) (lf 1117024659922944112) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717255) (lf 1157555955245629448) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 1098993767195230220) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 100066162573446) (lf 734170311808974864) (lf 100066162573446) (lf 100066162573446)) (node (lf 3825655849) (lf 6346382606463792283672) (lf 3825655849) (lf 3825655849)) (node (lf 12617996333166656897094) (lf 115459728089170) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9150697582724241866934) (lf 1125991177314582566) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400995) (lf 1134996726765027356) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 9298239963929923944478) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 1071967772794011722) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388959) (lf 9224317884044176670758) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1161938600137375748) (lf 3252619) (lf 7748542331546732412970) (lf 1161938600137375748)) (node (lf 8486285992611741450374) (lf 783718705078321192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 9298086847040151207976) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 7453115184498247565320) (lf 6376087583) (lf 6376087583))) (node (node (lf 2885787659) (lf 3277107) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 1080966176089964602) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 9298239977124063477814) (lf 1663051) (lf 1663051)) (node (lf 16175128745) (lf 7453124193896525578252) (lf 16175128745) (lf 16175128745))) (node (node (lf 82209907429036952849072136) (lf 3539297) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1387141674337476658) (lf 6420169578360718196752) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 7583965261) (lf 1107974028415385612) (lf 7583965261) (lf 7583965261)) (node (lf 16174948529) (lf 8781397854696597929998) (lf 16174948529) (lf 16174948529))) (node (node (lf 14698373277) (lf 1135014318145765392) (lf 14698373277) (lf 14698373277)) (node (lf 33539064487979) (lf 6198817663272125448220) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 1071947981584711718) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936701104218) (lf 1107994370991112262) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 1351813) (lf 3178765) (lf 7748542335944778924082) (lf 1351813)) (node (lf 12416524455) (lf 819749701120606252) (lf 12416524455) (lf 12416524455)) (node (lf 1564833) (lf 7600878309163263246382) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 765702105733611528) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000834017453136196747268) (lf 3522881) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 963883583041880142) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053962173398212802) (lf 9372062995410194464846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 6567788564747913576460) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252833928) (lf 3277175) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16443220149) (lf 7600833256674315042832) (lf 16443220149) (lf 16443220149)) (node (lf 50033483997203) (lf 1157536164438687758) (lf 50033483997203) (lf 50033483997203)) (node (lf 136905641074869) (lf 1098976175143141390) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14832345229) (lf 918823944382414872) (lf 14832345229) (lf 14832345229)) (node (lf 138001528610995) (lf 7600878299267658596380) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711884953) (lf 1157540564364312618) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134010) (lf 1126035157779693686) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1630343) (lf 3408153) (lf 1108019662040252486) (lf 1630343)) (node (lf 1342104577880973322) (lf 981880387217866798) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5704884297) (lf 9298086850338686091310) (lf 5704884297) (lf 5704884297)) (node (lf 1826977) (lf 9224119709167897591816) (lf 1826977) (lf 1826977))) (node (node (lf 25840603766799) (lf 3195211) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288703017) (lf 1080981569252753494) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 1157502079175065608) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 7453286323483111211020) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 116560313385092) (lf 3391869) (lf 116560313385092) (lf 116560313385092)) (node (lf 12819292339) (lf 9150512881256066826256) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771155) (lf 93469495533610) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672243) (lf 9076870019049658892302) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122608365592719) (lf 900809546141335580) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389107765) (lf 6420223629252828135454) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 1157562555134066738) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243729007) (lf 7453376409769309945894) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 92918464454789) (lf 3227943) (lf 1126035163148402806) (lf 92918464454789)) (node (lf 103915460059301) (lf 918834390481076278) (lf 103915460059301) (lf 103915460059301)) (node (lf 1468220762757849094) (lf 9372026952319524274228) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1925315) (lf 8781541966586139164680) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955783) (lf 3424597) (lf 113810124955783) (lf 113810124955783)) (node (lf 8855234388183685070992) (lf 1144046259834699888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405532717199) (lf 725157614727577612) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762365821102) (lf 1126034056657453068) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117659959279750) (lf 756694357259911184) (lf 117659959279750) (lf 117659959279750)) (node (lf 3825639449) (lf 6198817661073102192664) (lf 3825639449) (lf 3825639449)) (node (lf 14564384979) (lf 16375906433) (lf 14564384979) (lf 14564384979)) (node (lf 13872528070710259286072) (lf 945849391242690602) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 99517145063557) (lf 783715955963707422) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228341815) (lf 7379481348182792060968) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1157555960211685458) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 1108019659892768806) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 8781596028473365381162) (lf 1335431)) (node (lf 26940786663433) (lf 900812295390167080) (lf 26940786663433) (lf 26940786663433)) (node (lf 516157) (lf 9298113868637915480104) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 738668413341253640) (lf 8523604047) (lf 8523604047))) (node (node (lf 5033517067) (lf 3424565) (lf 5033517067) (lf 5033517067)) (node (lf 61026049777679) (lf 963880282359513160) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033081278475) (lf 9372080996614564446262) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712081577) (lf 9224011624975863758860) (lf 16712081577) (lf 16712081577))) (node (node (lf 114908697059469) (lf 3285391) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622771) (lf 8855139796094808195088) (lf 12416622771) (lf 12416622771)) (node (lf 14027448525) (lf 90169483993102) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 6567806580245934718990) (lf 16443662515) (lf 16443662515))) (node (node (lf 119859250970780) (lf 734173610880778264) (lf 119859250970780) (lf 119859250970780)) (node (lf 67624193450027) (lf 8855148809891132719132) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901705) (lf 1157562554328760358) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140467) (lf 134153975922762) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 9224281861844227407922) (lf 4764803079)) (node (lf 101716168319113) (lf 1080958479508570156) (lf 101716168319113) (lf 101716168319113)) (node (lf 1548449) (lf 9371765740242601426990) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 945846090828759048) (lf 778321) (lf 778321))) (node (node (lf 95118293082253) (lf 3293509) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458745999) (lf 1117005968225271886) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249052440094493458444) (lf 9372081013107238862932) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15772246187) (lf 8781397853597086302220) (lf 15772246187) (lf 15772246187))) (node (node (lf 12147990681) (lf 3424633) (lf 12147990681) (lf 12147990681)) (node (lf 31339772796967) (lf 7600842263873569800208) (lf 31339772796967) (lf 31339772796967)) (node (lf 1522263958689046546) (lf 1071945231530573838) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1117027414004367540) (lf 1098987170259582990) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1302559) (lf 981874339165716504) (lf 1302559) (lf 1302559)) (node (lf 12550824107) (lf 7896044218846057807900) (lf 12550824107) (lf 12550824107)) (node (lf 67626341195851) (lf 134151827439649) (lf 67626341195851) (lf 67626341195851)) (node (lf 2072701) (lf 7748398214159633039398) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852274697) (lf 3391773) (lf 9076743951245441122378) (lf 40133852274697)) (node (lf 8633913991695816810658) (lf 1144009973803499566) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5704851461) (lf 8855401021365870575662) (lf 5704851461) (lf 5704851461)) (node (lf 1810593) (lf 7748398197666958622728) (lf 1810593) (lf 1810593))) (node (node (lf 43433863536651) (lf 3342667) (lf 43433863536651) (lf 43433863536651)) (node (lf 7583703081) (lf 1135024766928781398) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 747686057956655112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648379043718479918) (lf 9224173754562449391628) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14429708441) (lf 3506557) (lf 14429708441) (lf 14429708441)) (node (lf 16577388723) (lf 9371909838938003128336) (lf 16577388723) (lf 16577388723)) (node (lf 16443416787) (lf 97867541782578) (lf 16443416787) (lf 16443416787)) (node (lf 136905775308983) (lf 765703207124287526) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270361) (lf 927848736091652124) (lf 270361) (lf 270361)) (node (lf 12685107381) (lf 7895963155152276619294) (lf 12685107381) (lf 12685107381)) (node (lf 14698569931) (lf 1157540566243360838) (lf 14698569931) (lf 14698569931)) (node (lf 115457138711704186634616894) (lf 9224263840848648126502) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110512261111941) (lf 3408169) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992683) (lf 981884785264377910) (lf 12684992683) (lf 12684992683)) (node (lf 8486430125394151096454) (lf 9371846809433940754486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1597603) (lf 8781559980984648679432) (lf 1597603) (lf 1597603))) (node (node (lf 927828394321764486) (lf 3473751) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1378133375436881971) (lf 1144052856904466556) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131406606491791) (lf 747686058225090572) (lf 131406606491791) (lf 131406606491791)) (node (lf 1657395039200723024) (lf 891802895702867982) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10330573028833030774792) (lf 819744752043212816) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639513) (lf 8855148807692109463576) (lf 8120639513) (lf 8120639513)) (node (lf 14967038163) (lf 141304022728826) (lf 14967038163) (lf 14967038163)) (node (lf 136905775554745) (lf 1125993376337838122) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810740302977712260) (lf 878304192522305566) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4228309023) (lf 7379517376979811090472) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 141303620681838) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 7453286339975785627690) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 1099009162371514410) (lf 872488965)) (node (lf 1333096279248805896) (lf 963862690173468712) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 499745) (lf 9371909852132142661672) (lf 499745) (lf 499745)) (node (lf 14967070927) (lf 7305550239107557474312) (lf 14967070927) (lf 14967070927))) (node (node (lf 42333143932939) (lf 3473723) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 1135017070347386952) (lf 97318524477583) (lf 97318524477583)) (node (lf 1486237360156401674) (lf 9372080998813587701818) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 131956832010408) (lf 891802895568650252) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 97316510998665) (lf 3408241) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170917) (lf 6420178585559972954128) (lf 12148170917) (lf 12148170917)) (node (lf 14027432137) (lf 765690004797399054) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 8781415869095107444750) (lf 16846315731) (lf 16846315731))) (node (node (lf 1279055281669775372) (lf 878296495538143256) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 103916399648939) (lf 7822176177757792567324) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384969) (lf 891806189405683745) (lf 14564384969) (lf 14564384969)) (node (lf 139105067163867) (lf 134154512793682) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 9076870038840868192306) (lf 9597689991)) (node (lf 12416524425) (lf 819750800632234030) (lf 12416524425) (lf 12416524425)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 1125990075923906568) (lf 729169) (lf 729169))) (node (node (lf 112711552966797) (lf 3227975) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 1144027568137027662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980237) (lf 9372026971011221946454) (lf 13758980237) (lf 13758980237)) (node (lf 16174915757) (lf 6567806579146423091212) (lf 16174915757) (lf 16174915757))) (node (node (lf 14295670937) (lf 3187075) (lf 14295670937) (lf 14295670937)) (node (lf 11437512784544570728486) (lf 9297978747454954586128) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 133605361361107) (lf 1107974028549603342) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511255) (lf 1098989369282871310) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960982613844549646) (lf 734173611149213724) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9224227824150620029098) (lf 7896134290838605381660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 1157562554597195818) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599029) (lf 9224137740059081523238) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 9224444004624952574026) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 954862087988478004) (lf 1417261) (lf 1417261)) (node (lf 630789) (lf 8855419035764380090414) (lf 630789) (lf 630789)) (node (lf 2105553) (lf 9224137723566407106568) (lf 2105553) (lf 2105553))) (node (node (lf 81605370723237347941498886) (lf 3359055) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 1117012565295038554) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 1157518571849728008) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 7748542315054057996300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282224775) (lf 3441023) (lf 12282224775) (lf 12282224775)) (node (lf 16577388711) (lf 9372062961325334003728) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 111061680865313) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 945847192219435046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1319065) (lf 981874339434151964) (lf 1319065) (lf 1319065)) (node (lf 12685058221) (lf 7822239229252087496734) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 141303620354118) (lf 1810525) (lf 1810525)) (node (lf 140204578889951) (lf 9076707902657212792870) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 110512261243017) (lf 3244331) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686285) (lf 1144014371850010678) (lf 11879686285) (lf 11879686285)) (node (lf 4899528713) (lf 8043708257722201391158) (lf 4899528713) (lf 4899528713)) (node (lf 1892551) (lf 1099009160089813000) (lf 1892551) (lf 1892551))) (node (node (lf 1187857) (lf 3539291) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 6346364587667236257808) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 801729253753634828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974511) (lf 134151425605646) (lf 1974511) (lf 1974511))) (node (node (lf 1777817) (lf 927831143100301328) (lf 1777817) (lf 1777817)) (node (lf 16711622839) (lf 8855193843688383250456) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 801732003941990438) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114361) (lf 1071954578855804978) (lf 16712114361) (lf 16712114361))) (node (node (lf 1324087980348211239) (lf 954852741804097566) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8523341855) (lf 9371765736944066543656) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 141304023384186) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 9076599818465178959914) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 1098987172138631210) (lf 90119)) (node (lf 96218610196615) (lf 1134996726899245086) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292335) (lf 7822347321140702724136) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 6272523563778688778248) (lf 1826911) (lf 1826911))) (node (node (lf 7379454317793767399558) (lf 3440941) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6936768500368374268044) (lf 954865386523361338) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399305) (lf 9371900852629469298742) (lf 14027399305) (lf 14027399305)) (node (lf 16577781959) (lf 6272532573176966791180) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 3473761) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089973376486105250) (lf 9297843639466133225488) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5436465225) (lf 1071945231396356108) (lf 5436465225) (lf 5436465225)) (node (lf 1974481) (lf 7305658328797149446158) (lf 1974481) (lf 1974481))) (node (node (lf 14563877001) (lf 1080953530431176720) (lf 14563877001) (lf 14563877001)) (node (lf 16711622825) (lf 9372026936926361485336) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 945847192018108454) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 945864784405479494) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 7748524321546269409330) (lf 11074084997)) (node (lf 97318121824393) (lf 1144006675268616232) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564861) (lf 7895990184446622285868) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 9076437670186895654920) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3440961) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 1135019267223158860) (lf 131403384971431) (lf 131403384971431)) (node (lf 981897982156300482) (lf 9150548944137946316878) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1925323) (lf 1107975677682827276) (lf 1925323) (lf 1925323))) (node (node (lf 7674566190327676371080) (lf 3539313) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443187381) (lf 7600815242275805528080) (lf 16443187381) (lf 16443187381)) (node (lf 16174948497) (lf 891801246435426318) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576181) (lf 7453286324582622838798) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1548445) (lf 837759151089598488) (lf 1548445) (lf 1548445)) (node (lf 16845873339) (lf 7895990175650529263644) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 1157536166317735978) (lf 14564368537) (lf 14564368537)) (node (lf 138005018534075) (lf 1126030759733182574) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 1098993771087544390) (lf 11208351879)) (node (lf 1342104577880981547) (lf 927848737299611694) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1630403) (lf 7896134300734210031662) (lf 1630403) (lf 1630403)) (node (lf 1827033) (lf 7748380183268449107976) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453707908) (lf 3490121) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719401) (lf 1135023665269669972) (lf 3288719401) (lf 3288719401)) (node (lf 61028331806795) (lf 9372081032898448162936) (lf 61028331806795) (lf 61028331806795)) (node (lf 138554170245292) (lf 9076563773175485513740) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 98966516727940) (lf 3309947) (lf 98966516727940) (lf 98966516727940)) (node (lf 135802102669479) (lf 7600977371862391160848) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089990970954113218) (lf 91270472278054) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1684415537923153974) (lf 9076743918260092289038) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14966579343) (lf 810737553593761820) (lf 14966579343) (lf 14966579343)) (node (lf 8389107771) (lf 9372026939125384740892) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 1157555958064201778) (lf 122610245066955) (lf 122610245066955)) (node (lf 16980549821) (lf 1098976176753754150) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 110510650499207) (lf 3522847) (lf 1108019662845558866) (lf 110510650499207)) (node (lf 97318390292645) (lf 1135006073083625524) (lf 97318390292645) (lf 97318390292645)) (node (lf 1468220762757857351) (lf 9372062977818008420398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892547) (lf 9224173752363426136072) (lf 1892547) (lf 1892547))) (node (node (lf 96217938927759) (lf 3293523) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653521) (lf 1135039058432458864) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 141303619846152) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017742) (lf 9076743917160580661260) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117658348617862) (lf 878285499884830736) (lf 117658348617862) (lf 117658348617862)) (node (lf 3825655833) (lf 7379400274593406222360) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822162) (lf 130852890878062) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372063017957162926262) (lf 801734203166572586) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1466531) (lf 1144003926019784732) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 9372026940224896368670) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 1157555959674814538) (lf 8389369941) (lf 8389369941)) (node (lf 140204310388927) (lf 1099009162103078950) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 8781559999676346351658) (lf 1106053)) (node (lf 8486322021408760414342) (lf 810740302842593320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325167) (lf 9371873823335123632168) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 7748263089678137262088) (lf 6376054863) (lf 6376054863))) (node (node (lf 5033271307) (lf 3309875) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 1116994973108994106) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033081294923) (lf 9372026953419035902006) (lf 50033081294923) (lf 50033081294923)) (node (lf 16711999689) (lf 7748272099076415275020) (lf 16711999689) (lf 16711999689))) (node (node (lf 82209907429036952849055752) (lf 3211631) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1387141674337476658) (lf 7379400270195359711248) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 7583965257) (lf 1157560353560641548) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 1098969578073276430) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698373279) (lf 1144003925214478352) (lf 14698373279) (lf 14698373279)) (node (lf 67624059232307) (lf 6346391615862070296604) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401625) (lf 1157555957258895398) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104186) (lf 1126008769500627014) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 1105927) (lf 3195149) (lf 8781560004074392862770) (lf 1105927)) (node (lf 11342766217) (lf 918828892922937388) (lf 11342766217) (lf 11342766217)) (node (lf 2105535) (lf 7822239238048180518958) (lf 2105535) (lf 2105535)) (node (lf 9371950412022486253726) (lf 801730902752641032) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 86321394720901) (lf 3547567) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105872015) (lf 981897979403911246) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 7305658327697637818380) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570453523) (lf 3309943) (lf 5570453523) (lf 5570453523)) (node (lf 16443154597) (lf 7895981161854204739600) (lf 16443154597) (lf 16443154597)) (node (lf 50033618214931) (lf 945844441963970574) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664330421) (lf 9076599803072016171022) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861581) (lf 927831143637172248) (lf 12684861581) (lf 12684861581)) (node (lf 12819325099) (lf 7822239228152575868956) (lf 12819325099) (lf 12819325099)) (node (lf 9150562459341049888920) (lf 1071950177184858145) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034554964132026) (lf 6567806593440074252326) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 1126034060549767238) (lf 13356032135)) (node (lf 102816082665643) (lf 1080959579020197934) (lf 102816082665643) (lf 102816082665643)) (node (lf 630857) (lf 9371873826633658515502) (lf 630857) (lf 630857)) (node (lf 1810649) (lf 6567806576947399835656) (lf 1810649) (lf 1810649))) (node (node (lf 43432789811215) (lf 3244363) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702993) (lf 1080981571400237142) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 725157614459142152) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 7748434228663000907788) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116560313417860) (lf 3416479) (lf 116560313417860) (lf 116560313417860)) (node (lf 135802505322675) (lf 9298086833846011674640) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368595) (lf 141298654019626) (lf 14564368595) (lf 14564368595)) (node (lf 136905775538391) (lf 1108019658282156046) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1318945) (lf 900827138327379996) (lf 1318945) (lf 1318945)) (node (lf 4094009373) (lf 7379454321087469649950) (lf 4094009373) (lf 4094009373)) (node (lf 14967070923) (lf 909835987185123398) (lf 14967070923) (lf 14967070923)) (node (lf 69827243663455) (lf 7748524314949199642662) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 110510650499205) (lf 3260711) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119232770189) (lf 927841589735833654) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211393167559) (lf 9372062981116543303732) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925283) (lf 1098987169856929800) (lf 1925283) (lf 1925283))) (node (node (lf 113811198697607) (lf 3359063) (lf 113811198697607) (lf 113811198697607)) (node (lf 1466419) (lf 1135043456478969976) (lf 1466419) (lf 1466419)) (node (lf 131406606491847) (lf 1157503178955145228) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762097385646) (lf 747687707626749966) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 774708755769425936) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 6346391613663047041048) (lf 8120639541) (lf 8120639541)) (node (lf 14564384967) (lf 17248977060) (lf 14564384967) (lf 14564384967)) (node (lf 13872528070710259286072) (lf 1071950180809293866) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 99517413499013) (lf 810737553727979550) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228341791) (lf 7822203205952626606120) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 134154512769106) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 1126034058402283558) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1098993769208496170) (lf 1597575)) (node (lf 31338833174537) (lf 918826693899681832) (lf 31338833174537) (lf 31338833174537)) (node (lf 516153) (lf 9371900844932887904296) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 6124958618387998687240) (lf 6375989279) (lf 6375989279))) (node (node (lf 1155085) (lf 3359031) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 963880284506996808) (lf 97318524510375) (lf 97318524510375)) (node (lf 1486237360290627659) (lf 8043744288718243676218) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711753897) (lf 747687707492532236) (lf 16711753897) (lf 16711753897))) (node (node (lf 97316511015049) (lf 3309935) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025331) (lf 9371648630159615164432) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448521) (lf 141298251186190) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 7305676343195658960910) (lf 16846348531) (lf 16846348531))) (node (node (lf 14631256220) (lf 878288798956634136) (lf 14631256220) (lf 14631256220)) (node (lf 67623924949035) (lf 9371657643955939688476) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 801734195516096545) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140443) (lf 1107996570014367818) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 2617368583) (lf 3162383) (lf 8781596032871411892274) (lf 2617368583)) (node (lf 12416524453) (lf 1116987276527599660) (lf 12416524453) (lf 12416524453)) (node (lf 2105533) (lf 7600896323561772761134) (lf 2105533) (lf 2105533)) (node (lf 778273) (lf 1071946880395362312) (lf 778273) (lf 778273))) (node (node (lf 112710479126669) (lf 3342661) (lf 112710479126669) (lf 112710479126669)) (node (lf 7010555477762724118670) (lf 1135020366734786638) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432139) (lf 9298140915524447191126) (lf 14027432139) (lf 14027432139)) (node (lf 15772262573) (lf 1098969577939058700) (lf 15772262573) (lf 15772262573))) (node (node (lf 14295474329) (lf 3449251) (lf 14295474329) (lf 14295474329)) (node (lf 34638307680295) (lf 7895990169053459496976) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157712302098) (lf 1157555955648282638) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1135041812513849524) (lf 9076689875064563744782) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1288081172622204942) (lf 1080953530968047640) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 138001260109995) (lf 7527172387765978988572) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072694859) (lf 141303620124714) (lf 67626072694859) (lf 67626072694859)) (node (lf 1711438235534573660) (lf 8781415882289246978086) (lf 1711438235534573660) (lf 1711438235534573660)))) (node (node (node (lf 40134926016521) (lf 3440925) (lf 9224317903835385970762) (lf 40134926016521)) (node (lf 1053937981860438178) (lf 900818892459933748) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 598021) (lf 9150548926545760272430) (lf 598021) (lf 598021)) (node (lf 1777873) (lf 8781415865796572561416) (lf 1777873) (lf 1777873))) (node (node (lf 43433863667727) (lf 3375437) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703057) (lf 1144031964036055126) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 1157516372826439688) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 7453376395475658784780) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12282175623) (lf 3359103) (lf 12282175623) (lf 12282175623)) (node (lf 12819292327) (lf 9371927853336512643088) (lf 12819292327) (lf 12819292327)) (node (lf 16443449557) (lf 141299190890546) (lf 16443449557) (lf 16443449557)) (node (lf 140204310421687) (lf 801732004143317030) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270353) (lf 954852741669879836) (lf 270353) (lf 270353)) (node (lf 12685107373) (lf 8855193846986918133790) (lf 12685107373) (lf 12685107373)) (node (lf 16846119123) (lf 1071965570347876385) (lf 16846119123) (lf 16846119123)) (node (lf 115457138711704186097745982) (lf 7748542329347709157414) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92919001391241) (lf 3424553) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234445) (lf 1080963977066709046) (lf 11611234445) (lf 11611234445)) (node (lf 8486466154191170060422) (lf 9371864823832450269238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1089999768120737954) (lf 1098989368880218120) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 927837190414786694) (lf 3359067) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1378131176279400466) (lf 5756068777307456864272) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8781650092566125297862) (lf 1157516373094875148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657395039200722992) (lf 909817294212382734) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 10330573028833030774792) (lf 837759150552727568) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416639157) (lf 9150296712871999160344) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 765703198936973345) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 891810593760657458) (lf 16712130777) (lf 16712130777))) (node (node (lf 810742502000967812) (lf 900809546275553310) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341879) (lf 7822239234749645635624) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1157560360137310318) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 7748434245155675324458) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 73733) (lf 3514795) (lf 9076870034442821681194) (lf 73733)) (node (lf 97318121824421) (lf 981877088682983464) (lf 97318121824421) (lf 97318121824421)) (node (lf 466993) (lf 9298239969427482083368) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 7453124191697502322696) (lf 17114587355) (lf 17114587355))) (node (node (lf 24740957921293) (lf 3506491) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221927) (lf 1144024267454660680) (lf 131403519221927) (lf 131403519221927)) (node (lf 1486237360290619402) (lf 9298086864632337252424) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 136354878521512) (lf 909817294078165004) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 114908697043081) (lf 3441009) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 7526983229984559317008) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948557) (lf 765700456868823054) (lf 16174948557) (lf 16174948557)) (node (lf 16846315699) (lf 1098971777096564750) (lf 16846315699) (lf 16846315699))) (node (node (lf 1279072875734892573) (lf 783715955561054232) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 12685107379) (lf 9297915703657241051164) (lf 12685107379) (lf 12685107379)) (node (lf 16711885015) (lf 891806195512819754) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 1108000968060878930) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1122439) (lf 3326223) (lf 9224443991430813040690) (lf 1122439)) (node (lf 6789194545579406164104) (lf 837765199141748782) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1450145) (lf 9298059828740921819182) (lf 1450145) (lf 1450145)) (node (lf 729121) (lf 6272640657369000624136) (lf 729121) (lf 729121))) (node (node (lf 774704907479523460) (lf 3260743) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715618958) (lf 963886879429279828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 9372081014206750490710) (lf 14027432077) (lf 14027432077)) (node (lf 16980222125) (lf 7305676342096147333132) (lf 16980222125) (lf 16980222125))) (node (node (lf 12147990661) (lf 3195259) (lf 12147990661) (lf 12147990661)) (node (lf 101717107957927) (lf 9371765723749927010320) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605361377491) (lf 1157560353694859278) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511223) (lf 9076707889463073259534) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302671) (lf 878288799225069596) (lf 1302671) (lf 1302671)) (node (lf 1548349) (lf 8855364982673246896156) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 891810593559330866) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 7305712385186817523750) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 79791760605864921497911300) (lf 3408159) (lf 1108019662308687946) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 963869287243235380) (lf 26941055131661) (lf 26941055131661)) (node (lf 696325) (lf 9298140893534214635566) (lf 696325) (lf 696325)) (node (lf 1712289) (lf 7305712368694143107080) (lf 1712289) (lf 1712289))) (node (node (lf 81605370723245044590043142) (lf 3457359) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16174686383) (lf 1135026963804553306) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 801729253485199368) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407411798191) (lf 1098989369148653580) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14429708423) (lf 3473791) (lf 14429708423) (lf 14429708423)) (node (lf 9076653869361651925158) (lf 9372080975723843518480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 111061681578058) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372063017957968363734) (lf 1071947981786038310) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1319057) (lf 1080953531236483100) (lf 1319057) (lf 1319057)) (node (lf 12685058205) (lf 9371765731446508404766) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 1157560357452955718) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889919) (lf 9224281855247157641254) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 6198790635083801870468) (lf 3260715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460010125) (lf 1144021519950659638) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101460473106039095304) (lf 8855364996966898057270) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892519) (lf 9224443968341068857352) (lf 1892519) (lf 1892519))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945179827) (lf 6420151563962208682000) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125265038) (lf 891801246301208588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 1107975677817045006) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393353) (lf 954852740864573456) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 9297915701458217795608) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 1157522971909570598) (lf 14967038151) (lf 14967038151)) (node (lf 16711884985) (lf 134152365310002) (lf 16711884985) (lf 16711884985))) (node (node (lf 1324083581899038726) (lf 963859941058854942) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12819325111) (lf 7600959370658021179432) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 1157562559697469558) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 9224173771055123808298) (lf 2105597) (lf 2105597)))))))
set_option maxRecDepth 524288 in
private def p43458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc071802d17be31ac0fb83cd06de1adc1888c77112a17ac40d89510f752f7e0718a7f0d4a1aa43fe8437085e31ca53fc66b2371038e40087ff14fe038c33587331add29fe35386a90ddf200c3ff865d0ca6110421b828709861b22071c6a70d461aa433587fd14fa29fc40087ff0052038c3988df5212230d2071c0290ffa04f40a18b850ffa2004649859906ea07543ff8c95176617bc1e9819f10aa2064426817700a2240c4018c8f14fa29fc3f9865d0886110400c86ef0d6e31dc060850d0256190c07280e3190a185c5ef46ef8d521bba639c31d077a31cc614cdfd1b6e0e5c6e446ef8dde025c3fe880119261ffc64a88030fe630a436183d10cd635bc3988733027a050c5c28bb303aa0dd42cc85ef0ee2068c89d89328ddf1ffc401865d0ca6110421b82870ddd477e40187ff0cba194c377c6c30d921a9c26146ed8dde198c3764c358ffa200c647865d0c96110421786cb057a13f461a86d1190947762f783d3033e216c40f89550f75476e38e91c8a3b3079c38f83b90611475e049849aa3ab37842658df8a1a304bc86851bba376200c3ff86a30d81474e29c88e5801a239448a880ea3a31a0437351cf8d0646b28e6c1bf032524f602f8869104724f441151cb889615140a08192a3931ffc3fe91c78bae1eaa883c873220e11aa8e2c441085e013c02482b6a3871104217804b008a0ada8e0c579235946fe02691aca37b16dc29b51bb90061ffc360866b1bea35a48dcc8010ffe46de1978732a36b200c3ff86a90d8146ce3fe86290cc146c61f98363084946568c99194a35f0b840f4823ea35b111c23c51ab8a3a122a8c1d1830345469e32191a70fa946a632187d9234f45ec48051a59032224c188495792ae25644a551a38b4605328d0c1db07b20ffc2225071887210a4838519f8e2219da3b3c5170ecd467645d846aa33717e426147678ece122a8ccc4a109f1465e4528424a32b08fc33f8210a2fb45f4212519383c2078c11f51918e1e1d823b3c44708e200623b1c7630cca1d9a8c7c71b060d46363388018a3171c5c3af5189872e0bea8c3c8211219308e3fa87f91845461640d8934a307190c42a894f12052fae5fe83fb17d546064a7888491d7253c4754909903e2424321517f8c8e13e28bec8a322f725644ab517986221094449894f114933ce35286c699e333cc6788444a2ef0b841ee81e9050d35ce6b98d75088945d638b8676a2e71acc33b517183d245be1ee8330a2db0dfc0a3516b8d1619da8b4c3dd05c211126cdc6a50ced36666cd8d990889459e3f086e89af335e46bd8444a2cb19fc33b516383c20c8c11081f4a2c3245443f515f863a051a850c49b2142092a41cc839128223328aed0eb11c5456e47f8946a2b303848abd14b1179455683e88cca2a71a0c33b51518d6a19da89ec3d32279453e070914d90da452e495883aa293112435a84aca28f1a0433b480991762024466849aa28b079c35983b704b5450e3558676a2831dcc3b2513f8cf21f6c3b4480d9076203443681fe8fb31fd43ec513d8fee17bc21281a3114a44ee4a78854a2731fec37c9137884a248449188a8a26b253c48e513391c6250e4958942a26309bc05f512f863a0c84752512d8e3619da895c95911dd44a648d88dd92b22372893d0a1214944961249123a15a21ea890c819110a099288fc6810ec9447614782951a41446e87f8468a23323fc4605117893e4456850824ca2270244146824ca223230c1268817902e220a887c88110270034408c8131021443684a8468a217205c439510990e611b4883c817118544164a08838a197432c10151038af201340b651018076200c40086990d3611ec109846903fe43fe46088ff10e143f633c8698a1f7084c10048cf901a233c24f50f9805a006287bc46911762024466849ea1eb14e4879d0ed08d943c633c8676a1df200c3fe86790dcd43b645d894111c143ae49588cea1d30ce417d50e78e3e19da86cc8030ffe43620a2c145003131fe36986cf18fd439633288010ffe439429c85370a921cc433d8dfb0ac619f46ee50e58cca20043ff88e71026223c17d82f906720c2c399867b1bf5438e19c856321a1438601f8018a1bf0be48678536a1bb23fc47350db922a239286cc2710d85322e40188010ffa324c64586cd1901435e01d8200a1ab0a3c12450d383ca19da868c53905f6433e47388ff111d433601b82950405432e435880911120bea864c02d029d431e40188010cba196433e90c589161a82861c037007634a2860c4af0d8142fe40187ff0d82200c3ff865d0ca642fa416c93d105942fe36190bd84ee130a85dc8010ffe155439850b9922a223285bc49d216b003446790b39256202a858c067025542be088803d01ed42b683e81fea157097436150a98cf637da853c74318cd429604a849c995b1d046565077812a41da851d09f093d4286440909f91fe234a84ec0490031426e2659099893e425e2369095a1162332458c93d1161424e40087fd0aee1d7a62ec8030ffa317463086cd093d42460228018a11f00f400c508d91020932845c941117521f6495887ca11300ec84050878cda19ac842c5790a8d420e235847b0d314206101907f90f641f64a0886aa0f7132c236507990061ff415386e8a0ef132c24f50758076080a839c441085e41c60f181e5056d41be28782d50df1) (q (ReplayFast.packedGroup 6 0x4063fe880302022f1c57587ff198a2bb442a830d11db013400c485590021ffc09f81410e71105e20b87fd100619742208443021204b45ad865302022f1c576865919ce03fc69d8855170e015465188ed001e130c24586a709ce12b40c580f491db1ff44018aeb15da424242ac7fd100604045e38aeb15da04cc5ae8018882f1ff4401865d0882110c084812d16b6105c21b806915d61ffc6628aed19ce342c07f8d3b061a012400c802d167d106640d84188c670a1c361441991da152a20bc8030ffe1b220cfc65d0ca6130a080c8030ffa1ffc66283d3020220642f7885502ef074c0cf410787a617bc081c1d3034504063fe880303a62004661884d02022e1c2cc837502e5040608487fd1002200c32e8443088204045ad812d00ee01e435041018ffa20044018cc3020232f42c6890310be1ffc66285ef03a604243f98177082e0da4071815302f22f9c3098643037a041c0818ccc82ef24cc3fe88031002330c0808cbd0b1a240c42f87ff198a17bc0e981090fe605e43b6874101c6054c5f386130c8648840db8107199904063fe8803020231b4499880119861fcc0ad80e306d204f40bb8cb28203229442f884d0ffe1ff44018cc507a6074c084880119861fcc32e844308820dbc90f8b8723ce18cc2c68cbd02aa056c5f380e307ea10940de80c902522d6c91188030ffa106408081bd02aa2f9a911c7fd1006200466191e70b2a328c2c68cbd0c66213490f8b8706de229442f87ff198a0f4c0e981090fe605540ad8be701c60fd421281bd05a60414610807d1999479e3fe88031002330c1b791e6a443240c42f87ff0ffa200c66285ef03a604244008cc30fe6197422184410e82038c0a98be70c26190c0db80c9020604a45ad521f86de074c2cc8172a43b0f4c4a6519190021ff48c8521b926e213a90cc8a70849485633e869aa41f121434c51f18d5243628f5c6a30dcd460e35186e8a27b2004401865d08861104095806700ca1a826e4c803100243f266ec6af0dcd335e33c869a82131ff440187ff198a04242f78cd682131ff44008803198604245c383750b32075404b87ff198a05cc426881910aa485466bc1a5178d042604b87ff0ffa200c662880119861fcc32e84430882335c0a8803f02ae05640228b5d17ce038c3b18cbd02562f1c0e8836907ea1634309874116b617bc1e9913d230604246744cd78052200c3fe8c6f95d62bb400c4bdf8526363a5c4c959112d2d768f887fd1002200c661815702b2038c3b18cbd0e8237ea4a6c7f3129a1eea449c93b103b242c428430f85961bea186c80310021ffc3fe87f30cba1964220843d085e46dc24586990d42483c33186670cd219e433f867b23d609c436091af005a0ae45ef9219061e330c5ae8c6f18ce143c0eb82d7079a1bec48e89211032207444988a92362038c1af82ef061a0db45c48c2b82ae0062187c6590cba122c33c867f243210bc22082b90ffa37742ca830f185611f466b8ce5051e3372187c7f306de37241875219885e110415c87fd188236dc6c8828f1be9485e0238018a42b0f4c0d15213900620043ff87310cd61b0a908c8030ffe1b0a907c80310021ffc34c86630d85483642789371209482e40e884291fb208447e52099236481e4ac885c925319e4374481f928224a2034c0690ffe2004401881f0e6101a640187ff00d219b43605205844647ca901c535219e0bda8fec8010ffa47f2900c8010ffa1a1c3b0406980d2200c3ff8bfd0d8219bc0a251ff90021ff421e842f06be1c3c34391fd8b061d7a8fdc86f21720bda8fcc17902d547de3348698a36f196432e848b100620043ff86a10d3247ac33291b6a3eb00a400c51f383c207d28f8c8010ffe04dc09a8738a3df20043ff87fd198e1d0465f50c58e6630d60a1873080d32ff41978069186a013c635d1eb1006200432c865d218930d64018801088210f411f8c3480d3200c40087ff00d247b434c4069900620043ff806918d547b633186c0a3d7200c400865d0cb2110421e823f091619fc34c430f879a0c3c3b88893129e24ca8f4c803100219fc117869a910b0b441e882650df644d444251e78fe624cc3b850798d5e41e28f2c32f005a07da8f1c803100219fc112869a9b930bbc21e842f0cfe19ec6c88dfb19270d7c63ac33901c531ae36086630d352ff640188010ffe1ccc40fc66b0d8106860e985ef07a61eec4aa881f10b606825c2c81d12412cfe8da828690f300ac00c463d80ca006220fc82110f105de2c9877081c7038c3fe88011926200c64787ff192a1fcc36186c102ee18e431e85930b32321c5c2813717660f4c3dd894d02f220645ef891d167e0b5c37d41778ffa20046498803191e1ffc64a87f30cba110c22081771766074c2f783d318ee1eec20f837306ea25344aa8bfd170a206440f891d10b61bec0d1850f0a26025c63a8b3f00fa04b20bbc8030ffe038c36086c30ffa20046498c8f0fe637243b88933126a24ec40c881b103e253448f885118d62e140ea817700a22f7c59f91e185ae144c37d4c6b8ffe1ff464a87f3026e04d46438c6b0bce42ee1e687ba9b930dd41b78b85026a31aa63bc3d30bde1dc43dd893318e7253c4a64bdf8cba110c2208bde986b431c34d4bdf817204b245ac7132175225647f88b480eb01d400c431185aa1bea071c7fd1002324c3ff8c9514fa) (ReplayFast.packedGroup 6 0x3445d8941100d44de014913580d604b2893c941233943f6438886b11fe2504473887b0a72002c12650f98672432a649cdbb088210bc21e84371af2324c6cc50858cce19a400c8665060a04e40b24b33966634b433f867921092cce33d8b32a16702543ff87fd189e3134858c787214f1e1488b4b338cfe2cca850c7cd0dad424e0998164986320043fe8c30994b32a43678ca4966719e459990858cba192c220842f057219f4619c4f71b9130c661990850e7e1cf461850858ffa200461980e30e82316a6e4c045037e03ea69dc8cd0dae243e4a0890e9a1744241014ce781f6063c66e4b33888210bc6a18cbd1a6e34fc15e87cd16662d1e3fe8b47189d32e60df8198996f32dc3c38cb899bb19a43338665060e01140df8cc30031331e3a18792998704fc0c84cc18aba11b23c5c78b0f1201a265fc095214132f632e864b011213f2657c3330405328e893824a968f132c33e8d289667447433f8d1a963f2ccc5a380d7163d0226331865d0c96022434184f8993b038400690b31075022640187fd088210bc37686e70d0a0ada043c089001e021a188c7fb06213256171812898e31b5424d909f122d31ae30f87f098af18942c24c339866429c62b4c69a0fe091a632c1e7069a0c24201816497d3149c175812a979714548cc4b8b8a3a17cc33046f98ff61be25afc52502512d6e39785fb0f912bd61e987b891fb18b420887f10fde23be38b867b1b3523262ce86230a2e1982452c6a30de1225e02280f290a30f343fb82c5236222944284867837216e447e88668b1f163c0b9485790ae2cec1658b5a90af0b5c1648c6483eb00b40fa41a383ae02842f681a290a31fdc2f387ba909f1c4c22585550a891596321920d02e501a60348565007a1ffc3fe8ca28acb1ffc3fe8801198e110c32e84410aca04b45af81d710a22e2c1ba859910ae24dc427817290a3197403480450ffa1ffc22084430aca04b45af8801198e2bcc57a81010fe631b4638801906de04ec65a85930ee224d449b885090af1ff43ff865d0882110c2b2812d16be04043f98851923e47822b2c7ff0ffa2bcc57a91f5008a01a2238c7170f59105640088030d350cee8838200840f0a9412d419d8d0e2322034ccc31a2e11c410387ff0ffa2bcc57a8801088619742208c6b090a04ac5af8069033a05540a98c950ec647bc67480ff23ea343a0ceccc308e231ac242843d088231bc3ff87fd17d231ac238865d0882110c242812b16be033c657846f040e05b40668c69040a2d72034ccc3087a11042388c6b090a1ff43ff8b8b0cba110c0958b5f0aca32f40298c25047e07e403484370ca619642ad8cdd06620bbc07f8801198e16641ba81d7040e0d440b98c9502ca212c4278959126e225c42b833b082a0fb40ce8c9d03122f2a2b2c7ff0ffa20046638b8b0b320dd42388c6b090a040432e8441088604ac5af851305ae075c33e8463040e1fcc32585290af247040b98cbf109621444ac890b11de24942b286f90c121b2c66085d509f933763fe87ff08e231ac242865d0882110c0958b5f00d2339c07f8d0b199b00a40a64cc3840e1ffc3fe8af515e643e265ec06919cd31ae2388803100219f434c48c98e32424a238c7fd0ffe19742208443197a04ac5af8803100219642458c6b23c611c2423c847115e2322238d0fd0cba192c220842f08e132f63ff87fd040e328e5798af510b7009400c4207807e081a238c4ff057e216a103c04d0ffa1ffc32e8441088604ac5af847110062004325842f0d42372427f885b040e0afa42dc7ff0ffa32bc0808c690da2328a238c85b08e200fc42ec65d0cb2122a42dc7fd0ffe21745af8803088210bc657885b0096328c15f91c30cf23372651c7ff0ffa32bc4018c690dda034469b4b6b924a2116485884490bb110c32e84412161216e3ff87fd0202110421786cb0da231a402582be83770b5c289810a80d31ffc3fe8af510ba06ec0348b6b10b531be11f8b5c90bb013442e41bb837601340dd885d807e46da0ddc1bb0c722172636c139003121763ff87fd15e62bd400c8025236d06ee03484bd0375210e35a8840828b051439848418e1e19ec33b41bb82021ff43ff806901722d7c28982d7017a2f2c04b8801198e2bcc57a87f323ea21044218caf03762fa40a8894d1715210e40188010cba192c27e84f90cf211c434c4841807a01248db41bb83ae033c30b810b1082210c4ac892310ba21640dd841503392f2631c844716d71ffc3fe87f3034a47d457989e7162f074c8ee46398c72216c0344b098af2059a42dc65d0ca6130c35392108c73111c22084370c720a1c42ac1e121f118e6223865d088611040f2801910aa0094096885b0c7125360ea83750b3205cc44987708c7318e44a6485b90021ffc09d81390e7118e608088010ffe1ff43f981d510b64774663863916bd216e08088010ffa1fcc5e48b170c730dd431c91e09037255440cc90b10b518e60ea88010ffe1ff448e891f1032206c42781730c721664663921d1791253608087ff0ffa1fcc5848b6b1716144c16b85ef07a61bec89a894c970f1c3c33b4479888e19f423c4b5d9006200490a48a598e6229259fc1e504a219da576c4470cfa19da410c4470e26421220bc82110cd0c361b991370df50406080803f0ffa200c080802518dd042635287ae8203042408084171a15))) (q (ReplayFast.packedGroup 6 0x2c8c45a8213100620043fe823f18922d365a88b4d0e7e31fc1008d8e989322d404480c90cd2199c89e806d00311dbe33f867d011219e48f7864b0cba032427f83690cce198c616876f0cca198c3ff87fd18912f866c982951bed2d465f180cd16a12d365f080cd1699312e00c81eb004a08fa623c8010ffa311c65680e2988f1cf43a18c80916b19fc45a4c3786d2199433191c89867022433c8bdf0c96197406484ff088210bc15b83690cce198c3ff87fd087a10dc1de8c2d18b6313c6268c370f0e19ec6ff835f164522d633e88b506d2022406486670cca198c3ff87fd0cba192c33c84ff185a471c3b7c64b0cba022406484ff088210bc15b8bdf18b619ec3b78de91bfe42cc6dd476f8c96197404480c909fe200462587f316461dbc623815b129a2e0a45ac67f1169202e405800c916b02240648441085e46dc45a492d925a342a47ac8df124623d245ac67d116a315461988b50cc60da404480c90cce200c40087ff0ffa1974325803723b619e427f8c2d18b6313c626867b0d42377c6ff8de908f61e1404990f6986722d46198c558cf6364a619c8b501120a5433c90a8916b19f445a873b0cc60da404480c90cce1974325843d085e44dc1af867909fe2c8c618cc5b185b17542564b23985a20043fe8c4f0e7e312a45ac6630cd2096c1b49137164622d46c84b238e7610bc21e835f1002200c350847b0cfa19e41c583690112199433187ff006e476c14a8c751b8e0ce4591855d08d622ec4a0888905ea0c2c3998df49647038c1b4864b0cba022406484ff1002470c62d8c7b125b1cf46404915922a24b24a2c915128924d600c813b02cd0da633e83688edf20043fe8c4f0e7a312a1b4c67f06d115866198ca88abf034406b8b2286d319ec62a8089019220043fe87f30cba19643258441087a10bc2c2835f0cf213fc15f8da117be30c46ef8d931b9637c46fb84d1188e30b46278c4b0abe158419a833706d21dbc3c189350faa24dc4ae4da18112032421784410cf20afc325865d09fe315421e835f0cb2161433486630ffe1ff412d838b1b4231d46458c8918ee35ec26882951862313c6268dcb1be21e1409790e49b43198c04480c9085e110433c82bf0cd20eec12d4c8b819210bc22082bf0c96197427f86590b0a31d464484d1191535ee6f091b11bfd31de9108d9298ab19ec62a4c5ba42a431c6ed4c558112032433286630ffe1ff432e86590c961104217858518aa377c6c98df123de0adc33c84ff1bee1344645855f06d231261dc87ac86d31ffc0448dbb051a31344008c4b0ffa313c3f98dff0f0e1e1461b91131892063443d8ba3128221ac866836918ed315632c864b0b0a0224064866310061ffc220842f23de0adc33c8bdf18620ccc62a911b1b42488404890cd10d6250443d90ab0491315661883330c96197404480c909fe199c3328663100620043ff87fd188e315462d86cd1b1e376c6f68037040613344388de711fe12b447385b10a6215243988df497bf2f7c14682951b652f7e5ef8d7aa443360c2b18d889b4336b42b18da0a43f11b490ed08b10f5485626784d11ba148361db87aca3df02240648441085e44dc8dbc679057d46c62b18df2a26f19a43319135876a096a88dcddb0ac637b2863c4cd1bcd022633f808899cf059c67380f29a2f06fc07a8ce702c92d1e8db8d428113022433286630ffe1ff45a38cdd87761eb25a3c089168e337468b4c9b8b6214e264cc03b223641d264bc7ff0ffa325c3c58c9b0f0a326265eccbd08d9421665288bc922324ac4884cdd876a3372698d0b5093d32de3e68792992f1ffc3fe8cb7192d345e044866321b2345a5a3c67b168d339e01484430cba110489a4811801a20444384b4799ce2d1a692c5851a41342e01d8d0a9a4301148d84c89885e10f41af87ff1bf2363c6fb8dc71bda0ce42b180e319121e1c3c290d099cf10bc21e835f0cd2199c220843d008a06fc00c816519ce01c442a823e99cf200c40086a100e6431a63ac42f087a0d7c6ed8de11bbe360c63a8dc0997b22f4653c7cd194b24ac48886d6968f19ec5a34c8b90061ff46528c46968f350c33c91b696670a24865408996660224690867f168d022633d867f011130ce63d873f194d02265998089168f19f433187fd0cca1ffc3d58679088210bc15c865d0c96176461940898ffa199433187ff16661eac2d887ad0716110421e842f056e346c69f91db0bb20ee46988d2d197a02241af8d251a6e0ce4868828f168e1cf46454b33888210bc5998679226e34846de8db3210a1a2c34382b91b76339c3e68c92a10b19ec33f8db31b7a36ec3e68da10ffa110421e8437085e0ae46bc8c93007648348428333238636b42b191eea41b15740229085066605843a580fb125e13148f351378cfe44da8f7c10118b61d2c368892f23cf446423651dd8f2644cc29c51378cfa44da673c6670cc6139c0248ce7095944de33d9136a39723fc4738538a26f1104217867905722ccc33486670cca110c32e86590c9647740df8045112e00648e58585226e059a8e5c5d52395477633386630ffa197432c864b1a8634dc68d8d3f09fe34a414787cd095a175469885850ac6316a8e1c6670cca17542a35085837e011484251b7885e10f41af8d371a3634fc6928c758f9a31d28d8c1bf02d9220e4418793114225228cec46d2333) (q (ReplayFast.packedGroup 6 0x20ee0df80f48f0b1a0c2798739809246b22b0c111018514062a485b10a6d110e2b185b70886001c00484fb893e11c68ae85388887158c2db8443001643d2221c5630b6e42621b4c12f21c50b06280864909f50aee15d842b058101d6354836900ea022438c844b21a510560f2908e80eb0da422581e50112320463b836908961ce40f280890ffa19743258441085e01d46ed8de11bbe360c63a87cd0e4219dc35a844309ee34a415f8c5b052a313a03ac36908961ce432e864b082a1ad403a84ff185901d620a83690baa10541b4844b0d6a12ac0f280891006200432c86990d3601d48d544158d521052221c36901122004401869b0d3219ac22581e5088210f41da8307008a2f2c00c81ed047d105632e87390c9613dc1b4844b03ca0224220842f08860afc20a8b4718b611c43c28c4b0e72197432584f7085e10f4221841506be2d1c62d85608f0b00e4217843d06be1ffc3fe883b10d615842ae846d1176250446688e71bd22f840498c4f18ba1e1462648e78896022459182951b2222d638986768ac302242b08d9317c24402435cc331b1d20ee3ff80e319061e1463e4471885e10f41af892c8887197439c864b09ee0da422581e5087a10bc20a835f008a345c00c4415916a0da620a86b306d20eec238436998ee10543598369085e10f41af86590c96161439c81e508820eec12d8d21057d105620a88e703ca110c22486b51075110e47384151bc2375439c865d0ca6192c27b8dd10bb616dc39c8ddb1bc22ac4221886a9563200c3fe8ab115c61b3456d48e791ce11240f280891006200467b48e7882a1ce46f08ddb1bbe1f343258dd503ca022440188010ffa194c6e885db0b6e2b8c67b433b80760cea221c0891002200c34d86990cda079467344158cba1054044880110061a6c34c866d03ca32b220acc770886079422484150112200c4008441087a349434c44438e72322c2218df91b2a350c62a8ca888871ce42208c8b0ca6192c2ed865d09ee239c22181e50112200c400843d1912315455886990d3634965e590d9047d325e09785349917011432e87390c9613dc0448803100219640df80f50d321a6c03d848a9913022440188011b1e371c6f68de7007604bc2db8c890aba14e447089411176420a644c08910021ff43af870f1be924862898643120e248c49091e091cf239c63bc0891006200432e86590d3247a424548e78c961ce447386590b0a325c6448b471916134463b8ca9852a2d4264bc8e70e7210bc22082bf1893079489a48e78cb2192c2c28c9708923124217843d1952325c22486590c9616140f283b511cd01d601e807499ef105434c8ce78cba32b632c8bcb0915325e39c865d0c9613dc61b8c97195924b66ca8dcd1bfe0ce44964cad885e10f4654c35f0cb2192c6924c978ca6192c2ed83b519713246152804701f5081e0f282068887022440087fd088532063598c478e3a19da2b0cc4710021ff42b048b58896079404488b498ff00e484c48d38f26456c4694c7b83ca1aa413b825898ab316c2658d2c989714fc33b48c183ca2302624c1e5054a011c0df8ce7003130de1528dc8901f203c0064abd809605b2496c0e31bf2200c400865d0c9613dc6f58c7f23aa24b2238c7ff0ffa11c2558c7ff0ffa2ac455c8785157930ce6e383391bed239e0df80450322059c09980188e73079404488030ffa197432590790d5e1b9c37482ad09f2112439c884111ce3642618c0ff01b92f2e01f807491cf1abc3fe808910061b9c26286e905120ab432e864b09f21ce45a8844910d7079441dc8411bb91ebe0f283b50e360d5418447398cba1ff404488030d5e1b9c32586e9055a13e422484c520f220044358d1b1b0600e439c85d509561a6423d8469117a24ac41d92110512093c0cc8197036a02f467b808b01c11ce6044907910d6360c3fe88030d5e1ba41568d1b00721974373864b09f2112426281e50ffe362463b846d1176250444488e111ce35fc09785390a6a16c42a4873907761eba39ccd891afe04bc04488010ffe36543c582f906161ce4391867691cf1ff404488030d5e1b9c37482ad20f221ac63b86590c9616141b483b51b2a325c5e591b490d719743fe808910061abc373864b0dd20ab427c8289098a41e421e842f218630c41af8c3316a2377c6f08dc10672080c438886b11fe25044738889186e17544278ddc986f0ce407188010ffe375409790e90f161e1c29c873d192130ce3ff87fd077617643d74c3181121ff440186af0dd20ab432e86e70c9613e42248289098a079433b91010e2a37725a8c08922012d36199855d1a1523060448676916b1c8433b483f914220fa439d14f040520f647f883c8edf009487044438e360d543b04415811210521b4c7ff0ffa1c7c90640898cfa19fc3b78089186e30ca044c3690112032433386630cba192c33c84ff1862198c3348089019210bc2208679057e096c12b864b0cba13fc3b788b506d2199c332843d0cf630b41dd8c75007221cc221818f0a8e057c62548738cf60224064842f08820afc45a82130ffe1ff45f08d931bd237fc6278c4d03fe024c3c28873093e228446a4443811200e4217876f087a19ec1af80c908820afc45a8213100620043fe84430cba2c8c623846d118223fc4388b51047204ac5a64b51885e1dbc21e867b06be02240648441057e) (ReplayFast.packedGroup 6 0x7e45a8823f215e243294bc2fd03ed4a565c2895e8c67200c3ff8441086e07843378632a5271a9c25e84a8a5230104106528f811a0922946c6a700ea022440188010ffe197432c8441086e1a6436186c10d36122c25e8239050d4a2e04683971175460e04488030ffa460a944c6a709514a1e37287f0a50b1c7c92e5283809e0842940c2bb057a013c16d820ea4ff1c742eb8544a4fb4664234527b88f61a7293cc40724ef0dec1af527581f603d4939c2dd025949c63b58748a397472c440526f81fa02aa936c0331cd549ae1448ddca4d3132c24d508180124202933c1f323e6097418591fca4cb02b4931c83511a949160979244a4c3443c125525f8bae213a92ec31d060d496e35590f0a4b31c742259250a4af157492ac5d723dd494e1999074a4a3078433b50d384ba434a927c44b0031493619791f2a4970f7416c8444a49300b40f94d058d0611d2681cd051a0611128b3c6ab0562459a8f2c1e123c9491e8878248a48b0ce417b52438b0a059a435c33323e607cc185825d05ee21ac1245241861647ca91fc91510dd48ce33f9232a47b05942d08584a47711f470d5239a30a1dc291bc563226d48d628c8474a4670894106517da2fa1f5a918c31f060948be11b922d864a47ca915c19b015948a623d855d08ed45c68b888d4a44f0ccc17d5225803e38aa2dfc57918ba11dc28b85bea3ab00d48ea45bf88ee47bc24185bea44742e440752218f621eb42058c6aa42b008c042520d86fa1e02902c4dd090211d28fec24b10d60be28fcc5b1095e4292433c60d10cd172634e8699070e1e022dfc5bf0b9219828f7c71d0a8d47a608980bea3c308b41064d25834a00a44ac81930292053c1d383b303b234928efc67f045a0d1410751db809e111c8e451d580623bd28e4c1e323e92026265880920f5471e1dc8958a387127c8e0d15d0a6d46de3e5874aa36b00d423551b18cfe0a7c8d7c229041906b60c981db035a19828cdc7810d41464641e8880a31f239429a518785ba0ae28b8c817049145a628d84f6a2c70a4c12444678996119a8b0c1a50321456e4328424913f219444f514f851a00dc101513da102092289bc03b08d5237e46f8900a26b1a7434c83872263167c3c051278716064288dc179004a0212880c35f06f6059a87bc38b06660c22296c52d0939439638f81e70d56111c8a950e3851a092286cc1790109434e10981f2a153420c85450978072133484b849aa18f204c44782f6a187235424d50bb837e225a841c3a7210542a638886ab0f661ec43f087c108894266290812aa1070ecc22250798b5a0532837c32903ed24ce4998dff98e61ee26fbc0ff015537ae1908c549bbf1f2c3784ddd866608426eac49f1ba3157426291ac9b830b2c90c4da1906622026c4c2b30419360e14482489aff1c443df87b09a5b0acc6e44d29806203fc00e880b106202aa692c3810889345e1a891d899ef0c2c12e81f699cf1aac223868315e932b60268ca9888e21e60f0887898ab1c7c1dc8306967f449c403494d8072253257ac1e1233d25660d2819691db111c476494f8f961d124a6c4cd08d9250637c8b85120124de03c812a92571d2c29c87cb0b621eca433c1d110cd0c3616a830c9247022459f490d8d96315247ec7fd11f922163fb88849217079c3b749078ff22532482c1e721c1163e0ea858e92071fdc57a48ff8ff242ea187c7fb061d231e1bf91688ee31fe43b847d58fea1f523ebc7f50fad1f4e3fa87d28edb1fe43b6410f83ae043a085c1d702151bde3fd86f68deb1fec37a46fb8ff61bea0b8c1d502e105ce0ea817282eb07540ba47bb8fee1eea3dbc7f70f6d1ee63fb87b89143242c46348659216219240ac8a1102922464508890906b228441a482b914220aa419c8ff106520a647f882891bf248c46f48db9246236a479c93711e5231649b88c4913324dc44c4131929e04c247cc94f11f123664a788d89137253c44d48f792b223da418c92b106120964a088248c8724343214901920e190a455c9050c8522a6481864290932404321442591561092402c8a9084904c64248130801b20140064815902a0032403c80700193256400880301121a620dbc1d1036d06e60e881b8821b075c08641bd83a206f2188c50f062131ae3fe8c6a96b71ffc5ad4c8b83be32525afc1df16bd07d60f081f49913079c8c741bb83ae06ea640c7fb23c131f6013920498eb00ac8ef4c5d809a4702625c08923f92fa62d191aa97c30dfc8d74bcb8a3a466a5a3c02b22612c8e1bf917095c700b48b1412d83be04b2093c1df024d04960ef81248257077c095412983be04a2254c449095109560f2825484a7079412945438896150a2a0c44b0a812b6e3fd906e88ef111c23b4475888e11d22a2c44b0a89151e2258546895b1124256420b83c6082a106c1e30419129e22484a689571124255430983ce0c22107c1e3041d08460f182108fe31ff43f8478190021e020f9c1e103e507c60f081f083ef07840fb430583ce0c12181c1e706050c1e0f3830684b3079412c425b83ca096a12bc1e504ad1fbe3fe87ee8fdb1ff43f647eb8ffa1faa3f4c7fd0fd11f263ff87c89563077c5f4492d81124642473c03f23f1229e21288a710ef24dc43b48bb85f621ac12548ad884a190c8c388ac9147228c21248af884a22bc456488d85f60934435d1611119)))) (q (q (ReplayFast.packedGroup 6 0x110421791e30571215e22486a724221ffc40186c1097a1e2c3f987151b9a1c4c6f9812f0ce63444257825d01621104217807523e221748778857057e012400c80251175215e03a84af054a215a42ec449088210bc27384e5057e215e6a1804f011634a442d8cea8fe71a9c3ff88030d8212f490884490112110421b92510cee0794143478b81121ffc3fe8441086e1c4457a87ad12460a1a325cdfd0d4e022440187fd0ca636dc3258df50dce13949464653a3e235ba325c6cb016211042178241057a4a34319c6a709ce038e2ec84ac8163192c05886a701c62174223808910061ffc33b86c1097a18ca325c0b10d4e038c42e8447118116d614a803703fd0c36021885a8163038c42e8447011202c40f7c1e50d5219da0cec6a904ee095a058c85d088210f40f7830d18de1ff43ff80e301621a943d687ab0c96063c0f786ef061a067442e84472306200c32e80430046006436086c3017203cc27e8c5b148a16ce52a86cd149d0c3605886a501c62174223808903c619da058c0b11aea07be058885d088e038c0f080890cee1a948dc8dfc833b02c4071885d088e460c0448df90d4a49446b440b1a30606746b4865d2306192c05884fd03de21740248ca883df217432e91830c9602c427e8049098a06746d98de701c6111c40187ff0ca6342426186ef09661b240f0825d197e0e2c1cb8dc703de0062058c0b1061a478c377430d90ba476c058c19d230602c45ef8dc91a6d02c68c1819d1bce217404480b1098a30e442e80b1186613143fe87830112194c3258c3d18c102c63fe8c3314aa200463380690202460c0ce8de71b660254664878301c6217440187ff0fe61974329864b088210f462784fd009216cc630849f0bb623549278817016209241268b3b04ba0f441c58395072e144c3648c75061a371c2618bf3060e008c5e4823e8b67217432e91830c961ff46198c4f09fa012452a880118ce04040ce8de71b66025466480e310061fcc2d8878b0b6a16dc2d9824d1bda22042a3924f213e11bc058849b1882215c2868595128130ce8c1819d1bce36cc04a80e310ba1ffc61990b31876312c2d8878b0b6e09346f688810a8e427c237849b089e30fa625c7ff230606746f38db3186630ec529885d0cba192c85984fd00921e0c3298c5f0bb6493c05881bf01e530ee04a90b09867460c6f3878310ba0224329864b098a30ec6198c3d98ba176a61dc089187316dc62e8dec986702543ff8c5f0f0e46ec12684af1102427c24e41ef83de0c1a058c65d088202c43778027025902c640187ff016106760ce885d009a079c42e8447003247d440187ff0cba194c26186ef18661b22614c06f025902ce63988a8816302c405986c89793022442e804f041a111c92781ed23ea1bba53fcc8116d606ea0cfc191015e03ca0cec78310ba02240cf819d1872324c94191e317921bba0cec42f086e10f4220819f1b32369c3c180e310ba022440087ff0ffa0674900875f1b5a0ccc2ae85b7025e434429c88e911220bdc1858df6833f1e0c21b842f077a30a46258d7114fe1ffc6258dcb1bd20e5c04a8c3d033e429c61d4c3d851e478c6c94a7f989629fc6fd4c298f9a29fc6144bc9888e10f4217835f009e472253fc0e310ba111c0448bc9187a078453f8676987b21748ff804d1a352f2642e804f179130a63e68783086e10bc1de87fd185230f41478d9123c635ba6fbc7331851312e0718c4b10b9376e04a849a9b770eec12d4b5d8942176a071c85d009a038c3ff88030cd61b0c42e8b5d03d636ea0cfc8030ffa067c61e4dbb8ce63656223801881c7038c6b74d8f811637da5aecb5d10b9355e0458d289a372d7404488031002110421e920f232933be6f887cd1be5316e220843d086e10bc88e8d1b1af130e66de87cd1b7530ce0f58b5c921b02ec00c419f8d9a30e2071c8030ffe19ac36186c10cba194c3258437085e1c4438a871301c6130c2ed8277077a2562071c70f0e261c440cf87ff100619ac360885d097a038c6f88df30f9a013431c48bb888210f463740e38ffe200c33586c1097a1c3c38a8711033e1b0c12e867310ba111c0448801088210f4071833325062d7434c804d090a08fc0f5801881c722ec6e58dcd1aae1f348f191ff01c522ee220843d086e10bc09788bb1a2235cc5ae91e3047200848f882131b2a33ac6de828f0066023440881fc917730cc486839711764a2c0488d0f19de1f340248638986702244018801088210f46b88b5d0d321f342428639009e08fa486d1f11b761f348f18c92833f200c3ff866b0d860974360885d088e460c044819f1bce12f4684890d1866371c6b48df523e22bd43898db31bf237b41cb808d025e22ea619d183186524368c1885d01120ccc941890d18671c546fa490d9b1e0ccc40087fd1866160c3b1419fa3061ffc401866b0d86067c1418d68833f123440187ff0cd6067c360485da51a4a6c4869183251a376c63b8d8f18b634dc400880301121a6432e864b09ee42bc42e4c5b80ea316c94e490da51a243494d529d97be2d4268dc293051e346a94dc8011006022434d869900ea197432c848b04721bba486c8011006022434d8699251a19748c1864b09ee01d442e8239215e4a6c88e890d1ab54a6e401808910021a6434d8c7710ba08e46a452999056230a486c8011006022434d8441087a) (q (ReplayFast.packedGroup 6 0x4092957d02f099a40a20f6c00f03da0832956cf2b1e4a132c793520f8cfe08941c1837d241e47ca954c26f25514aae13881f2a553095c12c8d1b085d4a9e16e80eb02514a9630f87a50fd94a8e35a840f080a096a950c6b5080e0ffc12d529f8c524a3620587eca4971ad4254914908ea46b48b8c61b22e110be015826f085e492c94681f6a38716dc8e1529b801e096412b81f303ee4a1c1ea929aa51b0f54946529d8d5e095a94dc401251b0b6c222528783ee0dfc0f94837905a20da941c027046a47ca925c26f005610bc1bf81f69b97013c6e5524181fe017a909c0470d0a0acc1085211844a19fc0f9920f801e083a900c04f235947fe354826d04b147c62db8538a3c718a43f751c9904620da8e2c0ff1d3546ee3149286a3730e140b251a78d164a0a8d0c5b709f546462e991eea307096c1eb8256a2e708bc94851718b3a2e2a8afc4cf093d451e48a89129b771acc1538dbaa23b130c362511784ea0e961d28258a22b09dc01480c2a1df1ad486fc68b009e096c106825707fe42fe1bc90a8a167096c8548256a163133c24f883901c142be35a8258a1530b841eb84449bf3011c6fc50a788de13e2839c1df03ba010401390728ffb07640ee87fca10707640ed83b5032141ce111807e9bfb077c0ec8df89bf700b40ed81dd22bd37e615280f29a7f1a1c69f4df7812220526f8cdf71a46022c6f84df783be076444b824f1beb07640ed81909be70ef40c84df184ee33f26f6c1db03ba05226f4c7210a85379e36186c507c237862ff87c89b9b00d401d8e449b971a2c23a4dc78b3636f631186609b6f1a043ed875e9b67174c2554dad8e3e0c1a6d3c71f060936660968d9385ba095a6c8c6e701d61ba26bdc755241935d63558679233d35ce2bd87190a8535c61f68363232d35be2f780a51ad3040c40d87b886df0dbc3b64d638c4a102c3ad87ec9ab707948fa4d4f85d604b26a4c59d0b5605aa0d7c1af1a8700a40a34d3f809a160c8d64d378cce1a6a694c6690d35349638b91469a37095c20082589a231bf433c8d0f081e1b9a687c6790dfa1baa684c5f30bf21512677c0c701820b8c0954ceb8d461304674c6fd0d8933961168347041d01a6034924a8b7f01a42df4cd380d23492664c069215106b603481ac995301a48414b8b80d22e2a464c0691191231e03488c6992b01a48d0466180d21982222c0690889324e135825698ef01a412b820d042209ac1bc844498eb03b40c94c6f807211a2633c5b1098a12b2630d0dd0a6d091e869824698bf4a5437c44a3894619da62dc61907fa469a625c3fd0fad31068bd87d6987b175c0c94c398cde19cc619c7ab031e1eb25fec11101012f7e35983bb04b12f26144888c96a31be4496cb8512712436011924e912b1acc6dd48858b060d7a401c397111920062bc85468fff04ec0b547fd86a205922b0c0230ac11e2e027820e8ddf0694063465d8122037232cc029034a053a329c04b0419192e01e924e8c87010400c44c78baa12aa220d19101c110f62668039221a475a21bc04f08ed10be137802b03e501d60138074828b07948b941018372105c32140b18672342a044c095222a376a03ac22303e501a6034847b192901a65e480b10512022440188010cba1964220842f0d361a640348c7709160ae411c87fd098a35245a88d5a80d32f2432991e3028a200440180890d3602c41028699090a1bbc04b807505121ffc220843d086e10bc6a78d6319a635bc04a801f125a35c43c58881122e092412e86c30d461a946b48d730c961f342638101110a01a23c5c4af01621e2c8e28447112a11842a4890d242505165e4865323c635bc5e480b10ffe200c360866b10021e2c8e28447028a2ff2377c0750dde4a6c8f1865297931aa403a90be9283025488b4923898a342a460c12f21bd215e04a88568ffb022440187fd23d522ee1dd8c7a9107084c920485d8d4619da42bd1710935194e058808910061ff4220842f05720adc35186528f17022440187fd088210bc33781e320e60ae4329c4f30dcd192e6b48d71214235d203ac64b00ea02c4220842f0f164a3427284e70ca51e2e35380b121de1e2c460928c8f17192c03a86a721de02c4220842f0f16194e32982bc8f17192c03a86a7252602c49468653011211d48778441085e0ae40f189228c73220c12640758d4e112405888030ffe110421b842f24221b0425e878b21de18e403a8287057a0ae43f9c04710a918e6353878b21de1ffc40186c1097a1fcc387867301620224460863908ea248c42b88bb0f9a2172491c4490cba110484881bf185203d242ec6a721de1fcc38a8dc70e2637b409787ff10061b04257867324220974224885d1a6d2306220842f0092013c15f48bb8fe61c3c38a8dcb0e2637c409786a70ffe200c36084af0ce6484412e8449118234fa3c5c6a70ffe200c36084bd095e1fcc38787130e2a19cc908825d0f0611240588441085e1e2c03a84e509ce0afc027863910ae22ec3e68cef1b9634fc09788c1811634a442d8ce8917737b46e38d37025e21760458d2910b6339242bcd090f9a343a3c5c0b1088210bc94684e509ce0af2325c6a7089202c404488030ffe1ff422084370c96484436084bd0f16344401087f30e2a1c4c3878dcd1be604bc42b82871b7a023442e86e709da13142728d431bc235ec01c919c90bb) (ReplayFast.packedGroup 6 0x89434e409b83be076c98588bb05064c1204ccbb703be07640ed81dd0b62026425284a101de026c2a4930f048a022c6f8853301a6420c6918147061606441c588c08a6737c404c81df03b210fc21684ed23b909162a484c50016001c29981d903ba002c003855d0ac605a4686833306ba0d5467a8cfd0a6e2384474907d1122080c17d8289048a0e2c12d8cfa813702640ef81d9087e10b404d84ed1be2477698e81e503c60ae444b4df18b622edc04c80ef098a4c5a04dd1dd01de118c04c84a10cb6077c0ed865f1be20304011848b013611f4668531f83b2077400781668a6711b48768532a3bb03bc04c84a1098a11245db85b123ba37c498b81e121214c762249090a62f07640ee800b000e003c98e90f4a3bb077c0ed802b018137c604c80ef098a2edc2d881d903ba002c0038df1066605a42ae90f49be3076c0ec81910716034c841931703ba43442ae8167001e05225d4c225041d2c8614490a081df2edc07791dd1752034c84193171642013c0ec81db03ba002c2d8819107164c7c0a585490a6e23a44488df105f54c7e0ed81d903220e2c0699083262e0774005830b05f2223c86e8539263b15740b34ba983be076498d8df91751477604c84a121f103be07780990942129496790f901a6420c44240ef8132128407790f983be076c98740ef9b0202640ef81d903b62c845d490831b7e06441c5889703b207740058007051203bc8658df186660592442c43b03b210b40ee804d02ca22140b34d3d8fb647425d4cd9f011a33fa04cc6a701312d1e0ef81d9087e10b407c80f5008e0ae2069d31f19f60244676409b81361e8a04cc1df03b202640f3801501ea4a4c98b8bb703b2076c0ee85b102ca059c199855d2639026606992930131032e0b28169009a161204cc1df03b24c345db85b10196026404580911a1a33ec8418cfd03b2076c0ee819107162d1c67a804b02ca059c199855d21a12d1e005800721f102660658bb70c9a07640ed842d0b6233b469e808d1a3e176484187ed1a82348c0c8838b168e0264005800717520a9c87c8d18975310fc21682bf1a6a1f348ee855d0ac64804693409983be076c3788d350f9a2ea404c8b3a81972edc326842d001616c414480cb19da34f40468d1f0bb2096c12b90830fda35041c58df1168e1bc469a87cd23ba15742b191bf1a4d2d1e33f867d1a320da459040d38892210433d86770b622edc38d871701a614a432d865503be076c2ad8435087607749908b4726470cc40a5532183b6076421a842d1be5034e69f80d2a63f02340458d1ea63b449c86840d381a64c560ec81dd00960d740b24d39a24e0bea590ccff0116349a069c1df03b2034c67f808b261a349a069c1df03b2034c67a808b261a3462069c1d903b6378c89393151a72032e0ef81d901a603540658b20a62b1c6c98b81d903ba002c003931521964c661998168a62f33f40458d22a62b19ec00580070aba1d3c29c88e1211641f423581ff260f11ec980c2130d3d378e0ef81d9261936ae88c8468976f4c0433d8de31b561ad40f28449260e37bc9808de31b562d0e35a81e50892210204dc1df03b6026c5a18099176d4c069808dab1bc6077c0ec931501164c5c98d8df90baa374c841843b085a0d7c98c531b83be076402484e701e94c6632d864d03b20774231858502d14c5e2ea8d2ea62311ec04053019bc64c046d5cde31b5602349889315887610d421f842d0baa340a988c1df03b612f43d180c09b57378c2ea8daa9bc7378c9889313a62602540498d1ea62736940488d2aa623378c0ef81db262234ac0458d01168e357a988cde3011e024c67681df03b62d1c689530f80520302986c04501e94c166a680951abd378e0ec81db086a10b4022930d2606025c6f18095260a36aa6f1c09703b2076c21a842d1bc64c1661e8191077a079c3d1924ea6074c14981530d83be076402280f501e6193432f82ad09ee4c349878b090c9a195445d85daa61f023c21d8435087e10b45848d02a61b378c584c1d903ba2c22985c029017d4c263b98732a60f1c6433b5305812a0234680530399f6023c6d2485382ee06e490388528f4700a43d1530183be12f488a52ff8ee61a7a97ec7150609332e91182fa961f077c0ee821300a6021c66547a3887610d421f842d005a33c204ec7a30fdd026e0ef81db0136027458752fb86f6083a953c51b254d4be61bf8377041d4bde015828303ed4bd618e81f4a5e712140218474991701fc042852519154bc601c84cd23394bbe042807f0b3a149433052ed802e0b9c16d80f6a5d70b6c16f8d36a5d30b5c28986f8a5cf19c4398873507c20dfc22252e58b3a1612971c0cd07f206f2970c4470892145c27c52df86ea1db296ec03f02d94b6e335866325b3084410783050612100416d837f0636111296bc5a30b3611da96ac6450ca213f2969c28104f6111213cc27904fe1112968c40b0c4a1d6c3f84b5b87c22d6a967c4e709511bb68d686eb0dda1aac6b152cd98e621d26c4c0470d0a3622965c7bd0f594b2633f869ca58f1a248ba52c58d5a13b425452c39046017a960c04b06ae084295fcab1024e4af6292869ca577146c95cc61d09fd4ade33f820ea56b00ac25e8283018501d61118027008219fc91991f300ea4ace107840706ee01a2958c0dd255f452c45e8468a55b4ab495784cf09a2))) (q (ReplayFast.packedGroup 6 0x1982a29c5d926b9360e12e8d82a8a3176425553db852e4f6a766c08d1d994f6e15193daa84b204ca12544f82220302923c293248d513612b8b3387162ccaa25d0dd125d512620382b6a87f4c6ca1f544789ce4c6c9255441895a5104254542790e2223ca138202a75f4ebc10154458eca510e20591e2a88312846e59171240150fe96784e71b964eb49004c7f899a31fa24ac4950a7150f61cb824ca21b443424d543b91aa49a2a1cc0211d3d33062628cc0a86f1f6c3d95431a8621ee2a1ac0211d3150ce1f18258a72f0b9c9cb492780fe2d7c042421b8436107e20f8926a863252c47b85baa85f022c40951fba3f60802a16d10501b550ae2d185a717f9456601c915908d150a61448c98a84f4ebc17d54259102438aa11d14b01c143ce879853497930ccc5e454218b624342a0fc347042150762b1846aa8370a949ba5419854a0672a0bc035282b11f42345413876e0962a08c6450ca213daa07c2dd088950361449252a81703cc07e805ca8130a9c10854078ac611b2a02c26904b113062608660a807157490051c1a3824292a00c1a502914ffe32885f919dd426605f9099018d4ff619883df02914fee0ed81df017d4f9e1ef83dd27ce10cc1ef83dd025602fa9fcc3d506614fde1c08148a7eb06c40a453f386aa4762867d0cf0a694fc62038068a7df12fc08f80c2a7db00a426081b1018d4fae63587aca7d30a8c10853e7818e148405f53e587fe11128dac47d23694f8e1ff8401234d4f863cf83db0f9136f6256930b1b794f7e02583452372083a9eec40104214f6e222834727ad4f66020820ea7af08ac107490d808224329eac1dd03b6051a9e9c2dd02554f462b58483086d4f3e1539182a79b13e430e862327454f2e142827d0889473e1a9830489cb139425691cf09514f261db8c7aa78f0134241856f08ed4f162ad85a7028d4f0e2f885f9095512e626c84b909514f060a68db382de0182633c56d0a852ede2368c670a71174e2e98db3176e12b29dfc5b127454ef6021848508ed4eee46a849c8927124c29b53b9876a0c1a9dbc04d08ed4ed60218d5aa767025412553b184264e7a9d7c38b0512096a1d2c27307494eb68b884aca7570b7c15b53a9898a4a4a9d3c2690536095a9d2c8e50a6d31de3548c76a3df04bc8f749218ff62482978c09325e11106048844098b7074462d419f801e067a2dfc67d0b7d20161f68804814f00c405346ed8d061bb26b8c3c11ae110be200842ea1bf437c8d350978126425a9cac67927294d8e16b9362a6f30b2c9bc425187ae0942651c0951945363e00e8d8e9b33008c8704d258d5634926b7d32d1b310f461e88d6ea1df43bc8d34bfd80462ff258bc7f7162d45460f29150a6ab19ec9aa53538cf64d4a99ac04726694e8e39085469a7b1aac69e4d0d84e2343296fc59925bd4e8601486ee9a1f1a8c6874ce58cf63392688c6a31a21445e35991169b671ac46d9513f8e2e44fa6dbc7171b6d4e7e01d81fea2cf1a148b3525d8e424972902c683240930b62258c2c920717bc48153878d6a12aa9bac04b270d4bce20293749613013458452018d164802899c67d25e541ce2089132886f1a2c21b4075a0e601d26bdc59f1af5353e2938d4ea54b1014952539d8d6a096a9cdc7210611477e02591dea7331c841835151889245429cbc51b025145ae22381e322d54e5637e869aa7270cac0f843a58d660e929c8c4d1052a342a9c7c39d1be14e362f284b4a6c7144c0858b6b26c54e2e1eb842b07520a1a9c4c91110d94e1e344835d04214e1638d835506094e0e2fa87c8a7030b6415b479b87b61e6c3e4537f83aa0db48cb537d80560a0c0f9537b85961be2402c3c106c620129bcc6d10df14dde16d8407040a0ada9bac7a526e7187c3f742518f5209441de47bb8bde1eea9b8c70f26d146ee2f187b682131ec4084871723754dbe0ec81db03294db63f689298d461bf4494536b8d022e1a9b4c68110b94d9e27686e0a6cb1c6c0f390f0a25b079c896536385ae1be29b0cb850df5206e40d8102a1e31a8c878535f8f9a1d2a9aec6a7097a12aa9adc71506420c1a9acc25d23c94d5e11c81f2a6ab1dcc34c53538ee61a6a238c47109394d462b180b0a69f13349a6c28d10ad4d2e267829310ad317e62f87d698971864625493392661dc29a4c8ab268f23cc2b353458d5e21029a1d20b10094d0638d8308a67f1f34469533da64e00ec4618468a6774b5c3304d7f8be635fa99cc39f060d438e04890e2a66f19a4333908ea66b0a94106533385261b52998c7ed1aea1fc290ac129242a04aa997c6b509514cb6171812ca657169c2ad53298d5e0ab412d51cfa39e45c4682532780762052992c35d24254c7623b851723594c5e1f282d9050d4c3e38b86a50f651106220824ca61712ac28a84aca60b1a9438887bd0f614c0e225871324a14a6e01884cf1a6147be44588e305f214dc1858549029d47761da90aea26718b43f650bf889230b42ea866b0a8d37c615482990889371e183837706113436354929a9a130ffc0fb90bf23e52ede28a871d1a121c748f78dc70a8923062a7856d0a81029e045801d01fe037441b80a68dc31ab425645338046423a122c53722661e42077c61d0955026e38886b30f7a1ec43d68145081e1b8463540998caa076c0ec864d176e14a404c85db01364c0c1dd819081a7) (q (ReplayFast.packedGroup 6 0x1aa412d42678cca0c120f6c2672b2a198c0f6559d86d6228aacdc3b504a556661758128ab2f0ea41db87ecab2b099c14b8256ab27342418355918e261512ac7c40705be1112ac6c0c10a36039467750d9809a00b4242823921b1562e37e95898d8a1b041f285fb0f91561e3328663095615142a385f92b0b166c6de55838be2166c30d8660ab0345dc34e557f8a321a62abec011029955ee83c8734aaf315542ed5577811e12cc24e460583621812abac51f0a3a47daab9c1810307060cab8c69f2adf1a641749192aadb10241af478d8b6e1e32ab5c37706fa1ccaab4c3bd0806064aab3c0fd015155960f181e11ea9558e0d28192aac318943d9555f8cd20dfc1c1869e8b9319a42e45235890248d434c555d832218840cb464383c6190aaadc55d0ed1556604594b6aa930b64aa45557851a0a547fc4c31a29630c297ac23925e955560da80e0aa5b1a1ca965553834a4262a3cc871111e51e410155518cfa4c6aaa7c08b1d31553646188e9176d4f6e34493da98ff024c63f492183ae248262dc7f518b516fe02685bea58f078c96350e78892439a2e9c6b10ba54fbe01193ee83431fdc0d053d7807e4f5aa77c68929dd50263429408921b078c48653cf8d5e4f3aa09c6b328254de6284937897fb00f45fe53c78cfa4f1a25cc6ad09714ef633e93bc8ffb012c3fe554b8046044401e8082a13b112484e517996663a8a10ac217042a45e2aa4c199081a0afaaa3c4ed2a8b0ab468740ed81da0662aa1c3810661550607085b12a7f0e2ca9ec1b5033154ee1478f4aaa73173c25655378a920532a9ac44903ca0062a99c447213954c61538685041951ee224947aaa5f0a34446552d83c22e1aa95c29b088954a638886a522d552b60f294acaa2b1ef43d5541f805a00947184dfd8d12011c1528dfd283e5452a93c4850d3d5496223870f0cf607baa91c22526f95486a8f8f8a83db07c40f681f2a87f1a9ca1f551f889219fc0f186b1233d4f6633f822f27b1081e359867f040d5476144951b898a343a186c447061910560128414aa3307846cd55178026005c9595515a66a0a94a7790b2aa270cbca88c23903e94d160f29344aa1f007c71e531b89ce012498d550d85be4d4a90bc1e30892485a39cc4e70e71511e0249446a97b52f493d4cf38f7a33caa85c339229d542637e8698aa0f117c22b94fea8c31acca3055058f7a1b0aa81c5631ee5506677d94191d4554060b78168a9ff00ec29a94fda1da11aa93dc03b211641f4234927b273d1e8625687a10dcd081e6fe82a5040e4cd412b83b1045a42a2a5ac71129695146358945081c71ac407154f784e22f7a929c7bd0e653b4e81992931da545d633d9174a48b0a3c929488b8ac6222c29a88e111d241f444894f724894ade11292b6a9f71c9436154f980760a3c12354f786160bc48f990cf8426435a445c563219e43a2123cc6906160be4444888b20fa21f412381fe98d347cc0fb821304ba31a40ff54f58b361d92a79c6a90d4e3daaa78c6a91ea953be1ac82af042153b60478ebea9d73adc97b8f60a9d31fd43fb878ea9cf13b468754e58d5a4daa984c70f2611538e35388408397072c07a52b38cfe4acaa70c70f0ee61cc2a2ed0b9128a0be4a2e8790a9bf12cc76c51518e3619ec8a854dd84724df2a6dc6a30d8d53663de86c0a9af1f343c654c18d525302a6ac6a904ea0e8c12c54d385064792a68d23f26bd533e173812aa99b18943f454a58d4e5292a21c70f0ee6510aa65c7cb1251532638a86768c731f3431c544da89a096293dc21324f552c67cd828929623be2a63c37906bd531620887f0a987007c71d41458e220512a60c277097a1b12a5fc6c5297b1bcc36a46ed8dfa1bb2a5dc6a5233d52e612e86c4a96f204486654658f7a519498254b58f7a1cda136c26d15c61112a59c3392199512e2db935f289614e2a58c4f31a1d43ee83e90faa95f09c48f254ad8d522e1a746c08d1d1952ae095823326f952a62fa86c0a94f0a4c12654a589ae138c33084bb0b8612aaa21c6872885332e04a83971995528e3698792a94316dc1cb8940a93f44ac2b4456185061582a4ec095093d443e01b83970122443aa4dc0311c994e1e25d85c3270d52662db929b81264a6aa4bcde703ed52564388200a92718943f74c478d56311a98dc475263646b2a12c091284952463da8790a91f3f6c3568fe6a88b51143af548d91064912a45c91526bd52263da873684db09b48375487812a024c78154858126023c74254838d56467aa40cf630e1e3d82a3fc2a70d5e437a9d6c70f27591f663ec947d837a105e20b8962a8e30a3c4098871110251c2a3dc6b122e94eb63b98734a6374c6c27393ad259d51e617d828928ef0e2c9ce5125865e44948f25475898a34fa137c26f23c944968f9825d04264492a39c28f28e3092486981fea8df1c447d4546d8ee61d7aa35c6b304b5450e38f9142a1cf1ac487354698aba4d7a959d233044a47cc95981f2a8cf4be403454438eca1d7ca2191aca8cb1eaca31c4050fe15186954826f27f51bb627982b30dda484aa2fc32b03ed139635684e4a8bb1ed41858736a8b74d646515425806e5092372c40f0dca478a991c1dd0caa10d40ed843b0cb6156c99153d7868a4f5a887d10f2225516614a80e0966706745998c7aa8af0ccc8d344c1897e1302a2ac4f109be) (ReplayFast.packedGroup 6 0x1e9c32d864d03b2076c0ee804b22d630f498a924296cb05f42ab814896c7375429c43138e2a48c2133c2210626099c8f94b618b4a41e2580c02d16010826332820906092c1e57d8211081a1112582c5a702d12c060fa90a903ed2bfe2d4920c95fb187c9d14afb841e0b6c1084af98d4a488257bc227053a4a42133c00f04ce083a4dfc401258126a638d91ce933b08940fa499b85ce04b24c9c67f0421259e7848f0d09963c1a4abc1e90e6d247e2cd85fb0cc123fe3f7911f0fd921de3cc907290eb255c3dc485b807e0592320c51508ff130c2ff86c287430e846d6442188920062037c48f0bc222a447c85ba80db01bc036441f807a216a20ec46508fd073e23284d480db073c036803d2b82107a036c06d039e190421181d303ae0744028841d00de2c2c03b9593171a2e542108877123e1bea210c42308420872364c2dd0579106e3208423083618dc3668c5e883b01b40a981d3039e074403681d71616018c20e463b8dfa19e434e441f83a607444de89bf003110760e981d1137a26fc131c023003101be0a9806d839e098c0e981d500da26444c990e080db074c0ea81d715ee0144011806d00de564c5b18b67083e2da2131c1d303aa073c01e89911326216a10cc03f00fd073e4d489670c76108c210841d03aa075c028899b03f2073c1ec83e704c61b245808afb160e062c10c8b0510ea1e246ff46c98d92073c1ec8afe84c7073c1ec899b007e2be44d4826303aa075c10288fe8d93073c1f383d908662be44cd81f9007e26a4131824103aa075c364937711ff2bf4036899c8d93259c4d481a50c76108c210841d03aa075c028818b0d922c045828afb160e1e2447f499b92ce06fc4cd4aff807e2be44d4896716c2098a4cdcaf913520694131824103aa075c0e7843307b20f9ca248afd0d93564c09485210d91073e4b38aff007e2be44d4840904c607540e78189088a00944d3899b05ba0b6c03f4aff807e2be44d481a512ce098c21c837915fe00944934aff83122bfc5b0c0e703aa00944cec9a7133726744cd801895ff009403f4afd95fe2bf41218b0095f326a40d289670812098c12081cf07c62be4012803f2b8d2be621c95d1050d26a60a9896693430094321499b9336090c4cf499d933a090c4d049a7934e26a400c49f5804e07ca4cbc3e3050d259e01281d103aa05e44cb899521c1107e21184210622107c10e4933880e503a496c5210985242e171828691ff086496687b8913b14ac2dc48878cfe083231fc9f313ea0062131c17903aa075c31f84091216098c63d86a904b6096413a82d9039e11141bc888712ce07943b7488781ce322a131c63f02f207540e981d703122bdc0e981d50c7e1024485826304d6073c13a844506f205e41be899304ee221c03781bf2b261a82443c1e521c1098e48586a90c7e10240bc8423084210740ea81d3039e014412b888703122d94a6a844506f2098c5b1488783aa074c0eb82dd03122bda31fc179121607540eb81d115f222743548d9303aa05e40e981d116c20f640e78c9527ca0df41bc8b6d110e2dbc0ea81d116ee2dc431f863b084223fc0ea81d10c8218fc21184211259221e2118421083a0144131c263110e21dc10e489d96ea075c0bc81d103aa2be40e7890b03a62d84ae7959516e618fc31d8421083a1aa463d82592b320df41bb8b7716f61e0c44e893316f12dee0e881d516e22ddc0eb8af9254e074c5b0863f0c7610845bd88ff96f223fc91c895096f70f8c30186bf0f9200940cc932f029a187cabc4b7583ae05e40e881d515f2073c48581d316c2573c5b986410c7e108c2108b7b0d520964acc837d16ee574c496c6bb16ea1bec4968770aba707440ea837d16ee18fc31d8421083a2de43c38932913b07540e886410846107420d86bb16ea1bec44e839aaba30ddc94155cf880e0ffcaca55cb8a421b126c9c2e31b25566612d825905ba0f8c22255938a4e5662a4ac66d2809242e0bc8db512161524012814d1b2b0cbc6a54c7d806e50bca4a490b9a9636d4197890b1b52073c6da95c5063e365c09781e12b9636e401f8c7d1aee222c6ca8d9c863f1c5418f9592ab9b1024a6355cb9b6a0d241ad95caa85f00dca1755cb839e572c6a555c787c6111417095c6ab974b4c8f255c98bfa156aae3c2e300fd57160138d4aa4c7127493180a89217242c0128179029a15546da54138af64952485c44b03aa074c02881791216050c4c894129217242c0bc8377004a07540e88d73007e493c0f1956d1329242e225890aab870bf4ad98143032d15462a89590ab8307540e981d703a22d840358b0aa8271dbc66c53e586ee4f9296cc7150cce005c96c53f1851e07fa8a2c37728264fc48a24913a1421f3448955bf86860c5418242b185624b02645c03f004a05e464555bd825e0074a1255bb8c2e109443281b8ab730d74025820ea3f707dc0f9830b042647eaadbc715060d048e2f8861f0cc1021e091823b090e021aa95c2ab2a554cee99d84feab6b012c0b255b38e421512ac2d3c32b0956c635a8256ab5f0c7c0f855ad9ae615ec1aa93852b5704f40b449138f26251448955a5867e012c9ef95a504cd07b614b81ec89cb013427255a9919a569e48790a0913b2e1444e5433a8660642ad2c3412b470e040b255a18322102418441ed843e07b2acec3c12b39567e3908304ab2b))))) (q (q (q (ReplayFast.packedGroup 6 0x4422582ef0cee3564008844b1b352de635b875d03b2076c0ee8b7b0d6e1d740ec81db03ba34e45bc4d598d4e356269cc04b002a34e43ae82ef087610b41af867b0e32112c33b86a705de35660f78b829a731d7422582ef0876076c21a81dd0e3a34e40a4855527aa54641984d398eba1adc177843b03b2076c21681dd0cfe19ec1af8b7996f205a23d4c435085a1ea41de4b8f899a253484a8498965b1d74177843b03b210b40ee800f263e05942bd835e901b203406e4b2b8d7a1a723aec75d1ac9210e265910c8ebb2e3c23182ef0cb619340ec81dd1ab207640ed875d002a005c0c8819310861ea4420484383b2076c3ae819305de193432a93210bb6005c00a88428ebb07640ee816502ce1d543ae855d06664c545c784631a72361c5968b2b19c534e60ec81dd02ca059c2ae83331a713566065865b0c9a10ec0ec842d03ba16141af804b02cd34e60ec81db0322064c1c59420971f2e3c09781d903b607746ac804d02ca059c199855d1b26152429a88e9112234e26c9c12f03b2076c0ee814b06160bdc44790dd0a7216c40c94d599aca08646ac4d6585de2d1a6afd22305f12e3e6f782191ac92d1e32d86550ab6076c0ee8149005a4c8a596c03f03b2077442d816706660d742ae85831b0e374c01281df03ba01fc040821308f60cea595cdd300a2196c32f848b08fa4c0419d46df8c9a077c0ec865f09f21b7c0794b1f83b207746af4b1b83be076458680ff163d2c360ef81d9165a2d1c58680a51636035c5954b0d83be07640ed8b0d01ae2c2a5a3c1d903b6028c06780a1171d2cb659680a1168d2cb60ef81db165a02945884b678dfa34f2128c7172a3107ae0f58dfb04a11e9e2678293214109463d38b8303b2076c2168191032609445b34ba9809e1a2c5d44d8d904a201a6b3c71926d1357e1aa81649a0f12bc6514cd18772175c9b74c5f899a13446f24b69a1c62c3e83f914e8f4f077c0ec8b0f112e378c2628289008a2da43d3843b03b610d421f842d03ba05940b3819103260ccc2ae838b0b6225046bc8d0b1b3d2e0e6b38d5e92470a244914b69961e1e9c6e78d851b4a09740ef81d903b6225c6f18289098a2da443d82490132064a5b4c03b03b20774845907d08da41d42ae9318968f07640ed8ba3019a2e42587c7a70c9a197c27c842d2702343c3d381eb0c9a10ec0ef81db086a197c21f842d03ba13dc15c8b4705062c3c6d28db11af2367c68f8cfb18be0a545d18b3501fe028466d8d93087a009c9884b0f83d60a0c326865f0f4e13dc5a39313087e10b415c825d03be076c6ea8b69161e37646c68d351a0e13341468b82961f2da421f842d0572077c0ed8c5f161e3464676828f17072e8c0508b34961f10fc21682b903be076c0ee8cd104922e8c5c18b3510f60284845907d19ea33fc9cf8b0f08f631ba6eac64d0cbe13dc0ef8d011b9e36146f28d2b09a20a545238b3501fe33846d6c03f10a92da65b48d27269637626c9c43f085a0ae4326865f09ee10ec0ef843503ba36946d88d791b3e347c62f8295087a00fc5c18b3500aa336a6afc64d086a195421683bd0bb64dba3d3c67d1abe359c22381eb0c9a07640ed86550326176c3d395189acf07640ed8435085a30f46f94d5f9bf607aa678c64d0caa0ee42ed4cd1887610d421f842d05260a546bc4c5f8996133c6934b95847e1a720f5c1eb087e10d487c828696f7059c5bcc53b0291215e32681d903b619540c981910776176a3a7cc7f1b7d07ae0f588570e9e2de4012953496f300fc42b4b758892268242bc1eb0e9e09c425786b7094202ec35a825d0876077c0ec81db086a10fc2168cd119e230b40c890831aca093c6a9812f01f2355c689474f83d6197c32a90bc8d6f07640ed819288e7193432f84730d0213fa0f5c1d903b6197c32a80bb098607ac250819283d710d421f80bb050e07ac10cc02d065e4f520f5c85716ea10fc21a80bb050e07ac10c86550cbe130c22486bd0d6e196c21d8b7924a21a7434d848b0f021d3c8d64b7996ea10d421f80bb050e07ac10c86bd0cb610ec32f8b7a96eb215c32a865f0176130c21f8435050e078421048578176195432f84c3086a10fc35b86bd04322dd40078449050e2de432d843b0cbe215c5bdc67d0cf6122c8cd48578cb610ec928869b0f021c6442b4b75887e10d41438b75001e2de60f493d496ef1a443994b75801e493210cc0bb04312dce224908e96df13b415c4b6d851a4e7a10cc43f086a0a1c01381df03ba08e410c40bb850602ea42bc65b03b619540ee93d502920cbc2ad40bb817612f46af40bb84ba12bc326865f0caa1234261828304ee1adc35e80bb16de2dc46a68d5916e62db468984f9099a215c14486850dd52dce32681df03b2197c02380f301ea0acc27b47a78c9a07640ed86550bb61e9c0c84b7183c6111c027801896df195432f848d09861af435b827705060974257842d16de2dc49c08b73098a351c6a6934d1a252dce37586831a8e3534689934f1ab12dc60ef81d9261a12bc32f8655091a130c141827716de09742628b710512215c6a64b7189e6131425781df03b203cc017803d1a9a33446ac809508fa44325b7c48d0c9a077c0ec865f087e10b415c8b6f01e603e402484f696df09745b6cd4d1ace4d2c6894b6996d234d468c828f0996215a5b4c4cd2696215c1468d8c96cf) (q (ReplayFast.packedGroup 6 0x145c2918d3c9a0300440098676863f0f54222409981320c7a67fc09925b133f604c9466926702644994cfb813254aa48fc099123d33d604c958e99e30264ac24ced813236f2671c0992b0d338604c9144824702640914cdf8132560a66dc09927c9139604c84e4960302645804cd581324cea583c099160d334604c95c6999f0264a8b426d813209b2260c0990981332604c92b299530264a3f4c778132529262fc099255130c604c9440984f02649ed4bdb813251522e9c0990ba52ed604c93ca971f02649c74279813209e25c5c09925cd2e0e04c92d2970302646864b7b81324bba5bcc0991be12dbe04c9170969702646844b4981324b6a5a3c09921652d0604c90a8885f02642174b378132492a59ac09921dd2cc604c90de965f026463b4069813201a22dfc0990b7d2cb604c8cc8963f02646544b1d81322e2a464c09911912c6e04c91b2918f0264463466181321982222c099088911c62db8470961b476438f83b9066646dc3d94b0986aa4d02581c0b9265924160e39274910b024c26688578072466463747fd8ac6425a3d1c5cb0a8d1d7635292c68e9f205446a84cd093d1b8e14784a28dbf13348eb46b78b6e127232fc4c52851196e0f394c88cab157459f464d995e0c222afc02726ad14fe34181ee894b19ec3b444a39026423224cc025029111ce3519152887f12cc852443b9862202a21ac039102510b6223867d02890cee2628c2c8433079c00c41eb8e2e1d920efc1e521e107766c6805e826324f410040998262420c04c41318d6e14fc09881dd0baa37120eec5290a7e2d1c10c8d5283b741d401d910683b300ec408939e8263026429f813119fa1e8c13b93fa8263026429f81df03b2076c6918df9110a04c20edc6b70b6214fc6e1808f013219340ef81d90cbe07740648857161236fc27c8039099a1d3c24f816902ce2334199804b007e422c83e8d7d19be080407f8b0308d104c604c864d03be076432f8de3112e0ab427b40c58cf2450a052cbf1181a035c5ec40998d6e077c0ec843f085a1d743fe8099014a011444b8b6f01e9029604c85d50eba02940ee81d90aba05a498f81db03220bf49ea40a5814a009405280290eba1ff40628131006e00cc66741318eba1ff4052800f018a07640ee8165066616c40ed81eb0262333c671828d229e06441c590fc83d737ec6a6413183b21d74052843f085a1ff415b81db224e07640ee800f02ca0ccc58f801b0a7e10ec0ef8435087e10b40f58d2f1a060a3407f8203163a2cc443892a5285e2cec098861907fa217c0dc41eb866607640ed81eb05fa06420f5c5b103b607746fd814b0a9214c4470907d229e344a062cdfb1a8d02963ae809903ba196c32681d9014a0ccc06580c502c902963ae8099014a031458f416388921ab4340912c818b1c6c22481e7018a11cc2528676818b19ec9448449094502ee33d912c814b02ec21f875d086a02946fd8286814b077432d864d03b21d74065843f085a1ff415b80990892079c0ef81db018a346467a81eb09420064482816319aa03fc5898b2f014a2d220f5c4490ffa079c0ef81d9003224140b18cd503d603fc2af8b4a818b077432d864d03b21d74065809903ce108421f842d0eba1ff415b809903be07640ed804d007e058c0628d1f19f6336c0f580ff0abe2c4c5978b4b014a12845a440c583be03146938ced199e07ac19d8b2f04862d0494b8d128677077424c8b8100aa014c19d449983b6090c04f8d13252e2ed20f5c1df03b62e9c59b809f184d03160ef81d903b60a345d38bdb166e309c067809f1a1633fa04cc75d013233c46fa40998eba1ff40ec81dd161202646e78d850dbe07643ae87fd161202646e78d851b4a1c8422581eb03ce197c21f842d03ba4f3415b8d2b051a12642ae865502ca0ccc0628d0a8cab1d740f381eb08961c8458480990cbe4f3421f842d0ffa0adc6c28da51a560a3424c853b001e37b224ccd2b1b9e077c0ec81dd263e059c01f93fb19c2340407f8b35018b43c462f4099961207ac3ae87fd013216c421d81df03b210d432f843f085a077432a8d9f1af21b8c9e682b71a3e13340628499171e23342ae908b20fa05a40b38c6f066600fc86b8cdb00ae2c0e02c8b02818b077c0ed84af161a031467d46e3885a10ec21a875d0ffa10fc6bc8b091b3e07640ee86df808a059c0b2855d066601140ef81d9112e248c07a46558eba1ff45848655008a1c84225843f085a2c6c15c8de303ce1b7c37186769637076402281df01e51ea6199838b273519560ec81db224e1d7466881eb087e10b43fe82b70caa350468c87a921162c6c199875d0ffa2c246938d19007641f4390844b03ce080c14790f11a692c6e5848d2703b207740b4885b0aba46d466747a9813216c443d88cd127e09348528791051e12bc3da94db1a6919560ec865f16124f3422587fd0b62077c0ed865503ba06441c587a9263e05a405f890506662cb42668941051a335467a84c316352cb66c08b0f961e444a3d4cb0903b2076c32f81dd0aba31fc6c0803722260a3443d888120fa080c84f8333214a059442d84af161a003c6778cfe8ebb1d742ec93208e9f157429f8b090e9d1d7629f875d0caa197c26181eb03b2076c0c88b830f3e1ea4363475d817600ac6a940bb83be076c9fd80bb018114fe3ae86b716f22cb498f853f0cfe) (ReplayFast.packedGroup 6 0x1fc26fac37d0d9a29f26f7c66f0cd21c0c37546cd8efa07846e781e303ca0df421c84291bb20ae471b86cd148a29bc0fd8e4a8d9b1b4c3668707149d376633786690e061b9a6e7c103002a00440f181e103ca0e1c1be8389087210a46e787791bb228646f686491bde37d45bd82b90fe2283451386d31c6d378e6f18dee9bcb37946f74dd99bfe0e1c334837d071237ec6ec4dff86fa0e242cf8dee9bf7145c6eac5190d39373e3bc8387071226646f68dd5143219241be8a1103c607943348439085237d415c87f1141a289c3698dfb0d3a28542938dce9bf7283450c801503c619bc0f385250a3a12044b680f7095203449568f0d06723d326fac0151be719bc33487030dd641c46f8c1bf02c937be00a816a9bdb0e241be801502d61dfc1c4837d020619846f2c0151bc7189c0b24dd982060054330862b02c9375628d851712da374e02a8a1495172a4c292897c94eb015c4d54a6194ea29841788a8a9b9f01544b64dc580a601644bc4dc38c4a1eaa6dfca1100b229aa6dec6270b0936c64e689d908ca274a429c3c510a5367e4cc81fb133d35fe1c986191afd364e0f181e7298d35fe1cb84178372105c3ea4d698ff60b544514adf8c26186456b4ac787fe49da553c28f2221283e0bd816493cb06644eec1e703ca10046ac49d1a7561b9a4aac1e503c23dca42cc2db056d20662cf95088f131e5c36046038206005433484771a0a188c26ec4dd0cc1141600a81e303ce059c93c816c87a301540298a570d2e283a1e6c011030e05221e5c2e12325041e1ed83bc820719bc08385f90bf6180c363866f020e4f0c2fe85fb0bf217c41e886510c8a1774339801107ae1e2436083c70f061eac04b80c1032627746df810313a627944e8848f0c160f34a18410393ba041c2fd85f907a217741e5810310b2206446d895512062a9c55b848f0a0a12d24eec1070bfa17ec2f883d10bba2b7c4ee83cd1ad1180e08385fd0be2065a0d8c6d923c5041e08380110cde06c21e8c107002219bc1e881b1829e06c40d986010c06271e1e386c687a3041c33785f90bf617f42f889c7032e1b1c1eb83d0945707840f282e11455299e0f081e514570f5c14348ab85c21b0a3dfc3d70d8d0f461e8878983ce0794ab446058a0a123c26944198dfa1b021e8c10714b2299c1e985dd0f060e9c1e88903145625541e38819012e040a17cc12f05f1041e08386730c0a1efc39883830f1219bc4558d7f07aa17cc3d58405088a106438486c291571e242f988ab032e272e0f381e507aa55a2455c605083218046c947bf8c0a106433787bf0c021b1a3dfc1e703c2041c008814907020cc41ea87890be6065a3c4c66f08321b1c302c1070022079c0f083e10c0618149fb83308c0b17d430186050326100c0cb46058bea1efc1f086031395106630287c5083118161ee81070022079c0f081e522de10e41c093f5050d10661ee81071b3e16c420c8605078d10661ee864f0c8a07840f2841909820a1a20cc1071156367c35e84190f1111be334869c88330b8416c82e303a619cc2d885450bba19a40d08ac715ce262c52987fb0a261064569869d15ce193c322935314fe1614068846f156d1e2635e86011b3e16c41ee864f0c8a07840f284c112160a1c21582d90f11367e6cf8db10c0217cc4ee4db187ba19cc08387310cde0f1c0d889d713a21b04349844d1399367e33981070e6219bc6cf8adf158e17cc55386c10d26113454d43c78cde07840f283c69b3f0684455c3dd0cde079c0f081e5012e242c143842b08720b6417283310f8a1b0430085f30f1222ac58b8ade91570f740f2809703c2242c143842b05b20b940f3843906621f1433786c10c0217cc3c481d3020e00440a485dd162e2b1c4c58ae70a261fec0c9841902aa2b4a20cc6090a56162420c88aa8f1327744f28969138a277c6d885132376254c5c2830e820f19bc0f081e50bf217ec08380971b3e0f741e3c6c105ca0a1a083c55903c2079c09e85f10bfa17ec2fc866f2786005400881e50d8e1b041ee916f05ca10a41b08383050e03041e38dc31b7a26d44dd81071032255448187830f120ef44d34dc383ce079456e8aef020e20644aa89030f061e241de8a8e9b7b074c32886450ce619bc3fc85991b7a2a9c56f89cb0f061eac0c9806f1b7e2ada4e5c1e703ca272a6dec1e703ca041c40c895512061e0c4e5c3bd032d0f1e32886450bba19cc33781e703ca27744f289d11322278c3fb81d50b3236c46de89510f720f1c4e583bd03261eac03789d31b7f03a436c84fc80df182c282806e9b7b166490d81729b63079c0f287830f120ef44e54da587161ec26cfc5f90bf6364e33786c69b1b0b5c0864d878bae4764ae18c548277012c0f1844b06ba15ec6b9816b027600626c2c61d08f136063459201263a35f630e86609af301140df81669acb56b42bd8b09031e4e8a6acc19307b20ef26a9c67d1a9b013462e88010af24f1c30e931d0b8219826a3c095011a3ac2372c35d0b061b926a0d50925c2343a69cc3b506111d8e1d194328dcb1a1c9008437009e08443c5869703d61b943b14d35899e56a424f4d2f82f2059a115c22704561112695c7170d5650da693c3332311348e225871d1b35347e0f3918d0611346601b828d0881344e097814702920c2c2a492029a1b04bc04984cd23413426884939e9a07))) (q (ReplayFast.packedGroup 6 0x38e29fad3c3003e335432c93f50aaa38e29fad3c3003e38d402593c3003e335432c8549003606940a38b711c62078c2108e3327ca4fd49e1801f0036078c00c86710cce33540d28b711c62001400090f30aba05ec9ba835d1a421da457d840f176a42629fac4cd099638549928e36a7cb4f0c00f801b03c610847198b711c6200140008e3b0ac643cc26284cd099638546968e36a7b7011ca7753d5855e4b029e6c3ff081206429e5cb49081a06429e2c32908892676197899ca787012c9e151fd872e47f29e1c01b19914e3e223804f10a94dbe55895cb02554da63519293097a0a0c95a84ed15621b129abcdc9198234829a7c23303e5496e38e844b24b5099e19f82669a7734ec8af517f8cae45fa8afc09322bd4d36045803101fe50b4403530d8e3e4c329a4c341062a0c0a9a0c1b50aba05b22bbc6870aee151c6b8c543235a4c7430e85f125ae198204ec66b0d0e46b43b48629080a1b7404e489b87820bc46b8839991360e62212c2cd0792109299dc6570c9e130a649c6a91925336e1ea8cdaa65f187428a8660a65b16a43c0532385b610e421586b3168d4c863b9870f275a17ec399516583c2333c8b2531f8b4a53d298cc67b28d9082e14e820aa62f1a048b853158122529a989c4cd18dd4c46224876ea61b0edc857c307215e0c22977c6270c5642fa90ed16309a2487463740eb81d64f4a973c51b0cc14b6e16d823f08520ada96cc28f251d4b4e26784b323ad42be1bb939d215e4a8403442ff86ee0d7c213833085fb0bf417f9220a3d747ac0ff478b8d161e2a926c02d24994b361738124a5571aa413892ab04b2095c0fb928705b62d22963c05906921d92959c83d0cb945ae358871122d5433e19990cea553225c4cd80faa54f4b041ab840d2b69446e01f911aa52f121c0405289a7fa053293cc15f033149d693f85d7077605040cb522384b2095c1d783a32445492e21984390661490e0268474a4730eec9945231898a038a8f1c00f23c5488e14b8444a41b22e423552038c3a170c26d8660a3d7034402f51e3834a56328e7c1a5017d46de9d18cf12b6546ce18483030cd6231c12c51a986a2469a8cdc3071b8e01a2670c71f23b233849dc508f8c22423a6f1c6111bc5466690381b885d30ba41bc8444a31b546414351718fb61aac37440678a4a019c095433d86ca07ec19e41cf8a0e073a2b2c1d50bd21592613c041184d086e188805704351f6630c80d70da61f62894c385047d0f469bc80d707f20f4226ac5090da24de489484d4a2a70fd48a2c6170379165e02a83670b2e05d28a1c6570b3e10dc27f513d884e10cc15e51318c3a13f2893c40f0fd9447e36093170d891f1619c90c688331a8c3e28418a2231674330510987b61112883c44b00264f140a74d8d8c3e176a5b5d2e916d6363204cc099062543f6333869d0d320b6c87cc387088943be6ed80952169438638985550a851eee1e987ba8a1b1fd4367850d235102ce0e985ef0166240a86fc2050d3942f63bb8660a167109c3e187eea1531dec330447988f2122a84ac3ef037911e62788478a11f1cf43ea508d8e521e0267fc43119fd0b2606682c90219420e2c9836ea0f314ac30493489bff19845ed857f08f137ee2fc8df58a3a19826f6c52116050e262d683890f01378e3a187d4839f183c0e74dd983aa16644844dc18ff637026eac751226136362898d8c99ff10cc1f083e5047e00b40fb4b4987aa10042224b418cfe012c1a881e70e2a2d2467f8676841307dc8f9830304124f745a042a7854e1abc12d868528120ffc5974dcf8dfa47aa2b9c04f240a4f44330857309de11e2084c6b501c622542ec83bb02113716265828f128136fe04a913c9337146c4cd4cd5803e008470142538866109c12c82530d5e0afa557cce3261615e402684e509ce138c2a093c319a920362688295101922963c9824d0f960a244524a758b6e04bc1cb91c30a6e238c43e894329460932366c74314950166366805894c316a428b86608eff3754330405980b2040c33483870efe37ec3304a579b8a29d44b249a7948a2acc3678aba934719bc25681e7155e2984956405980b237b2366c01506fa0e246f1457d8afa46b21e8d209037901666e7838307121b344d389a307a201644b9852514ad1b361c483870d9a367e00a801100fe149404249a79b9e1df400a866f0cd20e1c1be83891b7e367c6ec90711bea149428e852301ea1b9c3bc89a703ce07847bf83391f51269e0f181e703c2269c1788f56934f269c0299078934f19bc00a80111bfe269a83cc66f12ee37fe43b86c09beb367c1c38df38cd21c0c34e4dd99bde367a4cfc99f00a625c26cfc1e507120e1c6e784390852078c15c837d1b7e367c324877d002a19bc3bc87f11be611ec292851d090203dc2548dd91516263c4b886d31fcd37660f18053135e37644cf4df3802a078c33786690d3a11d4293851f1b8a03dc25489af133e25946ecc0d112cd36fe4d28dbf00a614944ba4d9f9b3e07ec02c8053148214944b846cd8c92373c3be81e30852392c6ec87790fe237d40fd86cc9bb30e246f983830022053432b86490efa040c21487791bb21fb492a855a9be737fc6f986cd83c6079421c84290d9a29546ec82b89be70e24324801506fa10a43a88df30fe137fe0f1877d1c9619246e78429051207ec6fa87511bde) (q (ReplayFast.packedGroup 6 0x1b0c3888731296a0e0c38485d1063f347498287e3063d519e28380b2a8ab1744330544185a2143c37d4893a5be16640b9c89302e54bce1aa8b090af64bcc39084a4a3370ed4624919b04b10276026844703ce0d5438d8b090d0e027433b5437809a4c72a19c5c10aa6150268fc47d226d082e1a8804b037e5694ada835902720eac222820b053a0b9c0794139860604e468f4359834e0e7c0c8434786b20d1c222464b804a192a18dc3170636111241bc3212b6e438441b884ea8631d4c946542da62a0a4cad3887aa8531c642a3541584ba157a31ec02b03c24df431e92b4a81300d423e84cb24f910be63d842f03394fd62a490c8a7bb0eec695539b8dfa084c9a94d0580923412981c03b255d448e14690e3006e448a97cc43104e6488a97ac04f0d160832104c02d04114b9601a801d10254abe9f8907f25b1498e19c8200a41b14742d4848a9acf112c6b351c98ac643d28bec95d11e615a25aec6470c9e2d725e0c51111512ebe5d78bc10e862f0a8a0c3a70f59386600b866707fe4f72484c1d7121117ee39485fb0ab51cae1f0872a9b7329a452d89ef14761f661fc87d89b6b1f1c2224daf8fea45f26d4c40908892fce3078611181d2fae5f583f707e62fca620c7f507e23104ace472b87061cac1984da387fa1f526ceceb71d66497c75d4d97895217345304cf980961c841a88cf9060920662ce88189b2b189468e4d778a3e19826a5d285063a2d2c6d34d43806e38623ffc00f06ba1ffa68ec7110d4a545267ccafb2735336633c8dce97b71d943b0840529252bee57d821125f22d221d0c319074127260d28d42906f14ec0c6814a8d1b1a34361457d8d0e15f2248c5170a4a03d220fc5710b02198206ad3c70cc101b60ea806d000e107c66c800303ae11f402e8823117250542628bdb03aa01b4003841f19b2000c0eb847d00ba209445980d51b5242fc2a18da30a921244230441f906e3474ae2841e906f01b406a8da90116024c67c8da309df17549ae441f81aa36a4225803d13920062036cd7709de368c0eb81d100da365c20f8d1d01b64414466844f0935107e41b8cd900da11ec20f8cf92a9608e46a5406d9aee13bc6d1806d1b2a132c6d74d77906e336420f8cf901aa36a4225803b007255942998d1c80db20dc66c806d1b2e365401d80391aee484c68e4d95906e336420f8cf901aa36a42258d9503ae074495780da9b2f20dc66c84ef1b46107c67c80d51b52112c2668d959a3a14cc4e4c1e11a9520de2778da303aa075c00f847d006a017441188b9282e132c6d786a301aa36a46a58db50cf24c0a277c41f19f213bc66c847d27524fd2277c0d51b52107c67c844b00da008c01f84ef003219bc33981030baa33b42a3441f883e00ec01a8d7719b201b49ec44ef8ada06040b5441f906e03546d4841f0af636e220fc837083e15742778d1d0042365466c803d00da03546d4844b03aa074c01289a1003208646bb8d970672269409b89c8971b06fc29ac17910b5107e2778d1d01aa36a441b855d0042112c29a85450ce6365420f8cd8906f03546d48535171a151a29ac02101aa36a40e981d70b6217546d184b324c513be29a88371b4603546d481d703a217545ed85470aba33c43568daf09a213ba29ac8371b4603546d48d9d08fa336403693d91aee17542a285410cd6157461684c50a69367641b8d9d1b4520de01081d303ae074425984cd015220dc06d4d9d81aa36a401081d303ae17542a285410cd6157426384af08d602a441a88c297b703546d48b8d8e2636d2585d1e3095114d601d81d703a213be06d915708d90826571804b06a20c7410444dd809633220d9c5a70cc103c627784dc81bf17e433040d581aa04bc6cb80df1b3a01340788447043103c60168d4a81bf03c406f8cd881e303540978d9725ea352a06fc0d5025e365c004800503aa075c23e805d104622e4a0e94291a95035629a8cd9003e074c0eb81d125ca0354ab28d77009645046ce8447086e480423d84c501be03c468e9091037e35e48fa81331616266c5c640f183a24d348fa8cf881bf1314345804b19b207540eb81d104261e2c106834506ae0a2407593c701e23474018805d2392037a078c1d303ae0744078829d17b62c2c0d98444a28303546bb92e5241a158c6dc835d0d1236d4387914081ab14d466c8db51a9600cc00f81d503ae4934109805b104a201c06a8d9d1053111c026885481ab075400f803303ae016c41188b9105221c49cf9415051203542628dc91a394b962ae920d1b3a013422388551a9503ae28d80eaa41b14d466c801f1b2b07540eb803508fa0174411920c8a6b05e401285350a9205346ca8db48a6b01b4473817910b6189c2ae80252812367401f85290a6a23848458d4b0472021423d91371aee4b94344820ea8534f0c6dc542186424e12a07c5630a69502686c8d4aa7fb0c8497e53fb83c24c429fbc6ab1a7a1bc416f9448a7eb07540eb8035003e017494c941499130c7464453e5860a4f9418353e7864256dc18293e587160ccc58753c3863a4e125b8c5b118fd22269e1888927ea006c66a81e30096006433392f915f608445a481a52796064422281bf27cd22269e1801f27ee38bc9fa830b00362dc471881e3000a0004199804b06ba006471d844b1c6a0bdc2b1888921164f9422a846aa7ef4fd400f93c30642) (ReplayFast.packedGroup 6 0xc4444c80b302150c460d087f7175e53242f3810b12a631cc19e8b8506222f0458a42d38f7a1a9436087110e621dec2ee94e10aca52d41c1946d0cc20c7c13e84c30f7a1a9436087110e621dec2ee94e10aca0f4407141cd8e2243c447e86211a39043629082e3160602e40948661088a073401e80fa80af52d438887bd0e620e0ca368b890d4a53842ee84230cee19fc87882fd0d1e1b043bd856507a202f4052810d05a61984303805685a71ef435286c10e221cc43bd85dd29c215941e894b528da02f405284230cee1a3c1c1867f21e20bf45c4810d15da140c3249465031e1e9407c82d31976318c6468be5198a1d0c3ec42d385aa142437d89251142142c36880d1065e3bea086cc9f190631345a7821b1955015e38887bd0e62177435284230cee1a3c360877b29c215941e894b528da02f405284d319422d6465d8cb118c61644283805705a6034420e88470219134e38887bd296a1a94398838329c2177421186770cfe43c417e868f15da1b043bd856507a251b405e80a509a614265a28b53167a2ce423281fb0da23f42269c2d50f6e2494450891b11ba1424269850b98a2316461f858900ae1072269c5090da203442699363091a2c4a211c7bd0d4a1b0438887310ef61774a70856507a252d4a3680bd014a0f741c1866903c60054211869d0a3a1984303858f1712343c2cb80f705fa142c55b8ae7131629ec52980d103f61b44786459783c2079405c890a8b1f1ec430f87ac8a171e0c2cb8953170a142c4be8c811565142e3c1859712a62e144a8921b0b1e142c16a87b68a17277c56689871586074c28595148b1f04d458f82c30f6e26dc56683710b1d1ede28486fa8b2f46eca6487bb158206344eb40bd8ef61ef435286c107061c4434888c7028a19dc8bb80970172130405e87e30f5a2e243db81a1138a25a44e9859713bd1ede55b8ae71316294c2cbc0d114fd1596388810321e226321e8c515265e2c6c68e40a58e221ef4398877b29c21a9436085dd296a51b41ee83830f060294211867715da43c433f868f05fa1edc3d68d1d17120634a5185030a420f440aa8403088a0b0c2cb88a9182a30946028bfb173e2dfc3fa859106ce303430a8564915353243dd8b9c8b2f25444a9921b170a1bec6018b7d1652165c5fc47b7a4fe315a1e8c3d10c6222a448e8c730f6e303430b8bd8915322a430b8b271902302a454cbd7061e2f321e8c3d117362ffc5938c0b180e30342f7859112410f464a588a9183e2fc41e88bd892972f4c5cc8bee91532c64a6488a9129616449038bcf17da4b8c59244238f7a1a94360866902061a7428e8b6f1b2a1982052c5dd0e221ef439886a50f0602943478677143228745128a1b1442142430795152992108c9b08952814b038c38887bd296a1a9439883830c761a7433486c128da1e0c0c78ba70a0614845cb94ef163202946048bd51802304460d861717550296052860f0c262f42052cba12a2a303460f8c0517e2029426ac46509a92e865e98bef180e2e661e88c12963307440eb8b18972f2e9c2818b970c761a74334818f0e221ef4a5a86a50e620e0ca7092c905fa51b43c187ad171206345f58bb317e6303c5d287f717421d0c5cc8bf529ea2fda5d0cba1182d2ece6048c1d1802304460d8c19083618545d5c59111512e9e31d8b970f7a1a9436094e1131a1c44398877b28a92e96612874317f52e5e31d87bd0d4a1b04a70898d0e2252d4398838328da34749829465080a1924a63498d8d4a1c444c6418f8bba23f40c742fd85fa48845c9c3ff06bd2e2620080689627025c26144c98c1e519a19ecbab0e862eea059c5892992252c8bd9207171244ac3ea8b13016607440de88a90ad20cf42648c4e81671fdc5cb8be701662f8a589c7f7190a2ecc0598c8e84370b5c10d410ba99206844a98bbd174e2c4c5c98bb92416035c1638511021522661ee8383088a0fac5ee8365174a1f545e18c53196a32cc1e9833d1132074c6e04ba592b625746398899067a2e944818c5097bb321c5ee8c2f0fb231e2607d51717421f544ad896118e62194a648bfb17b202948a98c0c974330746128c0f18422e842c487f7016714240595517982e2f4c5f787d9180d2e465c88b11019a2e8aa8ac589115153d62c880b2a9b7279c4e287d913a553262f387b691531fdc2f388a8a94f1864a3e87d2a357192426148a9915231cc3db4bc183ae162c5e049e187ba1a94135844507621eb4a77946a931b19142f994648c03111c8d545dd888e112433394b528da0f7438887bd0e620e0c3528783294a1b04a5394c929de2254a7a924d29b653843bd869d176a111424584c312160b0c02885dd0c8a18043f886cb1a1e4b84064898d0f6e2c5c4a989e115d32e1437b498d95d22dac4c654f587ba231c0f494daa9df103c03454db885610142088287017a0642a64c4490d4a1ef438887ad1a3a0ecc2f994c7976a130aa53c7bd0d4a1c4439894b5070651b41ee94a50d82199c25f851d294e1eb41dd9580a94f1a94360851d097e199ca5388c70d39086e1b281fb0435529e20788952b01529635287bd0e220b9458f84450f621eb43f185c50e0e42a20c7c6a50f7a1c443d6818f1a39528e2f9861b0cc151fe00b80fb01ea0b745a4546d99e61a943de86c30a3e1c44398946d29c21bf43bd94650be61982a36c6a50f7a)))) (q (q (ReplayFast.packedGroup 6 0x40c33782c102ee12ac6cb869c82ef2b7c0e881e703c219a48c5810b0e561cec3c1831f14d22954575836b07f21fec0dc8865084a1afc51c40bd802a19a428c869308ee1ae405e406d83ce0784334918b02161cac02c86730ed21cec08180150cde1e0c03687b30c5e0f6c0b385ad0cc2074c07d81771b72074456f831f157629541fc80d70372219410d8a2706d606f435d8a391a2a10920decabb14aa035c33786690de207840de421b8cde19a437883ff03c20ba40dec3111df505de00a80fb0cde19a437883ff088a078450089ff141227ec30489ed02ee1b4c4f482e70379074e00a81e303ca24cc67a80f51a7a0aea0bbc9fb1412005433781e10cd21bc407d89ed07f61b4c3ea895f170a05dc0dec96b01a23bea0bbc2eb04362b6c501406d8cd200548d681e703c2462c085872b0ce61da439d801103c619bc0f287830f3e05dc1f5842b080e1bc407d81bd0c7e27fc50489fb13de27b430887d50da6257c5c281d313d20b1c6208dd700da34cc1468d8a83a71a549bc8a02837b016456f81bd2326014434b869506220b4c6d1895d12be25844628b8510ca074c5228a931566143c9bd41d383a6292c520858b0a0e10720e9c1d326f22a32169cadf15ae2aec52a8a9f15d6035c26a41bd95be074433786690de2079c0f0872b037a2a4455d8a69144e295416380d705a65674903909485a7078468a41bd83a207843fa8da322f606f416980d70da63bea169ca3b141a0f1c16a82cd149e1aec51441d381ae42520deca8514b6286452282c72b3905de085879f03ce0784334918b0e56016433987690e76078c0f2878302ee074c0e88adf05a60f143fa83fd1b4625848bd8865037a03249fb82bb29b636e41f3844505860f1c3ec8a852b3a28621e3ca3f2b3a28321e2c01503c207945488abb14d2279c51383ef07820f9c1b583c50d7633d451c8a5501f6035c1218ef0878b2aec0e881e303ca34f45758d69240e06f406480d705762952169c1d3021619a48c580590ce61da400a81e50f060f145488abb13ce0f9c22282e905c20b6c69e83111472295407d80d705a50f1656f86690ce61da402c873b03ca0ff46d1895f12c22e1443281bd01924ddca6d83e7088a0ba416182e706221bdc4c380cf1565074e0f381e10cd2462c085872b00b219cc3b4873b002a00440f287830c7e27fc50489bd13f627bc1f8861107ce1f54222917b03a627a417482e105b60b9c69e89eb01f60c444f6896b01a20b4e1218f1c83a70b0c3fa83f12b3a075c20d896b05d6280a0bbc10b0f3e0b4c3c1873b078e18440e980150cd246b4008831f0c7e0f141f887d512b644ec69781770bda17a44fc8be913f90b4e39d810b0f3e1e0c0e98a0915761e7c54883ef15ae184c0dc8863170a19a48c580590f86111416186930f6e2baa0e9c1d315ae28245488abb153e184c1f784650b1606e42b488f310c1074e16983c703a60c7c4fb43c7863e27fa0e9c0150022162c18f863f13f60fc4232917d0fa9042e334918b0ce61cec08180150cde1e0c3d687ab02ce16b4085932f082e063421182d3078e074c54d8ad3140e2adc2c5846522fa368a1e3c9bd13b20b4c6d889cd1b46162c8be42d38c620b4a0e9c4170cd20054081866f0ce61eac8c581670b5a042c997873b0f0617bc21181d305a718d4308861505a62a520e9c669231619bc33987ab002a059c2d6810b02064cbc21185ef07a6074c20b87f50e761e0c1e388751b450f1e4ff89fb078e27da211c5d11639105e33480150cde19cc3d5918b0f5a059c2d6810b0e762b5c5048af30c26074420b43c78b16119428383c6882f1fdc081932f157617440c68b1d0cc2279c54f85030bde162c23283c7a93e212219ec9f915520c7e56f83fd082d0c464d382fd8b661b4c3688aea85a72aac4fd8abb0b16316a085c66f0cd2462c02c86730f5a1da41ff810b0d8d086e07e851b0a4a2a2c4fb8a9f0fb229020e6c1e703c24fe20c7c5910b162afa086c4e10cc1042e1eb8bb5078d03be3fd87f915c902f633784ff01de0b02059c40f08021eb202bc7110f7a1cc4a5a838328da0f74a5287110f7a52d43528731070653842ee842321e21b043bd80570b1e1ec43d68c6b085651b41ee94ef09820cbc44a8286814b1894a3140578bba1c4421190f10f7a53843528057014a34743129464814b015c38887bd0e621a943bd94e108462bb430d927f0b09015e38887bd0e6252d41c1946d07ba1a94360877b0bba53842b283d11712043421186770cfe43c417e878300ae02cc2818649096e12fca3287a5031a029405e8baf2992254c5c28b1f05861bec5e38bb10e862f1205ec7bd0d4a1b0438887310ef61774a70856507a252d41c1946d07ba2e240868b1700ad02963de86a50d821c44398877b0bba53842b283d1296a0e0ca3683dd021a108c878818f01f219dc33f82fd15da02f405284af04ba073410d8b170215086e7f48fdd1e224d2c44a8fba821703e40858f37208a412c14a84cf1745042e07c810b20b63d342668b90821700ec0858f3f0996023c4218b11177e2eb410d8ba2839b06847758eb91db63a4c085c29509a22e8a059c7110f7a1cc4a5a838328da0f7435286c10ef61774a70856507a22e240868057084619dc33f90f105fa1a3c05e80a50f06198430381cd05a6187c2e6818d0986025c5da827d07d6) (q (ReplayFast.packedGroup 6 0x3444b540cf81ae033c4b84565802a03cc28d80fa8a1f1b440688f3a8a1b145c34c450b8cde145428c86c08a13045488f44d585ba0ada269c5ad2ae5109600a81e303ca0ae415d82dd01e90fe602c801103ce0784174c5a50ef64a220e9c5ab2ae501b60368103002a078c0f3816d02ce102c1bd835f0fba074c1fc866083a701b400a816d03c6079c205816706f60d7c3a981d308460ba48c944238cd21a7c2918d2885d310cc33782e905c21076aba86c4878310740f181e707823c1220ec1e303ce0a341498fc4882f079c0f295652aae3c521e0c28f1e550e6e3cb8198863f19cc0f381e107be30d41984101826a04dc39b40bd8a92015a036c0bd0202105c56b83fd15be01b433980150cde1e0c282816d02ce292c1bd81bd0f5a2a2412181b91466219435d8961159a1b3c3eb40bd8202105c56b83fd063e02f456f806d0ce6005433781e50f06559419c8a7302ce0dec0de87ad15120f041cd8a5e8783078c0f3837b037a2a240f082ff026a1cbc4ec8abf0bd2214a1cdc3c10372227c1cd441780da19cc00a866f02da059c1bd81bd0f5a1ef420b441b952229541218a38882f078c03681e7002a05b40b3837b06be10ac1f581bd0a0a0c7c0808adf03a207841c482ff0836074c11f841d0fea1cf45478a51082e288a20ec1d1152229545788a270ff2105e16391992b39074e00a8d2e817b0c7c0e980bd0ac6495420b441b94d21cf4532441783ce07847bd42d58e7a1d0453e41a395e21d0c53c40bd83a60c7c0368673002a19bc282816d02ce0dec0de87ad0f66068c16a8a550e7a02f452842d583c6079c7df81e51fe6040c3378669051e0a348148f250de213d4270821b82fa19820e9c06d0ce600540f1866f03ce079433481d30a0a05b40b38a4b06f606f43d687b31512068c7f98fbf04860a3c519821b2051074e0368673002a19bc0e9816d02ce0dec0de82d487f300541fc41d3802a074c1fcc17d02cd0f1e04980911fe9074e1e381d315ae040456f878314960fe41fe81e303ce079478a8f05051e51f462543f98202074c525846301ae2aac49482c087c316c484d41d380da040c33980150cde0f1c07d80f30a36198430e81d2878f01b428243c586fe073219ec5270dcd0c7e036801502ee0c7a0d1c0150cd2068a18fc06d03c219bc33987ad0f7a3ea20d1c4770b56068a187c1e303c23d8a17bc0211d4d0b562ec87b285a704dc0c942c9812254ba0d1c103002a19a498e8d7d2359040608089fd141227fc308806d0ce6005400881e30cde079c0f286690f0614140b6816713da0ccc1bd85a707f606f43d687b30c7e42342d88a050e7a1634847895d230a23cc2b381a31f923ff41478243207a27ac10dc6bb0dd1068e097853711d222441b782f6820301b433980150cde068c08081d382ee1eca0d1c06d0ce619bc0d187ac837b078c0f38b92834700540bbc1e303ce042c563816c821700540b3410193fe282400a80110f061e7c31f83f10202281439e908f12ba461484189ef02ce0f840f381e107021ef41984101802a01b40b380bd8f7a0e22036c015002219a43c1873b2316042c03680bd13fe282430887f5020227f42c481770f3e18fc1f887d512c21ddc30e8103265e19844fc85030a361794484896a82ef162450486110f0628042ef852b0b724d1c47d4101817a28244ff861100da042c334918b0e7600540808193026e059a080c5a50fea079c0f0872b13de040c00a80110f061e7c30e932f0c7e19844fc83f10782146428d87d5140625ac4ad896305ae075c89d88af03460db44de8137132902f603686692316040c00a80bd02ce16b4080861d14c2198428c801500b219a434e8d2f05b6464a080c73b0cd219cc3b4918b00b2042c03680bd002a059c2d681bd02021e0c0c9831f02ed06f608186730cde1e0c28186610c3a1ecc1ed893319ea0c7c5758513131d040633486730ed2462c02c80bd03a2042c39d866f0f0604043d983db19ea0c7c56b8ae115d616242ef87fb20f10406334918b002a059c2d68adf03a201b4085873b02061e0c3cf861d265e198428c831f067a2b5c5488aeb0bca16241f787fb020102f603686692316042c3398103002a078c33780bd07b61ecc0b3861d0b5a298433085190d3a05e467f40bd95be01b408586692316016433987690e7600543c181d3017a086c3cf83ff088a064c0b381bd063e2b8452a8a2707f20b9c0dc80f310be0b0447c848d0b76177c0bb421b817a19a48c5810b00da074c56f80590e76040c33980150cde07840f287830f66187453084770eee198499785030a32146c07982c1091a46442fd821b0d8a0b8414383cb012e01441698da312b6257c46c920b170a0b549c68a49059225fa16acaa3061e290a169ca9f15521134564418f8b12063c54a421b95be07445098a27143a283450a8a1b1442285c1f7858b0bca143205ec06d002a06f4334918b0216074c05e80f30192084c0f381e10e56016433987690e76040c3c1821b05a64c3c30e8a610d390b4e56f81d107fe1114171831f036e29a452a8aeb147221941b583f90ff6109210dc51b05d61ddc222866107fe187498741d38cd21bf48b841bd95be01b4334918b0e76040c00a878308c611dc530861d0326059c18f8ad714aa0fe40dc886111e615a42c48177826e2b2205ec6692316042c03680bd0426) (ReplayFast.packedGroup 6 0x448d1872e8e7b177c83c472f802a01b4381816b03c618dc0f3841106be1d4c0088147034e111438491f68e0719a403781030d9e1984381877723151c0e036806f02061b3c33086370df6134e334801502d6352426946fb83c6079cab646cf838601b231bc06f00da040c36786370b561be60e186608c6f1b3c1c286368deb295c4b68dd313311b3e037806d02061bd436787bd00ae30e42d1862d0cc11b3e37a925502061b3c2d1855a8d9f1be41bb86690ce601643b286cf085201b400881490a1a18b49ca87f08df31bd4037806d020600440e191a30cc11bde35c8d288deb0164367868e89931fe426446cf80da00441bf82d506fe01bc0368103002218b433091a30d9d1b4627680e28d9f01b431684290cd219cc02c83790eca54243f8468f8cd21a7a31fc011029118de33480590d3d01be383806e8c23079c0f0954285ab14340a3406f80da01bc16a80590cd2195c33980110cde079c0f086110c6e18fc361872b0f7a1e043b48153028d18fe339866f0d7e30ca31bc06f0a1a01b2308c06f05aa016432b86730cd218443b4862f0f0118d61e5869c8c5f19bca6c461180da01bc16a815303ce004433781e10a1a1b042fdc72b028d1436339866f031606243d944098cd2078c33781e50dd21b9c270840d0a2e0adc16d869c85ab01bc334866f05aa143437342d580de01b433486730ebe17ec16a81a30b22184420483108c23145c8fb459183c23e92204c5911a510b560f181e7081249da0d1c2d503462b422fdc6690ce601bc3af806d002a34a42c9816a85ab0b5456b873f14e5164e2048d928b23078c0f2840d0b210bb61ba889281cf288c4b68999142e287c2cc82ec80df039c03787530e0e19a4337957508461a6424383790a1f0f2c362418f8a4a1a62037c5930f2e01bc339854703ce078433480e70eca1cac00885fb029d01be33785930f2e4c2c339854703ce078433480e70eca1cac3cc80590e0e1f6c0368411002a4c740f181e50f060f9c22282c30c220aec16089a30c261fec0c782e30bf6179c95686bf0c5e18d40eb85e500de123c2878a4b0b12292231ac97505e225da317ca5f12e6296452e858905db075c037418f8f061c1c2c9879903ce0784334867301ce1d94395805900da10441f38445058619bc3cb930b002a4c743ed86110582151c0f181e50576268c17682e70bf61a5c3098503031d179e4be81d70bcd184e16081e7156629dc5468a6305e24ab20c7c7fb0df6246c5c288f7031e184c52e418f8bbe063c31781d70c6e22744c0462f8bce182c480461392fe2a1c53881d710090bb602c841107ce111433492bd05d917ee32b85fa8c2306fc03645e98ce619bc0c586108b9b147434e45b985c211ba2c9c7070cde164c28e86c08b2f078c0f082e700ee08fa2c9c01502d605e4334867301ce1d9402c870700da10443378593088a22ac237459380b219a421991930d3916363398669258d06ee0f181e505be0ae2073c06d0c925314381806d08221924a62859700b210e433481e30cde079407380c90c69039e2cb805903762b9407384310872192403694c50d9619d433981e50cd2163451b918d012e4d8a2c6c59700b206ec57280e700da1924a6286cb0b1a55d4552458d81464d8a0ddc59701ce17a449288450c2618fc06485930c9201b4a6285b909c212bc0eb805901de10c421c86cb0a061634347809703762acc317860f0b991a3e257866f03c2079488f4593886210e40f081e5159a06ec04b80a3050e28ca2c6c1e103ca16342cc8593159a26cc55f81bb012e02840518137050e270a31fc06d08221924a62859700b210e433481e30cde079431ac2b70a1a1baa318c015002205ec0b583770299184e2cb806d086210e433a86730cde079433486130c6228bc8c686c110ee1e5c4ac463180b255d2309c59700b255d4309461183121ec22f4c0e700da1924a6286cb0bd24ba456645e981ce01b432494c50b2e16342f486cb25d20164aba8aa28bd3039c2cb805901de01b432494c50bd210c421c86cb0c2212bc974862f8cde1e2456c46138cde52e2308c4af03ae140c339866f0b6218242f085471202236ca5c85e10cae140c08186750ce6079433492e9146a463404b84b5091e156c5598ac30a2e113454c40e78b2e01b42088649298a039c21884390d96195c28186750ce619bc0f286691302261c308896f231a1304360897b0f2e261430485e10c26249437a461380b2262407785031bb225941c284228c23261c36585030cde19a412e82d10d8a1be428a851d12361bac4be897911ba41c406481ce81cf149c07345e98f7a17a2302cb510ee117a62cb80590ce61ccc1bf84228b2f192403694c508221c0c0f186690cde07942cb85150a3a1bac34e82db037e0ada2cbc64900da53142e484110e0619bc2f486050b2e1112302c2d905c237bc28b8df28bcb29b45518a830bca29622f4c64900da17a4a6245ed8e0619a466b869905b6145c6f745c98e06195c33786690f02172466b85b30a2e0b6c37545e98e06177633786c481cf19bc334851b0bba039c37545e794de2acc5428a5b0bcb1fec1f6889a8bbb078c33781e50cd2146c26a86ea866f0cdc9a145cd8c0a178446f45b989c20054337866901ee149c37545b38e06078c0f0866919ae1a64243823e8b2f1f04360459185b60ae2067c0cf13da))) (q (ReplayFast.packedGroup 6 0x4863348ab10241143633485e9079503560368015002203542cd859f0b42167404085b8882f19cc0f1866f03ca19a49c080b30fc21aec37343e59de20a3c77743c19f160cdc7b0439b8782105a19bc03b1a11035606a80cf00221afc165c1a50181043607a84f50219046e62587d3140a1cfc4f840d582060b5c330870705ae033c33784c10d81033e02a81030ce600540f1866f03ca19a406786bd0d7e0b5c08d82cb01aa198428580f50dd602cc9c042cb81aa0b2a16bc06d0ce619bc30d8dc28237035406786bf02360b5c3348b2a85af07940f080cf0d7e1af403686730cde19a451582e10b1e1eb414384270a210b2e06786bf020619cc33782e30a42299c2c7866082430b5c8fb411b80da040c339866f0a3a2dbc6e1866081ab033c35e811b00d9033e0f281e101aa0b94533899700aa0642066c0cf13f625f40668a448237167c2ce91f681ab07840f2862f0ce619d4334866f0d820f948c682e10872447c03681030236035423788c9062207847d1411b80aa1e641cd410f82361b0202ac05500220054081806d0c4e043c090850d0cd21494ac982cb0bae0cdc02a810f00da0b2c2b781210022005408186270a1a195c334852508ea175c2c281550316152c33981e703c230e42fd876082430b2c02a806d0c4e040c00885e50cc21484090818b018d048602a856f0cd20054036862702061794330852508ea0484165854b0ce6175c2c281c10bce1e5c1f2876100b211122f3c06d0bca189c33480550206198429282cb0bae149c61c8337866e1a622f2c2cb00da00442cd85a1031605222efc6b90d3115be081806d0c4e0154087851b0cc20b2c2ec856f22fd0b2e087805500da189c08186690596146c46486610b3e177c55886988bbf004400a810300da189c02a810f0596146c286811d00220054081806d0c4e015408782cb0a361434330859b19a5143633085a10bc90b2e087850d00aa104403681550c4e040c00a80110bbe2ac41758b7b047a0b2a2efc50d021e015420884d500da19bc31381030cd21baca6285df0ae2063c330450d8cde01b431381030ce61ecc286866100aa149c29286690bce2c7c2f4c0590d31179e29385250cd20b9c34e45e58252049c1738b7a89ab078c0f284d48a1b1434008806d02aa16ee2cd81488b7312d40a6411b83c207941f2890a8233166c0a6410f82320054008806d0c4e043c2d0810316f6166c0f381e1047a015c944411980aa01b4087859d0b42167c2cd91f71a9e12d4666410f80aa01b431381030cc21494293811b0232043a288c5df0d310b2e2228b1f0e06065a02ac06d02aa01542f782cb002a00440408055096b19a4aaf957087a7078c0f38e851d120ce4749405580aa55f219bc4110c4e167c2ef87510c0636f202ac0550a1a0cdc165806d0c4e247c1e984b500b2375225ac6690e0e1a621e9c7bd066d0bb64cc82ed14450cde2f480558596004402a80c1017e1af4167c5b9059d0b5e02c863485ab0b8434e42cf802a0044040810f83c6078433491f700b22e52050c0810cd255c204fc06d020619bc3de805719e61b0c2cd8d7680ab004402a85ef028d015600a82cb002202042a5878305aa0b5c02a916d0b49015600a80110102075c5118a11142a26644b689c10ff20dd402a8511013e0284505409f83c6079c1e782cf013e043c70283371c11028635d86bd144a285c2f583d31206028440d42d7859619a498042d5a3ee0b2e008860900da05540a3806d0596189c081859d0cc2148c16a851d0e0619bc33a867303ca19a4362918d05c2108a165c06d0206189c2ce86610a3a0044060850d002201b431381030b3a198428e80c30a4619bc36080970c12140c464854b0f061e643cb841102aa075c33784a90c4e078c0f28669037e4e0437587f10b06268c30982cb0bca179c24784b485970b2c16b8970896b17942f385e10c1612d42dd88f711ad0b5602c860900da055408186270b3a198428e8523002218bc6ea82d48c1301b431381030b3a198428e86090a4619bc0f381e10e561b022f7c1e703c21cac02c806d187217bc6ea460980da189c081859d0cc21474291866f03ce18bc3628b23084517be00881e703c21cb439585e90291177e3a887f08acf078c0f2840d0571152e0b0806c81cf286461180e68a572b7456285df15a21824295854a82e70dd40b992de8a97159c2a588eb11e11696334956e899316940a441d394de28f43698a7c81ab19bc33485ef0dd101be334957280db01bc08186cf0cc219a403685ad03a501b6367806d037e01bc26480d509fe070408186610c6e00540f181e702d60d7c3bb8db681ab01bc08186cf01a9075e0eb877a8f131cacabe477b83aa2592397c6fb02d5132603681bf09911c0e1f385e88bdf19cc33786bb05ca2c7c3d644c980de040c367866100da13240a984d28b5f155c02b44c98f0601bc31b86cf01c61c0c03681e303ce104400a816b06be1cec3ed87530e5e132408186610bde155c2d745ef802a01b4381816b03c618dc0f3841106be1d4c3c1806f0d9e038c39d87db0e5e132408186610b46015a264c1030cc2161c008866f03ce0784925833122de0efc85983df25121b1c2d1933b213201442f789b3137226bc4c889ab099226ea2f7c17105da213457789e318e617bc3dc474183ca0a5414995648e5f01bc08186cf0cc2) (q (ReplayFast.packedGroup 6 0xac634282b087cb18b4a6243cf8d5e4e9a1e6c62d08221fbc02a88ef29890f16097888a86eb1ab43d0436f8e225192136c1ed04d90d9e3b286250ec10d8e19587c726110d8604a8d30867b0a5c64942fd8cfe08b43be869a85e319dc39286c080f7149403d94ce85a300d449e939e83ab167c33041bb85760b7468d82be824310342038164823326ac4d8844d135904361b3837514f1039e04084b4813f078c0f28401275501de09e873280db1d040f181e103ca0d8202ac05500da01dc30d8d9480ef01dc04f40b78f7a02ca04fc09f00ab046407380b700aa01b43378669024206ec08686fd05ad048603680b70cd2206208cc0e7016e01540368103002218943f087db02420e141bf8118824301b405b87db0c4a00440f381e103aa166c09041d582061724330411985e20464330410d8206005433786690cc2043416881e303ca0752086c4e1067a04320eac40110b106ee0dd810303aa1982178cd93002a46e42e440e7816e01b4081866901ce232417886251b9d0bc6081806d01ce1674330866f1192148c00a8669016e340c02a84910dd641c42e442d78c46189437342d18dd2146437841d5816e01dc33786690dfe1b9c28a86c481cf18ec05b40cf8a3247da05bc06d020619a40678d7b03aa0de417880b705ae19842ce869e816f0bc40ea843903ca078c21482b9019e0dec1bc806d1af601dc02a8103002a004433480e7016e1a7c46480fb0dde04a205bc1e503c60ae402a806d002a0b4407d8129242a02dc5b7819285a3040c16840e783aa033c1bc806d1af61bdc02a801503aa10e40f281e308520ae407980cf06f20dec008807f05e201b49688d7b020619a43c1869f1192167406686610c36039c17e80d7133d0bf60f08e1485e30754067837900da35ec21141d580da033c9688d7b00ee040c0f181e703aa10ac1af85810ae21984337870b08390756067807700da040c3398015002219bc0f381e10cd2075422283ff03761eb43d982f10bae0bf41b784750a2a0d8a1b7cb6f0a461b1217ec65706b61612178c661123e04820eac05503aa0f6c1f3819083ab19cc3379140819f01dc0368103002a00440f381e1019e232431181d505e2030c28d86610b36168417e8ccd2512492c1bf921485fb0bc4081806d019e2324311801100ee0754061851b0cc216845fe859f096a033c008807703aa0bc4061806d0c46040c28d86610b42166c66642f183aa040c03680cf119201dc02a80150cde0bc417e899b06de03cc1e285a50d2a1b121e2c06d0c46040c464866900b21a64a28851909f90dbe0f181e103ca0b6c11f842905710bf617881d5019e01dc0368103002219bc0f381e105fa0d8e28c86c486c33dbc1468f5e814728a44b880a314850bf631186610b36168428642f180da033c3118103119219a4178859f0efd0bc6081806d019e0b46464868e83ab01b406786230206232400881e703c21454330859b0b420736944818faabe0532067c07700aa01b40818673002a00440f1866f03ce07840f280cf0576109407a84290802103c0dd87b30236198466f81218b424a2208dc5272b95033e02a801501f6033c0f08efc81af078c0f081e507ca3bea067c0e300aa005407d807700da040c33480cd0242035c1cd80eb13da291423a83f5079a189416b81bb0afa0f6c168818f03aa073458f80cf05d60d8c17e811a83ab015400a80fb073601b408180cd079a189452a81bb13da0fd452281e708720d8402c8b5f0236294404b84cf0e7e3b4a06bc0550242033400a80fb0022079c0f080d707160bc40c880cf24960f7c3088331034a0dfc493812481af015409080cd002a03ec03b80d713da291451f83f5074e0754168818f02360d841b181cd019d063e51483c9031e0f1406742d180ee28a416182cd05a22c7c5068a4f047a2ac20eac055148a28fc06680e300da040c00a81e10cd2134426781d505ae0f3423a8f8483ab0154066801501f61e7c3cc83112ac6564a0c7ca29019a005407d80110cde079c0f083cf07922714067924b0c224dbc0d28926823701544f6861703a201b408187831b5e295431280a50f321e943a883cd14a629345288a410fee178c28385951159035e02a812100ee078c0f0874107e6105c06b89eb058a046c2b289e8823701dc02a89eb019a01b43c182e7163e0d8402c838506fe28144ca80cf0ff207542cc83c9114648648bd918502362824052873b06dd035e02a8121019a005407d866901ae14442b78b1f00b234a411e818f025515be3a080cd03c607841738a190acb07ec7af451180aa00543348ab105d62c7c02c823d0d3e01e40b24417882e27ca286c23d2511105e06b8a84879b16742928660837701b4339866f0c36558206ac5a102c9033e51d8a5b01ae27ba03bc05500da040c06780d5016a01dc2ce85250cc2186c0c9412193e229bc06b8a3c81d7079c0904077819e0354075811f002202d4036810303ce078433481bb0d3a1a6403b859f0cc217ec16b41bb819e0354075811f016a01b408186bb05ae19842cd83cc82434ab41cd8a4481d719a409080eb0796143421480592a1206ea075c0cf01aa04840758417022a01b408186690d3a1a7c35d859f05ae198220bc1e303ca105c15d412181aa048406780d500aa01b408180150aca03ec31186610b361684288454b8b4216ea288c0b50c7d) (ReplayFast.packedGroup 6 0x3a44ae80cf00a2161c02a801502ce05942cd85710ada358c6c981bd07d606642f1811902e2241c4258af1140a481c30c81b881d3063c1b98173002a2ac407481650d1e144e1bc85a4831f033c0b980150022144c2d0859b010214ac0c785a48a5705cc347451386e6033c323865702e619cc00a866908ee01bc6bc816702d613fc36c875f0c1d01be067817300dd0dce0b991f682ef35640cc40cf8cd205cc08180cf03861cba067c173020605dc47a89bd019e19820bbc173020619a40bb89bd0e5d05de0b981030cd205dc311872e85db10ac21983bc8587299c21583bc82ef01540818673002a19a40b681bd0ebe51142d98b1a82e7040c33980150cd2232428b8173163619843af81c302ee26f20b9c1031192015433980150cd2161c2d585a31a9235e40b381c10586364c03d873b0ebe06c4077c0ef03ae00440a4818b06e605cc4d989b7136a26c4176896486e703bc5688ac515ca2b744c482ed8a261622161c103119200542d58167038235242d1858700aa19cc00881e303ce19a44e1837706be1cec3af944503621b2c31f8445058605240c582ed0a560dcc3b6817312722ba44db49cd80aa079c0f289c587aa0ef24e1c5a30b5655f24e0c5ad0d1d265e4cb86c485d30ba433049bd8c3a18ac0cc450f8a321454287846e91eb01540f381e5085210c41de472faafe198231fc3df0c7d183e2c9868e8ad31ddc39741cf8c1e11940e788f50ad126ee31487e8937300540f181e7220126b62d585ad0d3d268e00a80fb080e1092369c9a30da626624d5c01503c619bc0f28669057604844e849a99ac605924d3c311019a388a4d1cad708ca2a7a2efc6690bbd266e5218a49089a29024ccca451496119452049958cde19a437880ea93231c642a28cf128511d5e314875690031a140f18800931b0a4c251436f9a3a18a41b7498b84e209624c2c49d22ba46f24c0c039280d25fe04a824c92f7100415c49799b92461c41d482790fa209a3ddc5171635136e26d87ba92eb25d414a82931f6525d6784828f1e3125ce00784a90cc611d2263c5d5210e131a2dec2132481136635684a9095613642de496f86724a2a4b5c05524b520ee022883a92d317cc2fc854092c71c8485749618a424f4a4afc33327b1257601f808492b700ac210495380aa19f48cf4951896e12ee3538c77095112de35384bb096e528c676494d8cfa1c1c89a487385120fca400c71310b918368488dc901ea0b7461445f5900215e433291be8bc301140df813902c90e6601b8093051a36fc8a78b0f10e60f0c43883ef213e204ca4e8ddb0c1a17840dc886710be04bc1cc44fb825e13ea2a1c68b0a8617d42a3494b8cca24f68858817113924962ea8ce28eaf1d5c94649218042007c700491d8c3e33622e3c7ed056e1bc22dec5c70b79242625d84b70cc1241602a90e69207007c71a4901897623ea47ed34f088923ee92191bf0afe37d237bc6f719f623e63bc88f7847a4e5237bc9290fca1f9c97086f7088a0e1c31d4221851e422496c421f843e0884222432b86561112308c1e723e9181604580ff0c210df66bd837d265a11da2cac5950c0923ce3c083890b3e05aa478c59b160923be17090f891d70ce4a3c48df8ac6253246ec299055201a45a4825891b7188c07a45f5809e17d224cc179093123662bf861d237d235e28a84c2873b0e74462cc93088922be26288a0915b0b9c04048ab8126204a454c0270c85228e0a6814725ae5722450c2891b9104fe1dc8c550bb204fc0cb489f8aba348244ed11321ee453a44dc3192671226601c84d1243e4c52449c4cd0885222e19c8397161d21de097886490eb05bc0b248658ac65532431c55d16e1218602a8d2490b317640cc4853836a14d2426c0230841212601495528f331e64182484788024422422c5212945206e02280fa86ff0dfc5a4425384e6094a30bc617037108161bc820490331484093480d8d4633a2402c4bd25891fee11592908ff3478c8fa47f581220a3485688068fc702fc060825d1a0d1f76267829312811f663e186c28fab0e8422283150682369a3e9d073032206642fb8d8c8f734c2c3dc84aa8f8300d401d8e2a8f7713ac33047b9897619823dbd26b23111ec62e18660870b0e1497d47aba8ae46223d2c095287916f62de86608f431dcc2dd876508164dca3cfc0550d06111ca41435393520d4c3cccafb06111dfe3828cd68ef70d8c11b82330889048e2d181228e7b188c853420585b6081411f4479883a2fa402484788e5b0d7455e45f58be24b5c2fa47258ee619ec9a9869f0a46122a385c04525511c0e21593ca88f3192423c46ff809237fa37bc6671a811bbe04a8a748b13162439e4131806604c2376c5572af51b3e01b955881d70b04075467587fa529a31ec5a9228518de00e934c8c5f024c8584613899e34ea308c03b1019182e0498d348c13192448245ed8d46562a1bac66506e90dbe352836e8b6717b42d9460381224872153d3cf054d17d60278d808bdf1124a7245eb87565682069c67f01a517a602386ec84db00b413645e78cf220622f2c4490c79178e5ae84b48b9300a48e745bb8e1e4c622dcc09122c50fde1fb8de28b332e04a9a457d807e34ba2b7c0950491159633c9508840f011c103451180565182286c4f31a0912d62f9932e883b168c6fd44178bea4f821f9c67f22e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1982083c103014201640b982c3032203a605181030cde45840d384c3138d035e30d81d481ab01bc0f08efb01ae3bdc77a84cb148902d60f081e507c602d448540a1814619cc00a801103ce078406a80a1031603a4398814d25120ddc0b240ef8c364442074c0d50142062c66f810a81cf01bc00a812724e603ea050c0e701aa069c0518055020619cc00a801103ce07840cc80a120e618b420886610ae243140b5858d088a4a242d180e9115a144a074c0e7033201540509073082218b408186610ae203542c681a7088a1dfc3f740a181ce066405081030386198407481b10a5605841e9863081d3040c33080a30ce6005400881e703c205ac6a4859b0e620732050c0d5034a028c0818015002210a421581c9038a0c7c3308129029a168c05040e781aa069c02a801503ce07940c483bd07fe059206ac055020600440a380d50cc255744e689cb0392186c08540d5802205240a381e303ce07842a5855701aa0bfc26940d58b4619a432380550ce61d7c98f840b0aca1fba051c0550206004405180e7020e035407486610fda03bc0c8810d028e2d6c0a4410d8ce619a42d081530ec903be08180e701aa03a433080a300aa19cc1f387c901de169c09a873481df028c08180e701aa03a433080550fde0434051810301ce0354074866100aa1fb41f387c90b0e1fbc33987350bce1cec0378673002a19bc334876506ee11146bc81670e021bac26a80ee821b168c2b240e98c5a187c07440d58ce6028c33481750ec201bc33782d50206035431386610b42039c0d9859d037e26ac3788107021a07847d28673014619a40ba876105aa035431381b300de040c330859d01ce16840df89ab020e0434187811913360a3c4aa411985aa040c06a86270cc2028c2ce85de821b01bc334866f0de201540f181e502320e6c08681cb067255941cb8feb0e823c4a086c06f14de269453c8a7114d6074c283810d089a29b435f86b9145a29dc162859485ab05d406a81030386134c33041b382ea0354081801505aa070c0d9816a82eb035407380a3020606c41bc8175038619841e9c5a30d1d0b56313891e836319cc0f181e70cd20d7c0b0875e82eb0154081867308620ddc39a87c881ab039c08380a300aa040c33981e303ce06441f387c902ea19840d8891f0e6a03541bb857106bd03560d8801501a9072e547873f152106c633980150cd21d7c4dc816c82eb040c02a80e7020e06441f387c901d2028c339861b021604d409b8734820f01540f381e5020d03a602a81e703ca064c0cc83e70779039e08180e90382039c0ba8660830f0ffc6f24175802a37941ff81990c36059a08cca5514a21cfc51e40e78206015421387c90aae161c0e080e90206015421387c90856028c339801500221cd4a008187023204a4073411981d200440519401038210ac1f5806f002a032407a80fb025a101c02885df023204340ba884b103a481c49d8771156a45145024187802a16740b340e9820610a405180e9039219842d581870b4a2702074c10300aa109c3e480a302f210ac214810303c6078411f80e90cc216ac4e040e9885619cc00a80cf0e6a04dc0c881930c360ffc0b640cf802a04d40c8819319b6072a051c10303ce078402c872b019e1ca407480a30b521a4c33082c3036219641b9842b05a90dce0e18055002a078c0f381e5077a0d7c0cc81cb8c3605b2051c0cf0ee6072c0bc80a285ab040c33781e103ca0a1c88e42c380de19bca9c40a3819e1ca408181cb0b5a19840f3805501d20784395805900de00540f1866f03ca070c32c8609024e028c8948695079610ac36283bd0986173c0cc40a380de005430481c30cd2078c0f2869d0c761c2435d86b90576111406682c30c4a056c03780150c12078477d806f03ca078c15d81d307a6035c05142c383ca078c15d8669002a01bc23a816d081606f416180d713310b0e0f281e30576015479b8f171e663ce43e6841a8397033c39481e703c21e220d8c773019d05c60378015039503a6067810307ce0f6c0c881970c4242a2067c1e703c21cac02a810300221f241f383db0322065c3108b610cc101be0b880cf002203a403781e703c217ec28580e9036205c4067806f00b2040c0b9c0150cc2167c2b4816681d305c4067806f00b2040c00a80110cde19a40b986230b3e198428c85150a360204074418f8aaa4c242c2417382e2033c037805902060054337816702d6070c0c586fb02e64c2c85e417380de01640b880cf002a059c0b586fb0ea6070c6bc866908ee13e41608519081105c60378103119205c453040cf80de16b402a8103002219bc0f381e5019e188c0aa86610a32145428d81730182064428586c507b60b0a0b9c1a700de040c2d680cf0c46198428a85190cde07840f286690d8a069416a828682e326f40b983d90361033e0bc806f0b5a040c0f381e1031e05c439581350362033a0c7c06f0b5a040c09b818f0cc206c60e1861d0325063e28a851900de0154337850b0e5256220b8c06f0b5a040c008814f034e05cc0b8866082e7015400a81e703ca070c4de816d07fe0ef20b8c06f00b219bc28740e98c6a1b12067c50b0cc101be0378173002203a44ae823d019e03a4008817312ba0dcc0c782eb00aa00540b881c1037e06c42229397035614ac2a5816a8a5719cc33481610ebe164a0b8c01102e6) (q (ReplayFast.packedGroup 6 0x1bc02a81030cd2176c62e80b500f219a429291f700b2028a067c07900de19bc0f081e51b9220ec2908508818f028403680790c9201bc02a81030cde19a437386eb081e1fb42bd80c71076148425485db13c9031e037866f0cd21b9c02a86eb081e01e432487ed0ea241c42d940a180da01e4324806f00aa0054337866902da0dec050852301d201e428e8525002a124403780150cd246b433784a903ca078c15d80b4814301b400a816d06f601bc03c864900aa078406a80a10e761414063928d01f6033a06ac06f002a19a48d6807903c619bc0f2870d0a4e147c07a84a92892033406a81e303ca512403c806f1bdd0286036801502da0dec03c806f0cd2192402a866f014203a637394310b650286036801502da0dec03c806f0c9201540f181e103ca268c15d80a106b61fbc067c3111df601bc33480cd0147165c34e40a183ca078c03789a3057601e43248055037a26e4946916108560c4409280cd1e9901b603c806f00aa00540f181e50cd206d40df8153038205548d6817901461c340749073018e0aec18880a100da3fa47a6901f20960a344cc406d80de07940f182bb06220784067806d1df502860f281e3057601bc00a8669235a01e402a866f0a3a12a408081a3071243840508f0d1fa23fac7ec88931fc10406037866f00f21474254847b03c607947f48f4d203e412c82d828d012213348ac40e980f2192403780550ce6078c33781e103ca19a43b487ef0dd64b6c9c0846f01cf147436240a380de19a40aa81c102a606fc03c864900aa19cc0f181e5056e028c3b48def0fdd028e0f281c1037e078c15b806f002a19a40aa91ad02a601e402a9073020202840518f111e1a3c4c78387cd06222aec29186d2814707940df815302aa078c0f081c1056e015483981010142028c7af40a18142028c2c8806d019f29543668a3c814701bc00a8669235a01e4337831103a61d04291851f14aa291452589990952133c3a19044814301bc00a8669235a01e433781e5010a0c440e985230a3e12a44ca83391e6e3c841478998810b078477d4079810a05e408180790142198416181c301d25572050c669010a16b42d5818280f319a4042810303c6078404f912900f226b43304079813e01e405080a30b1a021400a8011038605b40678c95029d01e6050806f002a19a48d68079010a040c0f1866f03ca169c33081370586070caae819302da027c30f944902561bc405ac0cd01a9028e05080850206005405185a70cc2070c0b6837b037a04dcaae40a3814219cc03c8085014601bc081801503c2041c2d58661038614140b6837b037a4584aae80e7016a03343988efc820f19a40428103020e10ac219843906e619842d68182820f021405181030ce6078c0f091290d1e16b41c486610e6e070c067410180de01540f1866f03ca19a40e181c10b8d031e03780550cde19a437586e720e6141205ac085014619cc1c481350e6d028604280a3020619cc00a81e303c219a42d086610c4e186c0cc819311ea027c64a81350142031c39b80b522521604479869e818f040c04285a10cc2186c31382d2816b040c04285a10cc2186c3138199013e23d40c98c950a69028608180850b42198430d862700aa06644ee809f00f201bc05089370199028608180850b42198416180790c36189c02a819913ba01bc334866f0c4a1bc42bf80d480f3021403780550206005403c85a10cc2189c30d89e501f501e6042806f020600540088669235a02842d58661038e05c407d807905ba182469085050b1a24cc0679161034a053c1eb8be9018d028604280a3020619cc050810d00b216b433086072aba071c0b881990b2e187c05a8101071102d600a806f01f602d406486730cd21cec3b489a312661b2c1df83df020e1fdc08c810b01ae27dc54f8a810f0e19d2086c0a1010a01bc08186730cd204343b2875f06f632e40df8dc91076187c0c889330cc206ac0c080e6821b01bc00a810d0252071407d4129821a101c690410d810a34841bd86fb1371028609480a1021904a647a808500de040c00a80fb01ee071c2cb89c10cc1043604f806f0802159c21240a1814223d40378669010a19cc0df8dc90a0a20ec3af85970db61a72050c08500de040c00a85ad0cc204340e380fb0802109436d80a0821701bc55d89fb14b628640858a30823327fc56b8a5f14662874085c1d1036e0ff41b582cd22b5041e0378ab715362b4c06bc58b039d02860378cd8810b040c00881e703c2028402c8107010a1a5406b810d05d1035e00a81e103c6028402c8085020e027c11f80110d2e0204081810b0b3e035c09486610c4e558a085c08501421a5c0858015020e100c0b3410b820e027c00a801103c2078c0508059010a08fc040812900aa079c0f283bd139a06ba04fc05503ce079417640858142040c04286610eee00540508103010a19842cf810700b206f40b54085820e028402c8085037a3792042c107014201bc02a8103002a070c04280fb13ba035c0b340858142070c008801502160214083806f0232027c55886f5019a1dcc7124119821611ba086c06f00aa00543378669038e03d407d840113ba109430f8d908217028434981030b521984083805503ce079408581870779042e051866f07ae1b0a083c1070332040c37c83f90141041e083818b0022028408186210992) (ReplayFast.packedGroup 6 0x214a375c44910c11b9e0108e828dbb1a4c47546db8d6211241e984491f4a0dc47d446d9898a0372369cef509ca3bea366ce9d09ca3a8a35dcf6909ca3dba35cc6b1089219de06886768d27437488c8563176d1a3e00d83eb19a9135614784d5094519de1e98f8c8ceb0f4c71d4673809a1842337c55d036a15f2334c54900ae3dc2326cf8105d23dfa325c0371c2918fe38f867d06c50eb6438888111390d3e07e865c86131c7c1a783ad061118d60da81688c630a2407b462d8d6211241e945098d0214221c4c3890d41189e0dd82568c2b00cc6a1460f80663872306c02907cd0dd637e84ed06e9181e01b87f48bf700f401280188bdf204c47545df8d6212b433d867906dd17760218058890b121488d45c7855a4a722d9c2950c1516b684f949c8b4b00a4188459f8ac64e422cbc2952141165688c89468b27113c26443e1909e0f8487045918966023c264439986720e622c6c8c320f5162e6f483e12b651626049874e8b0f024c267857e87c315741f045818dfa1b0a2bfc5b71a6115b6023829d235d043e08791f08ad30c641814567896609746ab453384ba0a242b7452b8e2e0d8c00b9117067a3394222834727d1148e1cb8095199649ac251451fa7b22f241f9451d80961aa415292c123062cba036c4c508f601b228cc0f111f5144e11795268a1f234ca4e450ba5d6324a284d07d21161f6c355803b21ae4e7c1998289227e330437845058ee61c3c28285078e1e034469f85830dba16ea282cd3f0b065112281c09511ca46f226ac38b0c99134e22f888489934c9ca1d44b788961c640f744778aaa35ca239c02907c50046008895a88df0044623442580221832211c011116910860088472883f00443fc42f180220bc220dc0111acd1026008864a8807004442e43fd80224c421fdc0110bdd0fe60088c2a818b004406242638022098a1f5c01116e50f9e008842087c70044a99430d80220c321efc01121390f4e0089174879700449b543bf802251ea1d4c01126610e76008937087370044299438f802243c21bcc0110edd0dce0088b8686e300446ba436b802236621b1c0111b350d4e008924e863f00448cf431180224242187c01112690bfe00888ec85d3004442042d5802231b2169c01123e90b3e00887668033004400c42c7802219da155c011222e1a9438b8aed0fb61bf466c8929055a0aac14d917f21fa1bdc3b342c5851e132c0f342c3883e239a143c30b05f1099e14784cb03ce2334403845d1bb508a6146894083cf243ca5e41e58996110a0c4c81f031105d60ba926283c7004469141e199b2343c8df82d7224d075e2a494890f210756687929f1251074e38a81ee83a3004438a885c839f13ccaa241cda16a55da0e5c4c508f6490a0dec4cd282d06de38981ee836709741c58de7060506c6144821312524e543e5876b0e8d06ae2bc80b48347329c436418b90fa0e2c4bf41878b62061a0c4d271019904662578118830f15749d14183a0fa498a0bac2130c7505ce01b88aa82e324a43ab8d0e82ab05ac1098db282a7099c5c195ae82931a24adc9375270a2c24114837e8253084c9ca4125802252ea08fd48b117d046e38d835282330974406410f898a500a086c5632369042e31d8aff2729041e18d95b68207007440a409d8b060272080cb8f07520e72073c339218e204c185887101ce47ca075c1792a6d03a601d8563281e53fc470847b20fa446c073c21324c5037e1a483630ef61114384935281ab00b404c40d180222bb2067c02d09b90286016831d0141033601d908b20fa44dc9838200818f00dca5b40b58e2601346b8882081471c846a640a1ab3e2d2c9cc409f86464a0a042d07b0996421203cc0110892538a037c35d27b101b62b28cd90ed6253a02cc011109901566e891d280a7145406f40158af21502008c0790e0e004433780790cd214940f181e10d3a1a641738059047e047c08d80790a4219bc08740118146028403680790a0601bc02a81e30cde079c0f281d710760aec1888011059e14742408487095203ac00a8085019a014c0e0897d12da25c44c78965130e4de4163861507f60dc448d913922f60efc3eb83bd071e25da029c06f00a62914506899f1cda133473a405380de078c0f280d1135e28640298e49051a395a00ac07900da079400882cf090e07841e580cf118e0b8421889c9050d004603780a303ca078c41d82bb01420c4403680b5018e07940f182bb00aa005400881e703c219a406a80810d32388c7248e631cae39fc02c828d072e08fc04f8a3e81ab01e433780e6819f01e400a8011085210ac94b9192814301e432480550fde104405040c783c6078405a805100da01e42ee957500b208fc21980550206004433781e703c21b0c39587c90e52053205ac06d00f219bc05a80e70de902d603680791b3e028c0f281e300de20ec15d80b5038202844d340b583ca078c15d80790c9201bc02a81e10fde0c4471b40a380da01e4324806f00aa00540f1866f03ca19a437386eb224e103c05081bf056e0b6c051816b0ea2108a051c0790c920154a188422814301b402a80151352059a036c17900f21c1c0368079016a195c28e80a1018e066425b80a2818f078c0f08669013e44a434e40b583ca01b4037866f03c212a405181990326027c0d289968147031c0f281e3019e0aec03c806d0c92))) (q (ReplayFast.packedGroup 6 0x52ca4dec2e1041926e60478093012a3a1a3fdc445053e1fea4dbc2930c5d26d6357899a93674f140fb4997932e0a4c2ae93bf0c1526561cb87dc802b00549c78015014226524d8c02d199126be3358c5e935b12cc6ab49ab8b62066c0cb45bf805a4aaa00ac5bf00291e8633d87a093531c549f344fd8fb613f2269c45309a51c0e21487028beb2abc2fa45058cfa1412295c67f0a551ee635387b888f3168c23c463d8c8e18f24d3c61b1b0915de38c8576896f19ec25b411b8d12046a4c5c6a913152006225880088df112c23749a58d6a46da211c44b0845268e35295048e7b145c39e45e58bca4da21bfc2db06fd267e34495b892d31c6cadf45ed806e47aa2a1c02d224913f634093f681e3007ca0440b58d522cc200ac543133213f4246898f0af24f1c33e91bf01e225a405a85c10bda00522b9c7130805144e33e851289fb12342b9804f0896006465481418cfa15e48df943709fa44c40e18193028200523cdc67d246915ce3cd85730aa23dc23cdc04f0cfa123422585791a9a46fc9db9437016a19ac3cd499b9a72466c2038c48932f133c4cb87a92859150e2a189998e42354a4cbd35f228e1e9a4bec2930c15150e2a189948f7f0a2485c87aa8a8715e42a1866b0d1602d49008437286e0134120848d089625f43cdd2d5226213f400a81c32206059c1698357026e2f2c0ca879b0f7e0ef24cac48d12ee263e6a987190af219f4a1b8c5d009a44c427e80150386440c0b3837b026e0d7c1ff819492ef15e433e8c5d278e25da4c6c4cf285926268af9315099e0a4caa04987aa7a03824a6c481129915462e0855092fb15e49e88977a86603c2452c4c5114925c602b8fa28e0b1c14222496d8aba438243ac33310e92596248842492bb19e416347f984ba0e2c3fc495b8cf60b1237dc8950552121e1dd93290f7a1bec3c483272611048e38883bb0d661ef402b930512b61eb4243812292b7225415483bb26521bec3c4823d0db52556225894f8bae49fc49dc3110282473249cc17d1af110960df8424926f2ed48f48444926b160c69049338aba0ccc47d491b804a0694a2748fb89960a3c68548f582f235e20e3c5d1038e064a479c5b11a39135640884d491db00ec93488431012233423d855d20fa2132475c54918c123960198e5891a71ef486048c98e220342382c2a10e0a4c5a3eac2a10889045e012871f02f231943ea823b022e01fa299cd0f0a66203245ac01b05fd0d8e33d8362915b0a3c2658a46913b00cc710486388c61b2c26882bb0582291a429c1a50052214a42ec47b1109214e92a835302be30f2280c6590a0225623bfc3bb0896175c3bf9254909b446c86788e6909711ec39b48418cb24cac4e448218d4a33cca8284af103b1bcc63847f9a60a47e4679477fa4ea1dfa3fbc04d05a5046626680930dfa19e4146927b10f6233412481191bb51fd635287bd0b7634749aa8b6f0d811fc635280570f7a2f2c36047ef87762254aa48bde8faf16c405247898f7a1c4435283bb112a163c3d680b70fe1029698280a51a39026e1dd809b11291e1e3799332816f1a9438880b68eff49e400c474f8cf61d3a3bbd37702151dc631d8213066d1dbe996863a8edb11ec87e476b824204cc0c84767899e475a3afc32d08891d5e427886321c11d4e88588910c7d195623d86548ea34464989474f8ee616ec5a687608b5b1c7c2ef43ad8b5a0eb23a3c33916651d0e2238860855719ec3598717071e3404155473f88f64c4a39bc63b0aca4c8c1c391170dc7111467d87e112511b6e33d92fe83cf134414a81e68dab111c21046b9888e008c347c043003118fe19c93af21d10a6e223829a8c5b18ec47785648c57111c31f429b8cfa049212ac6a5076e09ac14d825481db174c07645df806e1cda076c0ed0bb2177c7ce40eda8a603b21fbc56329fd03b6315868f0d7218ac31686d10bb203b407184c50db604bc35884490f060fdc751828f26a20f4c75343f7898a00ec046933d264e201c409919d123241f4440855d098a0fdc23e81bf0afa38da1fbc28f25b21b5c36a907507ee4a54a20462d821217642ef8f708c571ae401d84490c5a1b8c74180910e8218aa371c6b9007618b404680210c571c342ec862b025e1b6e2ef8f7e8c5718ac36586b90076038c262919d0ac61b6a315c6b9007618b4a2880e30a2a131438685d908c613fc32286470c560f44371872b825e3dfa371c03b03321cfc1c586e31df518b607184c50e1a042477894351d323d9c045812f233a18b4a8146b98e561ae422480e30da2176407684e71d3a3ddc7c4808d004204bc147831119720e2c01284a3006638c2395c6b90892038c2ec870d098a1cac7418e9b012204bc39f874186f23352395c6b901c61764386872b025e023426285df00421cfc77e472b8e563dda39fc28d006e128ca9f87288d731ae4071810909ce3da235cc70d02123bc47b394351d321aec09786cf06723dcc38b86b8827f0a3c9a840ed8bb2038c224813f077203b410c45df8d6211242ef831e8e6f13448f383ac8e6308ec88d472fa58622e2395d3c718ed1ca60488037051a3272084c5d928a20eec5ef81990d7e0704084470d8bb2112409f91d9077200640ae81988e0f02444c647018892169237dd117088a2de464946f788920c4237ac4d111324d0468c46f189a20a5464c91590666) (q (ReplayFast.packedGroup 6 0x4622443c449062200a44434aa39c6a2a6e2b18e3a910f221c2248311003601147bf8e391d4a00d49728a951102038c52f8faa910f06fc2318a99006a38bc54984eb110e0a2454d888d153f0cccada8d2102fa01e42c24a9b87160e5c65c85d91c79221e022870b110d2a665498a9588920c4400d84c5233a15746bc813302fa480c8e64a93808a06fc07d8609107649cc513c6510cae289a25ac521096a20ea548c04706a52a3e2d88a88951b0a243d24a8b8416345c0a48efb1f4e224c7d24a898af650a23d4c4cb293a233483e8dc50f522952543d3e518762d6c6264a858cfe33e253fc35516124fcc1c58a7f1b8a1bd42db8f00950707947804a818bbe3c0253fceef1eca29f62db87dc94f7455c06e4a7989a20a4c65e4a77807200ec7774a75807200d470a450f9c760e5c3e6850e94e73e644458f9694e3349c108443b803a10ea537c08f1d3129b61998289132529ae2658e3d29420a249ba4a69811a3a7a533c0470031299671981e51c75298e74f81e51d4d297e1cb824d101e0a2485c8d27132529267418a491c2929762b1935e94b702342514a5986f238f252bc70f09a20a54637874f117a1f2c6524a55851e41d2529d2931d45294601d84d1052a32f2527c4d1149b024442b459789a2165a525c4d11301292604692e4948b13449994a43876a31ea520d0ed281d105e20b8c7a918b33ec46244d99212136220bc4bd26ba09dc20b86c686870de471d431786860c5a51fd11320fe2db2515c33327f9135600e84d4945349cc41d44d5811a1352513c6a709b624242544a159e021f3477f49038e4215ec9798546915703f40614567a40a159c23f482f812600c402ac0551a611a1e47491f08b0732e40df88d91429137e58f8445034e06420d8c58303621a1c48141b1945207e400a88ab0b0601342238d5b1d4212cc005800905de3e7c19c81b11df2073c5068f9b0aba137c7d0935f125e24c484f910b09361bfe457820289bf06fc9e384df07761bfc2e281988363160c00a848d061a38d40268f9f1452111c6ad8ea109661aa45138f9b240a11fc12e8d8f105e41f440f81b0945300542c18a2b1eb922ae2c1867d1156240e00a8447295a3e72455c8ab002a160c1868e35120600cc7cf83390d522ccc50e808f1d4126ee1748f9c836300541868e3500663e7c19c94b324c6080c0d88f9a9157005418689031c6a160c1208f5d0d16013c4dd8a29012600c445584cf102a245c46a92d31d421aa445d8277033a488c7d0828919ca42847cf4a3d806222aa51cc86f141a2454a34447f8dfa11fc4064a158bb617dc0c84583802a111c026867d142a3e7c2c18f9d024a0e74a214a15802a19f451c8f6d088e0ce47ce81251f42222c50a94b113e928e600a804d0fee3a847b68095061a38d47ae86e523be3e7c2598f9d2a523e841cb8a391df206fc2f48a331f360a2414e82af0c72111451dc5b1034e064a51cd1df012a26347cd91b105621a8c37e84450f8e1b0c12e824b146f36846c74a3585120ccc4014a338e164bd2518d22b0321190612e864110191fde22387f6945f0a2438545198a3220324c4c095131128b60df870a907320e406e4a2b8d52535419e8b310546477c2224a298a3a3be2408c0371022542a4f5c12f13d5289ea5991550ecd289601081cc944715745064a218b6e55da50fc8c91df919de22384630cee1c5ca374247806e091a50ec81310e2223c31f49eb806e542c4f5881094372de4a3547ab9102223c3d587a494330cb40a34a178b6e182a4ddc0151eba3db46548f9a9333150c8184883806e31f444190c6929b23247ca45ab888a0a8c96045798ece00dc84f89d08aef2244885948d24c5137e33e8447024a253221bc179004a4a2200ac999137615e400a8d7909be1a2c9008437286e13c42d594330cc1137e00a80490aee15e422381bf062235e4690837b06be10ac20383ff01f6225c0cf84df0259285614789f4942706fc1888d791a4205fc035835f080e225a508c1bf061d28366bc8d2106f6573c1af4a0b80423a5a504c095011e3aaa503cd471f650c5e18b8304940b111c02488549407006c00c4a019a1e449c66c49f5812a0e5c3d29081111926ee2048014931f53344dd91ac846308c44fa456b9bc21b0a271c6a72635131e1449227234d014e0278cc8802b00542ea84c70ad642fc2a084e30a9e014a2b5c56b002925de04580911d55028e92a85d7014900564bb867d014600549c7898e93ff007c0108e0c8f570a243d547e980423aa235cc6a701a115ae2b589508903135c2408dca8357533457e87e8828317548db4015828213943418015035517d6a1c801f0d7238ca0a0c2ff028219f46a6866b0baa17d24fec55d0e26151a4fdc6a7058d27e68878f7280870084912804300b23a5a4fbc04d07cd27ce2ea884e93e34cb434d41ab83563e524f7c3970e0d27b600f8e36848f0a3412349eb8672006c002800116d209748fd49e9803e38ba4f3c01f1c29279600f80211c11278e00f80211c25277e0108e0693b3007c4ec49dd8506275a4ecc021111238124ebd3a10b921484a554043809e010c91249d380360d4a4e8c871110251ca4d5d577135602b2128c687088e09424e6c6a91335272e869860683eb0c8c0fa49c7812600dc26794588a7f111c29f49c3811e3a0a4e0c5550cb1068e26782950346) (ReplayFast.packedGroup 6 0x1dc7cd8f7d1c6e27b405284c5025e112423e80351ede49f4048808d1df6169475140a580ee27b471b80351efa3e6c09780a51ede038c7d383971ebe443c77d8dc9015e0a2452d8ea2814b11f47b780a5011a294a052c04b006a201c59f88250aba158c0aa8fa480ef01dc716847d006a3db405284cb282e22f445f90eb21b63dc405e8f670176002c24f88430b6216dc259815f1ee902ee05d94211ee502f623e801f0996505c45c88b11ee222fc86d88bd21d604bc07880bd1eea015c2a4849308c102f62db91bd08b2125a05dc1e5281e02f47ba40a580ee3dac7168f6d014a1c347ba811b0176505c45f89151ee205240998f7282372d047b840a580ee3dac7168f6d1ece02947aa80ed1eea02eca0b88bf122a3dc403c8f730672297205dc449098a13447788045062206fc6e4883b05ba0ae4200876a814b01dc7b68f6b1c5a012c0529417117a22fc48889151ee219fca8f80791eea3dcc850926b14b9029602580771ed613142688ef11b9220ec14e92930c12289c0964077817601dc08d80a5079a29b2252c4cb14910f3603b811b14ea132ca0b88bd229621f487583cd13123be21e6c4cb282e22f4875949d0b62025453a847d108612cc2db815f1eca3eac4d48f0082bf31548e3912e814b02ec03b811b099612344bc897b1c6a38bc70a8e2b19aa0a4ca50886326a2029471e82d31c76057c0ae83cd0e2e129208dc48d009622244bd811b1a2e293471a8a651c7929362659417117a43ac488949d149a3e8477c87a71f3d29362db8b411f5525ee53a84cb12f238d4717812f149125e653a8095099603c44bd834f1df204bc7794077899606fc03b87c1014a099c45e886d20f6505c2ae8e2b248a3482133c87d21d652742d88cb907160ee44bf828f1eba16dc7b240a58f82025426589791c6a38bc715812f051e4d4471d867b04cd01de02281bf012a082c4bc8e351c5e38e433f80a506ba29ac387877302ca015c3de8076814b132c2468a651c7638f42b1812509f616c41b780a51559292604a927d089e43ba4bcc095099600d4078847d282e210c45e84b321d652742d88193034a3a840978e9a90af01e47b0415586ba05544cf40bb81763e44719801f08fa215c4bc8ef690af13440488c6f10ae22f4097887d1ef24c545248f9492f302ec719847d006a3e444bc846b149a04bc7ca8f7904160c849fe942118aa0ccc52f4a4d837e38cc23e801f006a17824bcc1bf0aba158c27f8d211f2e3d6c199835b051e326426289788bc311ac59f88bf011a436c74f85390b62558a27fc55d0ac61cb47cb41498e3619ec22489fa82674ff41998a5c817704cc38685e1001213fc05d93a9149e052471a834f1df105260048149270a0c8471c834f1df90526526834f1c7a38ac0a48e3a869f0a4c23e834f282d29367808eef1dfe0a3c54a41498ac6294205dc00b0e1a052405d8a6d282e22f443e8a4d270a2c24190838b262a3bf2526d41714be0ccc9fe8f611dfa0a3c52640bb889213142688eef051e1a9c25685b101763c0477f8efd0c7229261c5935a82930024005870d14920d440a493fd1dfa13441498a4d1c7a38ec54ac563197929360049417117a452c32e80ff1d4913fe2f080090266011422481bf04161c3423184ff098a13ac52687010666297c23694171545297e45f88c3122a442c52a8f5d1eca29747b14a4da70a0d5416a81648bc304cc2f08a75149a293c9d48a5f14db38ac70a89a91c71297e00f847d282e49f4461809122163bbc52a8a2b1df9293e224804b0c21293653a8cd5149a293c26880910e0e215c8ce8a49071611f42b18b091c75293e70a8eef1d06135438a8efc949b335453a835102924ff477e84d10122215c8ce8a4908fa2a6a2f0c133089216942f04701808a06fc91e8d208bc3082c3e084ff098a2a540468e97051e380c23e8c99066644bc97e8ea489ff01140df80fb10760b7415c83ab080e1782099c4490266002427f897b05a6012c3808e2f1de611f4268829318de0d3e30188bd04ba452c1a785c88e0304bc77c8f5d09a203b4380497b80160024524812f1c5e3a6c4bd8ef2949338d47508ef912f711f407f84d105264ac227fc4490b4a11240df8a93098a13fc2ec893b00ae3dfc0978f9c89ff13fc3808e2f1f063d5ca0b828f117a244485088879efe01e47c04701801604bc71a8fa11eba505c1cb8aa689ff011427f8f7b1c5e3e0ca0b88bd117e244448a8f7f00f23e048508a6d14b913fe005812f1c6a3e84a0b8397117a19fc43e824d0512107e385865282671c04099888709fe112425e841e910f4a4c27fccd509fe03b40718e2b1dde131423e8a4c89ff335453a84ff12f611f45278eef1e023a0c147839714b504ce02583e7005204ca27fce3d1c2a27bc717413380960f9c00d8a7508c6221c07194510bb2145427f81c30c46064c0998166910f221c4bdce2f1d363bcc23e808d09a249f2443c88709a202444f7927d08fa38f2443cf0114923a0c440808d14bd1c064438701153121d6199889e833f006c02281bf112e067c07e838b00ba21d417d40af808a112418881bf01f620ec057811312f6064254cc7c1153e2a640468ea4953f1f0454c808d1d2e3a6c750828f152613149a880791d4d221e2248311110e02340148e9b1d4a380c0df8463152613142759417117e547c85c8ea9153e)))) (q (q (ReplayFast.packedGroup 6 0xf0e225893b0a890d5603b840902090986130915a844f33c42a34105828238cc01a847d044e3bdc26880910526180c8ac9417117a452c43e891101ba093436b80ff020a0f0c1f786190372448442f4227828201dc1aa8f791aca3e5c22581bf0622361c7cc87cd1c66119c1c5822688cf330c9cc4355889638cc23383551f2e11dc7ca4467929e3e621aac3970f9a089e7ca884f21c216c42ae87930b2a46d20a0c22700ee1a9c0a0422780ee119c07485d50ba62a241138f811f063bcc7ab8a5113fa0d52113c493072e213c1138fa88927213c7d5446781d2012c2ea83e70ba606344278fab1f520d561138335872e3dfa113cefd09a250b20c6c57b0ffe35ca07ac44b1efe19fc07a411792da3dfa07ac71313f503a622585d51276473446085410a8a06a43358cec817b006c1f340bb8896175449d95b280ef03d403b80bd01763e6c7be8fa3004a05e4246803f0e2a4ff4190935b113631941a08c55029a27240a3844500323e9c2ac8ea3031a021c2db84c309662a8205dc0f51ede02f47cd8077022e3d7c074822701750b16266828d148d089e0108ea302f2006c22e8457087a50041138efa817700ec0978095264e02ec52488e908a6133406b8c9681d300ec09780950266117c074411781ea3e6c7b780bd00ee01bc09780951f460b147d387110d4a1ef49ec81170a3d0b160978095031502f603b803f01ea02f47c942678a9225c2115ca811ec903d611580f51eda01dc19a848d09263d7414782671df2218c1b58ea125a6233446a894b0589099e01d84cb04ce22f4436907b10ea295219ac0f500ee00fc05e8f90845703d47b68077007e08ac7c88095066a3d7414786c911da3be4259886305a63a8219ac0f504563e447bd8077066a0876344821c866b01dc012817901ea3db404a85e1037e35e499b83350aba4f5c57b92a70012111451d909a866b02540c58fa10d4a3e749ec83550a3d062e1cb851e81eb03d40c5833508ce4e141908f7088cf3dcc0f28f751ee21c7c1dc91d90f7a2be219ac07701ea062c24980950996123401f8463066a0b0453f82bb08ce0a3c4768a4709660b4c5318ea71d523a0c2b185ac88cf12347778f630526218c3fe82d309663a5a19ac02502f2132c01f8019037e099c6bc867106b214d445e855d18ca0d04233844508f61cc20c5c0f500ee062c19a8f551ece04bc01d84fb0aba05e4473857d1af20ccc0da8ef1219a45344e344fb899643cc87a8f710a9216dc02b8f74831701dc07a866f012a132c246846303163d5c14788ed0d9212cc16082bb1d36291c1b5418b80ee03d4337818b012a132c246803f08c604bc27d82c114ee0aec37a876b0fae0a3c25288ed148e008422882d30de23a0a3ebceef0d4a0a4c43183d28ed729dc04a8f651e0212943a4c8ed08a21bc227dc179012a04bc26581bf0d9235e429a855d25a2468427d8f6511e63d8237ac12f099616dc377845f06c11b260bc81bf1af224cc29a466f831601bc03b418b81ea01dc19a809503163e047b1812f007623b425284af08a20bdc378891b1dfd062e04a856303ca19bc004812f213641ec7ab8f831efe16c445e828f03164c12337c1e50ac6132c3378a771492117c879466f82f2025426581bf1af214d419988fb1eae3d947b087d709f50cd603b83350bc300940bc803f27b208bc1f983570d9201fa2efc45d0ff915be265856303ca3c0401c84d321e50cd601281791af24cdc2ae93d715ee4a9c19a84451efe069c50c43558e221ef408bc38b244103d603b803f01ea08ac7b584931eb6045c1aa8b0907161bd477b83551719045e2498f5b1f2e158c2b781171ded15be2ef8a510e3e3e6208bc03f037e045c29a8f990666297491f8a5489ff0c6c97e449781220234741415f837e057a249c35127b111061e68f7287db00e4268919c81eb03d403b83fd1ed50f3603c8f7086e701e47bf418189a20a4c220866f1131057e01f885b25ba060403588db0b0903d603b803f01ea04bc01283e71ef103d603b815f01ea00e401d822b1ef23bdc7ad81bf09fe0cd60df8179004a14d499b833306ae0d1457b8d13034e1112115c3fd00ed057e01f801b00420f9c74f8f7902f206941b594010cce15240af8f97043a3d6c147822710c63bda113c1a502f200fc0df891b1af250ac0c984b5294508760bc835d26ea267c11392a70a6a06fc15e415f82f2158c0748d1312be3d6a07ac03f07fa3de40af8f97043a02440468ef71d3e06fc1b581110ce203d407984c5051201bc7ad8f950ee61d3c975840f057108766ae8d6100a2202c403887d20fa01bc7ad828f14aa4fc486a84a307da0cd4166821d0786229a0afc03f0ac604cc048808d1dee3a7c0df81110bc203d4079847b098a0a24aa59351045e3d6a0aac6a706e504ce40a88c30ac6507408dc453231d02f601283e6814b44f4115407780ee3dbc7cd89ed014a38dc01a847d01763df45458f5f017a3e949c283211f4502f623e923711863e8c88589a906424ff477d8c5506663e9c83a88af088502ee04a812f101649f443e90eb098a133477d8fa311421e944bf856f0ff23e9a057c2d31d45029603b8f931f3602947b78f931c6e11f401a89ed015e3d7c0a48fa50ac648dc45c88bf11863e8c4118915221626a49fe8efb066601140df90750e920a24483940a815f0d449fe8fa2814b) (q (ReplayFast.packedGroup 6 0x1aa4097817f06e63e5c26585b7144643d21b9c12f03ca3d6c19c8753126229720bfc12f1f323d947d685630ea61632035c00700d60dcc1878f5701da3e0c22484631f02158c1bc8e2f021a22fc48a864680d7001c31781090b4201ac01d885680d7168435a81bf0ec601ac2ae8d2125420d242228b7902fe56c2035c6b5037e1d8c224831100360114097954d10562244337816500d6112435a82e902de38e423e805d01fa05ec36e46f185d23d820bfc2e3112d01ae0bf806b0dbb2de444b46c988c638f423e806104261c947d5466f86660d2417d8b7928ed16863378f630076011409786b508c606fc2d086c90aba05b46bc92a124ed1b260df803b08920c4409784632a9a442c2368d1f098a38ec40d940d02bd168688c85a128f119be09786b50892118c2b182291eca19bc34983790f8119be39d892f0c8f4d7c2d0c333008a1ad40df8d210e024e1c0b285a10b9e33b2317c30f000d1866993954c8c271ad41da81bf18921d8c9a48b788bc3158c63f85ad8b621fba0dcc56303ca06e22d5cf831ef2506c9ba85b71de60a2401c8c7f0c5e15740da872c8b2f3e0c7c081e51ef116567ab8a511de5162e38a899a8a9b0cf42a2d1df0cfe16aa27dc6a9000d12c600e8e9e894319ec34e440f857e16c4207835b2ab643d2233c6b3077622540df8cb90ec616c45bc90f50692227a1f8c55d11e90fbe882955525b90e6604581e7100d0d8e32786470bb50d0e045843a866b132c2688ef6861f19fc28e40a3861e028c4e18ef6861f0fb48ce84cb1ded08a601d808482b7056c77f41b994a23d6a0d5c61b0bb6193c2c2415b95063bda051d2f101163a7a042c12f0d6a1b7203bceef01163a5a003c085000e01dca0980a31f4502be4619416810b001c03b80851f4602969fe90e102b620da042c0071f4e3dbc03b8f7d010a3bec0d58f93099a02bc0dc8fa5045202947af4229872e0a34547894083733bec7d38f6f111617847af40af83563e4c2668397015e3e94544813b0b6208a47af40af9c6e11f47c9844b111610f47af84b3009602ba0d5c5d5109e3e8a0cfc44b008a15ec5088d72810b01dc20480071c6e3dbc03b80e91f26112c28785a50b623a8c21f88cd1f46422c870855d2369001e03b80070e3a112c1b180848177113c64c4085810a01dc00380a31ee1001e0428f7500ee118c00389031ee606ac3e680bb1de213445428f5505760a542cb8a51189e245c2ae9119274631bc2278c4309420b0205dc0851eea01dc00389031ee6112c05d8a851eaa00ec0cf839b1d32023c2ca419f89961234022808500ee112c2318a031c5a11f4a0b88b9117a208c48890a1051206fc6e480f301fa146c02e84f702de15d46bc40bb81763daa003c0851eea01dc7b381b9000e3bc41878f550456067c7b9430f9ed6112c0258ef10bc238b423e843d09660b4c74c4007810a06e403b8007033f1c642bd8a890f423dc2003c0071eaa00ec7b5844b1ee6067c1cd8a131d3215740478544833f0c442658f671eea38b42879417033e16c445e800b119d001e22580071ee6063418840079ed6132c7ba844b061e001c01a8e2d073613ec74c430f861e002c1f08f70861f112c188801b09963d9c7ba819f1c5a0e6c74c83ef011e16c4698419f899611f40789417011e22e445e88bf1d32208c48890b921420a240cf422ba9664e242cb41b9810a01dc2ea884f1ee1061e389854d18cd06062599096820b117484b408580ee06046c38181061e04142658077030e0214a098ef31dfe3bbc92b8546830f01dc1aa8180810b0a4c01c8783012a132c29492550aba226484d880920f602141f884b1117a219ca11418188c60414246830f0582025426580770c320aec53b81810e4235942c581ab030e06e41498997189e2a1c7b141878e423d9411581870f5106e653b8eff08ce3bba0c0c4cb14ee060454485b1293a2334845846908f6243c83e91050af60d0c04a833507320a4c30989b701ba29143e887cf03724824640439994ee02541a7c3e11df90cd64268f6483030d0c53b809508960cd401083e11dfa06047d5839706d63a6a19ac34314ee0254265839907c23bf419a81808687132c1a18a890b625274466908b282e385471e89951c5d0d0e1a189e9244a279c00f8e3d111638ea1a1ca77012a132c225839907c216b477e834f068638ac4458e2e87333c047c18fad07323d9230cc077020a0c3c2f08618814b15ec9ba899f0e5a103405246198096112c1698a75012a0f8409d85ad9d4a3bf425992d3087a233423e890f1c7a1e9c71d45458966202227dc4b324d22334487854487870f84752430f80ee102403b84fb020a1c8404a8a850f82162c22581bf008a0f0c29d830e8b2b12cc4764547851e02c227dc077081213ea2a2c873214113ee082807712aa0254265844b09f61f0428785b1293a426c466855d211641f4690941706662954715450f862206fc0228cb9239a0f641de83ff212513ee2258311012a124c265818d09f616c4a4e88cd2116505c2878e2e89f7011465c91cd07b20ef41e1842908560d5c2008665232a083a249ce3d006a11f442184b30b4a3aa2233c4cb051e1ea40c38cbc87df32e48e683c307b20ef433289be86ab19fc0f1414187160b22082c14106aa3bdc149809109a2118c160810500ee17847ad82bb0de2114c7ca85551889) (ReplayFast.packedGroup 6 0x28c7c9820713da00840208ea30636098c26686670a3a3bea18dc00105ba01ac7cd8563025e099c879420785ba01ac7cd8563025e028c7c9800725e2081c77d42dd80d63e6c2b1812f01463e4c0038fa7112616dc8f888e311d243ac354957728323d7c01d875283730ed49ad8fa2814701ac00386b50146162c7d140a380d63e8c03580a31f4a2d0c00340a380d63df405184c500d6001c7be8f9b04523d7c2b1812f00960c3ca9a8efb003600e48ce808b00523a8a051c06b000e3e6c1148f5f0ac604bc22491490b6214e4470908b021a268471b408588ae11a2035c00700d6021435480a282b710e41a084fe814f09dc75040a393361c547ce408580d6001c04280a3076a33840048b09014e0ed42628335037e37249a4835916f1029e35480a682471c544e640a3810a01ac00387af19c2048c0ad8a430145048e67083b5037e32e40c885f70bb618740918f951f5207947d541238e2a34e49dc883b1b920d3416e831a810b01ac042812322a2001a091c007261a134401c86b5014f266c624871505123ea42b18cbd1f5502160358085000e1ad42c58efc810b01ac309800680d7001c03580851df2134409181b9077622545ef828904ba0b6416d82bf081a101c0c891610a6a066c75080a71c690b6e0bf800683cf535422241b99f223dec0dc867b29aa15347ae81e7119a1d9c7ce844f14ad06e67d08f9f04563d740bfd4d50a99048e0848f7b0d6a11240bf8ef91f4208ac2338f5c810b01ac0038085021206e40918f81000e22545ef82d91efe02dc29582be8247001c779889517be0b647bc81230bc106e60dc82db000e0cf41c288bb0006282ca1c874919a90e16444889529aa309a19ec335007204bc0038347067a0e1445d8006870b00e40978384867b4dd48ef828905460a5c22283a506790d1e01c812f0126221440a844f28750cf674f806f011610ec71942db837200e40978335000e1acc2b782db0b42024c2f088850b263d8a16dc12f01460e9435983bb280a1512051c039066a15bc05185631f2e3a9c04990b525a506e60dc8717025e0cd400382db14ee22545ef87ef0cf60b6420742dba6ea0a5c20b83a50a8906e600387891df9047e00d8643111102160358007010a3bcc7c1811f1ef2165c2db85ab0cf6457c7ab81e71199047e4438ef309a200e42b18595197a0a2408f408580d6021419a812f000e06e419e82db09a60d1c01c800708ae117421e8570868f001c22b845d087a0d1a269c12f09ee00e400384d30ae33e547ad870f0ee619ec5998c7b06662f6a27bc12f0072001c26983478d123e541ae870f0ee62f6c63d42db800e3bf4354827718f6067468d8347057e0b6ca8643478e1e1a241ae8bdb0eea488a19ec335025e0cf400194390fd20dcc373433d83720cd4097833d14ee0d1c1c2c38509a7024c1ccc885102a113c86143859d3e3d6c33d8398868f3bdc7808e830b6e023c698433d837204bc20b803901461574a6a833d068e1a24025872d02d60e1458344179dee3a0c04780f100de38520dcc335025e056c26984f70ae206e420b8f968ae31aa42b8456f8072115c22e845f087a15bc8794571a5f215322b7c5631f2d13de7cc856f1f59134e269802114c61fa2269c15b00720cd409780a30ac63e5c7d6841781260dce26991c2810b001c035808506e6105a1f7c6b507dd105e35a8449082e006c00f8019007e0ba471c441789ee1ad422482e9082d13de53b86b5089204bc1748efd0cf63a941cc885686e70dcc04244eb88fa38e21b9c00706e64dd2042c06b09d6001c35a808507df09dc25e819d03764452042ca7707de282c04282f687df13dc2688a770d6a04bc2b88f631d4e0a5404586cf0876186440383331c7615741f7457194ee04bc1148077026513de53b8eef010a3bfa275c00708cf047c1b9c297024753542a2411fa3be19fc35a92c1168e194a035c06b000e047c09186b3037e22543b18b7906921b22091cf7b040e3d747cf81231f22132c44a8289144602c2091c0ed040e3d7208fc06b023e001c354867b1f3a1c3c1b982e8823f01ac00381231f223e847bd8f9f08ce3d7401d83391446047c83d4467837e001c2318c371bf2146c27b86230c3a348465c8357068a0e8c19e844482ff26ec7cf4123861e112435a8fa113763d7401d8f7b08c63e7c19c8123098a13ac38092a106be0dec6bc855d023e11b2091cdc9051228e483a406b800e01ac091817f0df63dfa0bfc0070b2e3dfc387867b0ee61aa4323412380d605fc2b880070d6637f4337846700761f040918f6088cf132c09784668d93445c0228895037e283c5bc466f800e1bec7ca457182fe001c120941b0ae200eca7886dc8ae3001c0bf941b09f619bc00381bf0ec6132c022812f0dba09ac69081650aba15c40b7907b21e643d445c845f0b6e208c29a86c884d70ccc1a4835b289a09ac22246dd8e7652047b086f10cf60dce3b983728cdf13ec03580071f2a1c3c3b9867b0c8f0ba41b9c50b05535354154825b17b60ebc1a4844485530aa45bc83491a42524c3b0417f80d6001c0bf83730c8e00ec3c48f608c8f1acc2d084cb0d6604bc23181bf077622543b18cb916f216c42e890f50e0215741bd8d788b4304bc7cb8f5b0b1b1d4c46188e9246e114ca074373840e001a0bfc06b000e0c3c0bf803b1eb63d8c0f28f6482ff))) (q (ReplayFast.packedGroup 6 0x57e259808f08e103ee02382d30052069433386710bd61e6444d833f088a0a744de91e88147028c07d815f0357103c7bd415fa87e03ee05180ef0566484c99281d481df01ac7c340a381460c34239820701460c342f4868b08e61b940df850f146603bc2d888d90512160c2ed838b0ca20b7426280fb02be06ac4a08ff912263ff20d5d02f122640ca0afcfff128240d207dc5e901f6057ca508f6f12263dca0afcf9312263e5a07dcf7512823e62051c0a30bf614741ae815e8147028c023851d0355028e07d804707860b4c33380a31efa0acc8f0856d037e143c9ea8d2d22c211142f183d72741028e07d8f770d96028a1e1c0fb0a4e3df407d8f770a4e028a07dc30f01f506ae169820681f706ac07d835d837e0d7429a41ab81f6057e2fd8449037e057a07dc3d901f64c940358f8881f7143c2d8804701f60b4c22481ab008e0b4c333812f037e4f54690916106660e2c1de83d505f61964475888e81f7149c2878047082e1c0407d83c30bb6194416e40fb86ae0d140df85b10b8603ec1c58191034e15b4222452785661a1420fc1bf083d143e0df850f197238640bb43d9808e0f6428e82d30bf6081a28ec6670a39136e0a785f1220d0f0ea0883c2882f1874304415f82be06ac2be40fb8cfe011c0df833321a215746bc817d09b6198407d883b0922149c86f43d98d9601ac7c78f69072e011c09783d9089219c47c280950b6e1bbc20b85491f1a3e2c9ba945d051221fc3d243d9837e3e3c7b48397008e04bc169850f1d3a16c404684171f1a4dd439682890aba472c12640ef89ce372c3458739008e03ba0afc1bf008e32e40c983d9077a0ffc70c815f0031191e088802300fd055622481548c5f1a9c25e862e8adb19fc2b6464393e21a72317cbb50d8e1b1468087091b6a1c8a311cb830d8918660cc8c950325184ea6882028bef074c7ce45e1806638d22d5c09514d1168648b90a08b2f198c332899a8b2b0ed48578665288d164e1da835123521e2c15191b28b13105432545719ee21c54a7980d08adf4574abb454d8526285a152c7150d7101660208058833f0a940cf866b1891144e28993bd2a3e35ec9ec45458d4a19da295c6a5143d13eea948efc89ef23247bf44d3aa523dfa24ad5291c71124ea948f70888334842bd8f8c88771d1c7c64417872e18e465b82891292264c4488d26882b00c40198eee881f06c47c84207837e081a1f0c03106850f0e30e85da87330a242628342870b1ad4aa8434f85d23e321a0c5b7105d0cf62fb85da86773a64367833908810cd67c28f6b1ef23bdc7cc830d13de00c4719431b8d4e31dc61840ef889206fc28784910b8603ba16eca291b910b6e3df880e82bb112c6ad8721076a34e40ae91608553001c058806b036f1c844e6415b8852056a0cfc2a5133634e49dc959b0cc60d2c46393348163067c058806b08960de44f6419f81623df40db8f9300d6112c00382a91ebe00ec0cf8efb0126133425b83791f4a38dc19c847d1932443414484b3033a3a8a0cfc0b105523d7c01d8007036e3e4c7be806b08960b6c005819f1f4a0ce42d285fb1d46283471b84b30aba11f40ed88af22190b6e05882a91ebe06dc7c982db011e3a8c131806a85b702c47be803b00d6001c35484b7143a3e92154c0b1036e3e4c035844b0c5e3bec01c8093099a26840258e3705a611f475181bb896644320dbc0b1000e01ac2258925036e3e8a07ac44f24d102c603580a30efe001a051c06b014602c407a8ef30072024c1f08f7e822f2444354819d04ee0a24a5f40f58162028c035800701ea1aa40ce827702fe06ec2e440f5889606e407a817f14ee045c115833508fa10f425983c2822f29dc0dc834e81eb3c0475484b3087a11f452c40b1814602c47c1806b000e03d425b8f81022e165207ac0b11ef203d403540b1814601ac00382db016201ac115c44b06f102c615480b11dee3d6c11582dc81631aa419d80b106350cd6715822b096e38ea058c6a90896249405881b71ec208ac7d4431b9dde3854a0b84b7117e3bfc50a891506723bf44b6874a8553112c1bc8f0109a238f425b941721fe0aa2051c0a300d6112c20a8006814701ac22580450032028c317831b0052001c03584b70f8201ac00383351c763a9c23e84b3011e210a19ac045099612342318a0d037e15742ba8cbd051237248b480f28637112c2fd844b0926023c1318ea8814701ac0518f7913e63dfa051c06b0896001c2fd80a31f3238cc1878f5b063643847ca431b8aba15ec68f8f97117e0ce4a4542dd896e3e5a154cfad29663d92131c44b0b49081e02282a5192237e4385851b041a198c6b741b98126270a058c5d51321028e074806b80d6028c0dc8006814701ac00380b10146008445d8ea2814701ac1038f5f00763e6c7be812f01463e4c1318efb012613341cc4263816201ac00386fb1f4502c603580b11f4a3e6c7be812f01463e4c7d382071ebe3e8c387803b000e13ec33d82e90ee6142ca6a82a904d63bec3b2855d1a19081e03580b11f4a001c295806b01623e94103806f13d9081e0358f9b01463e4c7d385b701623e947be812f000e13ec6fe8efb00721622058c06b1f363df40978007040e3d7c01d8339016200848bc40b18076001c16e86b300d63e6c2b1812f01463e4c44a8753143a0a2447484950161081e003806b1efa) (q (ReplayFast.packedGroup 6 0x547c7ce4109aa3e112415486ab025e0424375811f1f5200e44328df71ee1192e2668039149105c634281708bd33e640878f6a8b430164373459d80ae1524879452f8bd2192a287c8011df9137e117899f0c95134e809839d2021125625e8b0a887f230c498843e80db207c03644938dfa1fd2247cb170f2112061dd9304887f00e42b1898100da50721ccc08b1d810d0e02582a68683024c266857e86371344266905885b7203436082852705087622486850d5a0b1a0bfc4d1282d038601c812f0122201c8828df71232230c26882930e0e292c36b8d7f01c102d624980b51dea0b6c0bf821d0d0a00947b480411eee0ac40bc93d70ff610cc18d812f1f0e2434117892686373ddc2698f8e843b010401283e71f0a3e3c7bb8f69072e137c4c6821d1f190b6e02580b51c62007c24980b51f1e3ddc0bf8f69072e38c48ea8ef5021e04bc7c3813b1f1a0b6c7c2898d09be20047c5417182e2084216dc0b51eee04bc7c381278baa143a087c397012227bc251880f09be0a2485c868514e102d62498447002a013c0878f831de63dec093830d1ef238bc2db80b51ece0b4c74d86e5096610fc7c088cb12fa20b47be8d8f04ba1a8c121d20508fd02d600a810f1ef6124c7c181271ef216dc7798ca90dca3df405a8f80824f0ff4087804f0c1a3a6c2728f7d09263e0c779868b1c5e03fc1218f6705b61b947c0898f0f9a12049e3812706362d5c4d387b0863700547bd852f12a22d5216dc4e51efa0a4c027860d1d3600c424a83428487013c2728f7d0c1a3a6c07f803101161a2c59a8b370512131406e86e5107a16847c0410fa3b6043a116c01f1c59043e1868015048608b427281ab025e32a4247839905b6000c20f801d021e1eac74c42db806204bc027868b06823a7c16d8f6a845b090c00a831b025e3be40d58f9b0dca3e7c1168f6d072e50b424ac4c50d4e30c218dc243002a124c027868b02fe0c6c0d5848f073212547518f93003a0d021cccef107323bda24ac495083e00742db89951d311256a4c8334891f38cc71683998372043c3d542db81160e5c16d84a286374f1c18d4243802a124c027868b1e023e847548e3d025e022c00e803110260e647d384e51f3232a41214399802a3e8409783991eea0a4c1f084c5099e372c9008f990b3a25421ccc08b003a00c440a88d507324b4c7cc410f8b6e427c86e810f093d090e7ba8495105e0e2c24782431359123e2d88031001a20b4403910501fe0f8406c848f036a02a40cac19b032918f6014863c8ca72004085463da802550c32c461980520b4c0d2861912b255742ed86510be633ba30cce19077a0f5c21988488acf09dc42442278e26089cac844d38122062a241c04b0c1902d6305828901690e66018804f0d160e62151c0951d190a5e37e911e83bb00c40ee422d8d16013c59b8b35052e0a8c2728c7729aa120c31e8445045a1a7a0eec08b03b90e6659a8399166d124e24984d31eed131e37e91670d4a012c8ef91b1088a2ed43ec44938926131c2b386190ca6497c7c346539f0a04bc32982fd8d0a049400b80570a921aac37e91b105fa536459684af0b624702329cf851dea3e241aec6a5099e0a4c048882104ba16e49a5887b095e243c3c394d8853f0a7c00b835c8c9708bc08593d88c33131c7c545e98dfa459c17e8bb5134512660d284988a3b1a9428e4567898e548227dc6590b4e27220eec0ff03b9131e27d8493098e159c2b6c0150355159e2499529098e013c223851305a604bc0278f950ada1a9475285671f45160e12e847e8adb04bc14984cf07c23a92289c30d1c71131e263801522d63e72263c51309ca547c7d1804f0c1a04bc1498e391d4a12c691883e084bf03fc01880910686092406c825f2b7512564478881098e25fa249c4931eee124c7b386b309ed124e24a84931ed1125624a84b106aa3e1a258c4952a4212c40128041112a2f7c00c82a30cce33f419f44b1825e3bd47188889096236ec7c444b19f0a22541dd82890ad9125627d804f002a04240d5830d054e111c02781091ab63354097889517be0eec144825d092a12c42b689ad1d4515b601880931016452c94d84cf0b62261a258c68b088e05147ca444d919238e220fc4b11c6506be19681ae829f15240a7814d033605bc054844d00b90cfe012817927ae33440a3430f88360aa2157c08d24c1063602380a3031a2a42058c09514dd011e0518355008e028c00a8f77067e02c2023c30f067e028c00a80b109be3da433f80470146112c16982af012a00547c783971f1a102420f82890c7216c4287c84f1f15137e0588f88855f028c1aa833f055e028c00a829c88df06fc0c842af81d2028a14ec0b11f09083e342846e8147083c051868b061a0f8c014841f055e0a740df93df09bd0f6619392528567547c7bf406b80d63da2107c0a3041e484c0238685056615b2107c3d90146083c2878f8a841f083c7c5456d9b1206fc8f080f305ce186435289290dfa0fcc3cb86c31bda1b02107c7bd0e221a94023867f0ada149c108820f055e08b458f93eb2609149e3de87112ad62c7c57c451d8f864502287c7bd27b6011c2b68ce50ebe4c221ecc06b008e1a1415991e101461aac2b689290dfa0fcc3f084450f861b0c142841e8787158c495435d99ca111219fc2b303aa484a103c35127fa3e2a051c20b0145) (ReplayFast.packedGroup 6 0xe4a0b80ff14f50c3e8a4891d140106ee7d4810f03750bd608c8f72837706ec7ca42b39f06224c7c0420da69233ea0ddcf9d11263eaa0d1ca731ed5043e00a820d034606ec7b48041021e12dc7c6410f802a3d640768f8f006e0acc19c810f1f120a54309855d21c23e2a087c6b5021d0ace00a8f5901da3e3c35a8f770e4226944b185b107160acc7c48cb7127e41f47c58a2b2199068e00a820d03763da43bf81a285b7008436741a3841a00540dd8f69096e083400a8f851f1e01047ac81bb1ed23e3416d8f7703463e2435480150cf2108c7c542db8e42005410681bb139a3da2083c6ab020d083610682b188961c7415341078f7a1eb43f08106841b0c3c10642919a1e24a427492a30fd909d637e84bd05b64d72106c2f503760ac4106871305521abc0878f94841b0bd43898fa9016a0bd438981bb05220ac415480151efe123435786fd02ea12bc40686c104ea08320bac0390dbe10f4466847b20fa05d217ec75311850bd615481bb05620b5635782b388962572158c2b10e263dc2158c21105510a9e1c782a88523010415481bb1eaa1abc2258f610e2625720ddc015008206ec1548f59055200541488f8f052f497c7c54291802a0a447c684771f150a4600a888b1eee26a47c541bb8082106c22581bb040f1c741c741bb8d46087433c84231efe3d847d5888b1f5104e62728683037611fa05ac21d0551010609c80b50081062e0e88f9c8273062c02082a9040d048609c812085170ed49ad8f8a845f2334882865c831701042c9804f0d16111c02083512352062c94042278122553a10ec7210423112c1c7420d8f92191432884f91401047608e85c8837733ac9e3851883174f8c09082d5060502d602583510562477c05a4171892a1832000c0050002052e520941c823f158c08f40b5a36202d208fc03914f104263bb81d4816b11141cf856880df19b4338899a80b3022c75f40418082016405a82a910023dfa02cc0411ef604247c180591ef216dc05a8ef3099a0cfc7b3949d119a441401c88931f02012c9ba806f051238bc30c91c50cb9042602080591ef23bcc05a82a91ef6047c15486ab1f021ff437e88d31efd0166020833f1de602d40848b751ef60aa43568449007238bc02582b109063a6c07f91b123be11140d3864d1c5e11f402c82a908c6043445c8f7f10460874196805f00ba05c437e821302de4b245f4814a80b3222401080591d35042615980418082042405a850f05510426025804102123bdc77c833f1de2025409781bb041a062c780420d80823be402081091dee0cfc778812f016a0aa417e8efc837701040848ef7067e3bc404a812f016a0aa43428a7511123854403852308fa422c780941d24fa3bfc2628b668213010408485a113cd042602580b505521ab402081bb1e020424108820d1df1084602080b505520a9c7788397025e016424b851e8213010405a82a90d5a0424106c5d5044e3bf2084c041016a0aa41538ef103763c0453a86851df204bc084860d092d06ee05a82a90d5a11240208685063e3bf2084c3971026128c44787b68083012c08489d3008104260258109067e0d0402080b5055206ec106841b008202d4154822f0ca64f62106c2970552083426688011f2908361cb809100720aa43428343089e31bc45c88bd117e208c43e89432172093412594e905120a44145820d0422084c19982f507920fcc030836d234a4dfa1f9ce330eae38e21a1c09100720aa44008f9509d6443214bcf6b0eae3dc20b8c6a3052e05c20ddc44b00723dd47cc8091099a26842258e3d08fa0b4c0dd8ea8868302d402082a9053f1ab4087cc2d09d2175446084d8808304240878003000a222414f80411f42062c7b6404182120a7c020810f111202d49ec83f3051201bc010801b0d1213342ef8f7329423eb2020c10f1112010405e429f821e222402080b5054e0aa2087c109016a043c19f8341053e04bc7d08f911eda012c9ba84cd072e0a2404484b300de1864750429f8072118c025806f053e17a21a0c109021e0cfc05a803905520d04005812f1f22012c15884cd2362477c22281a70686137c012817914310d0e7c880b51c6a186423e81bb1d410d0601c86631f223db42668a48821f042405a80390552043c005812f1f422dd4241804b05620a9c71a8ea11eda11f407f839723be46c4222834126ea267c1448213049a209c02f434185521ab47b68ea1043a1c8c37e81710f8e0a2488f86c3049a12bc12e8a36821f02d4084803908c60cfc1a08fa1021e3db21a0c2a90d5a112401c846306820ba41e6810f1f550d0615486ad0072118c1a08df710ee043c7d6434185521ab401c86851ee6219402582b123be20541f3808b0c5e3a6219fc33f0169043e025810e867f0d0c154420f80720d02084c0b50552083c05a81090a5e3e44266809300720aa435586850dfa012c15891df098e46c42228ea10f8612cc361910d07ba11f419f8e348a5f19bc444806f016a0424337801b1112008415493d9025e1a2429782fd016a222426f82a88a5f0aa44448041045e54c429794348d130ccc7cb8e9f0ac606940bc8d128cdf04bc05a8109055236ec08f86638072198c049864b102a3dcc46188de8cc700e47b58f97012204ca14fc03901261334325927d08fa38b208fc7db0e2e1bf41c789290a3a459c14f41098212))))) (q (q (q (ReplayFast.packedGroup 6 0x43c020805d00e23d7403b80ed1f220aa435587bd02321bf43618f6d04ee1fc439b40779eba01dc7bd824f13523db2053c4490d5a068a03bc2a900ee3e4408c8f6d02ea029c21e417585521bf423d93551f3e113c0ba4163887a117444240779f420aa422483fb1f3e222c19c8f6d06f238d423e82a9061e197c148407180ba0104038807702c606ee6f58f5682c7058c266807700e2017401c8041025e06ec7b185630b3906ee02e807702c60aa43ed812f099a00e402b8549044e43ca03bc07100ba01047b28163099a024c44985b71ec6127c468894500ee3d5c9ad832107165244984407782c6133404985b7093e23540208071007204bc10791c30a9201dc24c922482c701c402e82a900823d6c22486ad02c63d5c0d1c6790cb5058e020807100ba058c7b18f5b007204bc0d18f55012206ec09941a3825e0aa4356887700ee01cc15440778082282c03b881482c70aa41fd8f5a80e3017403881a30556058c16482f111be22fc48a856305521aac63f85b1161a04647b342f19f0226a47b942c999c20eec7c0856311be22fc02b930521b615242d8853085870edc9ad4163899a00e409782c300ae1524879856302c50b0e0978093099a00e41598d3108ba115c21e42b38b621202155c05d00e2068c154805d0fb623cc3ed8c7f044f15742dd41a38346089c159871505560b0c4d48f748587133444985b7075a3dca155c2b3049f1c544da82a8844f068c12782ab0126133411382a885573dd44d48f82849f068c04984cd05521abc1a88f83044f16dc24f88cd0ee6422c39f85648347133409781a3049e224c9a88227051a3dd2127c16b1f59089e15486af025e00e417e88de834704bc15481a302d604647ba41a385521a04387812f00721abc3b982270aca068c42e4227825e024c26680391a1a16dc2ae849f0eca427c19b41a38fd2543c599827706660b0a0b5c093099a0dca038c05d00e203b40b58f6b034626a47bc41a380e203b402e816b1ed61c4415486ab025e068c7cb83392a160b24438886f0716437448a83c2834701c4076804100ba05ac7b5828d0e220aa434087db0ee61d3c3b084c509f905ae076816b19c23de20b5c0ed0e220aa43558039025e05ac7cb8563067219e4a138753289a446486e893113020f0c3a584c5049e377a0b5c12f01da0aa401c87db02d63a7ca1c808b100e142410986db0caa16ea0b5c7db0d021c441e783a50dc61dd41a4876080e3017415482ab00e205ac0d18f971ef23dac38a893d087d068e154867908921ab432d82c71ece3e0437e843f2216205c5b690e304260974a7d939482d7068c09780390552112435686790dfa05ac25c84bd26ba4a4c20c82f10b62187426286610d3247242448fad1ee6530c887416b825e00e4154822702d6205421f89f91f5905ae3f482f7111650d2038c2a90d5e01c40b5858b1ef105ae15486790d5e112432d816b00e63a6a0b5cf81089200e4154802106f238bc23e80ff021a22e4411805f04260cfc187407185521abc01c812f00e216347cb4071855201c4039c6fd298101c611482a90d5e04bc01c82f71d4e022ca17881528f25534199805b0aba38ec01f953502d601c4039863a8557017415482f506820fec155434185520d047cc8f6b072e4e6c51f434187f60aa217ac2a900ba1c3c35782f507f6266c7bc42f585521abc340805d0e1e00e409782f506820f3c3b982e90dfa2ccc13b93950d8a1b0c1998d1b171612fc3b28367123d0b0e9f693ef05850d0609782a90d5e1a0438780391d3e50e4045942f102a230c474877305d2509c19987650ec215743f38b3f192e347c23d85491c661b6c11d8b8a866f0ccca1342f585520fec02e42ab9ef226a47b5405d821e3e7402e827580823d820ddc3fd244901760dd805d01da01041b641bb8556017413a82f503764f247bf42ab80ba03b417a82ab19c23e02155c2ab05510bd613a82f500ba133444a828926a23ea217ac12f04ea133402e803905520bd487a855d227e0ccc04984cd05521aac01c90a3284d0bd62d893dc84eb01740768f948377024c266805d0072158c46f88bd22962f7c67088951d360a2419b80dd042603fc6458e2e82c70bd4154405d821e3e740208f61037601041b68163025e06ec17782a9021e1124356838f04ea1c8c113805c83f702440498f6a8377043c7ce82a9078201047b08163025e0e7c22482a906820e3c752808b00bb1d040dd405b8aba0ccc01c800d1046202c8a580ff00b6119402f805d03f605bc31a80d880b70ccc045801d001a208c07f83e10c6e07ec0da950100b50e7e0b1810f1f2a0aa47ce839f07831abc37e8c7b04ee203436183db1bc10e7e0978093099a0bbc7d588931a1a083c8e18fa90aba33542a488e7069210da053c4af0966029c40643439d3e107ca1741bb807210d443881bb098a3364687874d05124ec49ca41bb900e1bf4340927d08f649ec2b282890e9a24a20b1c04103760d0c1b68f7f02c60aa21b6cf6105523dc408c8f9486a31c6c4cd434383760aa47bf871b136906ee1a1804103760aa43568449021e042413a838f0e463ea415486fd1f3a10fc0d9c8171ec23dc4752828d251e06cc889434383760d06154829105120c3c262833f04263ea4231810f00823e742b183c0867f13a437e86ad272a18ec2d48a61121252a43dc432d8116) (q (ReplayFast.packedGroup 6 0x1747ac84e51ebe0a4c048935b00860e2c25184151c5600944fb4073800601047aa805d1eb2017c0388f5b09ca3d7c14982bb01223d9409789f71eae00a4012935b27fa02741a68e971c560e2c7b187eb01fe1f34a168639167613142d88819094d01c67b28f55012235142db807300e23d5c1868397244a38ac0188a3d101e49842518ccb111e251c86d82f90f2221448de40719eaa111c0384073888e04bc7ab80718e2a4d6c1c587dd08423d7a02fc2750007017c038805d000601cc7c480771ed202f401088bb1d3902f602e805f00e2010400180731f1201dc7b482c31eee04bc0768f85099e024c01b85ad1a6101de076835d1f0901ce02e805f00e2000c0768f85012600dc0398f6905863ddc03b8021003e3a7471883a5079e1b8c0c28327139101de097881511d204bc02b8549056614da039c05d00be01c4001807300423a7400289a91eee1aac03b8f8d06722da43de86fd215501de38886810fb61dcc2dd876102c20ccc0a0916080e703b47c2828d012600dc6f581731eed000e7c780731f1201dc05e801b0006083c7c240039f1e01dc05e8003024607ec7bb40bd82463ddc09780370b0e3e1422486b5041a3a74174843a80ef3e3c01b8f6913523ddc09789ef072e444c440909f21ba072c03b8f8480e73e3c0638f77017a04247c280730036083e00f9535007e38c2039c6af02123e1409780731d3a08362248037011617bc1a74109812604240fdc0211d3a006c2db845d093a069463d90eb071647ba084c5b7012604bc01b8108817b04bc3658f8f1ed2443c1cb91131102427c86e81cb017a3e120e5c12f0b6e429422d91bc818f1c544d489b51ed1017e063805f00e210b4076862b061a072c0fd85f506ba08b20fdc0ed03f608347b58f79025e20442a2420d852a03b40fd8037099e08344098d31122e16c436b87cb1a390836097835d1ecd072e07681fb006e3dbc7be8f9313da0a340b9c12f1016128ca1290eb0ff1031e06381cb061a05ca0e5c071018e017402f81230396083c0ba8f79025e083474f86cf067254947cb420f806e3e4c7be812f041a1b3404585ef03a314147d241cb80e2017c0638123061a05cc049803703960a5426781d10b6e15fc305812f0a0a3e020e8c30d1f0638f409783e1041a3aa20e5c093006e3e9c7be85b7025e0426405881521d623a424e80d988b246f2063c0d9018e17d41868cd5009a1832063c07100be036402e81090396074410780c71ede3d9c026860d0675031e01b8091051a443c25194250c0e204c4058d551aa23df41c88395059a22048a580c7061a0d9471791972302097c132420f866a3e4a0e8cf991eea3e0c048804d0c1a1fa440880791f59072e020807100be036408482bb025e3de4aab804d061a18347178e9b01fe01347be8f830cfa14147c0898f0f9a2cec96692be821326a42b840d980be01c406c830d0396074408441cb93d2543c1168397039504260498037102a235408485b722be3dbc8878f7c82133dd47d381091f0507461868447006e04bc7c18e2f1ece555c7be804d05a616dc267820f1d35072ea8789ed14fa08b206cc2ef013a0bc44d48f6f1eea16dc2d9405f80be1abc03880d9088e1c444ae40d980be01c406c84e50d5e111c0e58f79061a04bc0e893451f2d074601b833916660ce401b8343284d072e35781a281b3017c038830d01b205ce1068cd481b307440b9888f10e2024c01b81cb0d5e111c17486af01b1074627281cb061a1abc0978e2f009a083474d81d10966232c4168d8f04ba090a06cc0d90b6e3e0c31f8fac83971c5429f405f888e01c41b8807100be13947b58f9913523de409788b5221d017e45a84e503f61a0c038803702420c343fb850700be05cc40a887111aa074406c85b71eea542c7d640d98d06013402a405f806e04bc7c18e2f1ece35546a88e9b03a216dc14680ff11aa03640e5805e83a33e0c5108e9a82431a0c22381d08213133c1468093006e1c1c0b988110e52245c6bf86d680e301747c5807101da3e5403881090c560c34049803702421fdc3958cd5102a23a446a80410fde16c429b915f04cd0836223804d1ab5048603881090fee18ac1868cd50126111c01b872b0d6621847bf8a1d1f5104263fb807102420c340848cd50e5605cc4388f7f0a8a52cc7d141218c5601c2084c7f702420c3466a81090e5605cc4388f711efe542c7d44121a1ca01c2084c74300e301747c580711f5616dc0498037021204840d986a90082067463d82770782100415f84330e1215ac36241218d5201040978f7f29aa0ed4624804d04b20b6410682bf069a0482084c03700e23eac2db81090fee024c0d9c67d009a0c3466a805482133dc40388fab0b6e04bc0848f7f013a3e8c4be8fa8821304bc7bf809d0fee01c47d585b70126010435186fd02120784262849f036623520f0c6fd0d4619f40f0420f81fe0366117949c80bf03fc1468037105620fc885881700be197406c914f21c60b3410b83f504c2185a038c071041e3e5402e8f8b08923dfc33984e51f460a547d5804105763a9433e8149061a3ea471c87cd01fe01349e3898f0976206459d420f9f2a01747c581758cfa01349e38c77166d02f609786bb00ee13947d3910f009a02f203bc12f1f1e443c00f83fd1c6101c67ca805d1f16043c17786b90e464f1c63b8d3e80bb) (ReplayFast.packedGroup 6 0x2540df82210666348429a855d1cfa11f400f8b3e854f04fc33d83bf20b2058e097803b005a53e41c5824f02c60a9623781a51dbd093e010808d28e108868fd825d04f62e0c6df8b1f0fbe0d6c127416392b6132c04a88cd1492117424d413f805a04fc80b901d0dee04bc0b18339204104fe80b901d025e1c5c352867b24a2005c1df803b005a058c199813f2021058e01d91fb05063b1480880210b2104fe690855d20f622fc0df90db02ca326c0df8cb903260ecc09a81408177007c4ef4085805a02ec22486b107a6021479a813f0122058a09fcf17200640148048037025e0ce48fd828305b63afa042c6b108920f4c09f80851e8a00ec016812f1e9e0ce48fd825d05063d2c1108e90810b1ac422483d3010a419ca85887110da446443e9065012205fc86a94151cf50216146802d025e02141528339078a158c0d9845503b50a96358844907a641aa042c091007613444e880e12232021209fcf1f2042405c80e83390b3d02ee0fc82bb05820a9405d9007027e3cd404a8163a08e27ac826413f8d4a0f4c79a828d148e133c82440bb854a0b0415382ab01763d147a58f4f099604fa05dc095005a1334146816320ca419c2bc833901750aae35281f905760f4c16288ad1e950a9e15282c1054e3c7c8109017203a177c1a342a78d4a0f4c78f81f905761334523829520390a9616090430d4a0a941e990111e7a0a34829905f06364d42152c1f905760a9479e828d0636291a152c2bb1e32403c2688975148d058e097864b08ae058a151c0ff051a274426792b2852300dc0198e2684eb272cade426b902e442c046947284cf02540468edc84cb07048b04261826e05a212fcb8311f9095621383290281093e1448412848700dc0198e1e845f343c3148928845b03fc397931283a700dc0e942298d02474449186e8844f403c2da8f18842f1bdc714420f85124d5a106c31103e9073604e831d039a07dc181834d170507ee2db907683eb26e41cc8f1883bb16dc85241d38076183a0e6c31d075605020e5c1f3046621220ddc25d0426448a0dcc71107b106ce048881083571c3c3d0418f803a07720c6c015081d05ce32b84b482e31a94a6c41619412281a0a0c09d1601048604882a2821f00f432341098e1e0c5a083c0292801031e1548f88817b01ec7ae405d81920172051c18d0081011e0238040813b08dc0fa407b8146010202fc59b031d010e389838e8007010c001805f1df2112c3898015054e3bd2039c6ad12b901c619c910d2a3a27d202fc00300be01c4021871100e63bd4154807b1de609541db810680f7000c021807100ae15240398ef50552017c0208eef025e01ec77f884b07ed01ee001804300e21ef40398ef505521c4402f86b30fb63372039c04300e210b402f40718006017c0208eef008601cc15486af00e23bdc22483fb03463bfc1148ef280e301cc15480031e02010c37e805f0d5e01047778a770b163bcc0978071013a01ec77f409d825e158c3a9868680f753549a9826b047608f429a81c1088901c603982a900be01ec03881b880f7000c780804300e6385423e89e700be0aa435780411dde29dc2c58ef3025e16dc93e88130266474c26294271dfe157466c8d1106661c3c3b987e511fd01de097875280e7000c02f8ef500e605d477b407380be010c22380031e02010477785b70cfa54940e98eff1de60c3419c812f0b122ccc0dc81b280e30f3c2b3405f800601c402f8ef50552010c35580410dfa015c4d194d90aae15641e88d112702343a038c00300863bc402f8ef5055201c477b84490d5a068c779812f00e601dc24b837902e101de02180030082017c77a8a77055204cc1fd8efe80e70ff44f3407180063bc4780804300e20104777805f1dea0aa42db86a300e63bfc2b1844306d213147798cd9140219e432d86250c3e2b2a039c0031e02010402f8ef51de202542db804300e229dc154839d0dfa1dcc69b935500f65084779812f00e61b9c0e68e8280e7004c0d287e280e3000c1c5839726b63bca02fc0030a56000c7788f0108c60104777804300be3bdc369828f054a3bcc0978397009a183424b888d0d720ce43878efe80bf000c77880431e02010477780950b6e017c779830d025e279c2c491d306c21574262867d237d017e0018ef100823bbc9ad93fd07160ccc0908efb051e25044bf84c510f644cc83e85890405010e77e8003821e01740018f8700823d7402180ed0c5606aa021c10f0006010c7c8805d00823d747c384e51f363e847ce805f1eda1ad414a8447006e0c342c58e351ef619f41748f9f07de0ce4a5986131d4221c42ae808b01fe20f436c91be80bf3e847c389a91ef6222c2828f9e8087000c087805d1f0e01047ae848d0356010c9ad89a9076a3db2021c003021e3e72001c003008201c4021805f00ba10b47ac40718086017402080031eb2017c0388f5b0d622322038c0711eaa3d6418692251c5628f401888811bee23543cf8f5f0ece16e4257825d19e501c609781ba8087017402080031eb2010c03881751eb501c602080030086017c0388f6500ba3d6404985b700e60c3471580312932474c2bf8f5f0aba131434191be80e7111c91293b5141501c609781231ead010e00180411eca01747ac8f5500be01c47ad84e51ebe01cc03b8f57008627bc20a830d1c5501de00180411eaa))) (q (ReplayFast.packedGroup 6 0x12cc01b81b3072e16dc0ee8ca311a2097485c828703ed06ce02f802d07c6413a01bc12f006e0254097910f03ba3cd446a830d0206389201bd04f1ea200dc0d990ef28ea41b2127c12f00be00b482190611dbe008488783e31e7905ae02f9007061e0c34472413f80be00b419a816b20d2414c772839701ea12cc83286a302323d1409f8d0f098a13842c18cbe82d7017c19a802d025e093c1a18eed02d60504748434380be04bc01081210966192c46a81dd02823d42127c12f0076418476f839700420234127926120b209740fb83378d461bf46f343358076017c187d023202e4044762812f05e312cc04785b7004242da15bcd11013a0adc68742558716051a0d4c05f0283051c096c1bf04aa05041de881b112e10ac1ff851b0a6a04b20a3ccb9008a06fc23781a90bb6186c2be8416810b051c008929301ca4ad202fc05f0ba60212168c28d2a75021602f80a100be1dfc02f896b05a20bc402f808500be00540169043209202544aa8f3510a6537c2bc42f180be021422586a507a60b4401682f1207603d481842f180be49542ae844b005a0bc407a831124aa15744298f4b03023ba2178d05920be0a3c2a3833903b6134423e8f3d081239da168c05f002a497c803805f24be00b422586a507a63fec80e902106724954188855d27223c7a042c71d0896155442791e5249a0cbc4ab87350f3a1a44163405f859a017c04282d1066a3fda168c05f010a0bc4168902709ca40dc0168341066e0c3a1a0c03700663ca41f58e6085a30bc4016859900760214178805f005a3fdc19b830f206e0afc02f808505e200ec7fb802d066e0c3c81b85e51e520a3476782d11cc2027c22488610d6219e418f86fd04721dbc34d42d1804200b423e832d01fe1314168821323e607cc191833b9a222e0a19bc449012202347948ecf0032038c2ec81a518e90bc602f808505e20cd6a57903885e3017c042902d1fee02541789027061a3984019830f206e339c81c430f851e0be62a1903885e3017c042802d01ea40dc15f802d01ea40dc08c8f2884a300b42cc405f8b7e0b3402f808505e2281414d82f904a20a6c352803300a200b40fc8f2d013a02440dd804d195a4f1c1f38ed10f0240c4151879b207611fc5f0939485f3436473242f180be021414d8ffa80bf0b3402f42b3888a2c7c0e2916080bf0214016805f1fe640ac8f2924d065e09741418213047206ec7658e5f1e4a00cc15f92af2051017e178808500be00b407a809500760acc15f903b23ca49342a181bf050608e451742b3813a025401d848d005a0b6c197854303760a2414782b31e550b6e04a803b1e5a046481d857913a2113c3a8405f8d4a3fec04e871123ca493419787bd00ae0b6c13d82390e664c2458f8e4f0d2e3ff42c7847d0ac6017c54b42f1810a0bc415f802d0dee40947fa902f206200ec14791e50a860a0c76642f1810a0bc417c8449028e0b6c815844905b60c3a18bc63b265a4e52187cf2d1da20a341fe80e31cca131419643039e5a3b44732903b051a0bf6268832c85f3021417890251e4e00ec1e382f5851a2662178cff508923fec16dc711249a0cbc3de8b7702490b6686c937d25264ad411984d7025506ee8f981bb03ed0b360168d4a859300dc44e42bb8042007c70741cb8506072a0b3c27903e502164148084820700cc08141478bca0aea01fc09f007e05e401681f7028e05345c185fd0ab6166c0e0816685870a5419642bba5264ad495d935c82cb06fc022816483eb23c42ad4121811a008499340f7824207d2042c02d25560212059c12f0a6d021604e80850e224794926832f04720aec35287bd00ae2e0c39985570ab202cc3488695024a05c400b8ded07a203da15dc085249a08cc8f2832f0e22027435287bd00ae0a0c5c187332612156405986910d2a04940b88449002e130c159864900be2c7c29387ad082205b2042c085057e021433c86ab013a00b40fc82bb05850b1678b90091d7e0ce4045816285870b0c8238085013a00b40fc82b30512050415b8d11081a101c8bf82c5025e34ac89f85b10aba1cf429c863b0a6a238410981d321590b0e04282bf010a19e4355809d005a07e415d8085013a00b40fc82c305660adc688917f058b1e049ca85650472145c24542c38d56027401681f90e2e21843ed8cd9125213141448141056e1ecc203861d227e4b842ae87708577112416386fd057624a40a082b7081a216215bcb83269e0ada160cf4f0232417a15fc09d005a0a943f08b8303e607dc11993c485771aac3f0879517061b0a159c6fd0d5624a41178d0f0fc213e428a8622854b04fc49441638042220a0a0c09d005a10040a0837f171207ca09fc09d005a0ad41508b8313650216042813f02c6411c824802d054a1bdc82142a5805a04bc04a82a7051e06fc1528e6e854f00cc00f9470854b00b411c886b0a69058e803813f810a04fc0b182a520ca00b407a86f720a503d601d84cb012a274488c909f01ea11a2152c02d054a0a9c37b9058854f04bc01d809520d60f1422f8132854b04bc01d802d049e53e41c582a70dee0a92155c12f007615dc43242a78076132c04a8a4913a2446484f846908a249a2110c02d0ded058e042813f005a19ec1df816320ca00ec829895b09960254466849b13a2113c6d541638cf60efc09f803b013a00b40978163054e) (q (ReplayFast.packedGroup 6 0x411a02dc0370176003402f802d00b64794926832f04ba084c04282c903763a3c7a4808d255e0e5c7a1824b07f621ec0c18f4680b702ec0068085006e3d1401b800d1cf6039c02f802d03760c8c02d40e7851a3b9417e9064817700dc0068449005a395405d83111e3502ee01b9003001a021423e801f006e003476180ff0176493410986050262405419c83fb203102ee01b901680b71bf43568de703d2016c5c140598042007c705403780b200dc926800d017608e419792f700f2279401686f7249a084c8f2825d065e06ec70d8e891e5e00cc0468543255e0a2479584e51e4a48ec2b1810d117222fc4948823122a1f2c03089070e8902ee01b924d0472016401b832f001a4bdc01686f7025e479412e832f0892017c0dd8921020601e407380bb00660a4410b896f1c01039e0468019009a3a2a05dc0e70175040e01686f7065e06ec490812f23ca097402f803b00f21a9c15580bb9ea63a4c1cb82ae80b300dc0068059249a084c8f2802d0dee0ff478a86151c9e007c14180791d7a3ff407f83e7009a3fcc23e872f02190166197800d25ee00b437b83fd0c2a04bc22480bb020601e43538f2101ce15dc43b805882070ff405d802d0dee1854097924d042611240818059025a039c40984e50cfa21c40aa85b5203d04b603c82c4820704bc09680e7102a204c0ec8807118621c414a8825020611f42f69416825b1a9c04582ab00f23b1a081ce5707f6396a01bc00d07fa00dc0068103002200b437b805f013a3b447328f2d0d4e0a340dd83e7009a40ac181832d0dfa131419d8de6820700dc0068103005a1bdc097805f005a1a9c09683971dda3a047a889e304e904b612389211d2238940468033054e49847a5825d0dfa525a01bcffb006e040e006801180220134042405b867e344201bc00d0d4e00da02cc855009a016478b4037825e00b476280210dee0ff430a8f1f1cb2022c0b186f71e3e022c40a83e7006e016caa64037809a401a006c02d006e026401b91e5050600341068037249a084c8f2825d065e00b40818095224604b47678f2909660f8c813803b2606150c81b95110512398423e951b221904b601b800d020608340d491e504ba02541cb824b10f641f4926821322460cbc04e9511057604b47078e8f00662e0c93193f11dce089c771412d865e54448f2825d012a092c43f8945110220cc9268213096632fc05580ad098a03f458b878f0f9620ec16492af19b23d0a081c20d001a3b0c2598021011e3fdc0d48037249a084c8f2825d065e544472a8033025a55dc46688cb11a2235483e882d128a040c10080ad05e6123a096c00d006e0cbca888e5500660834761924d04263fdc25991e504ba017c01685b1025a400c28283e320323c6c9318d8f105a21a2096ce55013a3b0c010847d170608b40e08f1b025a06620d4c05f001a00dc926821323ca097480d912303523d220eec4b302834994abb400d841a077404a8037065e544404e924d0426479412e9123001a05041218e891c1200cc5c18543038a28ba121d51113ca16dc04a805f096655dc65188cb11a223541c5882d128a205c05692d904922c5c144878d028e1f2c4948f2a828316dc04a8397025e328c125888121ba0362006c037249a084c10681dd23ca097404a832f2a22027402f800d1daa399c01992af0a8640fc1448929170610143f387d2801b017c01b832f2a22278c9268213041a07748f2825d2246025409781410066003493082551d2905060a08e28801b12cc09791e504ba0254019810324c2003446a838b105a26aa0eec037065e544410691e504ba017c12185b703ba3af472784b32aee232c4168d8f02823c520eec20d006e0cbca88824300be07740a080f683bb0cbca8885b7017604bc016824f1c0e00cc40a80e711d20774763424faaee235440a8103264e18541f18e5083bb07749d64243a49a084c8f2825d00be3b247ff89e31cba12cc047812f0066040c6ab881311aa3c8c438849b115e07fa106c03723ca097402f820d04863b748169057011a0e5c125887b20fa493410991e504ba0cbc01695111ce600cc957926320a2415438787730ef61bb42b282cf1a21090e1068037249a084c8f2825d065e017c04e9511049e448c12181411e4d090e4ff825d005a0e5c097824317060f8c0e2826b145e31a2135c03b006639a2121c0f704864982127c32f2a22017c8f2825d13fe49340168ee1206a39e4046812f006656f415380e71e824174831877b044f1f9c152420da01a3fd401b924d04260cbca888e53044e4004223820c844f40347fa812f1d82017c23e818f02823c62106c033025e3b04010924d042600b4106881301ce21c42698311044d07762a480b283670c7497b416b834a55a44ac4139805a0ca413f81f6806f027401b92f706524df411984450506017c09c81a52742071438181930bc6206a09fc283066e4bda09cc55f13ad00de01b8055805a073201bc05f005a00dc02a9041205640e48188ffb1da216dc18684b32aee399446588d5006620b4135903b07c6013479692051b1e0974351813880ab017c01b802d20623fec0a082da806f017c016813f02d600dc83490531dca411c1cb84b307c63d14146888b011251d4833403780be04bc1278095006e3bb476c85b7061a384433e8033003e015488780491d2100de02f802d0042) (ReplayFast.packedGroup 6 0x4d6c1c593fd066616ac073828f12fe21ec440907d213e080c0fe8033042603ac25986b71bd6000c22385fb1c7903ae2428e0281cf047438a800d0642039c9ad838b0b56000c0248ea301d612cc2db86b71196234433e88b121b625140a4c1d7043104760068f95001a3e8c315828f001a16ac00180151d4a3eac25981158d6e235440b8255049903ae006862b1f4d039e0068003088e006c10b40a580e64394006800309e61e14223936519b218945004089801a000c03980151f2202947cd828f08e63a842598f9d27fa4d6c199838b12fe022443d84c520fa44cc2f08202814b01cc0068683002a111c0c54073816a00340018f77014a3e1c073844901da3e3c039800906f216940e580c7051e05245498f8d098a428448c8f8b221632bc9fe4073801a02d47bb80a51f0e039c22480031f161c5403985fb018e38c401984d50b4a3a72073c00d1f0a3e2c6f5800d00063e3c0738009037e0d647c5815b28424ff49ad8f8d06660d341c5844501d63a740d28029022609f405f40eb801a16dcabb88cd11a241f44a28203196e1e4c14494cb018d039e0068f8f1f1603ac74e80e7006638c438a811c81cf003407340eb801a3e2c2db80952aee289446880330642436c718941f01d646f2073cf8b012a3e3c2db8a251d3a039c38a801f023a38c2052c00d016a3ddc00680a51f1502d605a800d00060aa40d181151ef2112407686ad09da0f2c02f4115801a02d40ea8e9b034600a400182a9034a19e435186fd037e11bc5b28193071616c43f18111022a364424593552549075604a81a3016a00341548679000607547bd86a30dfa06fc0ed8e2f0afa14d42ae829106661d6c11441db8966008401d847d017622cc46688070a5a11820eac44b0ae5068e0068f7f016b003405a80ed055208b400184ed26ce1c6c66c861f01e9061619089c0823b047418a8185139102d6006800305521a8c05a871504f2068c37e801327fa0c849ad86ed07fe08140ea80570f7a0e844d181712ad62ed45e5862c83ab0034154821d1f223e5c2b183330dfa075414481db11361db2102d35b064225a498482050542211a036c03b0ac6503c1fb90f300da238213cc715001a0aa435193fd06424d6c199838b07fe0a8c144827900ae1ef41d085590e661604687822f14c218b213cc00d05524ff4199935b07160a8c14481d506421c54154839d00261bb4102c6fd1a1e24a499087bb26a9076635185811b06343a09ac03b102a230c37e935526a611ec10984692a3a076205ac0b5001a0aa4001820504fe0a4462a83b91af204d42374205816a0034154800304821bf40df8279052234842be810b040a075213cc1bf06b21a8c4b48279270a0a34584427980521c6c0d285eb04f102d600680b4854742244bf411d913606942f58445176a047214cc09505310a4637e86a30cf20a4214cc57f102a204c26288d5110214cc25786b6852b17ec0e542918bce0b5c2c2428d9bce4e2c4858445054242ea143c23f091618ea13fc309074225a4382420d812a0832107c333041d09e64b4889b034a24da130cd1d080a4c1211ac027046a098212bc6d50d461c9c2c0423784e208dc354898b04ae0a645bc88470d1a4e4a119c3b30401059e015922f04f2059c0fb8233065509d635587bd05061602066c55d019909ae04a91fc8177422c05d88751a3d09865c1945f040108de1928236849f00ec04784b3231e4c9c264856311aa22dc86186df01ae11820efc71303bd08d611a922c8493112c123c04510f1090e352925882cf00ac0b34237846e07c2118c3b51a72371c6d44197876a065a116c44900e5089e01d926c843311849148530842f012410c420d811a3b5a100c445170608c20ffc39703d3357c67b926083a71a9caa841cb89da4b149b3817305b904a6224838f09da4d9ca738cd90512187c893874d025207fa0ddc813110220544a483970b6e22942bf41a9899e0f820c1c2b50fa9058e2db856f237905560df8049088e14342798964826319f49e384bb18ee2402096c4b3108504662598815116e118202fc6a700be12b207bc2dd0a4220ea07ac4ed1401039e28185b7102a11649dd40bb8076422c83e86ff282d017e2e78a00801b0034050805f0456003202fc05f001a01c6225803680bf00b4955802d03960034081805f0176039c03880f7001a00540e980f5205604b408c8f2c825b04b472740f59fea0bd47934071801a005402f8071200e00548278f350836222c826407181ea003402f80711cb20464712407181ee00540e9847d025a04647a88e9108360b042598070825b11f478f8ec5096610f207ac05f001a404420d82c120c2222c79e40e780be003405d810301ee003400a81d3005a039c09680f5200e39bc79a82a31db103d601684cb01ea3c7c76282c31cb104b600a9049203a0b447a58e7d1dd20c6c1964103889600b42aa832f21c205340ac801881cf003400a81d301ee039c73b904303f225d476f82fd1e79039e8078f3b051a150c82c40bb8baa23043dc85d50aea4bbc2a081770332064c1ff8260810b114c298400d8b7e003202ac81b112e146c6b74037805a0c42006c055001a00dc02dc02d13ed00de01b83fd001900de01b800d089200b402d8ff7068202141888f28810b024414682f880b70034224802d062202ec01b82c900b63cc4048828d0a86)))) (q (q (ReplayFast.packedGroup 6 0x7ae00a8fd309a207240048fef03423ee411d9315285a21ec7f6908b121e05fc2348a451c9611ec3798239094107260d08fb9052602447f781c91fc600547e9803903d6044411d84a3004213bc75b423b83423ee41c5839724ba3f1a0f5c1a11f7200547e980390122129407880211c96005c75b41c983423ee41498fef0392044426785b7294225f43ee8fc71fda0e2c64441c98392392c0d08fb900223adc010855f04ba076c01c90d91fa507260d08fb9012200c400f8815118605fc0988fd2835f16dc4c241a18b7e3d82088cf5b01bf044475880df1fb50446a698fda81bf0084a5781a11fae544c72280df1f9a00b404c8fc107c6044200bc01706d506867ad81031fb5037e06f8f5b1fb600b47ef8e45003e3734a5791e501323ecc12e8fc1072e04bc93094d302c1037e7ad8fdb01be068492f8fd6834320ac722847d003e37341668fc1025e2054a57924d065e05841098db31391037e4618e4503423f5c0868fdd0cf61dcc388847d1b9a11ac2ae810f01be07aa0d0c8c31c8a11f46e6896d08d5063e11c9266822302cc1688fb31eb600c4028812f249a00b48f28111042607fc12e8eb1031e3f7c0ed847d05b63f62088c0291c8a02cc018812f003e3d6c137832f1f660b446fb81e911d20e2c280410f8ee619ec3b2840b0b7503ce00b839a8047008c00c8017a9ba05e40888016810327540d08ab8802f008c1658017004601fc040823b021e08f4083844b083a17e42ad81af088a27240d281c90e0603cc001423d802e008c0888489010104460888002821f000c11e810e846b0aa47ac421f91ce57342be4153862608941a58152842f1124025885483e712cc0fe41678f16010497a8407057a09ec9244119819e0102085c02d15c62e0c10f81f28167042c14d830b1e26015c2a483071e160c2478282df1e123bbc08c82610b6202cc47190eb2aee3a1428882751e06259ca4e41199dde0a6c783830b1e26015c2a483071e160c24782812f05be3c2411a81671c2e3a14a42892108fa085c08c429b86160a6c789430b85be3c24185800286130c2408542df82160b7c1848f0485bf0bbc16f430b82160c1c78585b706163a14a428021096655dc46588d1105a436c19791e5005a097404c80ad1e0a066c9fa80b28617534c085430981aa000a16fc6a7021611241748f1106120b7c08543099e0a385c184801f060e3c2c0978f07042e043423e88b9117e000c41190db021600b4926832f281e084c2a493c086131124026885500050b7ea898002855f22a402041f1888a55ac27f4133811e2892085c2af02663cd4020868b009e07c416f8ba9044a48cc203837d02160af4384869a83e304cc3728f34826704cc0f88f0f008208944cf413382660abe0f88f0e82670c2c78f82af1e8a3d3c020822500ea4df471288891d2200d40468133025e0c24796430b86063c3c16fc1ed008107c60068efc83db08940f682710d5209649088cdb03e10abe77e800d1e1e012c09d867f044a477c95b92330c860c5c157835705be33d40f882bd07aa47fa184c20900810c1e7878103000509aea88855f061609741354303801a000a17cc0151f850bd67eb800d1f210abe1a282ae842f00d410b42f385c642ea105c20b01450b6e3cf8fcc85af04ec023420b84160102168c091290e3eca0d3c7c305020ca40d383e8859f0ddcad1425b99f6096c164c929080a231411e82c2858b101411742c3a72a1de411742c185523e3a080c10104b62374183419f808237f40cf80468577003407642b58dfa015c0b889a30e6e09dc5e542b1801a03b40c58f6a825321c409442a7844a0a9a155d1650e2e0aaa157c3571705087e10f8b8320dd0aae8b282250e220a9e9ca920f062d0a963ed849285472e0c2af42a18e1a3f1a0c4c29305f905f603d8f5480fb003415481891ee601f420d8f6c80fb00340c48f7303163dd401d812f0552000c2318f710dfa0e749aa9353002e11ec0df8491051a15746bc807d02fa122a146d4fd23e1062600682a91ee21a8c33c84231eda04bc19c818b001a3dd415485b70ac619e429c818911c1062e0c581b10542003415482a31ee63db4334828c85471f6c2498f7085430034158818a836300340d882a883170a8404dc09b001a0a8c7c5800d0006445c1528a1b03161e22152c00d00060ec424342a3801a06c691c800281370c3422381b100660034001911707761b2450d8349013638e20d8c00d00060f8c00d8473036204bc0e782a3011e3a94a92878885471acc0068a1d0ced0a86102800d088e1a944a98f70851b04bc006806d055109fe37e8291159e2dac4c1422f845e4db213cc049088e0b4c0aa425585de0222114c4e90b9e1b8210bc0311e0d02d605a8095025e00060008132840b00347b4400188ae117c00041fd899611f401a910c83b7024492341d789564ae425441d58d5209dc31385c883471c5c3de8773261206e44f08bde83171dd40dc411d85d23fba08ac0351c9503aea4d8f1281130034039800303a600340448073002a3dec00180eb1efa11cc74d808d051e111c7bc84b31efe19f409281151f0503ae006807301cf000c2398155000502260398089001a02960e9800281130034001807301120294239800d0b5604749fe935b06660e2c0738f93051e093443d907d040607f40198213090a38ca073c11d001a) (q (ReplayFast.packedGroup 6 0x1fe03f81c30052005c03481a50cb2272427d93ff02f60544330844505a604c417082e50cce173207ac5db02d501fe03f89c902f62ed203fc1a5032601948b083d700ce0ef42e28041176a05ec1bb832703ea041a034c07f07ba01140df82cf088a01a417940e18d7a1a8203fc65900fe156427d89c900ce01940d2846f037e05ec1eb83bd03262c7c0e3813102e6198203fc045037e01fa05fc0bf034a473407040bf81c200a405f86210c3a458414181f7250e51fc2d240bf81ea038405f8113002203cc02080290be637b42ed8139250e0aca05fc1a500520a0c05f40f585064e82070d4dd13b9019e020806701ea0384136807a81eb09dc4e480170b924e840ce86a912c2237402283771be1038603381a5005205ec07083a3088a09a41e791e903a903860bd8067034a4584237825302a21114a4a8d5a80cf0ebc132404184c6112c1bc804101c200a41a988530aaa153c2a98065034a03d413b8283050a09f40b587c90b9614f429d84c101822ac403391ed01f610a40e093cd047e45840b484050ed20e2207dc27d050a0194222817b13922c8c1c186a081eb214c03285c9274221244b084c1085606742e581c302ed01062258041055e042c141842b109103962e4852127410386083802906a6069407085c92742054429081930b96170410d40e180ca19641ee810700520d4c0ac90e1050618f2032c2ef0366038407a806502ba0394277806580ca0ed407d916123ba4e741348273081a4d24222406581ea03840d982ef00ca039608880891ed501960d280290d4e4a4c25e860d01822c2c072851b0bba019419f81d681eb12340a78115023e03d44e481a5113617ac09f8304829f047c07a89c9034a1c84acf889b0bd604fe1bd8444823f03d44e48029023e112c1fc959e823f123408a80f50cb204c421c842b1392169c08f86110046199c3008bb50b920b9c175869c823f03d41828157139103d607080f5064200aa07ac0f505de022424680fb023e0c840d98f708263069401480c105c64e8208fc1a5022a272444d85eb060a0dec22281b300522ed48f48002822b19c438f871505a6045418086591392169c2ad86450ca217c40a881ac822b25648b086210bb617c40a8810681f7069467083b5032e458431085db0be217cc083865927420e0418c8269046211143358703189103d60d9815d05de02240c28f7081c306cc07d804081bb00ac06a8f54818b363c05940c3826200547da81111eaa43640168e3f0056479412e84b301323ebc0978d5707c602ca042c5c9009b018c011403fa13e43745b1402b83423ee47b080371fc6031404a803f001204bc7e381b327860c7475b8fed18aa12cc7f786b70b6e2334468908b21b600147e9941d0ac60212002c0371fc600fc0978fc71ec20c7462a8fef03423ee4062809503663adc25986b711a2436c46588b1105a233441285b7005a0024002802b1fce19e41f1804d0166228c10c81791c9603fc0a7403f9ec200b401f82ff1fa500fe01f8fc7018a00dc7f18f6100563f9c0d08fb9018603747f7826b022a0a6206ec0c503423ee4061864b016600ac7f382bf1ec1030e7b08021003e3adca6e8e4a807f00fc7e980dd1fde031401b8fe31ec2030c0af856327863fb2061c0dd1ec200ac0618fe6807f03740628f6100563f9c01f84b3018500fe06e8fef006e3f8c06285b703423ee404a802b1fce19e47b084710aba0c743c294eb0166013401f8021105e392a06ec2cd1ec1031606e8fef00563f9c08884e51fa61124a4780370cf23f8c0d08fb9058e21840628fed1f8e04bc0708375016503860488039000103760888f6101ba4fec72540dd806e3f8c0158fe7022213947e980dd1f8e1124a478679225a3fb42b187831ec2007c23e8035236a22e44118229140203d409f833f016616f475b40dd83423ee41cb80371fc604bc0158fe7022213947e98f6101ba392c00f803501c23adc046802d03d103860088f6081bb00dc7f1812f1ec206847dc802707d602cc048818e806f112c7b080371b5a392a01bc44b1ec2037401b80b281bb00ac7f380dd053e044206ec0151fa611f47b0802b1fce10f4259896b018704fc75b407f85a600a40d284db2ac500ae7b081a11f72047c015811100fe3f4c0088eb700420a842e98fe301c2072203fc1a11f72047c01581110c6602cc14980151fc6436433e8e4b120a0b647e38eb7025e12c2015c1a11f72025403f8e4b005607f47e98a0501b900ae03f8e4b003e037425784b31d6e00ac9be82830186084c07e83e31fa6132c23e80350e5e505a03fc0dd00fe12bc25985611d6d01fe86c8fd30996037401e802703423ee404a849b119620b411c855f29ba097475b8021015603f40bc807e81bb037472581a929ba3ada0d4c0dd1c9602cc0d08fb9096650549a540dd8166133c0d08fb90526025401881a91fa60bf40bf847d03fa3adc45e8603095e00ac8a5825d115603720d4c0b3023e00547f181a11f720b347e3812f035232b475b41a9852606a208fc1e51fc6047c03880b283cb00b47f781eb0222047c05981fb1fda079411d41fb805a3fbc0f58111023e02cc0fd823b87c63f4a0fdc1a11f7207ec26588cd2786422c7e39417025e09ac72541eb823e072611080b2823f3fbc0d08fb9039207ac7f1812f1f8e00b49e18fed0a9a04444fb811f1fa5) (ReplayFast.packedGroup 6 0x1a94036809f010e111c1868674810f027c036800d010e38c471d82a9054a38e2043c00d010e3e2c043809f0606003415480851f51021e181803d0046021c04f800d00420bdc74e82a50551021e02b8549060600340348087055202a491c812f00e502a6181803d0046027c00680ed055202147cb824f1d4d021e3de8057013e0c0c0068f8d0ee64c240dc813d028615642d781c70cc211bc0438b1e813f01b4181800d01da01a4352873b013e02a405b812f0672032c7c28e31018e062c04a828f0bf622343388f8b071606fc3de92210a69032e006806d0d4a232428940b79c5e0c347bb40a98dfa027c39d806d0a52003407681f900d21a9405480b71c620a447c587f1043e18ea05bc155060502a6181800d01e61134718409f860600340348463055248e40398017013d01ce00680731ecd027e01d800d01da04bc15885ab0001021637e87170fb64c5c47c851d030501b6006806901da02147bc812f0d4a02747c2829d1f2a015c152854900da3e5a04ec00d01da2532042c303001a01a4352808503163d9c91c82a909ee3dda042c01f006600343528089012a04bc4098871111e021446486771ad635b43e290e924c60e4c1c68214810b00cc044812f003e02544098881100e0c0c00686a5010a015c3de8549274a16c4982838b276625fc12e828f0b02031a042c00d01763e2a033c06900ce3efa02ec0690552000c7ab86d1009b005c05b805d29ee058408880cb016601340da80c9099a00e404f808509661b7c46688d5220a205406d812f01fe391c0e0809d0545027e4ec809f01f2069c0e08200809b044406580b3016e0174a7b8161015201344ec809f01f20662026c0c900720214026812f102a235425986de810b032492a855d0301013601684b30dbe232c416809d009a02140ca40a98222032c05980b700ba53dc0b08021019213342d8849f119a422c87585d70072202c097846d037a15742be8e46809b02b4054825d01fe0132065c0b700ba53dc0b081110d4a0394294802b0e22015c3de91e5249a0cbc2ab82810e6623bc1d981c503221eb42c781370fbe102c06540f9874e08ca072c0c90966008407282bf1fc249a4465882d01ea07f472340f5805a027c2af82a3010a09740e28a3081cb497c01540b78f06367402e94f71d560444064812f0056479414080e10c9602cc016924d013a097c11c80b714590386015951313b1017674b805d025e035e06b800280bb044404780c900ba00aa06bc9550179017602b82a90d960174231896b06e20a9437e80bd1ec605c400085630bf200d4496827e81a70124223883b08ea149421240c98192034c22380d7024a00aa06bc67d0191034e00a938f00f5032605f8066818319fc11280d3241a1a6a05fc0690173033c04bc07b0896025a033cf5900ce02fc757406781723f3c0978f5900561e0c06080670221030602b85490f7a1c440108fcf0d4a023c926832f23ca155c399827b05020e1c4778b1f04c21eb42d887df18ae1f841f2840b274a00bc0b640b99eb2112c2eb9255048600ac68e82610c4a1d641d440978eba011a042c3a70766097a040cae30c8500c6018801d248101fe04a94ec80d3361c1dc928500f637ac67082ef1ec202247b8406788923f5407185d90d623f4c57a867905d20dba032c449002e21540168eaf005e008404680651faa1c34a2885d90d623efc097802b23ca1c440f486bf1b49019600b8eaf011a00842248855005e00b403181cd1f7d018e09781fe809b157c723404181123efa00bc1a500ca0104033804d0b924e84072801700fe2724034808522c2064c2f182ed0256018c200881a80c701fc32c804d2742272404285c900c606940348193108a03940328067002e4584176812b08f2032402085e3017e01ec0148097077a10c41ed8d21062237241af82b90e761b2c04080b901ae276c58b8ad48173273c58b8a9c80ff018c00b804d01ca4e842e48067008201940d2807f0be6178c330862122c2271421587030172021440d812a8173019400b804d0b92018c9d0807f108a03942f98661034a019c3109161138a4f340b4406389f6018c03fc01700ce01944ac83d502d5018e020804d002e4e8425e8362802f013407293a1034a00a403185f30ba219842a58939009a4e8405f806301ca17cc2e8866109f601942d7924b002d018e0d2819300c601a602680e52742196427d85f90df1018e031895907660e9c02685c9017e0194034844506620bac4d14069809a10e400bc0171091018e0d291cc809b019c0328069084e01344ac83b302d5013605f80630c42458402680690802187405c80f90005013603480630c424584200861b0c3a19240d293cd0052030403f95ab1392206c0268cee80ff00a40d280c101c2041a031c069034a00a403f86510be217cc083865901821c0c03180e1809a06940148dc919dd018e01481a5017e01a4215807f0ca2193c0318429008201ec070847301e60a1ca0840e18ca233bc18684f880ff018c034842701ea0ecc3529161082201fc38892ca80ff10a421380bf00820194198884080c702fc034842900ca0694014860d26ba12f494985c30b9e03048f1851b00c6198408389c90aae45ba034c2850052005c05f8069008201ec0d2807f17c22ed40bd8383064e041c9ff855b0cae168c0708cee81eb019c020806501e9))) (q (q (ReplayFast.packedGroup 6 0x21ec83e8009002a3d6400a820306660ce4220800281ef0e5c07b803f01f3033c10540f7872e005400682c1001a0e5c0648faa81eb15d43d140eb802e335206fc0891ead003e1cb880f2172128c0f482fb0512003c6ee40c98e260842060c097002a01047f940ad812e00547aa805d1ed1025e002800d0006025c05682a8812f005c00a8005001a3a74001844b0bf633540608015000a00340db8f770482025c0c58f8f089624bc7c584b70e2643847c6838f0aba0ce49af80c68183025c259808f000a00340018833213e55dc24d85b1098a473441d819b2acd02feaa382a8812f025c002800d0552000c056d329055a02fa04bc005001a00547c28005001a00540934093926200dc3a54055837e015201bc55d008d001601b8b81006e00b46648004806f0014354819e800b02b408885bf01ea0014047809301be02ca002c5bf000a00dc05681110182131426684cb0166551404b40c181d616fc06480c1025e3d5a075c5bf009e03ac06080ad022215fc06540f581ea16fc00140f58b7e0014231823501db06fc35782ad033a0152075c5bf000a00d47158005007202cc2df8463046a039691c80e3a6520ab41d182c881bf03cc74b40cb804600fa064c1230055030606092ab01950306009800f006e215405e400581920304120800481b70ed42cb80d3197211bc278833c81930324065c0370179032641480c1805652bc7ac40bf8cf2078c25b82c5125100de05f844b006d02fe0158015020608d205cc103005502b60568251017a005412884670006551c11a40ad815a14a40f6807a815b094412080032a8e001411a40a9907603dc16e852512e5027e00b8146813710a4161409780f63d7a02fc0e300bd022e0d8809a810f1c3c087407d801a037a023c047141900fe7b2802b010e025c045811100fa3fac04f8fd5002a3f9401f809500a202a405980eb25a603fc14984cf107102a6045811100fa3fac04f8fd5140a3d92045c07d1fd600ac7b2844900221a9c75d808b01a249447ea80ad01523ef2056c271046e56c4059828905f902a67b286a7011603447ea80111d7601f47f581890391022e0158f65003e014403e8feb0cca1c4c38a8fe51f9604bc0458fd5007e138c05980eb26b2076a045c02b0e263f9438a8fcb025e01e47f88f6500223aec01a8001011a52bc7de407d80563d9433c86a308463f9403e811108920fec00884e50cb63fc475d8fd51f9604bca898e4d006a0004045808d0166551c7de407d8cf200ac7b28fe5010e1a8c0158f6500a2007c03e8fd5088e00fca96865b1f96005c0978ebb096602a407584f303c102a604a848d102643bc44084c503b214cc50085ff235501f6028848d00563d94231803508fa01f400b8ebb02c212cc21e910d0166131402282dd0c12344432b8a010ef61c9204fc07d1f7a025423e8035025a025e75d8f6529a600aa03ec01f08fa00d403e8feb099602a404b927d011e3aec4d78f6480fb11f401a86af013e3aec259808f221a10f403e84c501660ab4688822e8153002c23e803503fa132c09684af282e3aec08b88bc812f025c7f580f1011e3aec04fc42f1ec9025e01a86af00fa3fc416a8fe50002023c7b28c5f1d75021ea898e4c80fb047400992ab1ec900fe7de800580fa281401f807d010e0444a7883e3039e00a474b82590716023c2598f5f01a20014a4087111eca16dc99f86b6810f0e1403e403f80fa0974502803f070a044201fc3e3039e00a474b8f5f0036012435480871eae00ac09786a9011e12cc22395251ec619f418f8f650b6e1adc01f88cb128e20b4a6b8b170159021e04280d080fb000c138807c810b1c54015407d80064794015403783be00da034c713006d019e7c3800d1f9d01760068f6b00fa3d9a027c017141501367e994d31eb100f600a8f588047008c05f802b0d4a008c01e80bf009a11241e980e30bb2021a01ec0690172008c03486a5007a11242ec80e307a6021c7e3403d804600ac0348023007a3ebc15a81a30f1100f60118069002e3ab408884b3011e0084027805d1f8a132c1ae81fd218600f4782405d80d2008c02e811100ae156400b8ead0966013c37e82a502e23f2449688d70ffa20ec782403d9c8200f441a80f4809f008c352804f00ce2324015404f8046032403486a50cfe025ca9194f7044a333c15583d315ea013c07180a909ce059a027ced1206212cc04782250cfe40ac81d804f17524bd40b3837d0512034c34d84c51039017601180690d4a021404f80c900ba45941aa87112071027e011809f24be0d54015409f813e118c04294f7004601a43528fc31fee01d415595230152099c73090371d9e07cc816409f810a033c04f40a9844a01d4a2880c10d7a492204fc0230d4a013422485d30bb2038c1e98fe3010f0dc41b740858046035a02ec02300d2019c06482f8807b01a404b80231eae0174064402380d200340768303010e15b404f8023081203ba011c303013e00f400680ed00d2021c2b681f912d61bf491c808505ea3e1c7bd8f9f056200ec19c8f9d00ae268c0b8802304ba17e4496933b1b7e0f44318409f83f2021c00680ed013e25ac17a80691ef60c0c91c82b1012a38d42b68f8708fa089c37e86791f3a015c388840302e212bc5f4910d0aca18ec262877d25da08fa04fc00d01da01a4043856d060625540774087801a) (ReplayFast.packedGroup 6 0x16dc044812f0265008600780271f09007674e800f801e013476c804d001e00344ce8eae801f0074104801d001e016200ec00f00ae00340218040801f00340078023007e003400780650222007401584b300ae16dc1cb945a801f0074177804b001d00760039047000e00344ce8fce801f008c02c812f0042007402b8065009a08344ce800f209d01664ce902a8043397c0038e6b025e019402b804d041a0084737867f199e003c0928e70809b0034a91804c80af019c803800700ce01948009003001a3ec403e854900ae402c926832f23ca534c86485b70446097403f8ebf00b2066c0ee407d800e019c801800d1f62054c7f9812f00ca400433f8225199e04949be900b02c63afa032c06700ca003410b8fb080cb01f40068065133a020203ec007089200340338fcf00fa400a040c0f9010101f60168a6700f902060068fd280fb046400380651f9d009e013800d00fa0c0c7188033000e022400682bb1f1e0e5c7c3812f1f1601e47c6833921960a2414794e7018d01f60338204804f012c0138111000e012c0338fb11f9e01947ac40278606012c03e80270221012e003804a80fb01140404067802e019c002800d05163dda033c007000a07e40338005001a01f47c7808b05763e1203ec005001a3a7403e80831f0a112435a82e91f15020e0978005001a057c7c5855d0e1e1dcc043867b03de142c3b2834903cd01f609782ef000a0034120807d0316000c74e8f8f006e057a03ec07d000a02060068f8480fb0bbc002800d08920aec35a80031f1a3e3caa385fb067201540638e31051200cc01b861280e71aa412d877d11ed01be11c924d0055010e06a802a807b001c0068089007a3db4003803d001a3dec003800d01de4ca41568d0f125213d4acb403d807a010c039800d1c62003403e800d1c5d010e01e804300e60034040806f05524ca415683b524723e0ca8d844280df003403780b6810300347c2800d1ef201f615483b5265101be03785fa80e702240068f6b011200347b4807180120172021c03d008617ec04480711ffa002480940718ce219b4006899b1f01010e0068e3a807b010c01e8071000e01ec01582a9014e3d5a038c09b005a0fac00c8e40809701d403d403d800e1124013803d1c85009e00383eb004e01ec7ac40438086003422485fb1c61010e00680bf0086011622485fa808702240068e2c807b1fcc03d402f800e00b4224800510f6209437b80b306f2391c23e803104260cfc15b4019813200aa004c03d005e00346f58f75005e006401e85b700124d6c1d587150716003400b80430f221ed444d81f1286a2c5c2db935b0716003402187910f6a1c240588e991ee612cc0a08cb704ba3dbc35186c28087251c84f95771d3100269ad83ab07164ff4199871511360c844b49309275a11143da85490e121e441229353127e002487d403d805e00347b84019800e006401e8fb48033003400c402f805e037201ecb41202d00be003820900f500660038f6c8017004405740078016001c10e80a105510056444801f1c7d002e005800d002a025c00382551ed1002e003800b00322d0402140198142001a005c007014200f2003c0190096001c04b80151ed2001c017800b151215ec20d81ab008700547c5400b800e112c00a804500320304005802f1eb23e3c7c68e9d06720234401828f1f16010c0634045889616940014019819e0b5a003c007008a028c09d81f9003220041534045800e112c02280e9000600340158713071e0062034c00d01c10116022804b801a02e2022c00708960aa4056804500d20e3a022c0030896169401d82a9001600bc22585ab00960084090881311862204447838f0e263eac0228f948097112c1c787131d49001e003804b014601c481d82250cfe1bf420d808080e3012c08180a28097005404b807301723d5a003c015012e01cc36580070172025c36580cf000d011600680030076462410787a4805f497c352871d005e4594006802a805f1c74225838f012e005400382968033012c04b80191f6e0aa40058097005e38fc01a801f08fa011403e80710166134493e801112ed0116005809701e228241249486805f112c6d64019812e112c0038019005e004407d402f8096025c00380f5003200bc0e480c9001600e41f689ef0aba03da017c3fd1c9100662258045005e006404b802d000d011607a8097000e012c08880c90016112c06b855d01fe02cc123804501c2202c2528b3f1062392475a847b004e157c11c84b30106097493740ff820a4bc206bc04b01ad03ee1bc89d881ef464401f40f5803e002c01a804b012e001c064847d167e157406bd0e1005503260488095016603a403e404b85de012c4d880a2815f000c4028006813700b490b400f8cfe003c01792b7146a48ca005c00b0206003401580cf001702bc005801500063e2c4aa809b051203ea057c00b012e00547b4409b8aa21c4c0c38dc9217603d4973400b8456002c1448017012e001c00180c912aa28b420d809b062d002e115800b012e112c00380431c71002e17780a3012e14a400580d7015e3d52005c2ef0146000c00580e90159002e04b80070896081c001800b01ee093405d887a815f0bbc07d80a3001603dc1268881213e205c04b8007000606fc074801702223a5c0579577098a16c4688817681f7082c00580f7049a)) (q (ReplayFast.packedGroup 6 0x32fc44084c51066363c05580b301fa20ea004c00d022200440118005025e0034088803f072e0022008c005012a0034011803f0b6e035472094d323ca3ab412e84b32aee050465188cb03360e2c416846f0189002600493592765003e006806e8017003401594d300d1000e000800300221a9c034805b000a003c224800d00560ba400582210166024401c80d5005a4934031821304723ab47208fc908fa00c494c810c801700140038449001a3acc046802d23ca493404c825d04723f0c7238397049621ec017908b1fc20c440bf80b28007000400680ca8003001c002800100f6013c00580df002604440118f65002a000c015815b0e2a008c9ad889b28420eac0c1822e802b001c05e85b7000601ec11a801700923a5c04284b32aee00ac46588d126b60c8433e88b121b625141c5814880270004009400b800e01ec000800b0222004e003807b0056001c353800300f6554403c823509da017a005c007000a000403d80231eca0e5c05e812f012a16dc015800b035e1adc2a488d128ba42e486d89452902004c8c4400b800e000403d84b3002e3a5a004c005012a220484f90dd01b21ada000c005000e000c04480010012063400780ef0cf206fc005887b017638d401082910af9002e003800500020224004818d01de3e4400b80230dfa3e841cb86a32766190400380050046343c5468fa080130054052800f0016001c05280ef0006112414a400180020024022800280130054000800303a6003c154800b03950006002801904aa000414e8f93002e0c34004828f0b5638cc00d838b00da0072000c00500320224097800301ce003c01d801f01e650e42d580011f2e04d47ca401f800a0064073800f0076022409780eb1f2a005c2d58001026a3e5a00cc00500320254001801f004a009c13c800e804f0014044812f0076046c59f4025800a022409780092a0e003a00fc0030aba007c47a80ea803f00140448003003215743c2800f007602d40978023003e0a647d6401f800a00642ae808900061e14007803b025e02540118679037604d47d54019891a00641c58023003b001c04f800280330014154800f088e000c024830d1406025400d828f0031006e0028089025e000c251888d00660ccc19c89351c75006600280890552003c223800300920c345018095025e38dc019880f21723e8c03690e903a100561208004802747c42db8cc68013111c00d868f01d500160048013002a00740028ce1001a0c34007801905510076002800d00060bbc002800d1c721aa438a80d10202042401e40158026002400a801d003d00860bc81651af20ccc3aa80cc803f001400682a9016d00760048013002a001400680030552003c22385fb000e0024002800d0026000c00a82a9001e0f8c71a812f0052380c00e8e39003e38cc045808f1c7a11c42ae9525008d007e002800d0042000a00ec009000a00340018013095e12cc71994f3259d005600a8005001a000caa3801d01ca38ca00ec005001a022c00180ed0033001400680e300050056002800d000638bc2e3932907ae3dfc91c80728027002400e8013001e0014006800308e600540028033004a04bc045800d004e1aa4009800f000a003400181cf088e0ba400f80191d45009e75282f11f550066002808b002a04bc00680030032007c7548ea7067200dca25401f800a022c00a812f001a007c019808f026628742db8fac804b004c0078005001a000c0e78019002a111c0288f7d08e63a6c259808f1efe19f4a9286a9028a034c7c08f83098a1adc4668055121e2c8200ec0090026003c002801d0d66027200ec0090026003c002800d00060e140048019000a003400a8013001e000c0e7844700663de47c98f991f2a53cc1748f97067201dc3e680928033001c009800f000a0034001801919c2290c06d4019800a004c007800d0b2a000a00ac0070026003c002800d002a15b4223867d0bed00560098175001d004e002800d0552000c02880ec8013009c0048013001e0064012800d002a01040218e3f08fa00d4926832f042600742a4814d02de018441193ad117204347dd401d808200940068043065e4934013801d025e004c00780191c7e00d423e814b1f761dec9848079010e1ef4088855d051a00fa021c025133a0106012800d001213740154015804a003400c8014804b01040128f708083001c001817d0026003c00486f700b90096003801300d61c5411680408033001c009800f001200640be800307d601c47b5401d801a00240214019801a01d403740138012004c0298013001a00ac009800d00320074755830d1c7e007c0138faf025e009405984470096044414192f70cfa095c0928fb7293200fa025c013001a00740088eaa803b004c006801c8033004c00680090031010e00c8fae804b00241f1401380120f8c0014009800e00b40be80291d32009471680330026002415d8003004e0f343538f732aa2003c035869302510026003817d004e3dac00481331ece16dc1588f748027001c0168013004e04bc7b38f710e2a0e3c03586b9008300247b54027800e405c0038f6d001a26747da402189ce02a41ef401d800a030a007c007001e01ec7ac800f003a008c7c7401d800e008400780671ed202247c3812f002e00740018027006638c41f8815e804f001c0078017003a019c7b480211f0e) (ReplayFast.packedGroup 1 0x1f200040018005000e002c0068111012a00ac00780091c8e00b4a6991e501323acc12e8fc30966008c01f83970496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43458 : (runProg 6 (evenMask 217) (s43458,get4 s43458 0) p43458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h77 h98 h116 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s43458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u112 (R u96 Z3309 96) 112),Z7652,(R u1 Z3 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4234,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1600 96),Z5376,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z6713,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z189,Z3524,Z189,Z189⟩,⟨(R u118 Z1139 118),Z4514,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u116 Z1850 116),Z5684,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2612 113),(R Z6882 u58 58),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z356,Z3758,Z356,Z356⟩,⟨Z1287,Z4740,Z1287,Z1287⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R u118 Z2870 118),(R Z7094 u18 18),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u75 Z600 75),Z4026,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1451 96),Z4960,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2234 75),Z6414,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3101,(R Z7520 u18 18),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3339,(R Z7685 u58 58),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1017,Z4298,Z1017,Z1017⟩,⟨(R u32 Z1637 32),Z5414,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2431 112),Z6741,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z262,Z3613,Z262,Z262⟩,⟨Z1184,Z4604,Z1184,Z1184⟩,⟨Z1899,Z5784,Z1899,Z1899⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6952 u18 18),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z395,Z3829,Z395,Z395⟩,⟨(R u74 Z1343 74),Z4776,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2071 112),Z6124,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2939 113),Z7116,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z695 u13 13),Z4068,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1499,Z5087,Z1499,Z1499⟩,⟨(R u112 Z2275 112),Z6460,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3143,(R Z7551 u18 18),Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,(R Z7731 u58 58),(R u65 Z117 65)⟩,⟨Z1042,Z4382,Z1042,Z1042⟩,⟨(R u96 Z1656 96),Z5550,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2469 48),Z6807,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3649,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1200,Z4654,Z1200,Z1200⟩,⟨(R u118 Z1970 118),Z5868,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6974,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R u74 Z503 74),Z3868,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u75 Z1389 75),Z4853,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2131 u73 73),Z6166,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3009,Z7151,Z3009,Z3009⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4126,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u32 Z1520 32),Z5172,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2328 77),Z6500,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3191,Z7580,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z165,Z3463,(R Z7816 u58 58),Z165⟩,⟨Z1103,Z4450,Z1103,Z1103⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5580,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2487 112),Z6832,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z326,Z3699,Z326,Z326⟩,⟨(R u96 Z1238 96),Z4706,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2013,Z5998,Z2013,Z2013⟩,⟨Z2831,Z7015,Z2831,Z2831⟩⟩,⟨⟨(R u75 Z557 75),Z3885,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1413,Z4904,Z1413,Z1413⟩,⟨Z2200,(R Z6371 u18 18),Z2200,Z2200⟩,⟨Z3047,(R (R Z7498 u18 18) u58 58),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4176,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1558 96),Z5289,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6600,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3252,Z7614,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z7658,(R u1 Z9 1)⟩,⟨Z971,Z4250,Z971,Z971⟩,⟨(R u96 Z1604 96),Z5391,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z6720,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z193,Z3555,Z193,Z193⟩,⟨Z1148,Z4530,Z1148,Z1148⟩,⟨(R u116 Z1864 116),Z5696,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2616 113),Z6890,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,Z3762,Z372,Z372⟩,⟨(R Z1306 u73 73),Z4750,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u48 Z2038 48),Z6088,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7099,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R u77 Z647 77),Z4038,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1458 96),Z5055,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6424,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,(R Z7535 u18 18),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3357,Z7701,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 Z1022 116),Z4314,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1644 96),Z5453,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6747,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z269,Z3617,Z269,Z269⟩,⟨Z1188,Z4618,Z1188,Z1188⟩,⟨(R Z1920 u69 69),Z5827,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6958 u18 18),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z403,Z3852,Z403,Z403⟩,⟨(R u74 Z1350 74),Z4795,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨Z2984,Z7121,Z2984,Z2984⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4080,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨Z1503,Z5114,Z1503,Z1503⟩,⟨(R u112 Z2285 112),Z6465,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,(R (R Z7564 u18 18) u58 58),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3403,(R Z7791 u58 58),(R u65 Z127 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4394,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5561,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2474 112),Z6814,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z300,Z3660,Z300,Z300⟩,⟨(R u32 Z1209 32),Z4670,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1984,Z5938,Z1984,Z1984⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6981,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3872,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u75 Z1396 75),Z4870,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2136,(R Z6352 u18 18),Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),Z7157,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z766 77),Z4142,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u32 Z1530 32),Z5191,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R Z6524 u58 58),Z2333,Z2333⟩,⟨Z3207,Z7586,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z177,Z3498,(R Z7831 u58 58),Z177⟩,⟨Z1124,Z4466,Z1124,Z1124⟩,⟨(R (R Z1788 u33 33) u51 51),Z5586,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2514 113),Z6848,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z335,Z3706,Z335,Z335⟩,⟨(R u96 Z1245 96),Z4716,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2017,Z6024,Z2017,Z2017⟩,⟨Z2835,(R Z7031 u58 58),Z2835,Z2835⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3978,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1420 32),Z4917,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2214 u11 11),(R Z6388 u18 18),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3051,(R Z7503 u18 18),Z3051,Z3051⟩⟩,⟨⟨Z920,Z4190,Z920,Z920⟩,⟨Z1570,Z5312,Z1570,Z1570⟩,⟨(R u48 Z2361 48),Z6624,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3258,Z7628,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R Z7664 u58 58),(R u65 Z22 65)⟩,⟨Z988,Z4266,Z988,Z988⟩,⟨(R u96 Z1608 96),Z5397,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R Z6728 u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u1 Z206 1),Z3561,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1162,Z4550,Z1162,Z1162⟩,⟨Z1875,Z5705,Z1875,Z1875⟩,⟨(R u116 Z2663 116),(R Z6898 u58 58),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z380,Z3821,Z380,Z380⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),Z4760,(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,⟨(R u48 Z2048 48),Z6100,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z7105,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4050,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1475,Z5065,Z1475,Z1475⟩,⟨(R u48 Z2253 48),(R Z6440 u58 58),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7539 u18 18),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R Z7709 u58 58),(R u1 Z89 1)⟩,⟨Z1027,Z4338,Z1027,Z1027⟩,⟨(R u96 Z1648 96),Z5526,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),(R Z6797 u18 18),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z285,Z3632,Z285,Z285⟩,⟨Z1192,Z4632,Z1192,Z1192⟩,⟨(R u34 Z1929 34),Z5848,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2724 113),Z6963,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R (R Z429 u10 10) u11 11) u13 13),Z3857,(R (R (R Z429 u10 10) u11 11) u13 13),(R (R (R Z429 u10 10) u11 11) u13 13)⟩,⟨Z1355,Z4815,Z1355,Z1355⟩,⟨(R (R Z2104 u33 33) u57 57),Z6144,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2993 u114 114),Z7138,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z715 74),Z4094,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1507,Z5134,Z1507,Z1507⟩,⟨Z2295,Z6478,Z2295,Z2295⟩,⟨Z3156,Z7569,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z141,Z3437,Z7799,Z141⟩,⟨Z1077,Z4410,Z1077,Z1077⟩,⟨(R u34 Z1725 34),Z5570,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2478 112),Z6820,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z310,Z3666,Z310,Z310⟩,⟨(R u32 Z1216 32),Z4682,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,(R Z5974 u18 18),Z1996,Z1996⟩,⟨Z2797,(R Z6989 u58 58),Z2797,Z2797⟩⟩,⟨⟨(R u75 Z543 75),Z3876,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u75 Z1400 75),Z4882,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2168,(R Z6357 u18 18),Z2168,Z2168⟩,⟨Z3031,(R Z7171 u58 58),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4154,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1534 32),Z5200,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2337 77),Z6572,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3226,Z7601,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z181,Z3505,Z181,Z181⟩,⟨(R u118 Z1128 118),Z4486,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1798,Z5652,Z1798,Z1798⟩,⟨(R u113 Z2518 113),Z6855,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z346,Z3718,Z346,Z346⟩,⟨Z1255,Z4726,Z1255,Z1255⟩,⟨Z2021,(R Z6046 u18 18),Z2021,Z2021⟩,⟨Z2839,(R Z7083 u18 18),Z2839,Z2839⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3994,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u32 Z1430 32),Z4924,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2225 75),(R Z6396 u18 18),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R Z7509 u18 18) u58 58),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨(R Z931 u114 114),Z4206,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u32 Z1576 32),Z5338,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z6648,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3262,Z7632,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z3331,Z7671,(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨(R Z1010 u18 18),Z4282,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u32 Z1629 32),Z5404,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),Z6736,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z249,Z3575,Z249,Z249⟩,⟨Z1177,Z4574,Z1177,Z1177⟩,⟨(R Z1893 u33 33),Z5741,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6947 u18 18),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z386,Z3825,Z386,Z386⟩,⟨(R u74 Z1339 74),Z4768,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2064 112),Z6118,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),Z7110,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4058,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R Z1489 u13 13),Z5076,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2261 48),Z6450,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3135,(R Z7545 u18 18),Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3384,(R Z7715 u58 58),(R u1 Z101 1)⟩,⟨(R u116 Z1031 116),Z4366,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u96 Z1652 96),Z5538,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R (R Z6803 u18 18) u58 58),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z289,Z3642,Z289,Z289⟩,⟨Z1196,Z4644,Z1196,Z1196⟩,⟨Z1954,Z5856,Z1954,Z1954⟩,⟨(R u118 Z2774 118),Z6969,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z499 74),Z3862,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1375,Z4824,Z1375,Z1375⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6158 u58 58),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z2998 u114 114),Z7144,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4110,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u77 Z1511 77),Z5151,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R Z2318 u13 13),Z6485,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3182 u54 54),(R Z7575 u58 58),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z161,Z3455,(R Z7812 u58 58),Z161⟩,⟨(R Z1093 u69 69),Z4434,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5575,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2482 112),(R Z6826 u58 58),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z321,Z3672,Z321,Z321⟩,⟨(R u96 Z1229 96),Z4694,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2006,Z5981,Z2006,Z2006⟩,⟨Z2821,(R Z7006 u58 58),Z2821,Z2821⟩⟩,⟨⟨(R u75 Z547 75),Z3881,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1404,Z4899,Z1404,Z1404⟩,⟨(R u74 Z2181 74),(R Z6366 u18 18),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3042,(R Z7492 u18 18),Z3042,Z3042⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4166,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1548 96),Z5206,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u77 Z2341 77),Z6586,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3236,Z7608,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z185,Z3515,Z185,Z185⟩,⟨Z1133,Z4502,Z1133,Z1133⟩,⟨Z1817,Z5680,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6862,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3735,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1279 u17 17) u57 57),Z4734,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2025,Z6053,Z2025,Z2025⟩,⟨(R Z2865 u52 52),(R Z7088 u18 18),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4010,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1444 96),Z4935,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2230 75),Z6402,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u116 Z3087 116),(R Z7514 u18 18),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z936,Z4218,Z936,Z936⟩,⟨(R u32 Z1580 32),Z5359,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z6700,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7639,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u112 (R u96 Z3310 96) 112),Z7653,(R u1 Z4 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4238,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1601 96),Z5378,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z6717 u18 18),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z190,Z3525,Z190,Z190⟩,⟨(R u118 Z1140 118),Z4518,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u116 Z1852 116),Z5685,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2613 113),(R Z6887 u18 18),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,Z3759,Z357,Z357⟩,⟨(R Z1301 u73 73),Z4743,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R u116 Z2872 116),Z7095,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u75 Z601 75),Z4028,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1452 96),Z4971,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2235 75),Z6416,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3105,(R Z7521 u18 18),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R Z7686 u58 58),(R u65 Z62 65)⟩,⟨Z1018,Z4302,Z1018,Z1018⟩,⟨(R u32 Z1639 32),Z5416,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2432 112),Z6744,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z263,Z3614,Z263,Z263⟩,⟨Z1185,Z4606,Z1185,Z1185⟩,⟨Z1905,Z5785,Z1905,Z1905⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6955 u18 18),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z398,Z3830,Z398,Z398⟩,⟨(R u74 Z1347 74),Z4778,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2073 112),Z6126,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2942,Z7117,Z2942,Z2942⟩⟩,⟨⟨(R Z697 u10 10),Z4070,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u77 Z1500 77),Z5107,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2279 112),Z6461,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3146,(R (R Z7561 u18 18) u58 58),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R Z7773 u58 58),(R u65 Z118 65)⟩,⟨Z1044,Z4386,Z1044,Z1044⟩,⟨(R u96 Z1657 96),Z5558,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),Z6809,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3651,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1201,Z4658,Z1201,Z1201⟩,⟨(R Z1972 u98 98),Z5870,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6975,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3869,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1390,Z4859,Z1390,Z1390⟩,⟨(R Z2133 u73 73),Z6168,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3018,Z7154,Z3018,Z3018⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4130,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u32 Z1521 32),Z5177,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u77 Z2330 77),Z6502,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u118 Z3193 118),Z7581,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z172,Z3464,Z7817,Z172⟩,⟨(R (R Z1117 u18 18) u54 54),Z4454,(R (R Z1117 u18 18) u54 54),(R (R Z1117 u18 18) u54 54)⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6835,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,Z3701,Z331,Z331⟩,⟨(R u96 Z1241 96),Z4708,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,Z6002,Z2014,Z2014⟩,⟨Z2832,Z7018,Z2832,Z2832⟩⟩,⟨⟨(R u75 Z558 75),Z3886,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1414 32),Z4905,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,(R Z6372 u18 18),Z2203,Z2203⟩,⟨Z3048,(R Z7499 u18 18),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4178,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1559 96),Z5291,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6602,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3253,(R Z7615 u58 58),Z3253,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,Z7659,(R u1 Z12 1)⟩,⟨Z983,Z4254,Z983,Z983⟩,⟨(R u96 Z1605 96),Z5393,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),Z6722,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u1 Z195 1),Z3557,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1151,Z4534,Z1151,Z1151⟩,⟨(R Z1866 u98 98),Z5702,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2617 113),Z6892,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z377,Z3763,Z377,Z377⟩,⟨Z1307,Z4751,Z1307,Z1307⟩,⟨(R u48 Z2039 48),(R Z6092 u58 58),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2882 118),Z7100,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u77 Z648 77),Z4042,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1466,Z5056,Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z6433,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,(R (R Z7536 u18 18) u58 58),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R Z7702 u58 58),(R u65 Z67 65)⟩,⟨Z1023,Z4318,Z1023,Z1023⟩,⟨(R u96 Z1645 96),Z5520,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z6793 u18 18),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z270,Z3618,Z270,Z270⟩,⟨Z1189,Z4626,Z1189,Z1189⟩,⟨(R Z1922 u69 69),Z5833,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2718 113),Z6959,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,⟨Z1351,Z4799,Z1351,Z1351⟩,⟨Z2084,Z6138,Z2084,Z2084⟩,⟨Z2985,Z7124,Z2985,Z2985⟩⟩,⟨⟨(R u77 Z705 77),Z4082,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u77 Z1504 77),Z5128,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2286 112),Z6466,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,(R (R Z7565 u18 18) u58 58),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3432,Z7792,(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4398,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5563,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),(R Z6815 u58 58),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z303,Z3661,Z303,Z303⟩,⟨(R u32 Z1210 32),Z4676,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z5954,Z1989,Z1989⟩,⟨Z2787,Z6983,Z2787,Z2787⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3873,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1397,Z4877,Z1397,Z1397⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z6353 u18 18),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7167 u58 58),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z768 75),Z4146,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1531 32),Z5192,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2334 77),Z6528,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3211,Z7587,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z178,Z3500,(R Z7849 u58 58),Z178⟩,⟨(R u118 Z1125 118),Z4474,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5597,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2515 113),Z6849,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z336,Z3708,Z336,Z336⟩,⟨(R u96 Z1247 96),Z4718,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,Z6028,Z2018,Z2018⟩,⟨Z2836,Z7032,Z2836,Z2836⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3982,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1424 32),Z4920,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,(R (R Z6389 u18 18) u58 58),Z2217,Z2217⟩,⟨Z3052,(R Z7504 u18 18),Z3052,Z3052⟩⟩,⟨⟨Z921,Z4194,Z921,Z921⟩,⟨Z1572,Z5328,Z1572,Z1572⟩,⟨(R u48 Z2362 48),Z6628,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3259,Z7629,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7665,(R u65 Z23 65)⟩,⟨Z989,Z4270,Z989,Z989⟩,⟨Z1624,Z5399,Z1624,Z1624⟩,⟨(R u48 Z2408 48),Z6730,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u1 Z207 1),Z3564,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1164,Z4558,Z1164,Z1164⟩,⟨Z1880,Z5706,Z1880,Z1880⟩,⟨(R u116 Z2671 116),Z6899,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z382,Z3822,Z382,Z382⟩,⟨Z1335,Z4762,Z1335,Z1335⟩,⟨(R u48 Z2050 48),(R Z6114 u18 18),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z7106,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4052,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1477,Z5067,Z1477,Z1477⟩,⟨(R u48 Z2254 48),Z6444,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7542 u18 18),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,Z7710,(R u1 Z91 1)⟩,⟨(R u116 Z1028 116),Z4346,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1649 96),Z5529,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R Z6798 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z286,Z3633,Z286,Z286⟩,⟨Z1193,Z4634,Z1193,Z1193⟩,⟨(R u34 Z1931 34),Z5849,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2725 113),Z6964,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u74 Z496 74),Z3859,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1360,Z4817,Z1360,Z1360⟩,⟨(R Z2105 u33 33),Z6153,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2994 u114 114),Z7141,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z716 74),Z4098,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u77 Z1508 77),Z5137,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2303,Z6480,Z2303,Z2303⟩,⟨Z3157,Z7570,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z158,Z3451,(R Z7800 u58 58),Z158⟩,⟨(R Z1089 u69 69),Z4414,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5571,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2479 112),Z6821,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z314,Z3668,Z314,Z314⟩,⟨(R u32 Z1218 32),Z4686,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2001,(R Z5976 u18 18),Z2001,Z2001⟩,⟨Z2807,Z6990,Z2807,Z2807⟩⟩,⟨⟨(R u75 Z544 75),Z3877,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1401,Z4892,Z1401,Z1401⟩,⟨(R u74 Z2169 74),(R Z6358 u18 18),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3032,Z7172,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4158,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1535 32),Z5201,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,Z6574,Z2338,Z2338⟩,⟨Z3233,(R Z7602 u58 58),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z182,Z3506,Z182,Z182⟩,⟨Z1129,Z4490,Z1129,Z1129⟩,⟨Z1810,Z5662,Z1810,Z1810⟩,⟨(R u113 Z2519 113),Z6856,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3719,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1266,Z4730,Z1266,Z1266⟩,⟨Z2022,(R Z6048 u18 18),Z2022,Z2022⟩,⟨Z2840,(R Z7084 u18 18),Z2840,Z2840⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3998,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1431 32),Z4926,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z6398 u18 18),Z2226,Z2226⟩,⟨(R u116 Z3080 116),(R Z7510 u18 18),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z932 u114 114),Z4210,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u32 Z1577 32),Z5339,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),Z6652,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,Z7634,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3333,Z7672,Z35⟩,⟨(R Z1014 u52 52),Z4286,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u32 Z1630 32),Z5406,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2428 112),Z6737,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z251,Z3591,Z251,Z251⟩,⟨Z1178,Z4582,Z1178,Z1178⟩,⟨(R (R Z1894 u33 33) u53 53),Z5742,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6948 u18 18),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z389,Z3826,Z389,Z389⟩,⟨Z1340,Z4769,Z1340,Z1340⟩,⟨(R u112 Z2065 112),Z6120,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2934 113),Z7111,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,Z4062,Z671,Z671⟩,⟨(R Z1490 u13 13),Z5080,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2269 112),Z6452,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3138,(R Z7548 u18 18),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R Z7727 u58 58),(R u1 Z104 1)⟩,⟨(R u116 Z1034 116),Z4370,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2464 48),(R Z6804 u18 18),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z292,Z3644,Z292,Z292⟩,⟨Z1197,Z4646,Z1197,Z1197⟩,⟨(R u118 Z1958 118),Z5858,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2775 118),Z6970,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z500 74),Z3863,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1381 u11 11),Z4825,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2110,(R Z6160 u58 58),Z2110,Z2110⟩,⟨Z2999,Z7148,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u13 13),Z4114,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u77 Z1512 77),Z5156,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R Z2319 u13 13),Z6488,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R (R Z3184 u54 54) u58 58),Z7576,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨Z162,Z3456,Z7813,Z162⟩,⟨(R Z1094 u69 69),Z4438,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u34 Z1730 34),Z5576,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2483 112),Z6827,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z322,Z3675,Z322,Z322⟩,⟨(R u96 Z1232 96),Z4696,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,Z5982,Z2007,Z2007⟩,⟨Z2822,Z7007,Z2822,Z2822⟩⟩,⟨⟨(R u75 Z548 75),Z3882,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u75 Z1405 75),Z4900,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2183 u98 98),(R Z6368 u18 18),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3044,(R Z7493 u18 18),Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4168,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1549 96),Z5229,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,⟨Z3248,(R Z7609 u58 58),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z186,Z3519,Z186,Z186⟩,⟨(R u118 Z1134 118),Z4506,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1818,Z5681,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6866 u58 58),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3737,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1280 u17 17) u57 57),Z4735,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2026,Z6054,Z2026,Z2026⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7091 u18 18),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4014,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1445 96),Z4936,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2231 75),Z6404,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u116 Z3092 116),(R Z7515 u18 18),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z941,Z4222,Z941,Z941⟩,⟨(R u32 Z1581 32),Z5361,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z6704 u58 58),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7640 u58 58),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7656,(R u1 Z5 1)⟩,⟨Z967,Z4242,Z967,Z967⟩,⟨(R u96 Z1602 96),Z5380,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2399,Z6718,Z2399,Z2399⟩⟩,⟨⟨Z191,Z3528,Z191,Z191⟩,⟨(R u118 Z1141 118),Z4522,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u116 Z1854 116),Z5686,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2614 113),Z6888,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,Z3760,Z359,Z359⟩,⟨(R Z1304 u73 73),Z4746,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2032 48),Z6076,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z2873 116),Z7096,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u74 Z605 74),Z4030,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1456 96),Z5001,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,Z6418,Z2236,Z2236⟩,⟨Z3108,(R Z7531 u18 18),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3352,Z7697,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 Z1019 116),Z4306,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u32 Z1642 32),Z5417,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R Z6745 u58 58),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z267,Z3615,Z267,Z267⟩,⟨Z1186,Z4610,Z1186,Z1186⟩,⟨Z1911,Z5824,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z6956 u18 18) u58 58),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z400,Z3831,Z400,Z400⟩,⟨Z1348,Z4789,Z1348,Z1348⟩,⟨(R u112 Z2074 112),Z6128,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2973,Z7119,Z2973,Z2973⟩⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z4074,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨Z1501,Z5108,Z1501,Z1501⟩,⟨(R u112 Z2280 112),Z6462,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,(R Z7562 u18 18),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3397,Z7774,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1056,Z4390,Z1056,Z1056⟩,⟨(R u96 Z1658 96),Z5559,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z6810,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3654,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1203 32),Z4662,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6979 u58 58),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u74 Z505 74),Z3870,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u75 Z1394 75),Z4866,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2134 u73 73),(R Z6349 u18 18),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7155 u58 58),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z764 77),Z4134,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1522 32),Z5179,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2331 77),Z6506,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u118 Z3201 118),Z7584,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z173,Z3465,(R Z7827 u58 58),Z173⟩,⟨(R (R Z1121 u18 18) u54 54),Z4458,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1770,Z5583,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6836 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z333,Z3703,Z333,Z333⟩,⟨(R u96 Z1242 96),Z4710,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2015,Z6016,Z2015,Z2015⟩,⟨Z2833,(R Z7019 u58 58),Z2833,Z2833⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3974,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1418 32),Z4906,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2211 u11 11),(R Z6374 u18 18),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3049,(R Z7500 u18 18),Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4182,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1560 96),Z5308,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),Z6614,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3254,Z7617,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3322,Z7660,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z985,Z4258,Z985,Z985⟩,⟨(R u96 Z1606 96),Z5395,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),Z6723,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u1 Z200 1),Z3559,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,Z4538,Z1160,Z1160⟩,⟨Z1871,Z5703,Z1871,Z1871⟩,⟨(R u116 Z2661 116),Z6893,(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z378,Z3764,Z378,Z378⟩,⟨(R (R Z1328 u10 10) u18 18),Z4754,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u48 Z2044 48),Z6094,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z2885 116),Z7103,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u77 Z654 77),Z4044,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1471,Z5057,Z1471,Z1471⟩,⟨(R u48 Z2248 48),Z6434,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7537 u18 18),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3372,Z7705,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1024 116),Z4322,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1646 96),Z5524,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z6794 u18 18),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z272,Z3619,Z272,Z272⟩,⟨Z1190,Z4628,Z1190,Z1190⟩,⟨(R Z1923 u69 69),Z5836,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2719 113),Z6960,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z405,Z3855,Z405,Z405⟩,⟨(R u74 Z1352 74),Z4805,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2090,Z6140,Z2090,Z2090⟩,⟨Z2988,(R Z7125 u58 58),Z2988,Z2988⟩⟩,⟨⟨(R u77 Z706 77),Z4086,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1505,Z5130,Z1505,Z1505⟩,⟨(R u112 Z2287 112),Z6468,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3153,(R Z7566 u18 18),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3433,(R Z7794 u58 58),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4402,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u34 Z1723 34),Z5564,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2476 112),Z6817,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z308,Z3663,Z308,Z308⟩,⟨(R u32 Z1212 32),Z4678,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1990,Z5956,Z1990,Z1990⟩,⟨Z2795,Z6984,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3874,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u75 Z1398 75),Z4880,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2165,(R Z6354 u18 18),Z2165,Z2165⟩,⟨Z3026,Z7168,Z3026,Z3026⟩⟩,⟨⟨Z770,Z4150,Z770,Z770⟩,⟨(R u32 Z1532 32),Z5194,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,Z6532,Z2335,Z2335⟩,⟨Z3222,Z7597,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z179,Z3501,(R Z7852 u58 58),Z179⟩,⟨Z1126,Z4478,Z1126,Z1126⟩,⟨(R (R Z1791 u33 33) u51 51),Z5649,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2516 113),Z6852,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z344,Z3710,Z344,Z344⟩,⟨Z1250,Z4720,Z1250,Z1250⟩,⟨Z2019,Z6030,Z2019,Z2019⟩,⟨Z2837,(R Z7035 u58 58),Z2837,Z2837⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3986,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1425 32),Z4921,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2219 75),(R (R Z6391 u18 18) u58 58),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3075 u58 58),(R Z7505 u18 18),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z923,Z4198,Z923,Z923⟩,⟨(R u32 Z1573 32),Z5330,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),Z6640,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3260,(R Z7630 u58 58),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,Z7669,(R u65 Z26 65)⟩,⟨Z995,Z4274,Z995,Z995⟩,⟨(R u32 Z1627 32),Z5401,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),(R Z6734 u18 18),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u1 Z213 1),Z3566,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,Z4566,Z1167,Z1167⟩,⟨Z1886,Z5707,Z1886,Z1886⟩,⟨(R u116 Z2672 116),Z6900,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z383,Z3823,Z383,Z383⟩,⟨(R u74 Z1336 74),Z4764,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2058 112),(R Z6115 u18 18),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2928 113),Z7107,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4054,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1481,Z5069,Z1481,Z1481⟩,⟨(R u48 Z2259 48),Z6448,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3132,(R (R Z7543 u18 18) u58 58),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,Z7711,(R u1 Z92 1)⟩,⟨Z1029,Z4354,Z1029,Z1029⟩,⟨(R u96 Z1650 96),Z5531,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),(R Z6799 u18 18),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z287,Z3639,Z287,Z287⟩,⟨Z1194,Z4638,Z1194,Z1194⟩,⟨(R Z1948 u54 54),Z5852,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2726 113),Z6967,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3860,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1362,Z4818,Z1362,Z1362⟩,⟨(R (R Z2107 u33 33) u57 57),Z6154,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R Z7142 u58 58),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z724,Z4102,Z724,Z724⟩,⟨(R u77 Z1509 77),Z5142,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2309,(R Z6481 u58 58),Z2309,Z2309⟩,⟨Z3158,Z7571,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z159,Z3452,Z7801,Z159⟩,⟨Z1090,Z4418,Z1090,Z1090⟩,⟨(R u34 Z1727 34),Z5573,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u112 Z2480 112),Z6822,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z316,Z3670,Z316,Z316⟩,⟨(R u32 Z1219 32),Z4688,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2002,Z5978,Z2002,Z2002⟩,⟨(R (R Z2810 u51 51) u53 53),Z6991,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z545 75),Z3878,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u75 Z1402 75),Z4893,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u74 Z2172 74),(R Z6359 u18 18),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3035,(R Z7489 u18 18),Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4160,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1546 96),Z5202,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2339 77),Z6576,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3234,Z7604,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z183,Z3509,Z183,Z183⟩,⟨(R u118 Z1130 118),Z4494,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨(R u113 Z2520 113),Z6859,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3721,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1276 u17 17) u57 57),Z4732,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2023,Z6050,Z2023,Z2023⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z7086 u18 18),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R Z590 u11 11),Z4002,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1432 32),Z4933,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2228 75),(R Z6400 u18 18),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3082,(R Z7511 u18 18),Z3082,Z3082⟩⟩,⟨⟨(R Z933 u114 114),Z4212,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u32 Z1578 32),Z5353,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z6692 u58 58),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7635,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3335,(R Z7682 u58 58),(R u1 Z36 1)⟩,⟨(R (R Z1015 u18 18) u52 52),Z4290,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u32 Z1634 32),Z5407,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2429 112),Z6739,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z256,Z3594,Z256,Z256⟩,⟨Z1180,Z4584,Z1180,Z1180⟩,⟨(R (R Z1896 u33 33) u53 53),Z5752,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6950 u18 18),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z391,Z3827,Z391,Z391⟩,⟨(R u74 Z1341 74),Z4770,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2067 112),Z6121,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),Z7114,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4064,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨Z1497,Z5081,Z1497,Z1497⟩,⟨(R u112 Z2273 112),Z6457,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3139,(R (R Z7549 u18 18) u58 58),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,Z7728,(R u65 Z115 65)⟩,⟨(R u116 Z1035 116),Z4374,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),(R Z6805 u18 18),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z293,Z3645,Z293,Z293⟩,⟨Z1198,Z4648,Z1198,Z1198⟩,⟨(R u118 Z1960 118),Z5859,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2776 118),Z6971,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3866,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1385 u11 11),Z4847,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2115,Z6162,Z2115,Z2115⟩,⟨Z3005,(R Z7149 u58 58),Z3005,Z3005⟩⟩,⟨⟨(R Z749 u11 11),Z4122,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1514,Z5166,Z1514,Z1514⟩,⟨Z2326,Z6492,Z2326,Z2326⟩,⟨(R u118 Z3189 118),Z7577,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z163,Z3460,Z7814,Z163⟩,⟨Z1095,Z4442,Z1095,Z1095⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5577,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2484 112),Z6828,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z323,Z3680,Z323,Z323⟩,⟨(R u96 Z1235 96),Z4698,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2009,Z5984,Z2009,Z2009⟩,⟨Z2827,Z7009,Z2827,Z2827⟩⟩,⟨⟨(R u75 Z555 75),Z3883,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u75 Z1406 75),Z4902,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2189,(R Z6369 u18 18),Z2189,Z2189⟩,⟨Z3045,(R Z7494 u18 18),Z3045,Z3045⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4170,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1556 96),Z5251,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R Z6592 u58 58),Z2348,Z2348⟩,⟨Z3249,Z7610,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z187,Z3521,Z187,Z187⟩,⟨(R u118 Z1137 118),Z4510,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u34 Z1822 34),Z5682,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6878 u58 58),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z353,Z3741,Z353,Z353⟩,⟨Z1281,Z4736,Z1281,Z1281⟩,⟨Z2027,Z6058,Z2027,Z2027⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7092 u18 18) u58 58),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4018,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1446 96),Z4948,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,Z6406,Z2232,Z2232⟩,⟨(R u116 Z3093 116),(R Z7518 u18 18),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4226,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1582 32),Z5362,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R Z6708 u58 58),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7641,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R Z7657 u58 58),(R u1 Z8 1)⟩,⟨Z968,Z4246,Z968,Z968⟩,⟨(R u96 Z1603 96),Z5390,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,Z6719,Z2401,Z2401⟩⟩,⟨⟨Z192,Z3530,Z192,Z192⟩,⟨Z1142,Z4526,Z1142,Z1142⟩,⟨(R u116 Z1863 116),Z5692,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2615 113),Z6889,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,Z3761,Z360,Z360⟩,⟨(R Z1305 u73 73),Z4749,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u48 Z2035 48),Z6086,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7098,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R u74 Z606 74),Z4034,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1457 96),Z5053,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨Z3109,(R Z7532 u18 18),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7698,(R u65 Z64 65)⟩,⟨Z1021,Z4310,Z1021,Z1021⟩,⟨(R u96 Z1643 96),Z5425,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6746,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z268,Z3616,Z268,Z268⟩,⟨Z1187,Z4614,Z1187,Z1187⟩,⟨(R Z1919 u69 69),Z5825,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6957 u18 18),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z401,Z3832,Z401,Z401⟩,⟨(R u74 Z1349 74),Z4791,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2076 112),Z6134,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2979,Z7120,Z2979,Z2979⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4078,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u77 Z1502 77),Z5109,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2281 112),Z6464,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3150,(R Z7563 u18 18),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R Z7779 u58 58),(R u65 Z126 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4392,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5560,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2473 112),Z6811,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3658,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1206 32),Z4666,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1980,Z5872,Z1980,Z1980⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6980,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3871,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1395,Z4868,Z1395,Z1395⟩,⟨(R Z2135 u73 73),(R Z6350 u18 18),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7156,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4138,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1523 32),Z5189,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6520,Z2332,Z2332⟩,⟨(R u118 Z3202 118),(R Z7585 u58 58),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z174,Z3467,(R Z7830 u58 58),Z174⟩,⟨Z1122,Z4462,Z1122,Z1122⟩,⟨(R (R Z1786 u33 33) u51 51),Z5585,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2513 113),Z6838,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z334,Z3704,Z334,Z334⟩,⟨(R u96 Z1244 96),Z4714,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,(R Z6020 u58 58),Z2016,Z2016⟩,⟨Z2834,Z7020,Z2834,Z2834⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3976,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1419 32),Z4911,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u11 11),(R Z6386 u18 18),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3050,(R Z7501 u18 18),Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4186,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1561 96),Z5309,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),Z6616,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3255,(R Z7627 u58 58),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,Z7663,(R u65 Z19 65)⟩,⟨Z986,Z4262,Z986,Z986⟩,⟨(R u96 Z1607 96),Z5396,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z6724,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3560,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1161,Z4542,Z1161,Z1161⟩,⟨Z1873,Z5704,Z1873,Z1873⟩,⟨(R u116 Z2662 116),Z6894,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z379,Z3820,Z379,Z379⟩,⟨(R (R Z1330 u10 10) u58 58),Z4758,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u48 Z2047 48),Z6096,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),(R Z7104 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u77 Z660 77),Z4046,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1473,Z5058,Z1473,Z1473⟩,⟨(R u48 Z2249 48),Z6436,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7538 u18 18),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z88,Z3373,Z7708,Z88⟩,⟨(R u116 Z1025 116),Z4334,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1647 96),Z5525,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2453,(R Z6795 u18 18),Z2453,Z2453⟩⟩,⟨⟨Z284,Z3620,Z284,Z284⟩,⟨Z1191,Z4630,Z1191,Z1191⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6962,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3856,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u74 Z1353 74),Z4807,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2096,Z6142,Z2096,Z2096⟩,⟨Z2991,Z7126,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z714 74),Z4090,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u77 Z1506 77),Z5131,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2292,Z6477,Z2292,Z2292⟩,⟨Z3155,Z7567,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,(R Z7795 u58 58),(R u65 Z130 65)⟩,⟨Z1070,Z4406,Z1070,Z1070⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5565,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2477 112),Z6818,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z309,Z3665,Z309,Z309⟩,⟨(R u32 Z1215 32),Z4680,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z5958,Z1993,Z1993⟩,⟨Z2796,Z6985,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3875,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1399,Z4881,Z1399,Z1399⟩,⟨(R u74 Z2166 74),(R Z6356 u18 18),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3028,(R Z7170 u58 58),Z3028,Z3028⟩⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,⟨(R u32 Z1533 32),Z5198,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2336 77),Z6570,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3225,Z7598,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z180,Z3503,Z180,Z180⟩,⟨Z1127,Z4482,Z1127,Z1127⟩,⟨Z1796,Z5651,Z1796,Z1796⟩,⟨(R u113 Z2517 113),(R Z6853 u58 58),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z345,Z3716,Z345,Z345⟩,⟨Z1254,Z4722,Z1254,Z1254⟩,⟨Z2020,Z6032,Z2020,Z2020⟩,⟨Z2838,(R Z7082 u18 18),Z2838,Z2838⟩⟩,⟨⟨Z565,Z3990,Z565,Z565⟩,⟨(R u32 Z1426 32),Z4922,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2224 75),(R (R Z6392 u18 18) u58 58),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3077 u52 52),(R Z7508 u18 18),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z926,Z4202,Z926,Z926⟩,⟨(R u32 Z1575 32),Z5333,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z6642 u58 58),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3261,(R Z7631 u58 58),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R Z7670 u58 58),(R u65 Z27 65)⟩,⟨Z997,Z4278,Z997,Z997⟩,⟨(R u32 Z1628 32),Z5402,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z6735,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z247,Z3572,Z247,Z247⟩,⟨Z1175,Z4568,Z1175,Z1175⟩,⟨(R (R Z1892 u33 33) u53 53),Z5738,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R Z6946 u18 18),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z385,Z3824,Z385,Z385⟩,⟨Z1337,Z4767,Z1337,Z1337⟩,⟨(R u112 Z2061 112),(R Z6116 u18 18),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),Z7109,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4056,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1484,Z5072,Z1484,Z1484⟩,⟨(R u48 Z2260 48),Z6449,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3134,(R Z7544 u18 18),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,Z7714,(R u1 Z100 1)⟩,⟨(R u116 Z1030 116),Z4358,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1651 96),Z5534,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2460 48),(R Z6802 u18 18),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z288,Z3641,Z288,Z288⟩,⟨Z1195,Z4642,Z1195,Z1195⟩,⟨(R u118 Z1953 118),Z5855,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2770 118),(R Z6968 u58 58),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3861,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1371,Z4820,Z1371,Z1371⟩,⟨(R (R Z2108 u33 33) u57 57),Z6156,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z7143,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4106,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1510,Z5148,Z1510,Z1510⟩,⟨Z2312,(R Z6484 u58 58),Z2312,Z2312⟩,⟨(R (R Z3179 u54 54) u58 58),Z7574,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨Z160,Z3454,Z7802,Z160⟩,⟨(R Z1091 u69 69),Z4430,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5574,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2481 112),Z6825,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z320,Z3671,Z320,Z320⟩,⟨(R u32 Z1221 32),Z4690,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2004,Z5980,Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),Z7001,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z546 75),Z3880,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u75 Z1403 75),Z4897,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u74 Z2178 74),(R Z6360 u18 18),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3038,(R Z7490 u18 18),Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4162,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1547 96),Z5204,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2340 77),Z6585,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3235,Z7605,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z184,Z3510,Z184,Z184⟩,⟨(R u118 Z1131 118),Z4498,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1815,Z5679,Z1815,Z1815⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z6860 u58 58),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩⟩,⟨⟨(R Z349 u69 69),Z3733,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1278 u17 17) u57 57),Z4733,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2024,Z6052,Z2024,Z2024⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z7087 u18 18),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨(R Z591 u10 10),Z4006,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1440 96),Z4934,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,Z6401,Z2229,Z2229⟩,⟨(R u116 Z3086 116),(R Z7513 u18 18),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z934 u114 114),Z4214,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u32 Z1579 32),Z5356,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),Z6696,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7636,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3337,Z7683,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1016,Z4294,Z1016,Z1016⟩,⟨(R u32 Z1636 32),Z5413,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),Z6740,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z261,Z3595,Z261,Z261⟩,⟨Z1181,Z4586,Z1181,Z1181⟩,⟨(R (R Z1897 u33 33) u53 53),Z5766,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6951 u18 18),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z392,Z3828,Z392,Z392⟩,⟨Z1342,Z4775,Z1342,Z1342⟩,⟨(R u112 Z2070 112),Z6122,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2937 113),(R Z7115 u58 58),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4066,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u77 Z1498 77),Z5086,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2274 112),Z6458,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R Z7550 u18 18),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3390,Z7729,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1036,Z4378,Z1036,Z1036⟩,⟨(R u96 Z1655 96),Z5549,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2467 48),Z6806,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3647,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1199,Z4650,Z1199,Z1199⟩,⟨(R u118 Z1966 118),Z5862,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2780 118),Z6973,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z502 74),Z3867,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1388,Z4848,Z1388,Z1388⟩,⟨Z2121,Z6164,Z2121,Z2121⟩,⟨Z3006,Z7150,Z3006,Z3006⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4124,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨Z1519,Z5168,Z1519,Z1519⟩,⟨Z2327,Z6498,Z2327,Z2327⟩,⟨Z3190,Z7579,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z164,Z3462,(R Z7815 u58 58),Z164⟩,⟨Z1098,Z4446,Z1098,Z1098⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5579,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2485 112),Z6830,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z325,Z3684,Z325,Z325⟩,⟨(R u96 Z1236 96),Z4702,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z5986,Z2010,Z2010⟩,⟨Z2829,(R Z7013 u58 58),Z2829,Z2829⟩⟩,⟨⟨(R u75 Z556 75),Z3884,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨Z1408,Z4903,Z1408,Z1408⟩,⟨Z2191,(R Z6370 u18 18),Z2191,Z2191⟩,⟨Z3046,(R Z7497 u18 18),Z3046,Z3046⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4174,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1557 96),Z5257,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6596,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3250,Z7611,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z188,Z3522,Z188,Z188⟩,⟨Z1138,Z4512,Z1138,Z1138⟩,⟨(R Z1843 u52 52),Z5683,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6880,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨Z1284,Z4737,Z1284,Z1284⟩,⟨Z2028,Z6066,Z2028,Z2028⟩,⟨(R u118 Z2869 118),(R Z7093 u18 18),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u75 Z599 75),Z4022,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1450 96),Z4950,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2233 75),Z6408,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u116 Z3098 116),(R (R Z7519 u18 18) u58 58),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4230,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1599 96),Z5374,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z6712,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7642,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43458 ok43458)
