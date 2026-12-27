import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s35323 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3227987) (lf 1171593) (lf 1171593)) (node (lf 1417261) (lf 9298140897932261146678) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 6567734519353361776648) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369576617) (lf 7748524306153106620438) (lf 15369576617) (lf 15369576617))) (node (node (lf 113810124972175) (lf 7526974222785304559632) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412501) (lf 882794046778015752) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 7305604284502109274124) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768852) (lf 7453286336677250744356) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1253401) (lf 6715326497336932417564) (lf 1253401) (lf 1253401)) (node (lf 12685107379) (lf 801729254424723478) (lf 12685107379) (lf 12685107379)) (node (lf 8120901719) (lf 6051225688587089690638) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 9224317890641246437426) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550765582) (lf 7896134291938117009438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 1157559256599134258) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 7305604288900155785236) (lf 16980353237) (lf 16980353237)) (lf 3375389))) (node (node (node (lf 1188989886728896521) (lf 3490145) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 130304007577741) (lf 9372062984415078187066) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 7305712368694143107080) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639378441600868428) (lf 7453223280784909303834) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907356971112272592904) (lf 8043618164838932889616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9002857885867424759972) (lf 1157516373094875148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 7453232280287582666764) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 9002920925262728740900) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269787) (lf 7822230220953321111580) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 1157522971104264218) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 8707601871202370748430) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513899808129212) (lf 8707773038774536716358) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319069) (lf 9371864816135868874792) (lf 1319069) (lf 1319069)) (node (lf 178125984563269) (lf 1157554859894734918) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587355) (lf 9002758786880050085908) (lf 17114587355) (lf 17114587355)) (lf 3457321))) (node (node (node (lf 614415) (lf 3178869) (lf 614415) (lf 614415)) (node (lf 11745419407) (lf 9372081008709192351820) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 9002920909869565952008) (lf 14027448519) (lf 14027448519)) (node (lf 16174932143) (lf 7748434236359582302234) (lf 16174932143) (lf 16174932143))) (node (node (lf 46732801155093) (lf 6862891440528599253016) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639127) (lf 725164211931660302) (lf 12416639127) (lf 12416639127)) (node (lf 134704738771141) (lf 7453376395475658784780) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 9224254833649393369126) (lf 2039929) (lf 2039929))) (node (node (lf 119857371906203) (lf 9371864809538799108124) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091037) (lf 882795697723179044) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 9002812826777043746830) (lf 138003542139083) (lf 138003542139083)) (lf 2105599)) (node (node (lf 125356406571173) (lf 8043618181331607306286) (lf 125356406571173) (lf 125356406571173)) (node (lf 14430101703) (lf 1099008062255956076) (lf 14430101703) (lf 14430101703)) (node (lf 1827033) (lf 9003074038853966594068) (lf 1827033) (lf 1827033)) (lf 3359035))) (node (node (node (lf 112160656195725) (lf 3309947) (lf 112160656195725) (lf 112160656195725)) (node (lf 16174686353) (lf 9372081028500401651824) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 9002650696090946486284) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 9002920919765170602010) (lf 16174948529) (lf 16174948529))) (node (node (lf 47832447000599) (lf 8043618169236979400728) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 1125988427059118094) (lf 8120639513) (lf 8120639513)) (node (lf 103366625961301253300994070) (lf 7453151216593801478158) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1702429936701104218) (lf 7305793456577180106802) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 8117414157133615939732) (lf 7896017198347805163550) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292319) (lf 909818392851595302) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 9224281842053018107918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440913)) (node (node (lf 101716168335525) (lf 7822347327737772490804) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 7453124191697502322696) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941733) (lf 6567788570245471715350) (lf 1941733) (lf 1941733)) (lf 3211591)))) (node (node (node (node (lf 1237135) (lf 3391829) (lf 1237135) (lf 1237135)) (node (lf 90673421238059478307602444) (lf 9372080996614564446262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 8707556831907562078216) (lf 59928551661581) (lf 59928551661581)) (node (lf 16711753897) (lf 7748542320551616135190) (lf 16711753897) (lf 16711753897))) (node (node (lf 13892968591) (lf 8043492064049366286352) (lf 13892968591) (lf 13892968591)) (node (lf 101716973740197) (lf 1157540562082611208) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618231379) (lf 9002704739286475030540) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 7453367401470543560740) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210760) (lf 7600770212876601507868) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845873339) (lf 909815645481811990) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 7305604285601620901902) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019293) (lf 7748524331441874059332) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218076303) (lf 8855419026968287068190) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105533) (lf 1062957275004371012) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 9002704743684521541652) (lf 16980353181) (lf 16980353181)) (lf 3359007))) (node (node (node (lf 11342651529) (lf 3244397) (lf 11342651529) (lf 11342651529)) (node (lf 130304812884109) (lf 9372026963314640552008) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 9002812823478508863496) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 9224110711864247484442) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 97316511015053) (lf 9298077826646756917264) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424645268) (lf 891801246301208588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 9224119711366920847372) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712098007) (lf 7231925408891845099558) (lf 16712098007) (lf 16712098007))) (node (node (lf 3959660571) (lf 9371765730346996776988) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 909815645750247450) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978075) (lf 7231871352502177021966) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577273406) (lf 9002956972751445442630) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1315079681447624741) (lf 9372080988917983051816) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125908377247941) (lf 1157559257941311558) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 7453286327881157722132) (lf 14967038111) (lf 14967038111)) (lf 3391789))) (node (node (node (lf 5167521805) (lf 3342709) (lf 5167521805) (lf 5167521805)) (node (lf 3288702993) (lf 9371909876321398472788) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 9003074032256896827400) (lf 13893198023) (lf 13893198023)) (node (lf 16107815086) (lf 7453367395972985421850) (lf 16107815086) (lf 16107815086))) (node (node (lf 99516339658901) (lf 6862900447727854010392) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388631) (lf 801729253887852558) (lf 12282388631) (lf 12282388631)) (node (lf 121510330671253) (lf 9224263826554996965388) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693423836756377656) (lf 9002902911963730853926) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 1157554857613033508) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 7748515294555805351950) (lf 138003676356819) (lf 138003676356819)) (lf 3187075)) (node (node (lf 1324087980348211239) (lf 9298140893534214635566) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166964805) (lf 6051162634893771505672) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 6567734527049943171094) (lf 1810649) (lf 1810649)) (lf 3440961))) (node (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 168229171789875) (lf 141303082745889) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448785) (lf 7453151215494289850380) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 9224317877447106904090) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252047979033116695) (lf 9298113859841822457880) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622839) (lf 747686058761961492) (lf 16711622839) (lf 16711622839)) (node (lf 14564384967) (lf 9224038647673139658766) (lf 14564384967) (lf 14564384967)) (node (lf 1702429936633724986) (lf 9224254840246463135794) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 17044242358287) (lf 8043600158137004769310) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 1157554857747251238) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 9003074035555431710734) (lf 6241869901) (lf 6241869901)) (lf 3178773)) (node (node (lf 97318121808009) (lf 9298140896832749518900) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 9224011622776840503304) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 7231925400095752077334) (lf 16443613413) (lf 16443613413)) (lf 3408201)))) (node (node (node (node (lf 1630359) (lf 3539287) (lf 1630359) (lf 1630359)) (node (lf 12684992677) (lf 8043735281518988918842) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 7231862342004387381256) (lf 114912724082885) (lf 114912724082885)) (node (lf 136354744303784) (lf 8707809041183276679190) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 9346855575561) (lf 9371720687753653223440) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1125988426656464904) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823505596499) (lf 7231862344203410636812) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641205941) (lf 9224254832549881741348) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 119307280507029) (lf 8855148809891132719132) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819325083) (lf 1098966829831716886) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 9002704740385986658318) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419772) (lf 7748542345840383574084) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104910) (lf 9372026940224896368670) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 1126007669787672644) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 7453223277486374420500) (lf 8523604059) (lf 8523604059)) (lf 3227941))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702671) (lf 9371909871923351961676) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898132620) (lf 9224254817156718952456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 7453232287984164061210) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6493974569610265067656) (lf 8043744265628499492880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638307680295) (lf 1157540562351046668) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400518164) (lf 7748434228663000907788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114751159) (lf 8707664934791293583398) (lf 17114751159) (lf 17114751159))) (node (node (lf 6107160603) (lf 8043618171436002656284) (lf 6107160603) (lf 6107160603)) (node (lf 12685107373) (lf 1062938033081122842) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 8707610878401625505806) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114816703) (lf 9224471024023693590598) (lf 17114816703) (lf 17114816703))) (node (node (lf 160532187676709) (lf 8043618180232095678508) (lf 160532187676709) (lf 160532187676709)) (node (lf 125358554284229) (lf 1157540566511796298) (lf 125358554284229) (lf 125358554284229)) (node (lf 778333) (lf 7453367392674450538516) (lf 778333) (lf 778333)) (lf 3195187))) (node (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 9298140915524447191126) (lf 7583703057) (lf 7583703057)) (node (lf 14966972615) (lf 6051171644292049518604) (lf 14966972615) (lf 14966972615)) (node (lf 1657395039200706640) (lf 9224254827052323602458) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 98966516727957) (lf 9297870665461944008728) (lf 98966516727957) (lf 98966516727957)) (node (lf 1515577) (lf 1157533965415399438) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 9003074034455920082956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2040025) (lf 9002920926362240368678) (lf 2040025) (lf 2040025))) (node (node (lf 85837127663781805736230924) (lf 9372026939125384740892) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 1157562554194542628) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356763) (lf 7453376396575170412558) (lf 138003676356763) (lf 138003676356763)) (lf 3416479)) (node (node (lf 12282355879) (lf 7822239241346715402292) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614661) (lf 9002641686692668473352) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777873) (lf 7748326147769501958166) (lf 1777873) (lf 1777873)) (lf 3547567))) (node (node (node (lf 25840603766799) (lf 3383707) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089973376620331187) (lf 725157614459142152) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448525) (lf 7231799293808627335180) (lf 14027448525) (lf 14027448525)) (node (lf 1990835) (lf 7305658340891777351716) (lf 1990835) (lf 1990835))) (node (node (lf 12282175639) (lf 9372026936926361485336) (lf 12282175639) (lf 12282175639)) (node (lf 12416524441) (lf 945844442366623764) (lf 12416524441) (lf 12416524441)) (node (lf 14430134471) (lf 6567716508253387145230) (lf 14430134471) (lf 14430134471)) (node (lf 140204578857147) (lf 9002902918560800620594) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52228882915343) (lf 8043618172535514284062) (lf 52228882915343) (lf 52228882915343)) (node (lf 499769) (lf 1125991177113255974) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 6567716511551922028564) (lf 8389369933) (lf 8389369933)) (lf 3211543)) (node (node (lf 11342749833) (lf 7896107283534492270646) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 9002677715489687502856) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547813) (lf 9002812831175090257942) (lf 16443547813) (lf 16443547813)) (lf 3162443)))) (node (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906349229) (lf 9150566947541339553850) (lf 15906349229) (lf 15906349229)) (node (lf 112713566560397) (lf 8707610875103090622472) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 6125057707475405668378) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898505) (lf 7822239221555506102288) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 1157507577001721868) (lf 134702591025301) (lf 134702591025301)) (node (lf 119861130461395) (lf 9002749775282748817420) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664330421) (lf 9002902910864219226148) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969714099905612644488) (lf 8043537106642709839900) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001260109979) (lf 1157515274522755098) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885013) (lf 7231862345302922264590) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180221) (lf 9002956971651933814852) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270365) (lf 9150395800859894513704) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 1157536168196784198) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 7305658332095684329492) (lf 6375989279) (lf 6375989279)) (lf 3162407))) (node (node (node (lf 122893) (lf 3457393) (lf 122893) (lf 122893)) (node (lf 12819226767) (lf 9298239989218691383372) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 9002902895471056437256) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399170220) (lf 9224119719063502241818) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7674638256168252833928) (lf 9372062961325334003728) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 725160913396727822) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785941) (lf 7748515293456293724172) (lf 121510330785941) (lf 121510330785941)) (node (lf 139654621708470) (lf 7453367402570055188518) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 120407194837147) (lf 9371783744745506291740) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058205) (lf 1125988427864424474) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 7305712371992677990414) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056895) (lf 9003074072938827055186) (lf 1056895) (lf 1056895))) (node (node (lf 98967590600869) (lf 9372026947921477763116) (lf 98967590600869) (lf 98967590600869)) (node (lf 5839069255) (lf 1157554860700041298) (lf 5839069255) (lf 5839069255)) (node (lf 761937) (lf 9002902902068126203924) (lf 761937) (lf 761937)) (lf 3326259))) (node (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 9372081014206750490710) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 7305550241306580729868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 9002902905366661087258) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 954862087519273109) (lf 9297969744653746339864) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825639449) (lf 1062938032275816462) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834291348) (lf 6124985643284297842702) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827377979483) (lf 9224317884044176670758) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121506572230797) (lf 7895990176750040891422) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 891803996489564198) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 9224263827654508593166) (lf 138003407790235) (lf 138003407790235)) (lf 3547567)) (node (node (lf 26940786647049) (lf 7822320306140008218676) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270279) (lf 6124958618387998687240) (lf 14564270279) (lf 14564270279)) (node (lf 1712289) (lf 6567779563046216957974) (lf 1712289) (lf 1712289)) (lf 3260741))) (node (node (node (lf 10671497359) (lf 7895891089861657165840) (lf 10671497359) (lf 10671497359)) (node (lf 1482805) (lf 725164211529007112) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 6051225687487578062860) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 9002758795676143108132) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 6198817663272125448220) (lf 14429708439) (lf 14429708439)) (node (lf 67624059232283) (lf 1157509776696098838) (lf 67624059232283) (lf 67624059232283)) (node (lf 8191327264458147414166) (lf 7748308128972945932302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663513274) (lf 9002920932959310135346) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 52231030431767) (lf 9371783745845017919518) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564861) (lf 1157533967831318578) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 8707538824106122330132) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 12483674284) (lf 9371864823832450269238) (lf 12483674284) (lf 12483674284)) (node (lf 14631403723) (lf 7748308125674411048968) (lf 14631403723) (lf 14631403723)) (node (lf 16175112393) (lf 7748515298953851863062) (lf 16175112393) (lf 16175112393)) (lf 3457357))))) (node (node (node (node (node (lf 1237129) (lf 3277139) (lf 1237129) (lf 1237129)) (node (lf 59926403915789) (lf 9371927874227233570870) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 7231817306008113594376) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712081609) (lf 8707754997987748134934) (lf 16712081609) (lf 16712081609))) (node (node (lf 113811198713999) (lf 8043483056850111528976) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987297813) (lf 891801246032773128) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 7453178237092054122508) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768820) (lf 7748434241857140441124) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 13745439023113) (lf 6862900449926877265948) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 882794047717539862) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401625) (lf 6125012664882062114830) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 9003074055346641010738) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87421577519247) (lf 8043708244528061857822) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548473) (lf 891820489163980868) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 7453178241490100633620) (lf 14832803997) (lf 14832803997)) (lf 3391773))) (node (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 103915460010125) (lf 9371864833728054919240) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 7453286321284087955464) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441600868396) (lf 7748371185964799000602) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82209907429036952849072140) (lf 9298059812248247402512) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002857885867424759956) (lf 801729253753634828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 7748380185467472363532) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150688575524852891828) (lf 9224281854147646013476) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 2080612379) (lf 9297969746852769595420) (lf 2080612379) (lf 2080612379)) (node (lf 4094074925) (lf 882794047985975322) (lf 4094074925) (lf 4094074925)) (node (lf 9150562459341049888920) (lf 9002749776382260445198) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872510601273245884) (lf 9002920943954426413126) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319065) (lf 9298086847040151207976) (lf 1319065) (lf 1319065)) (node (lf 178126521434181) (lf 1098987168514752545) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070879) (lf 9224119715764967358484) (lf 14967070879) (lf 14967070879)) (lf 3506473))) (node (node (node (lf 614427) (lf 3228021) (lf 614427) (lf 614427)) (node (lf 3288719377) (lf 9372026966613175435342) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 9224281838754483224584) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114456239) (lf 8707664928194223816730) (lf 17114456239) (lf 17114456239))) (node (node (lf 46732801187861) (lf 7895909108658213191704) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 738678859104550926) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 7748524300655548481548) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528305946681) (lf 7453376409769309945894) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 981886983952629915) (lf 8043708243428550230044) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 891802896977936420) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 9224173755661961019406) (lf 121510733373595) (lf 121510733373595)) (lf 2105597)) (node (node (lf 1368103) (lf 9297996778346138517550) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 1157559260491448428) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 9224470996535902896148) (lf 1827025) (lf 1827025)) (lf 3350935))) (node (node (node (lf 112161729937549) (lf 3342715) (lf 112161729937549) (lf 112161729937549)) (node (lf 1466419) (lf 9372081032898448162936) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 5682263784414951669772) (lf 5436465169) (lf 5436465169)) (node (lf 16175177905) (lf 9224281848650087874586) (lf 16175177905) (lf 16175177905))) (node (node (lf 47832447049751) (lf 7896107267041817853976) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 725164212334313492) (lf 12416639157) (lf 12416639157)) (node (lf 12617996333166656897046) (lf 7748299121773691174926) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1702429936701104186) (lf 7453367409167124955186) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 8117414157133615939724) (lf 9371756724247253647390) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325175) (lf 1157536166049300518) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 8707809036785230168078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457297)) (node (node (lf 11342766245) (lf 7896161325630509187124) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 7748272096877392019464) (lf 13490495625) (lf 13490495625)) (node (lf 2007269) (lf 7453232285785140805654) (lf 2007269) (lf 2007269)) (lf 3260743)))) (node (node (node (node (lf 1368207) (lf 3424597) (lf 1368207) (lf 1368207)) (node (lf 11879686309) (lf 8043681238323460374586) (lf 11879686309) (lf 11879686309)) (node (lf 100344237589254090412032012) (lf 9002704737087451774984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136355549839560) (lf 8707773012386257649686) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 113811198828687) (lf 9371657637358869921808) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973740181) (lf 1157554855733985288) (lf 101716973740181) (lf 101716973740181)) (node (lf 1522266157846528083) (lf 9224065668171392303116) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576181) (lf 7748515306650433257508) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107194376) (lf 7822131141761518780444) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325107) (lf 1157536164975558678) (lf 12819325107) (lf 12819325107)) (node (lf 5973286937) (lf 7453178238191565750286) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019261) (lf 8707755023276515573828) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7010483411371519295630) (lf 9150566932148176764958) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515697) (lf 1157554859760517188) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 6125057704176870785044) (lf 1826911) (lf 1826911)) (lf 3408159))) (node (node (node (lf 13490135177) (lf 3260781) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 9372081006510169096264) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 9224173752363426136072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 6567788572444494970906) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059469) (lf 9371864802941729341456) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 1157533965281181708) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 7231925394598193938444) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114800343) (lf 7305712385186817523750) (lf 17114800343) (lf 17114800343))) (node (node (lf 6107144219) (lf 7527109337371195686940) (lf 6107144219) (lf 6107144219)) (node (lf 8389107757) (lf 1157536165243994138) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 7305658328797149446158) (lf 67626341195859) (lf 67626341195859)) (node (lf 14093889002893577273406) (lf 9224317901636362715206) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1315079681447624741) (lf 9371729710346070769708) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1026937276964864197) (lf 1126008769299300422) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587343) (lf 9002812830075578630164) (lf 17114587343) (lf 17114587343)) (lf 3457325))) (node (node (node (lf 3020136461) (lf 3252619) (lf 3020136461) (lf 3020136461)) (node (lf 7583703085) (lf 9371927890719907987540) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 5460875833932270125068) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654084542638) (lf 7748515301152875118618) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 117108525703317) (lf 7379409281792660979736) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292327) (lf 882794047180668942) (lf 12819292327) (lf 12819292327)) (node (lf 134705007206549) (lf 7748542315054057996300) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710125068344) (lf 9224263840848648126502) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 1098968479837356068) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 8707745986390446866446) (lf 122610245066907) (lf 122610245066907)) (lf 3219847)) (node (node (lf 100617059377319) (lf 9372026949020989390894) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 6124949611188743929864) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 7231817313704694988822) (lf 1810641) (lf 1810641)) (lf 3473729))) (node (node (node (lf 2080514063) (lf 3473789) (lf 2080514063) (lf 2080514063)) (node (lf 168229171806259) (lf 141303619682337) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965257) (lf 6051207673089068548108) (lf 7583965257) (lf 7583965257)) (node (lf 16443662515) (lf 9003074042152501477402) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 9371900836136794882072) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 1157516373631746068) (lf 12416622761) (lf 12416622761)) (node (lf 14564384919) (lf 5682272792713718054926) (lf 14564384919) (lf 14564384919)) (node (lf 140204713140411) (lf 7453376416366379712562) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 34636696870935) (lf 9371765731446508404766) (lf 34636696870935) (lf 34636696870935)) (node (lf 516157) (lf 1098969576328445985) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 9224470993237368012814) (lf 8389369947) (lf 8389369947)) (lf 3277077)) (node (node (lf 11879653541) (lf 9372026952319524274228) (lf 11879653541) (lf 11879653541)) (node (lf 50033081294923) (lf 5682263782215928414216) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676933) (lf 7453286328980669349910) (lf 15906676933) (lf 15906676933)) (lf 3424585)))) (node (node (node (node (lf 1630375) (lf 3359067) (lf 1630375) (lf 1630375)) (node (lf 11611185293) (lf 9371900854828492554298) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 7305649318299359805448) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355549610152) (lf 9002956946363166375958) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 26939175854093) (lf 7822230214356251344912) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 725157614727577612) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410953392339) (lf 7305649320498383061004) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 7453376408669798318116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 101715094446217) (lf 9150296715071022415900) (lf 101715094446217) (lf 101715094446217)) (node (lf 16845889723) (lf 1157559254720086038) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 9224065669270903930894) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 9002920942854914785348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 9372062969021915398174) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105521) (lf 909835981346619425) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 9002749779680795328532) (lf 6376087583) (lf 6376087583)) (lf 3260709))) (node (node (node (lf 110512261177481) (lf 3375473) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450159) (lf 8855419052257054507084) (lf 1450159) (lf 1450159)) (node (lf 8707854107422429315212) (lf 7453376393276635529224) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399366860) (lf 7748380193164053757978) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 7674566190327676371080) (lf 9298122862643030704144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680279) (lf 1157554856002420748) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530437) (lf 9002812825677532119052) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309215415) (lf 9002812839971183280166) (lf 16309215415) (lf 16309215415))) (node (node (lf 50031738740763) (lf 8855274910680699322396) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 1157554856941944858) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 9002758783581515202574) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089183) (lf 9002956974950468698186) (lf 2089183) (lf 2089183))) (node (node (lf 99517413531813) (lf 8043699245025388494892) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554316997) (lf 1157554860163170378) (lf 125358554316997) (lf 125358554316997)) (node (lf 778329) (lf 9002893894868871446548) (lf 778329) (lf 778329)) (lf 3227955))) (node (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 9372026971011221946454) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 6124958620587021942796) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200706608) (lf 7453376403172240179226) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 116558702772373) (lf 9297942723055982067736) (lf 116558702772373) (lf 116558702772373)) (node (lf 3825655849) (lf 909815644944941070) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 5534689832924518449166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039993) (lf 9224281855247157641254) (lf 2039993) (lf 2039993))) (node (node (lf 86322065875085) (lf 9372062967922403770396) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228243487) (lf 801732003941990438) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855819) (lf 7748524301755060109326) (lf 138003407855819) (lf 138003407855819)) (lf 3449251)) (node (node (lf 100067236446375) (lf 9297978767246163886132) (lf 100067236446375) (lf 100067236446375)) (node (lf 119310502125765) (lf 5460875831733246869512) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105561) (lf 8707556839604143472662) (lf 2105561) (lf 2105561)) (lf 3178821))) (node (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053122248883) (lf 1157503178686709768) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448521) (lf 7453160222693544607756) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 7453232293481722200100) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429659287) (lf 9298275989428408090648) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 1157554856539291668) (lf 16711622809) (lf 16711622809)) (node (lf 14430134423) (lf 7231799294908138962958) (lf 14430134423) (lf 14430134423)) (node (lf 140204578660539) (lf 9224263847445717893170) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52231030431771) (lf 8855274911780210950174) (lf 52231030431771) (lf 52231030431771)) (node (lf 499761) (lf 1157562554328760358) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 7231799298206673846292) (lf 6241755165) (lf 6241755165)) (lf 3293463)) (node (node (lf 12416524425) (lf 9298059833138968330294) (lf 12416524425) (lf 12416524425)) (node (lf 119860593524939) (lf 9224038644374604775432) (lf 119860593524939) (lf 119860593524939)) (node (lf 15369543845) (lf 9224173760060007530518) (lf 15369543845) (lf 15369543845)) (lf 3244363)))) (node (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218125) (lf 9298140900131284402234) (lf 15906218125) (lf 15906218125)) (node (lf 130306960629963) (lf 9002758780282980319240) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 6567779565245240213530) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 9297978747454954586128) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 725164211797442572) (lf 103915996881045) (lf 103915996881045)) (node (lf 133055269994707) (lf 6567788564747913576460) (lf 133055269994707) (lf 133055269994707)) (node (lf 134705544077493) (lf 9224263839749136498724) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7969822190145161576596) (lf 7527046286976412385308) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16845856923) (lf 747686059164614682) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 7305649321597894688782) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131228) (lf 9224317900536851087428) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270361) (lf 9297969753449839362088) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 945864784204152902) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 7453232284685629177876) (lf 8523603999) (lf 8523603999)) (lf 3211559))) (node (node (node (lf 221197) (lf 3482023) (lf 221197) (lf 221197)) (node (lf 1564847) (lf 9372026965513663807564) (lf 1564847) (lf 1564847)) (node (lf 114912858300615) (lf 9224263824355973709832) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135037413527748780) (lf 7231925402294775332890) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220629) (lf 9372080975723843518480) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1157506477624295438) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 8707745985290935238668) (lf 134704470319301) (lf 134704470319301)) (node (lf 136355683942582) (lf 7748515307749944885286) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 120409073885339) (lf 8043681221830785957916) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 1157562553523453978) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 7453286324582622838798) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 9224471030620763357266) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682631073957) (lf 9372062976718496792620) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1468220762757857351) (lf 1098993768604794962) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 7748542319452104507412) (lf 729169) (lf 729169)) (lf 3391797))) (node (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9372026973210245202010) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 7453124193896525578252) (lf 1712209) (lf 1712209)) (node (lf 1974509) (lf 9224263834251578359834) (lf 1974509) (lf 1974509))) (node (node (lf 1237015) (lf 7379517368183718068248) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 1157554856136638478) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 6567707501054132387854) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 9003074048749571244070) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 103914386137229) (lf 8043564129339985739806) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 1157533967026012198) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 7748542316153569624078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 10920724719606218145800) (lf 7822338320538517733428) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 6567680476157833232392) (lf 13490512009) (lf 13490512009)) (node (lf 9445732885817342951584) (lf 7231862349700968775702) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293509))) (node (node (node (lf 11745239183) (lf 9297843639466133225488) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834789) (lf 738678858701897736) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 6125012663782550487052) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 9224119724561060380708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 6346391615862070296604) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624193450011) (lf 1157515274254319638) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 8707538820807587446798) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 9224281861844227407922) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86441664234464075638292494) (lf 7896107270340352737310) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564857) (lf 945853789087875122) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 9224047658170929299476) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 1425580) (lf 9371873831031705026614) (lf 1425580) (lf 1425580)) (node (lf 14631420107) (lf 9002686722688942260232) (lf 14631420107) (lf 14631420107)) (node (lf 16175112361) (lf 9002893895968383074326) (lf 16175112361) (lf 16175112361)) (lf 3490125))))) (node (node (node (node (node (lf 1368201) (lf 3293523) (lf 1368201) (lf 1368201)) (node (lf 59927477723149) (lf 9372026953419035902006) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162629) (lf 7453178234893030866952) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712081577) (lf 9002902903167637831702) (lf 16712081577) (lf 16712081577))) (node (node (lf 11745353871) (lf 6862900443329807499280) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 1157533965012746248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 7748326142271943819276) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675405039931916340) (lf 9002812838871671652388) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 31337759301653) (lf 7379409283991684235292) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393267) (lf 891801246972297238) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 6567734522651896659982) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084829) (lf 9224471013028577312818) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 105014032031895) (lf 9371900839435329765406) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548465) (lf 909834887673495620) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 7748326146669990330388) (lf 16980353229) (lf 16980353229)) (lf 3440925))) (node (node (node (lf 11342585993) (lf 3539297) (lf 11342585993) (lf 11342585993)) (node (lf 130304812884133) (lf 9298113886230101524552) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 7748434226463977652232) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639371844329504812) (lf 8707601877799440515098) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907429036952849072136) (lf 7822338300747308433424) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9002839869819446395028) (lf 882794047046451212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 8707610877302113878028) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040562678857908) (lf 9224317882944665042980) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437673631771) (lf 6863008536317934354460) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 891801247240732698) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 9224110705267177717774) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 9224281872839343685702) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 9298113868637915480104) (lf 1319057) (lf 1319057)) (node (lf 178126521466949) (lf 1098987171535028294) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038159) (lf 7231925398996240449556) (lf 14967038159) (lf 14967038159)) (lf 3522857))) (node (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 9372062995410194464846) (lf 7583703087) (lf 7583703087)) (node (lf 14027448463) (lf 9002956938666584981512) (lf 14027448463) (lf 14027448463)) (node (lf 17047617742) (lf 9002812833374113513498) (lf 17047617742) (lf 17047617742))) (node (node (lf 1243039680132481045) (lf 8043483061248158040088) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819292339) (lf 747686058359308302) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771093) (lf 8707754992490189996044) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693423836756607032) (lf 7748524314949199642662) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 119859250954395) (lf 9371900838335818137628) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341815) (lf 1157533966891794468) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 7305793436785970806798) (lf 138003542139035) (lf 138003542139035)) (lf 2105593)) (node (node (lf 3691323431) (lf 9371783754641110941742) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 1157562559026380908) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 6051225692985136201750) (lf 2105567) (lf 2105567)) (lf 3375425))) (node (node (node (lf 112161730035853) (lf 3391869) (lf 112161730035853) (lf 112161730035853)) (node (lf 1378133375436881971) (lf 88520216551438) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448841) (lf 6124985642184786214924) (lf 5436448841) (lf 5436448841)) (node (lf 2007283) (lf 8707809043382299934746) (lf 2007283) (lf 2007283))) (node (node (lf 1252047977422454807) (lf 9371864807339775852568) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639145) (lf 1157509776561881108) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 8707529813608332689422) (lf 14564384979) (lf 14564384979)) (node (lf 13946306041455445753914) (lf 7748515314347014651954) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 8117414157133615890572) (lf 6863008537417445982238) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819226783) (lf 945847192018108454) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956382669815962) (lf 9002956941965119864846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490065)) (node (node (lf 11879653543) (lf 9298113875234985246772) (lf 11879653543) (lf 11879653543)) (node (lf 14564270217) (lf 8707502788712033533960) (lf 14564270217) (lf 14564270217)) (node (lf 1876165) (lf 9002758787979561713686) (lf 1876165) (lf 1876165)) (lf 3293511)))) (node (node (node (node (lf 1630351) (lf 3359063) (lf 1630351) (lf 1630351)) (node (lf 11879686285) (lf 9371864826031473524794) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114947084) (lf 6125057697579801018376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355549839528) (lf 9002920917566147346454) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 927837191354318991) (lf 9297915697060171284496) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103915996995733) (lf 1098966828892192776) (lf 103915996995733) (lf 103915996995733)) (node (lf 185823237144659) (lf 6125057699778824273932) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 8707745998485074772004) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84122774184073) (lf 7895918118056491204636) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 1062938032812687382) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901657) (lf 7748326143371455447054) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 9002902928456405270596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191075032088930599054) (lf 9298140884738121613342) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 1098986072023400516) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 7231862348601457147924) (lf 6376087639) (lf 6376087639)) (lf 3178789))) (node (node (node (lf 13490266249) (lf 3309933) (lf 13490266249) (lf 13490266249)) (node (lf 1433647) (lf 9371900864724097204300) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 7453367386077380771848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 7231871359099246788634) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316510998665) (lf 9298113855443775946768) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796967) (lf 909815644810723340) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 7305712370893166362636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114800311) (lf 7453286337776762372134) (lf 17114800311) (lf 17114800311))) (node (node (lf 50031738724379) (lf 7600896313666168111132) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 945844442769276954) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 7453232281387094294542) (lf 67626341195803) (lf 67626341195803)) (node (lf 1720445434923302974) (lf 9003074066341757288518) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 160531650773029) (lf 9371765739143089799212) (lf 160531650773029) (lf 160531650773029)) (node (lf 116561924391109) (lf 1157562556476244038) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 9224173758960495902740) (lf 14966972575) (lf 14966972575)) (lf 3506477))) (node (node (node (lf 5167751181) (lf 3375481) (lf 5167751181) (lf 5167751181)) (node (lf 3288670225) (lf 9372026969911710318676) (lf 3288670225) (lf 3288670225)) (node (lf 14966972619) (lf 5534662810227242549260) (lf 14966972619) (lf 14966972619)) (node (lf 17047339182) (lf 8707745992987516633114) (lf 17047339182) (lf 17047339182))) (node (node (lf 117110136316053) (lf 7895918115857467949080) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282290327) (lf 1157532865903755278) (lf 12282290327) (lf 12282290327)) (node (lf 134704470204565) (lf 9002920912068589207564) (lf 134704470204565) (lf 134704470204565)) (node (lf 2040053) (lf 7748542329347709157414) (lf 2040053) (lf 2040053))) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 1157559255659610148) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 9002893891570336563214) (lf 138003676356811) (lf 138003676356811)) (lf 3318163)) (node (node (lf 11745435815) (lf 9372062977818008420398) (lf 11745435815) (lf 11745435815)) (node (lf 12101460473106039095304) (lf 6567671468958578475016) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105565) (lf 7305604289999667413014) (lf 2105565) (lf 2105565)) (lf 3506497))) (node (node (node (lf 3154255887) (lf 3506557) (lf 3154255887) (lf 3154255887)) (node (lf 102816619602099) (lf 137449759055994) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 6124994649384040972300) (lf 5436416017) (lf 5436416017)) (node (lf 2056435) (lf 6567788577942053109796) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 8043744270026546003992) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 882794047583322132) (lf 12416622745) (lf 12416622745)) (node (lf 14967038163) (lf 6051207674188580175886) (lf 14967038163) (lf 14967038163)) (node (lf 139105067229371) (lf 7748524321546269409330) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882915351) (lf 7600896314765679738910) (lf 52228882915351) (lf 52228882915351)) (node (lf 516153) (lf 1098969579348983846) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 5682272796012252938260) (lf 8389369941) (lf 8389369941)) (lf 3293461)) (node (node (lf 101716168319113) (lf 9372062981116543303732) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107537483) (lf 6124985639985762959368) (lf 6107537483) (lf 6107537483)) (node (lf 15906676901) (lf 7748434234160559046678) (lf 15906676901) (lf 15906676901)) (lf 3457353)))) (node (node (node (node (lf 891803995751956616) (lf 3391835) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 15906218149) (lf 8043744288718243676218) (lf 15906218149) (lf 15906218149)) (node (lf 121509793849541) (lf 7453223270889304653832) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664285675688) (lf 9224317875248083648534) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 44531361898509) (lf 9371756716550672252944) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973625493) (lf 1157506477490077708) (lf 101716973625493) (lf 101716973625493)) (node (lf 133605361361107) (lf 7453223273088327909388) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 7748524313849688014884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280490633) (lf 9297870667660967264284) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824091) (lf 1125988427595989014) (lf 12550824091) (lf 12550824091)) (node (lf 14564384921) (lf 6125057700878335901710) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 9224281871739832057924) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 9372080983420424912926) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 909835987185123398) (lf 2105505) (lf 2105505)) (node (lf 6376054863) (lf 6567788569145960087572) (lf 6376054863) (lf 6376054863)) (lf 3309861))) (node (node (node (lf 110512261243017) (lf 3408241) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 9298140910026889052236) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 7748524298456525225992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399366828) (lf 8707610884998695272474) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7674638256168252850316) (lf 9372026932528314974224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 1157559254048997388) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 7305793435686459179020) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114521783) (lf 9224173768856100552742) (lf 17114521783) (lf 17114521783))) (node (node (lf 6107389979) (lf 9150422815860589019164) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 1098966830100152346) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 9224119712466432475150) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089151) (lf 9003074068540780544074) (lf 2089151) (lf 2089151))) (node (node (lf 125905692598437) (lf 9298077842039919706156) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1157559258209747018) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 7453376399873705295892) (lf 778321) (lf 778321)) (lf 3277107))) (node (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 9298276023513268551766) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 6567680478356856487948) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188794928) (lf 7748524308352129875994) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 116560313385109) (lf 7822230218754297856024) (lf 116560313385109) (lf 116560313385109)) (node (lf 3825655833) (lf 1157536164438687758) (lf 3825655833) (lf 3825655833)) (node (lf 9002984002601856041108) (lf 5682263785514463297550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114361) (lf 8707809049979369701414) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572230805) (lf 9371702681051725103134) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341855) (lf 1157522971909570598) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 8707754993589701623822) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 1384489) (lf 9371765743541136310324) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 5682236760618164142088) (lf 13490512069) (lf 13490512069)) (node (lf 1777825) (lf 9002704744784033169430) (lf 1777825) (lf 1777825)) (lf 3195205))) (node (node (node (lf 43433863553039) (lf 3506559) (lf 43433863553039) (lf 43433863553039)) (node (lf 133053390684339) (lf 725160912994074632) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948559) (lf 7748308127873434304524) (lf 16174948559) (lf 16174948559)) (node (lf 16846315699) (lf 7748380198661611896868) (lf 16846315699) (lf 16846315699))) (node (node (lf 118209782161559) (lf 9372062965723380514840) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 1098966829697499156) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 7305586271203111387150) (lf 14967038151) (lf 14967038151)) (node (lf 138005018534075) (lf 7748542335944778924082) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696838159) (lf 9150422816960100646942) (lf 34636696838159) (lf 34636696838159)) (node (lf 466993) (lf 882803394304573490) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 7305586274501646270484) (lf 8389369885) (lf 8389369885)) (lf 3326231)) (node (node (lf 6789194545579406164104) (lf 9371846809433940754486) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119860593524939) (lf 7231799291609604079624) (lf 119860593524939) (lf 119860593524939)) (node (lf 581671) (lf 7305793441184017317910) (lf 581671) (lf 581671)) (lf 3293515)))) (node (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 9371927876426256826426) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 9224119709167897591816) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 7231862351899992031258) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44533509398537) (lf 9371765723749927010320) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 1157509776025010188) (lf 134702322458773) (lf 134702322458773)) (node (lf 133055538430163) (lf 7231871351402665394188) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040563618513108) (lf 7748542328248197529636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969822190145161576584) (lf 6715398554930970476572) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9224227824150620029082) (lf 1157516374034399258) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 7453223274187839537166) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345131196) (lf 9003074065242245660740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270353) (lf 9371765736944066543656) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 1157540566243360838) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 7748380189865518874644) (lf 14967070935) (lf 14967070935)) (lf 3309863))) (node (node (node (lf 614413) (lf 3506545) (lf 614413) (lf 614413)) (node (lf 1433743) (lf 9298276018015710412876) (lf 1433743) (lf 1433743)) (node (lf 14027448523) (lf 7748542312855034740744) (lf 14027448523) (lf 14027448523)) (node (lf 17114734799) (lf 7305712378589747757082) (lf 17114734799) (lf 17114734799))) (node (node (lf 29139004497941) (lf 5829873772398985314328) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639155) (lf 725162012908371982) (lf 12416639155) (lf 12416639155)) (node (lf 117112149942421) (lf 9002893890470824935436) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654621479094) (lf 8707745999584586399782) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 120409073901723) (lf 8043699236229295472668) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 747687708901818404) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 7748434229762512535566) (lf 138003542139091) (lf 138003542139091)) (lf 1056889)) (node (node (lf 125355869667493) (lf 9372080991117006307372) (lf 125355869667493) (lf 125355869667493)) (node (lf 13893181639) (lf 1157559258746617938) (lf 13893181639) (lf 13893181639)) (node (lf 106390194915959185433296928) (lf 9002920916466635718676) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 9372063002007264231514) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 7748272099076415275020) (lf 5436465229) (lf 5436465229)) (node (lf 1974481) (lf 7748542322750639390746) (lf 1974481) (lf 1974481))) (node (node (lf 30238650343447) (lf 9297978751853001097240) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 1098966829294845966) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 7231790287708884205582) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 9224434977634488516646) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 121506572181645) (lf 9371729702649489375262) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 909818389160312865) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 8707773007988211138574) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211529)) (node (node (lf 10920724719606218129416) (lf 9298077846437966217268) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 7231763262812585050120) (lf 14027399365) (lf 14027399365)) (node (lf 1990885) (lf 7305649325995941199894) (lf 1990885) (lf 1990885)) (lf 3342661))) (node (node (node (lf 13892722831) (lf 5829873768000938803216) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 747686057956655112) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 6567734521552385032204) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 7231925407792333471780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429905047) (lf 6420178592157042720796) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949019) (lf 747686058896179222) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 9002686725987477143566) (lf 5973401685) (lf 5973401685)) (node (lf 1135045111048782010) (lf 8707809056576439468082) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 86441664369572614550798358) (lf 9298077834343338311710) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 1157554858552557618) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 6125012668180596998164) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 1523884) (lf 9371900852629469298742) (lf 1523884) (lf 1523884)) (node (lf 1679437) (lf 6051225685288554807304) (lf 1679437) (lf 1679437)) (node (lf 16711983305) (lf 9224254824853300346902) (lf 16711983305) (lf 16711983305)) (lf 3162451))))) (node (node (node (node (node (lf 1630345) (lf 3342675) (lf 1630345) (lf 1630345)) (node (lf 11068316686594672459788) (lf 9372062982216054931510) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59929625468997) (lf 7748326140072920563720) (lf 59929625468997) (lf 59929625468997)) (node (lf 16174882985) (lf 9224263832052555104278) (lf 16174882985) (lf 16174882985))) (node (node (lf 13892837519) (lf 7895918111459421437968) (lf 13892837519) (lf 13892837519)) (node (lf 93091568025198314593222676) (lf 945844441561317384) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 8707556834106585333772) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 7305793448880598712356) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107210772) (lf 7526983236581629083676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 1157533965952270358) (lf 12685107355) (lf 12685107355)) (node (lf 5973385241) (lf 7231817309306648477710) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 7453376426261984362564) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 122606218076311) (lf 8043744273325080887326) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548449) (lf 945863684692525124) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 8707556838504631844884) (lf 14832738461) (lf 14832738461)) (lf 3490077))) (node (node (node (lf 13490069641) (lf 3178861) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 8043744296414825070664) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 8707664918298619166728) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441399271468) (lf 9002749782979330211866) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82209907429036952849055752) (lf 8043699229632225706000) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9002857884217955877012) (lf 1157532865769537548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 9002758782482003574796) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114800371) (lf 9003074047650059616292) (lf 17114800371) (lf 17114800371))) (node (node (lf 50029859676187) (lf 8043600157037493141532) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 1157533966220705818) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978131) (lf 6567788565847425204238) (lf 67626206978131) (lf 67626206978131)) (node (lf 1720445434923532350) (lf 8707809067571555745862) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 1351717) (lf 9372026945722454507560) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1098987169387544646) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 7305712375291212873748) (lf 17114587351) (lf 17114587351)) (lf 3375405))) (node (node (node (lf 1946296333) (lf 3309941) (lf 1946296333) (lf 1946296333)) (node (lf 3288703017) (lf 9298122900026426048596) (lf 3288703017) (lf 3288703017)) (node (lf 122609439695047) (lf 9224317867551502254088) (lf 122609439695047) (lf 122609439695047)) (node (lf 17047617710) (lf 7305793443383040573466) (lf 17047617710) (lf 17047617710))) (node (node (lf 1243039680132513813) (lf 6641539518842936737816) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12282388647) (lf 1157516373229092878) (lf 12282388647) (lf 12282388647)) (node (lf 134705007206597) (lf 9002902897670079692812) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125068344) (lf 8707755006783841157158) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 119859250970779) (lf 8043744272225569259548) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341807) (lf 945846092506480676) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 7453367389375915655182) (lf 122610245066955) (lf 122610245066955)) (lf 2105585)) (node (node (lf 3691372583) (lf 9371864819434403758126) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453701) (lf 1157562559563251828) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 6125012669280108625942) (lf 1826977) (lf 1826977)) (lf 3408193))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 168228903354419) (lf 141300532297761) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965261) (lf 7305577262904345001996) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 9002956948562189631514) (lf 16846332147) (lf 16846332147))) (node (node (lf 1252047979033067543) (lf 7896134288639582126104) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639129) (lf 738678859507204116) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 9002677718788222386190) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702428837122097210) (lf 9002893911361545863218) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1302559) (lf 7379517371482252951582) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1157540564095877158) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 9224317870850037137422) (lf 6241869909) (lf 6241869909)) (lf 3522833)) (node (node (lf 12416524455) (lf 9371900851529957670964) (lf 12416524455) (lf 12416524455)) (node (lf 7969930299079227113608) (lf 9002650693891923230728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876133) (lf 9224119716864478986262) (lf 1876133) (lf 1876133)) (lf 3375433)))) (node (node (node (node (lf 1368215) (lf 3424599) (lf 1368215) (lf 1368215)) (node (lf 15906250925) (lf 8043708259921224646714) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114897932) (lf 6567779555349635563528) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131956697792680) (lf 9224281846451064619030) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 1187857) (lf 9371702673355143708688) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 1157559253780561928) (lf 99517816152213) (lf 99517816152213)) (node (lf 185823505580115) (lf 6567779557548658819084) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 9002893903664964468772) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462613) (lf 8043492070646436053020) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001528610995) (lf 1157554856673509398) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384981) (lf 8707556835206096961550) (lf 14564384981) (lf 14564384981)) (node (lf 68727329235005) (lf 9224263857341322543172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8191210140627843104918) (lf 9371927861033094037534) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105529) (lf 1157559257807093828) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 7305649324896429572116) (lf 6376087631) (lf 6376087631)) (lf 3195173))) (node (node (node (lf 92919001391241) (lf 3342701) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702695) (lf 9298122895628379537484) (lf 11879702695) (lf 11879702695)) (node (lf 8707800064226900869260) (lf 9002893888271801679880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 7305658335394219212826) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697043081) (lf 9371900831738748370960) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 945844441829752844) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400632852) (lf 7453286323483111211020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114751191) (lf 7748434242956652068902) (lf 17114751191) (lf 17114751191))) (node (node (lf 3959676955) (lf 7896044218846057807900) (lf 3959676955) (lf 3959676955)) (node (lf 12685107381) (lf 1157540563290570778) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 7748380186566983991310) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089211) (lf 9224434995226674561094) (lf 2089211) (lf 2089211))) (node (node (lf 160532187643941) (lf 7527109346167288709164) (lf 160532187643941) (lf 160532187643941)) (node (lf 125358017413317) (lf 945866983227408458) (lf 125358017413317) (lf 125358017413317)) (node (lf 17114587295) (lf 7305793440084505690132) (lf 17114587295) (lf 17114587295)) (lf 3162419))) (node (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 9372062998708729348180) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 5682236762817187397644) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 9002893898167406329882) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 8043492068447412797464) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 891801246435426318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 9002956940865608237068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114361) (lf 8707773021182350671910) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736280076) (lf 9371927859933582409756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 1125990077601628196) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 9224254820455253835790) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 12282306727) (lf 9372080992216517935150) (lf 12282306727) (lf 12282306727)) (node (lf 12101460473106039078920) (lf 7453115184498247565320) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810593) (lf 7453178242589612261398) (lf 1810593) (lf 1810593)) (lf 3522881))) (node (node (node (lf 5301739535) (lf 3359103) (lf 5301739535) (lf 5301739535)) (node (lf 102266796671155) (lf 1157502079175065608) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 6567716507153875517452) (lf 7583965201) (lf 7583965201)) (node (lf 1990867) (lf 7231871364596804927524) (lf 1990867) (lf 1990867))) (node (node (lf 118208171548823) (lf 9150548914451132366872) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622837) (lf 1157533965818052628) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 6124994650483552600078) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067032763) (lf 8707755013380910923826) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870927) (lf 7896044219945569435678) (lf 34636696870927) (lf 34636696870927)) (node (lf 516145) (lf 1157559255793827878) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 6124994653782087483412) (lf 6241820701) (lf 6241820701)) (lf 3326229)) (node (node (lf 12416524453) (lf 8043618185729653817398) (lf 12416524453) (lf 12416524453)) (node (lf 1486237360290627659) (lf 7453151213295266594824) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547845) (lf 8707664925995200561174) (lf 16443547845) (lf 16443547845)) (lf 3539273)))) (node (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 8855419042361449857082) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871749) (lf 7453232278088559411208) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 9003074039953478221846) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854089) (lf 7600878292670588829712) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 725162012774154252) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361377491) (lf 7748371178268217606156) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461493) (lf 8707755005684329529380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007061) (lf 9371657643955939688476) (lf 119309428007061) (lf 119309428007061)) (node (lf 16845856947) (lf 738678859909857306) (lf 16845856947) (lf 16845856947)) (node (lf 14564368585) (lf 6567779558648170446862) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792886373586534460) (lf 8707809066472044118084) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270367) (lf 9371729708147047514152) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 909835985037639750) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 7231871355800711905300) (lf 6376054815) (lf 6376054815)) (lf 3326245))) (node (node (node (lf 900812294652559497) (lf 3441009) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1433767) (lf 9371927886321861476428) (lf 1433767) (lf 1433767)) (node (lf 1695823) (lf 8707754990291166740488) (lf 1695823) (lf 1695823)) (node (lf 1080994217999302828) (lf 9002758790178584969242) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7674638256168252850312) (lf 9298275985030361579536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437260579666835947542) (lf 1157562552583929868) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 121510330785989) (lf 7453367388276404027404) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654621708502) (lf 7305793449980110340134) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 102815008792731) (lf 9297996768450533867548) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 1157559254988521498) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 7231925395697705566222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 9224471026222716846154) (lf 2105473) (lf 2105473))) (node (node (lf 125906229502117) (lf 9371864818334892130348) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 1062964971585765458) (lf 5302198343) (lf 5302198343)) (node (lf 761945) (lf 7748524305053594992660) (lf 761945) (lf 761945)) (lf 3309875))) (node (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 9372062999808240975958) (lf 11879702673) (lf 11879702673)) (node (lf 14966972559) (lf 7231763265011608305676) (lf 14966972559) (lf 14966972559)) (node (lf 1657395039200477232) (lf 8707755000186771390490) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 116560313417877) (lf 7896017195049270280216) (lf 116560313417877) (lf 116560313417877)) (node (lf 8120639543) (lf 945844441963970574) (lf 8120639543) (lf 8120639543)) (node (lf 9003002017000365523092) (lf 6051198666989325418510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 9002956955159259398182) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 7527046288075924013086) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 882796797234806822) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 9002902898769591320590) (lf 138003407855771) (lf 138003407855771)) (lf 3514795)) (node (node (lf 22542605918217) (lf 8043618184630142189620) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 6051171642093026263048) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 6125057705276382412822) (lf 2105553) (lf 2105553)) (lf 3227973))) (node (node (node (lf 5301854223) (lf 3539327) (lf 5301854223) (lf 5301854223)) (node (lf 133053390700723) (lf 1157506477221642248) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 9002686724887965515788) (lf 14027448465) (lf 14027448465)) (node (lf 16309182643) (lf 8707610890496253411364) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282224791) (lf 9372080980121890029592) (lf 12282224791) (lf 12282224791)) (node (lf 67624059232307) (lf 1157559254585868308) (lf 67624059232307) (lf 67624059232307)) (node (lf 14430036119) (lf 7453160223793056235534) (lf 14430036119) (lf 14430036119)) (node (lf 1144052860663513306) (lf 8707773027779420438578) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 52228882882575) (lf 9297996769550045495326) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 891810593559330866) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 7453160227091591118868) (lf 14832853205) (lf 14832853205)) (lf 3375385)) (node (node (lf 12550791341) (lf 9298077847537477845046) (lf 12550791341) (lf 12550791341)) (node (lf 13826097355) (lf 7453160220494521352200) (lf 13826097355) (lf 13826097355)) (node (lf 16712081637) (lf 7453367393773962166294) (lf 16712081637) (lf 16712081637)) (lf 3391821)))) (node (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577765) (lf 9372026955618059157562) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 7231925392399170682888) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 7305649328194964455450) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82208726765350394861289480) (lf 7527109330774125920272) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 6936804533563976614036) (lf 747686058225090572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133055538446547) (lf 7305658327697637818380) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618513076) (lf 8707773020082839044132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7969822190145161560200) (lf 8043564128240474112028) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094124085) (lf 801729254693158938) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 7748371179367729233934) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345000124) (lf 7748542346939895201862) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 8043618178033072422952) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 1062958374515998790) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 8707610881700160389140) (lf 14967070927) (lf 14967070927)) (lf 3424553))) (node (node (node (lf 221199) (lf 3539313) (lf 221199) (lf 221199)) (node (lf 12819226791) (lf 9372062994310682837068) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300559) (lf 8707773004689676255240) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734767) (lf 7453286331179692605466) (lf 17114734767) (lf 17114734767))) (node (node (lf 46731190542357) (lf 6715317487938654404632) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639143) (lf 1157507577135939598) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319253) (lf 9224254819355742208012) (lf 134704470319253) (lf 134704470319253)) (node (lf 139654218825910) (lf 9002893904764476096550) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 102265185861787) (lf 9298077833243826683932) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091053) (lf 1157516374705487908) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 8707664921597154050062) (lf 121510733439131) (lf 121510733439131)) (lf 1056881)) (node (node (lf 125356406538405) (lf 9371756733043346669614) (lf 125356406538405) (lf 125356406538405)) (node (lf 14430052551) (lf 1126015366369067090) (lf 14430052551) (lf 14430052551)) (node (lf 1827037) (lf 9224317874148572020756) (lf 1827037) (lf 1827037)) (lf 3359031))) (node (node (node (lf 94568470151309) (lf 3244411) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879653521) (lf 9372063014101892137072) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 8707502790911056789516) (lf 5436465225) (lf 5436465225)) (node (lf 1974449) (lf 8707773014585280905242) (lf 1974449) (lf 1974449))) (node (node (lf 47830836387863) (lf 9371765728147973521432) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 1157559254183215118) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 7305577264003856629774) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243499579) (lf 9224471006431507546150) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117288054694580748428) (lf 7822230222052832739358) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292335) (lf 909818394999078950) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 9002920913168100835342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408145)) (node (node (lf 97318121824421) (lf 9371864822732938641460) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270277) (lf 7305550239107557474312) (lf 14564270277) (lf 14564270277)) (node (lf 1982692) (lf 7453223278585886048278) (lf 1982692) (lf 1982692)) (lf 3162439))) (node (node (node (lf 96217938927759) (lf 6862891436130552741904) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412517) (lf 1157516372826439688) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 7231817308207136849932) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 7305712384087305895972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419859607) (lf 6641539521041959993372) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11584834534455804051482) (lf 1157516373765963798) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401673) (lf 9224047654872394416142) (lf 5973401673) (lf 5973401673)) (node (lf 1144052310303523002) (lf 9002956961756329164850) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 86441664369572614550798350) (lf 9371864810638310735902) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 1098976176418750514) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 7231817312605183361044) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 1523886) (lf 9371909859828724056118) (lf 1523886) (lf 1523886)) (node (lf 59928551710789) (lf 6125012661583527231496) (lf 59928551710789) (lf 59928551710789)) (node (lf 16711983273) (lf 7453376400973216923670) (lf 16711983273) (lf 16711983273)) (lf 3195219))))))
set_option maxRecDepth 524288 in
private def p35323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x281c4fe85050e86282433d87370d9621443a987610e8e28141ed861913f2186c4d687970bae1734825865307c610d2329c04500b622740ce8a0287b71d043a28a070f2e2a2c82883db0e8e28148258653106e1d4c3cf8ba1209e143446f8035133a17d40ed505185be0b844ce803511bd413e3cb8a8b0e821d1c502904b0ca620dc3a988510e8a281c826c7370d91194e3a08747140a1cdc329504b849e09444ce8033113941262eb85d3071e3ebc823c01107cd41163cb87410e8e28143a18a09074e27e430c83e3151540f609087970e821d145038747140a1d0c50487370bae174c2e68395071202ec26c81610cf224a436590390296214430d86190ea626b44fc8761086a016c44e8251140711bc05347978bc21d043a28a070e8e1d0c2e985cd0c661e5c50185050a1214344fe89f511be0e9c26784d1019a40ee332869e94071e5c3a387430c66185c3a08745140e282439b85d30b9a171481d80bb207a19e433d867d13fa275426780cd019e105c46f8929033615d419690450ea21e0c432814d0e2a04842ae8a03176314cc29a8bb0a08b1d043a28a0705c21cdc821c84f0d9140f681d80bb0c2e1d043a28a070e8e28143a18a090e6e175c1ca8393207a24a40cc8575065a40e438b837505be0b84432886d133a237c3a88757106a1e1c32c815108d611bc02289f5113a00d405c503da07602ec3a387430c6618d430b87410e8a281c5028737207a1b2c427885110ae1d443a9875710ca20dc3be904311be066c085801720622274128846f0cb1410e3a1874114121cdc06580c913fa27542b69041864e1c5a81ec2e105b6237c06489d4a0771e5c3a387430c6618d43a085cd072a0e2481d903d207f24a402e8164a07b185c3a08745140e1d1c502874314121cdc2e98395071e15d41968717207221941ba82df05c21d444ce88df106a047c32c803508d627d281dc7410e8a281c3a18a090ba6173433c867b09a627f281cc32d0aea40de3658717206b213c819c86710c940c62eb83950726016c05c502f8cf614142b686cb1fbf12bc7ef884e8f2f1e5c815502da0520e92815c7450e8e1832814c7dd1eea06c2813c7952033205c3ed4797a032409a3a7c7970e9e0e92813c7450e8e182a80cc7470e8618d43a08745140e28241c790270bbe19dc7e289d50cfa1d1c3a1863507260e3c7b3821b156a00b480c800b03e9409e33485dea04b214c43450238eb21dfa810c0091f5d407e7cf884ea03b19dc13b501b8ba60e541c7811b0006047a80ccadf0e82175c1ca8393151e02dc048889ca02f19d418c8276a02b0a0c0d850138a5e123a808c7470e8618ca2d5c7410b56176a807c259036607d2806c73d0a0216342de500b86ee1b247f387c89ff711e47fd4fe59fca0542804c7410c8d401e1c085c5032140162f283b2a00719c413b47298b7a1ca47ec88189ff306842be8ff8a0031eec1434fff83420ccc1ab83969ffb179c0df4ffb874e0f9a7fcc59f0bb53fae239859f1fe23fac2ed83f10a2e0eca7fbc1cd03e92a9e5528aa7072d3fd62e285c7072d3fce1d3857f08593fc62bb857907653fbe1f884589fdb1f1c1bb4feb88e63fac2ed4fdb9fb60dda7f5c3d308b13fa633882749ebf1d6441247719ebe1dc27f3c75310a13f962de878310ce206a7f0c5670b1a3f827f1c1a10b0e01740b14fe189fa12242de84ad10363f7e433880890431d5c41085bc9fbb170422c47fb877a00523d6c5710c3e082420787ad10461fea7edc7c51fb321c44374fd790ba1dc2752cea50a623a8a7eac01307cd3f4e2f283b09fa313341504fcf862607fa5a8c5f303812d3e5a78b51072d3f360d18faf0ba60e5a7e5c151050e1e1442987bc9f9319b42ef4fc78cce177a7e2c1b31f870cdc1504fc18bc2177a7dfc33704b20e5a7dec5ed0be610aa574cae915d60e5a7ddc5850e453ee614a81e1037d3ed60688fb501ad3ede1788fb58a363eba7d9c5eb0bbd3ec60d1851f02393ebe0d1811c8317067c1ad818a9f5b1fcc4004fa78cda3e9a7d5c4f1093d3ea618b81fe9f4f17cc2ef4fa58e5e1afa7d1c72f0c893e8639c872c9f3f219c3c14f9d8e7e195c1bb883910761f2a7cdc4bd09393e66337849e9f2f219c41a4f959002217e425885e9f270ff40304f9187aa0f0a7c7c21300bd3e36100805e9f1717c42ef4f898ce2177a7c3c67104e53e16438880c9f07123c402c8050d0e1d34423482790b6209a7c0c29d03813dfe27886ba9ebb19bc7ae4f7b8e861d047bd86751efb0c5c37c47e5902e1f923a7c74f0fb93dee0e187470e8a1d0c3a085cd0b8a19b437b86f91eba191435b86b90a4a0bd42ae84db055611247bd8f630bea2e727bdc5f516f13de633985de9eef1f8442e87fe8fe7212c3f94f758e9e1e5a7b9c7470e863d927b8c41907653dbe7a587fc9ecf1d1c3a18f668ed3216c3b44f6d84d23d842474f6b902e20127b4c0531565200e41888029ecf085431a4f65882e18ca7b1c49104d63d8640288170f6d3d7e42e87b09ebb1d143a0838f07021adc35c84f3059d3d6e0a580c69eb3030457b4f578f5e3d5642d878c9ea709fc1344f51897a035a7a7c7450e8612fc34e47b590621ed27a6c027016d1fd640b87f49e97216c3e94f498e8a1d047a3c4f10d6d3d1642e87e09e871adc16484f89e8321743cd4f3f8e8e1d0479ec2370c8d) (ReplayFast.packedGroup 6 0x1d6c3a9875510261d8441b8855014a196445a8a6114be294c1cf80810d96124c383870f1486296c2c78536873f01a416a819b0e8e1d0439b87610f9202941bb88b5069a01fc4e541798e8e1d143a187410e6e174c2e68a09140a281c1cf89f508d614241ed903f13fa237c0cd82e10ca226b4125861b0cb220dc3a9877b0fd605e408587a5079d05e60bc80450e8227f446f839f13ea175c1ca8393002e006c05c889c82f31d043a38a05073e27d42358745140e1d0c5048651135a186c39b824b0cb220e43aa881f0f9620dc3a9877b106a1d443d48783207e1e5c5e1867d13aa0cac4fe88df05c2066c1ed8509071e0e2410481a7055202ec067810702f224a2328c74113fa237c81f83db0e8a281c1cf89f50f2e1d0c50485d7072a0e4c1c78389207a19f44ea865313f24004154822b019e19440308017003e02dc4ce800b201d40063a38745036e06cc30a46518e821d1c5028743141218643a28a07073e27d42b889fd11be0b8481f83db0a1211ac39b80450ca2066c2e985cd106a20dc3a887530fee1dec207810b0f4b0e643afc0bb09b1194e3a08745140e27f446f82e103360e7c4fa85090e8e281423590010f4a011402e805b1252227412886530ebe1d843b187510ea61d543c1877b0f96207c0bc81088f4b40043a08745140e1d0c504903d0cfa27544fe88df05c21d1c502839f13ea142423587970bae17341c98389086a08ac1cc81a703660f3c4ce87ef049e07743ac87a4a07b1d043a28a0713fa237c170903f0e8e28141cf89f50a1211ac3cb874314121cdc2eb85cd17861b2c30c885513f21d543f69001079e40f41cc8434a0031d044fe88df073e27d400b801b206222724fec3db0e821d14503839f13ea14243cb874314121cdc1c983892096414c80d80bb019a032c4ea8929064e0b6c36589fd109e08ac3a881a72001414e1ed87410e8a281c3a18a090cfa2754827c0cd2035412e81f83db0e821d1c5028745140e1e5c3a18a090ba617341ca838f071226b430d8bc30cfa275406684d90552047c2f2904983e206f281fc7470e8a0e7c822503d808a1d043a38a050e8a281c1cf89f50a1211ac39b82e10d9621443a989fd03361d844948057113a094405349fd808a1d043a38a050e8a281c1cf89f50a121d0c5048737207240f430c889d00b627e21edc39f1fa61d0c3a08a090e8a281c4fe867b0e8e28141cf89f50f2e175c2e985cd071e0f6c4fc8435008a411c5e1861b135a016c02e889d125240fc16f82e105b6267446f89d50052412a823c7470e8a41162f1860a87b718641cd8b8a873f1e5c3a08745140e1d1c502874314120e7c4fc861907b627f433d8bc312d62e2c2f1860d0d4a1a740ea82790cd219ac5dc8b7d094a099c57987af053a1d245a4878d035d25ae2f783b287b71d043a38a05073e27e42338743141218642b887970e8a281c39b85cd072a0e244b5839907b622741288659106a1d443fb840f008a01444948165019e13344ea867d17850f6e3a0874707b6005c501c5d7072a0e4c05b89ff80f601f432549fb83660aa24b5c3db002e175c2e983e70e821d1c502874314120e7c4fc861907b6005c3cb85c5072a0e4c1c783890702003400883bf03263f3458789ff12d6037c46f439f87b6005c3a085d70ba60e541c9838f07120e041cf899d13f63fec0068011016e3f3444e801911bd27ee3a08747140a1d14503839f133a0b7c1ed80170e86282439b85d70ba60e541c789fd0cf614142b686cb109e1d4440489fb0c3626b4818889d0032237c08f8faf017612c41cc904693f71d0c3a08a090e8a281c4fe867b0f2e2f0c2f189fa873f280c3cb9045178618041cf89fb8e8a1d0c3a5c6650d390e7e3cb8a0303aa0ff41ed8017078a174c25083a71ff62e2c1cf87d30faa1d243a587990eba0f6c1e287970e82003400983bd00422b6c5b489fb00ea0722822c3db002e1e5c3a08745140e1d0c50485d70ba617341ca8393071e19e433d867d13fa27541d38ffb09b2033c21a800d002602dc807805e94070f6c00b87970e821d145038747140a1d0c50485d70ba617341c7861b209e26b4818889d140610d41f3804500ba24a4822903d0cfa2754009900ea08b1d043a28a070a020efc4ff503d8e861d04504832d0aea1d1c502846f04a206743a28a070e6e0e5481e503f8e861d04504832d0aea1d1c502846f04a206743a28a070e6e0e5433d8505207b1b2c42788510ea21d4c3c18761103a053c05185bd024205c4034900712d5280e3a08747140a1d0c504861b135a413c1ed80170e8a281c39b85d30b9a0e541c7838907320e9c4fe867b0a0a15b4365884f0ea2202425880bb023e237c05f903e82f3036c3a1874114121cdc2e28395070215d419685bd029e0ddc0bc8121031e25aa1edc7970e821d145038747140a1d0c50485d70ba617341ca838f07b6186c30c89ad13f2413c5019045086a011402d805d113a24a40ce82510aea0cb4329875f0ea21e0c0a78151017640f428688df20924146001811aa09f1d043a38a050e86282430d89ad0e8a281c2e9838f05be0b8416d9051133a237c4ea904ba01e003c7d74a038e821d1450389fd0a0a1d0c504867b0e8e28141ed861913f2186c4d687970e6e0e4c1c486cb10a21d4c3b08a0320622a3c44e85e304a21a94329822b03661832501c7410e8a)) (q (ReplayFast.packedGroup 6 0x9f457b8a6b05b60c9c17f80450e6e174c2e685c5177a1d2451885010d96213c3a8878310ca1d342678a2d0ada12240a88713146e250436b81530abd1d363a2874107260e3c2f283af07aa0f8c5d481f509be2c4c16686bc8e931eac0bd838f0ba617141c984db0e9217941d783d507c613e400781f48e931d143a08a3f0e8629040bd838f07120a844ef867d177a1eac0ea8a6b169a0b6c1938747147605dc30d87370ba617345c784cf145a06b4282856d0f1a1e5436587490e9a213c42887fd0fb61d443a984910742219440e846b0e2614ac2de47ab8e8a1d0451f8743148205ec1c783890542277c33e87470c2618341e285dd0bca2e3c1d087d30e921ff43f684db0f562ef4248852507f21bdc5da852f178d1fb63a087450e8e18343e0c5dd0d6d1eae2eb85d3077e0f9c0028f5c82ef05ec35287450e8228fc3a18a41071e0e240bb87ab054222545e147ab8f5607541cf47ab8d4a05ec5a487410e8a28fc3a18a410f5628b433d8bc307b625ac823827917160f142d883a08f571a940bd8b490e821d1451f8743148212843d58b8b0e1e09e433e8bc30bc640ea3d5c6a502ee2df40bd8b490e8a1d0451f874314820a7c4ef867d04fa2f0c2668af2853f0e3c1c48fd1053d1e9e1f183ae8e1f0e942d8d027035d0e7e2f1902a82ef0e7c2d8800f001605da2d8c6a5151605ec5a4874107260e3c3d341778e8e1d0451d85d707260e5405b88ab04a21cdc237865910721d5440f87cb106e1d4c42886a515b629a43a28a3f0e8629042e2838f07120e045878fcd032623944bf850d05c205dc0ba86cb0b7a1c3c1bb439f85fe01140bd86a50e821d143a185d30b8a0e541c08017000e000c00087ed161e2b6c0c98bc312fe178c33581690d3e1a7459982932036239406e80df02f228c413684f90926051a17fc17b0d4a1d043a18a410e8e28ec39b85cd0b8a0e541c98389070208ac4db824b0c360cac53485b111560e7c23789410cb2058c419883d02421d6c3ab87c10eca1eac00b800300021d9c0528b0f0326098c18a897f141a05d417f47ab82f61a943a3874114761d0c5208389072608ac4db861b0b6222ac5598b49071e2a2c0488adb00161e9e0fa8b6903ae26823b3cb7d071e0e04002800316d20b3c5878759856a05e22d8c3930bae0e54104c0b9036f000405a41838eb21d9a0bdc17b0306179c0de4183830605ec3a28747036d060e7fe817b913a01140d387410e8a1d0c520874714761cdc0bd8a2308d6060c4db81b50c15060e125861b0656082432c8f970f5105ee3a0817b0066258c455417b913a1a943a08745147e1d0c52087471476175c2e9839507260e3c0bd867d0cf6277c51681b3136e186c5458065019e047c57988e50206018c5878009016d05ee44e8045034e1d143a08a3f0e8629042e98395071e258c455817b128201942ba832d0366277c16d8183017602f44aa418383323f2a0bdc5d707260e5405b8069113a01140d386a50e821d0c520874714761cdc2e985cd071e0e2402b89b70496186c1958a6917862a2c10485f10f4e1eac0e0875b0eaa0a743c4886b023e2bcc0b0871711ca040c09085b1161e05ec0c1897e92c7023c44e821300c5257639b8929909e1b2a44ec6a50e8a1d0451f874314821d1c51d85cd072a0e2444e89df12ba258c0d98929136e250430d81651786033c33d8a2c92c7179c815495d8e8222744ef85e70e8a1d1c2e6839507120a740b28941125218324aac11f11c924a63a0889d13be1a943a18a410e8e28ec2eb8395072606cc0f889b701720e7c45548df8bce1d1c3a281e30c1922763a2874304f2179c81d87410e8629043a28a3f0cfa2ad42f387470e8a1d042eb8395072618340f880b9151e22ac0488adf047a191a44ac67d13bd06de0db860c91230e84447d0270359222e3a387430bd218ca3f6c7450e8228fc3a18a41071e0e2433c867d0cf6277c51682a90176033c066894111ca06642ba832d02a21434170810b0fcf1e0c43387788d4b178480846a18eaa20e2328c00b016d0e7e0a482010c36013c0338ab2848b0e7c122461590aa20ec3f643db8d4a1774350439f878a411a122c0db02f2037404080e1017617141ca8381048a0f6c1cf819287b70f1405d87470e8a1d0c3a0838f071226544c989850cf603045e18a8f12c6178430a81f105510e7e05d87450e820e3c1c4839f054619c435c439f82f202ec06d80dd01c20204122839f05aa1d143a083db149e03044f643db878a02ec39b865107b619643d2c8370f2f1d4c329c8510d9119463a38745178614de2f0860a873f1d1c3a287430e82298452f8a4d0cf6000454740818e8e1d042e28395070211ac236845f132222d45218081032509162e985cd09b2134c16a87470e82175c2e2839507260e041cf824503262644127825112aa222c01280b6848b1d1c3a0853713220914128895d00f6222a29bc5d30b9a13641cc87470e8a1d041e787ed0eaa21548268a5f048a09444e6807f11710f6e3a18741048a092c127825107b619f445d807f139d0f6e3a0838f07120f6c03f8895112227ec44743db8e820e3c1c489bf135627ec4cb439f873217141ca838107b60e7c0c943db8e8e1d0439b8991079e19643f58853106d0e7e034848707320b540cd87470e8a1d0c3a087370b8a0e541c0818f02420f3c3f387eb0fda) (ReplayFast.packedGroup 6 0x284c4f3831f0cfa1c42362c7410e6e0e3c33886b31f8a05e44f382d70cfa1b1230cc67d208116ee3a087370b9a17141c7850109fa292c2ad86771f8a279c33e82db0d9513f62b5900c895b1d143a185e90e9a13343a5449797022dbc1c78381092e2c4a09cc7470e8a04e42f086190c15125e1678758827304e42e985d707ce1d1c3a2853688c31dec429881c86d71d543b1417d8e8a1d1c01580290c2504e635284a10e8a1d042eb8395072617ac21383b110d604e40cd819d11ea22e401880b882731d143a0886b094217ac1d886a5084e174c1c781390b6616ec27e850714ae23d41b5812102fa00ac7d7417f8f1205fa0bec7410e8a1d1c52f87370bae0e541c980db021a03d407780b902f2264c45c834f02f90dae3a0886b0e8a04e427e8a570a0e23d42dd85b3094217ac3528427082e17342e283950712058c4a9836b0aba125c2ef436b8e8a1d042e985c514ba0dac27c866f09390dae3a087450e8e297c39b85d7072a0e4c06d810d01ea03bc05c8179132622e41a7812702fb094432c817d106621c43c441398e8a1d04435874714be1a9420b83990ada02ec39b85d70b8a0dac44a813908c216f209cc0bb0d4a0e6420b886b06d612842f583b1084e17341ca83890b6a04e40b184ac82731d143a087470bae171444e8a5d0272264c2cc8a4508b2239604486468273174c1c7813901a622ae01580eb1f5d22763a287410bae17142c78593148a264c0438458895b15b405d87450e821cdc2e685c5113a29742ae8561090e1b5c2568715204a202a44ec4a101761d143a087370b8a0e541c08fe10b26295c4c9818f01de034a230c46108de291445c84590106191a44ac56d01761d143a087370ba617342e28819103620743ad87510ea61e243c1880910ca1dec25884ad0e2a19fc24386d713da156c52e86dd0a6614bc244852b144205345958a5712a604dc27c80c91326036c47a817d06da041a1b5c7450e8215b439b85d30b8a0e241b5832d06420cac4a98a2113763f8c090813b026e29744c98593112a16f47f088191036295c3ad87510f1220240be84ad01b6121c27c48958e821d143a38a5f0bae1714230846f148a22e403e845890d70e642b680bb0e6e19ec28284b11012202c3a88753109e21a438b83710d951fb62f583b28ca312347b0826682f71d1c3a1874102f6194453047db8e8a1d0c33582930d3d1f4e81383a28f8302e445a47678be206fa34dc7450e86032c06483da849f093c2f1869a8e9b175c2e9874c8d3719943a287430d3e033c34e424f8bc6093c81546518c3a26f2127c24f0e8e1d140169044849f093c1cf87470e8a175c2e9838f0d360a742f88fb50022194234dc1770ece0184445869a8ecf1d043a38a028d371d0c3a0874714c2175c1ca8393071202e411588bb137a014c30e8ab2849f0e7c2eb85d307260e3c1c48381049e034c06b829d05261a6c7e680110e9b0f9c823469b82ee0e4c1c4802300c2222c3b3822b02f5093e1cf81770e8a1d042e985c5097e1a6c44580d10e9a001c0018029004613e403087c1049d05ee3a3874102f5093e3a387450e861d041c983890d3e06fc335824e8e9b1d1c3a285d70ba60e4c1c7838907023f3400883e720891a6e1cf829d0d361d343e9874980261d223e9c7470e8a0e4c1c781f50c191d363a387450e9a182a3c6c7470e8a184a3a6c7470e8a1866016860c849f1d9c115817b8c32187c4dc41778e8e1d140bd81770bc6093c1cf860d0bae174c1c9838f208e00b47ea81f48e931d1c3a285d70ba619461f3860a873f13344b5424f849e05dc33c817b0e8a1d0451f874714761cdc80d88e50a1a1b2c4288753106e0e7c32888ab04a211bc32b439f873e05da127c7410e8a093c51f41778e821d1451f8177049f0b7c3a689a082ef1d1c3a08a3b0e8629040bb861b136e0bfc1278057115611bc128819d0f1a054c05d874904c601143a28a3f0e6e17141ca83810fa628b4282867b050a1b2c59b89df10a2215c06487530eae23943b0877d020e028c06d8169031e25fa127c17b0e821d1c51d874314821e3405d82ff008a1d1451f87370bae0e541c9894100c206642ba832d02a21e0c32887511342184c3e3824f004e02dc03d8079138e25fc1a982df06ed1e363c6817b0e821d0c5208745147e174c2e6838f07120aa480d84d313be2394516867d1eb11e363a4826302f61d043a18a4107121d1451f87370b9a0e541c786770f1a17941d984bd20360aa447289df04ea14341708315050a058405e89408f1b1d043a3874904c60bfc3a28a3f0bae174c2e6839507261f6c4d0861305be1e3451684d90fa6018401380b7001a0f9a3e9c0bb0e8a1d0451f874314821cdc3e947db82f61d043a18a410e92098c17f8745147e1cdc2e985cd0e9a1e3451684d90176194403087d38196033c47289df0a1a0a12328c5d7072a0e4c1c780250ca207d2142c67d064e0a143d5c6cb0f76219c427478d82f61d043a18a41090e1d1451f8737071e0e2481780bb20360aa447280c113bd1d363a28741147e174c1c782e105ae23940bc802901e23eba3a4c7470e8228ec3a18a4102ee186c0bd8745147e1cdc1c783890542277c33e82db169a2e0413e8af70f5607543a48487205e28b425e8b8f111e0e923a4c7ab0e8a1d0451f8743148205ec1c783890542277c33e8b4d1702))) (q (q (ReplayFast.packedGroup 6 0x5f447882e10a1a066c39b8249137204dc1b9c10b02eb1df43ab88570d9104e63a08747116a01643a28a5f02fa23c4170850d008a1d0c53085d30b9a0e4c1c7845d002e006c00c8a29134e04e40fa81371372018c0ba86790cf629341d384d882eb1d0c3a0874714c20cac0d3874514be05f447882e10a1a011439b86cb109e1d443d48206826f005c1c783930e821d1c00c89a7027207d40d3874514be0b84286874314c21cdc09b900f13d619f43d5828682731d1c3a085c5072a0e04005800f039a2aec0c989cb00e2264209bc7430e821d1c53085cd072a0e3c1c4832d064e0c844a889eb143e05848078137001607344c88abb00e2272a02cc7410e8a1d1c52f817d11e20b8428680450e8629841c78389017601641b9832d064e0cac4a889eb1372054c0678fe300ae05dc45a846908ba005c00d80191452269c80790050c021d2202cc0bb0e821d143a38a5f02fa23c4170850d008a1d0c5308737072a04e42dc85750ada15c44a88a4d02ee054c067805d00b227ac4dc88b50cfa09241429007132205d4365445d8336042c053877b10a61d820bac19b10a2215c3a987570ec21f243be80a306ee05d408342858e861d043a38a610e8a297c06789eb0cfa23c42e9800d00023fec514904700362a3a09cc7410e8a1d1c52f817d11e20b8428687370f7e04e4006800b0d9202ec3a087450e8e297c0be88f105c214340cd80450e86298439b85d30b8a0e541c78381109e215c3a887570f061df427e810712a2054c0c7899101be0374529817909f20b3c2438263205e0a141f5ca4d019e27aa09cc7bf01761d043a2874714be05f4478850d0336011439b85d70ba617342e283950702064c4c888330cb221ac06f8a53113a116427c8a430cde225409c8839092612f452d842b02ee0fac22e8bb315aa3f940bd807312a2015c45a483982fa1d0c3a0874714c21d1452f8a4d01a619ec0a98b3702d22b7a09cc0bb0e821d143a38a5f02fa23c4170850d033601143a18a610e6e185c0648139002e20e452648958bae17341278f4f0bd217bc215486b81761d043a2874714be05f447882e10a1a066c022874314c21cdc2e685c51616041c43587790cf21d443c1886509fa1c4c4a886d702a6158457c88358a6a296a32cc7410e8e17143df8381072a064c4c880bb0e8a297c0be88f105c214340cd874314c21cdc44a8419106a294c06f8abf020e21ac3bc877b0cf21d443a986590f9225440a9805d00b22be44dc88b502de09241bb48358e821d1c2e28381072a064c4c880bb0e8a297c0be88f105c2143439b85d3113a13e424388350cf212fc3638fdf149920d62e285d30e821d1c0be88f107020e540c98991113a13e433780bb0e8a297c170850d033601143a18a610e6e21ac06e8179106a127480481d1002a005c41cc10b095a1de433e8838913b1d1c3a085d7072a0e4c1e08007077e290c05b8a29116a006c0398a72912b1d043a385c507020e540c9899102fa23c4127886b01be294c1fb83c1106a0fe2435c0bb0e821d143a38a5f02fa23c4170850d033601143a18a611626041c33d867d0ef2293441cc9eb0ea2033c3c184fd12a120d63a087470b8a0e041ca819313221d0c530874514be174c27c84930aaa293433d8b3715be05a458948338e821d1c2e28381072a064c4c8874314c21d1452f85d70ba6164c2cc859714b6290c52983c109f21164249855507e22934127867b166e05c456f47bf81761d043a2874714be05f447882e10a1a066c022874314c21cdc2eb85d30b8a0e541c9838f01b6003c00180090022041c3bc877b0ea21d4c3c187f7103a13f44a88153200e264436285bd0b26166452d8a4308b20fc41f4817708160e641f3878d0eb307d42f3860a8d8b1d043a385d707260e5405b88b50ba61714231846d08d2290c514817708b210641f3417d8e821d14362817c8e9b1d0c3a0874714c21d1452f867b0cfa293406689ea8e9721c43df417d87260e3c1c4838102fa3f32388c7410e8a1b1607886c381e61af2352c55f0dae1c4a32cc7370bae17343c1886509fa1c5c02285bb8c2e10d22dbcba916261d1c3a085d30b8a2ef427c853789be294a256c2e10d8e042c233c85706e3208c3be40c98e8e1d142eb85d301920f9c29b42418e8e1d041208646819317ac3a387450c1617ac09c87450e82174c0648467149d032609c87470e821cdc2eb85d3072a0e4c1c784ad0d4a109c7fd80b9149a2924457819d08de094432c8835106e20e43a887530eaa219442887cb0b76279c1b880c9209a0b8416b88eb02f203d47d740c98e821cdc2e9838f0a1a1b0c4758faf019203bc07a8945130a05e4196834f06ed0dc63a087370b76279c2db871706e20cb436589450a1a1b122dbc7410e6e16dc2ba86cb128a0b84362c0c911d516ee33e82db0c3216dc36544fd865a0542256c139095a16ec2f585d309fa119e7fd901088bb1d1c3a0846708ba290a27ec4db01761d1c3a187410e6e175c2e685c5072a0e4c52687ed082e109c05c88af033a11bc1288659106a20e43a887550f06207c27e8a4b0936156c2ae86f9024204ec4a28575065a05322ddc5eb0e8e1d143a187410e6e174c1c7860d0c6618d47b98ffb20622934457819d08de094432c8835106e20e43a887530eaa2194428881f0d8a292427e85bb14961b5c33a86f51f8a) (ReplayFast.packedGroup 6 0x298419680590bae0e541c980b5116a013c124820681df00d40d3802f0ea21eec3c187430e821d1c530832d0aea066402c874514be175c1ca839309fa03b44f5808f811e02660db88b4811f1d1c3a0808f009e02644dc40ed8cfa0b6c14340998366413c01b4035805e1d443c187430e821d1c5308575033201643a28a5f0bae0e541c980b9116a026433c867d13d603b427e804f137206cc3c687410e8e00bc3a88095006a2932076c7470e82025452685d707260e5402c80b9116a1fdc3c1874314c215d42e985cd071e02ec076811f09b223c41cc83a702ee014423480ef081d02663a38741005e1d4404a8a4d10ca1e0c3a18a61065a15d439b87130e2e185c04c803501d903be0bd8a6f036600644d340ed8e821d1c1ca838f0ba602ec08f88f1017a27ac2eb839300b202e445a8a290f1a025c0d9804f1371026636b87410e8e175c1c9839500b202e445a874314c20cb42ba81990b9a171427e814d00a2048417f8435074e28a404c84cd097a157c5de853314b502663a087470bae0e4c1ca8059017222d42e9838f023e29dc00d88f0812b1d043a385d707260e5402c80b9116a219440487830e862984196857503321d1452f87370b9a19ec28287170c2e025427e84b100a20e6421a82fe812b1d1c3a085d3072a0e3c05d80bf0129025e3a087470bae0e4c1ca8059017222d43a18a61065a15d40cc85d3071e054453780bb0036025608f88f0806b237c3a087470bae0e4c1ca8059017222d401787510fee1e0c3a18a61065a15d40cc85cd0b8a00d41cc83a702ee0144234814f1542102c0908f7b07d22adc2b08834806b179c3a087470bae0e4c1ca8059017222d4017875110ca1d0c53085750e8a297c39b85d30b9a0f9c3068035009e01444dc82ff036610d44f586170c3100d60088a98805f1d0c3a0874714c20cb40cc80590e8a297c39b85d70ba617341ca83930ef2213c01a89eb005e23c428682e10212041c00b80bb017e02e452688b50032006c4d38a29012e069c0d989b9009e026404a84d8813309241cc83a702ee11a43d640978e6e0e3c1c482a9012b19e4365402f8e821d1c01a89eb109e1d1452f85d3072a0e4c1c78389070200bc08d8fcd019a2934282809505be00a44d34095872a0e3c2e9811b0e9a1d043a2874714be024e39b86ca805f01643a087450e8e175c1ca8393012622d405c802f0062184a049c7410e8a1d1c52f80f314a6140440d878b0e8629842ba819900b21cdc049836d05ae05e480d80ed021a26442cb85bd0302026404a8a6e8127213c3a087470e8a297c0798a530a021cdc80d874d0d8d00d63e3878b0ef21d0c3a0874714c20cb40cc80590e8a297c39b85d7072a0e4c16d856d11e219642d985010a12294c514809301de03d44c88179069e0ddc0c08069016a22d401a809681270e4c1c78389070200ac7e640358e8e1d042e9838f06de093404989a7030200d44c880ef1f5d025e3a087470e8a297c32c85091452140452985b30ef215b447882db0f8e1e2c3a18a61065a066402c8737153203bc07a899102f20d3c1bb8181049a025c4d3803514dd19663a087450e8e297c16d874314c219f44ae456d85b6066428680bd020d0dce41d87a086571d0c3a0874714c215d42b68951019e29320bec7450e8612ec334869c8273214c3bd41378bae0e541c98083016d03063e48376813f179430540598e821d1c02c89ff004b1d143a385d7072a0e4c05b8027004a184a02cc0590e821d1c0be88f10e8a174c2e6838f071204dc09c809f005a07c430585e30bca030204fc139013e05fe3a387450e820e4c1c7860b0bce3fdc323409f827204dc3a08747116a01643a28a5f02fa23c4170850d03361d0c53087370b9a0e541c783890cb201a4005809f1486118c1b989cb010a26442cc832b06de09244dc900f13d619f405e86cb12a221340b0875b024205fa195c7410e8a1d1c52f817d11e20b84286819b008a1cdc19543738e821d143a38a5f02fa23c4170850d0336011439b824306570dcc051409f8cb2002c03481390e821d1c0be88f1116a16e409b874514be0b84286819b008a1d0c53087370ba6021c044899113960d4c121832b0146027c2da8469020605dc0c08ffb0f1229343ad867b109a1b2a195c7410e8a1d1c52f82e10a1a066c3a18a610e6e0e3c3b087630ea61d5442887cb0d960ddc33e832b13d6403c4dc46598e821d1c0be88f1116a04e42dc85d30bae0f9c2e28393071e194c22c900908320734031821303e9194e3a387410c8916e63a387410e8a17141ca8393071e0e04008800d0026064c0fa89910bce22743058a53077a037c5218073157d04e63a08747116a05f4478819b008a269c00c824d02721e342dc87530ec2029c04f846300d2290c1de86c48b731d043a2874714be0b8428687370ca511763a387410b8a0e541c083bd001a290c539819300e6264209cc7410e8e22d44d3824d02fa23c400c813700b21d1452f82e10a1a066c02287370002001c09c80a706e71e5c3b041398e821d1c0be88f10e8a175c2e985cd0b8a0e3c1c4846908c605dc5218459083218342f185e701830aa426c89eb0182293209bc7410e8e22d43a28a5f02fa23c4170850d03361cdc09b813908c611b45218a2908ba269c00c837288bb1d1c3a083bd005a2394362413780b21d043a2874714be)) (q (ReplayFast.packedGroup 6 0x1c5c0d38617045603d204ac035005e036c02c87470e82175c2e985cd0b8a0e541c783810242063c4c88125024e287c52d85610aba1bd407788f102361d3444a84bd156a2e3c5da842d080205da02ac035005e036c3a187410e8e298419685750e8a297c39b85d30b9a17141ca838f070219ec28280950242063c4c8812714b615842ae86d7090e1c4c4348753101612bc05d80bf00a902563a087450e8e297c282874314c219ec01a802f01b60cb42ba819900b21cdc2eb85d30b9a0e541c7824911e2046c05d814d0f0a1e1c3a98757101621b42588717073210b40bb824f08122ad201ac02f01b61d0c3a0874714c20cb42ba874514be174c1ca838f006a048404a80170192293412488f102fa046a124c50503320b8405f820982161f9c0a6417d8e821d143a38a5f01922934282874314c219ec04a803502420cb42ba819902921cdc05d814d01a61e0c0148751134e213c16f86ca8193025401a87470e82032452d8555024200bc3a18a61065a15d40cc80590e6e175c2e985cd02fa134426780bb0cf2093c0a684350f0e185c3ab886d0e2d05f606d87470e82174c2e28395071e0e040008007032613e44c88a5301be23c408d874d099a16da04ac7470e8200d401780c914b615540be87470e82025452682090e8e1d0401a81210e8a297c1c9838107120e3c01780db1f9a23c4170850d0e862984196857503321cdc081814d0f061d4482140958e821d143a38a5f07260e041c4838f005e036c7e688f105c214343a18a610e6e19ec04b809484131d043a385d707260e5402c80b9116a00bc06d85d314de11740288ffb05fd05f63a0874707260e041c4838f01b63f3447885d7072a016405c88b50ba61714514878d003616e454484f90a6e2a12064c525019105e604383fa819300d401780db029217141ca838107f6050404381928137185c0644055823623c201ac3e9005e036c02c87470e861d042e283950702063c4c8803514b6049c2c98a9d00aa23c406e8179013602f44f5817d1676081e33686f682fb1d0c3a0874714c20e241c086d70dba287c091c26d0639026e3a087450e8e297c170850d0e86298419685750332016439b85d7072a0e4c0a687830ea21de440d810b0b7a005c04d87c080ab1d043a383810b8a00bc06d8395031e26442c981270e86298419685750332016439b85d70ba617341c78389023602ec3a6814d166e1e043c3824f0eb61d5c409886d0a721c5c36b86dd0c2e287c21a831d0bde1f6a01ac02f01b61d0c3a0874714c20cb42ba819900b21cdc2eb85d30b9a0e541c78055024623c408d80bb0e9a053459b8787049e1d5c4368717006a16ea091c0550e821d1c1c085c5005e036c1ca818f13221d0c530874514be173406f80dd14a605e4091817d149a124c2af86b30df105f6170850d065a15d40cc87370cf602fc0a680970f05048e01787410e8e0e042e280db072a063c4c880dd01be1d1452f850d00aa14943a18a61065a15d40cc82f501de293433d80bf166e053457283db05261e1459087531ec6202c25740ef8e821d1c1c085c5005e036c1ca818f13221d0c530874514be1cdc2e985cd0a1a0b8406f80dd14a605e4249855f0d661b5c2ef80ef0cf219f426789eb0be609b414f40ef865a15d438990350d8d025e3a8892880ab1d043a383810b8a00bc06d8395031e048c4c84035865a15d439b85cd0b8a19e42f7817d0d4900be3a187410e8e2984196857503321d1452f87370ba617341c78389005e1d443c18865006a015404b86170c321c5c38a89eb0cf219ec1548a4d01761d340a688f10a1a0b8408387770ef61d6c3a9880d103a03bc4dc862f040e3dcc267848704120fc42498a4314a616542de84e108c6117c1da88b51452009c064420980aa1d0c3a0874714c20cb4017875110ca15d439b80970c2e1c541c780350e8a297c30c89eb07121c5c33c82a90cf629340cc8783017605341038121072a296c1fd81271322021c803420782421b5c02c87470e82175c2e685c5085a158425e8bb114b503be3a187410e8e29842ba8199005e1d443c1838f006a1cdc3a28a5f10ca025c30b861913d60e2419687170cf20aa405d84fd00b2175c1ca8393009e03ba04bc055005e1d443c180590e8e1d042eb85cd086a081c54c8003012a025c52683a71451081e10487410e8e01641c48393006a08ac4dc85d7072a013c10188b5040e2bea104c7410e8e01641c48393006a08ac4dc85d7072a2c3c559804f116a081e00180b880ab00d402c87470e820e4c1c48177040e08ac4dc817b00aa2aca103c177006a00bc3a888650f061d0c3a0874714c215d40cc80590e8a297c39b85d7072a0e4c1c783890c2e222c30c89eb055202ec27e805101df082445a4035806a17b47b3403581de00d4017875110121d0c3a0874714c215d402c874514be175c2e985cd072a0e3c103843507320e9c526867b0a0a12c405d80bf20a223c2103c03501de05dc02c81b700062a620dbc7470e82014401388b4830317cc1d940ef805e1d4443287430e821d1c530832d0aea01643a28a5f0e6e175c2e68a2901de293433d87170c2e054421a8177073605ec5c7900107b505462f983b081eb10c40bd817681df1d043a380ef01761e3407a89eb017a406c47840f5806a069c01787510f521d043a381b3137200043a187410e8e) (q (ReplayFast.packedGroup 6 0x1d043a18395071e009400485d30002047447b800b02f605d40be85f515fe040c53f417d960e040c542417595d617d4577409b872a0e3c01280090ba6000408e800b02f617943a387450b8a0e4c05d81750ce2183404d81f509f20a3c25e80d482eb1d043a18395071e009400485d30002047447b800b02f61d1453185c507020b3c504817501c229647ae84f882eb1434170819b0e6e05d4083417b8e8e1d1404fc3d5013d03d644783a281db0b7c0ee40bd8cde3d22017c41900c100b63e887ee804b1d0c3a080bd005e1d140168a2b08d61d1c39b80250c2622ec014825111ee195c3a187410e8a298c17085090e6e1e9205ec02d0e8e1d140bf8612805b1d1c3a187410bae171405e88bb0ca60ef422c802d01da4022016c02f0e821d0c05e88bb08de09443a28a630e6e00b401589a911ee0b7c28687a50cad03b605e87470e8a175c2e98393071e0f9c2f2860d039a07d407680f5029a17d453f8091154105365428091155503d6109841900c503b656885f5158d03264118764817b0e542eb83931e99028e128846f0145026e3a287410d6d02662aa83f8812f13341d840958cca024e2f185de811f17c47c040818cca177a02cc66b0bbd01562f785de80a301444a789390266245a028c05112f2049c50e4051825a04944c7403585fa3d8a017c7410e8a1d1c52f838900b217341ca802f12a2059405d808100a21a6c478819b006a005c39b850d0959014601a80810b9a01641c483950e821d1c017895102c6175c2e28393070200040028007000602d456f84970b6e064c45a899100e6290c22c83150aaa051a01ac08100b200d40288ab4806b00d402c87410e8e00bc4a883890b9a0e540b2874314c21d142eb869b00aa0f6c2668435011e026a02ac7410e8e00bc4a8838900b217341ca81650d360154047c7410e8e23c42eb8393072a016405c88b50b7200444d3878d0032117202ac7470e820e2402c85cd072a00bc4a88165019e2934195874514be1a6c47882e10a1a00d404080bb0e86298439b85d7013610d41cc84b1012e2022028c7410e8e175c1c9839500b202e445a8081151e024456f87410e8e175c1c9839500b202e445a8081151e17341c4802f12a201444788019134e00d40b2838f00160a14004849703ea0a3c06a40518ba60e3c02840358e821d1c2eb8393072a016405c88b5010217341c4802f12a205942e9838f049e2a3c01a89a7003223c4028c7111f5d00d61c480590b9a0e543a08747005e25440b2824f01022ad42eb8393017222d4547809115be00d43a18a6100aa026c0284081871201642e683950e821d1c017895102ca1d0c530874514be19ec33e83ea80ab1d043a385d707260e5402c80b9116a2a3c048800d15bd01462e6805907120e543a08747005e25440b2824f156a05dc1c98bc3045610240da8b8f076612f400680090b6d00d60bb80590e8e1d0c3a089b90c7205ec7b4402f80b21d0c3a0874714c21d1452f85d7072a0e4c1c78389070200bc06d805501723f3445a88f1006a05dc0288a6f0206006c00c8a951452269c1278ab50cfa27ac040863902f62aca040c393071206cc3009011045500d63a087450e8e297c1c9838107120e3c01780db00aa3f3447882e10a1a175c1ca8059017222d401a874314c20cb42ba8081011e19ec33e8a4d13d602547f98a290f1a006c53780ed009e02ec4fd89b8811f175c02c80350b9a10c430b87410e8a1d1c52f839307020e241c7802f01b601547e688f105c214343a18a610e6e40e2040c5d700b200d42e684310c2e1d043a2874714be0e4c1c08389071e00bc06d80551f9a23c4170850d0e86298419685750e6e19e481b4055806a1d0c3a0874714c20cb42ba80590e8a297c39b85d70b9a005c02a8a4d019223c428682e1011e19e404082ff0862185c81b408183321d0c3a0874714c215d4196801700aa293404a8081029e01642eb83950726014404c408f83321d0c3a0874714c215d4196801700aa293404a8081029e0324478874514be143417080ed017a27ac05d85d30b9a0e3c1c484d9055217cc0478177036e0eba047c7430e821d1c5308575065a005c02a8a4d012a0324478874514be143417080ed0176174c2e680bd13d60e3c1c484d905520664040814f00b2175c1ca8393074e023a040c7410e8e005c02a8a4d019223c43a18a610aea0cb404a874514be143417080ed017a27ac05d8035005e036c02c87370bae174c2e6838f07121e0c3c387510eae1fa443680930cf2134c26c82a3073203d417f83a7086228a430b82450e2a09b450f86dd14b6124c52980df01020f3a07ac7430e821d1c5308575065a005c02a8a4d012a0324478874514be143417080ed0176174c2e680930cf202f44f5838f07120aa426c85f300b20ff41d780f5036e0ff48088ab281eb1d043a3874314c215d4196801700aa293404a80c911e21d1452f850d05c203b405d85d30b9a19e426c838f017a27ac1c482a90be60ff41d784d3054600d402c870301de06dc55b83150aae1bea049c7830ea2213c3a08747002e015452680c911e21d1452f850d05c2024a077cb2b08062a72076c1990411032604a8035005e036c3a187410e8e29841968575033201643a28a5f0e6e175c2e985cd072a0e4c1c7838902361d3406680bb13d605343c287870ea61d5c3de886d01da) (ReplayFast.packedGroup 6 0x178431a86331033086c2164817807a2ada40acb990bea2d8a404c6651011204e18d814c901f40a41d0480d8ca61124012480b83aa08040d648098bd2177a3fcc4db0e291fde251848a8fdf086c0fd47eba06612c23f4c52f09211f9e18d81fe8fc30fc42ad4375862a07fa1a8c01303e90d0e20f83f68273137c391408b86860d541a8897d13ee022c07d8192814b067427084d106d604e405283750215057e0af8163067203523edc5770ac11f460ff83f701160d940c847cf8a2e143c1e147cd87a60ec23e5cacb159a176a3e4c6730aae12723e3c5e70bbd1f162ab877c8f870cdc12983968f831bfc37c857b0f111efe5588aaf072d1ef65978b2d072d1a6633386990df91eee25186868f73128c6d047ad88060ffc64e47ab9a6e0f2c5ed47a99fb61a6a3d3c4a10a4a123a3d2c47d050d1e86255878c8f3f004c0068d148f37004c0068d2e8f2f40641d2478d87fe0e923c5c6ff0dee0cd42354789867611aa3c3c2ab0e3d1e162f283d5075d1e0e25c849c8a9314f42a485da8f033d543b8477f8976126a3bec673093d02a6054805e8ef705040d081590bb51de6253848c8eef199c049477587c63f4a3b9c2e105591dc60eb81ac8edf11c41d7476d8bca3f4c1d7850f0afe176a3b5c5e50bbd1d9639586f88ec70a04133476188fa02da3aec52101a91d6e14d81c0873b3d2c1ce475984ce1a143abc5050f5d1d5621283b28ea70d840c9475187fe0e823a6c7250c991d261ff84a507491cb67b587948e570cfc2354727894e0a043284723894a1c42390c27f0e3f099c38ecf5703611c6e3eb87178ada189a02ac66700a91c56251848c8e2719d418c82748e23123437acf6f074919fe33f82688d97199c7c546c982a60512363c2670ee2039a362c15301ad195632a86a109c100b6285802c8137066c04d42d78a0e0b5a08ec2f1023906de39d81b68d670bac7df46a58e7a1b2a0ccc73d0d91053e0cc814e8d371ce439546958e721c9a050c19d0141029e0ce80a68217066c08541078336041a084c19b02111a2639d87128cab1cfc32a46598f861ee232bc7c30ee918663e1876e8ba7205c3b945bd902e1db22ddc83b0ff116e6429880e8b6f214c3f545b390ce20522cac8311089164e418876a8adb212c414453790ba1d72282c85b108113f641285bc89c3207c2de44d1903a16f2258c81b0b7912be40c85bc86ef1f341bb40a5833a0292122c59f048909263a18248850f069414340a3833a028a256c5171ff5125e175900e89131d0c7dd448385d63f1205cc1a5017102ce0d280b28163069405840b7834a02da0b0c1a102c102d60d280b482bf06840af41638342058a0c9c19f0325063e0cf818e823f068c08f41198346046208dc1a3023511ae3a18722831b067c0c64191833e0642234c7430e4111863a1871e88bb1d0c38e440f8e861c6a127c1a5049d102e19e8fe287d7076c1bb87c90563214c3cf42ad86ee16f47af87ce84c31f141bb420786ee1f443e7420583a207fa0a6c21b03f900963a387450e82175c2e28393071e3cfc3228647047a116422e8261081611a40128ac708c21774306814d03fa000c0fa821300722a820a6c7451e7e1d043a38647047a175c32285c508b21174130840b004a11842ee860b078a2d9c5aa8b5b012a2dbc1038b7308d210dc3a182f503ee18d45b48703040a21743f083bb09b61af4155826b0f721f0c42488630dce1224343814d07d508163d88f5304d22cfc0a6c2790381009679f87410e8e191c11e85d70c8a171422c845d04c2102c2348745004a177435c80fd0d6d00962eb87410e8e19142e28647047a116401281fd1e7e117413085f515a2102c23487450c1618341e281d5040a21743ae82ad03e2084c542814d00410ab61c9838f081d08160ea87410e8e19143238f3f047a175c2e2845908ba09842fa8095175200940fe820108162de4568878f03562d1410980391555009679f87410e8e191c11e85d70c8a171422c845d04c208b42fa8b9d08162de404a8ba9040e2eb453384690e8a1d0c39b85d305ea07dc23585dd0c16183431a81d517421c0c01284830f621ee442e87c30f3620bc43181c90dce0ab415885250a560fe439683fd000621bc313862107ce21c412584190f8a2aac1028376890709a47a9827903822d12235c5df0bce0faa1cac52507f109861ca83811eba19bc2aa831504ee0b2413042078e861d042ac820688d31d143a085d30b8a0e3c1c082cf09f21af2230c7450e820e3c1c086b90d6e03f416741ab84fe06aa22ec7410e8e191c11e8f3f08ba117e563803f163911762fa8ad1007e2c9a1f5c393071e0fac207c00303e9102e3a287410ba617143388f430d710fae3a387450bae174c309860d0bca000c1f3436f8aae1bda1b6c55507f50d060ea861286571ba47ca849081df03bc59942ff946a28cc30d89b285af066405f82dd021500b608583cd005a1dfa14fc6890d2a177a143c25b01690a1608980d484c3051c24f85a903250476014811c849f120c13080b684930d04390424588e23fba104c4790af2176a0e6c73f0cad05960d08164836f0cb438a41b58bca1e9a0d9c5eb075d05fe2df85c3086105f628885a508e6176a0bac27f0506369a04dc2e10a1a16f42308106804b026c01287470e8a175c2e98393071e0004006800b07ce1d64309409b8136))))) (q (q (q (ReplayFast.packedGroup 6 0x3451688f5008628ce58d85f5164928c6366869e945f19bc2ef4a2d801a002c5168a1d007a23d250eca1d153d28b60d081a500be086c0d0819f027e171c2ec85cf08560c6c2ad8a2b8cde1daa514c1a5033e06840468a2387e201824aac1a5083e2552510c5e30d9a184250fc201036128762fa8aa89427107c31c86ef07f1283633a83050df1282611381c0940f0a3c7fe48878a66124243cc88701ba21e2502c25108de0732277c47308b106462d7819281f719dc07d82770317062c1ad819109de281207dc67706c203ec0c88a058b46127a501c533091d08961fc843b088e2034111c57d0abd087e112821f054d087610e8223054d27fe24689fd9ede0e8a4fdc44f07ed27e631f81d293ef137c24649f58c321f724f6c4a101a527ae24080b693d3084c0fe49e78af611a24efc20b0422078c2f381f703a60d5c0df82e3054d10ce2f384329397084c4e549dd842a17b431b49d585d20a9a4e7c5e71f9127362f88080939707ec0fe883f132d26f62c289bc938f128c49149c58426085421a436786ce0d740ff451d8a3a14640a849c386be0d5c0ff49bf8be626724dec88b08d226ee19a81fc93730fdc2f9818107f20ebc28b859f0aee11cc1cb495d8b3a25724dbc2e7059d26b610a85ed0c75265e109881f1322265c0e049ab8e061a1a3f5c7eb0d1126a611681fa933b07f40fd81bd03822654197899c932f0cbc4cb49a7863605124d0c1fd03f626761ac899784aa0a9a0b2c58702c926560e082eb0379264e0f681be9323084c40f82eb0381263e2bf8396930b06f419b81be8867078c0de442f8866172c217497f87960e824bec477016d25e62cf85a5093d25ae0ff833103f52596117825d03f5258e11b81fa92bb14441044957846e1f9a184c30903f9255610d806287a710541e9839692a70b944a0495183fe25040fd40fb86c203ec4a7c5a90325251611b894511ca0d6c0078192928b16b42d7864c9283096419882a692730b94153493789560e8a494c19f03420c5409f4923874a1e667b7848e8f031e043cc491b8bea2d4a473c1a10346034a466c1a5033e068c473887900e6233247bc677093523d65ca85f516bd23c631a8637067623ae2c2846091cb08dc0ff48df8b520632461c50f117f16941cb48bb8e5e1ada45cc67504e922d61ad85a3027a063a457c33d02c12276279866f093522560ff81fb0662096c115488f882e0fda445c33f0c6211a2290c5210a2a1af2438c5210235180630085de90df17e42ef486b88d221a63bb846a8d171a2c2ef486787be1842432c55307f1217611b87ee90b7109c1d7483f83f60d640fe48358cb6192240bc5cb0b9216fc005801309f219bc40a880d0afa160c24e48158af215fc24e480d80ca018412d80b68fe317240ae84b90f87035c06982ed1f5d10a62f084290ef7196c31b476d883a0fda3a3cded094637a2012c0250f851d16012876c8e8700943bd4549804a1522104c025041105f6012817c8e8300947f546b3804a3fe2311c0250d65176e0128ffe872f00942ed42a7804a0e5a152c2a707060a92107c20f03f50e561fe83948c43188c31082010e6f0ff441a4729817a263205fc9e511b202fc4914653824e24da2ebc9c3138a1b644e045cd874a171680c88468b6309e434345019ed6211a22fc1b1077b1cb424743938cb209a21c7c5b107450e2620c81b4870308040fd43518cee127a191c59b06aa1ca217fc4a30e210b6e48680dd1185092e48080df117d09062ab8140833b09fc4f4417b894e27920bbc31b03f9022e33b8274804b022c3a387450c1600941de8652826f0ad413340ef9e8a0eea05eca1b024a2532045c80d01161d1c3a08645017a2b5422a8241102902f62eb87410e8e191440685c500d211642ee87450d6e1d043a383c10c89022e045880d0bae17340778fbd042602f40fe40ef8e8e1d0401286450e8a0ef41a88612817b022c01287470e82191c32281f700c6001c09b408b8e8217743a1808b0df20c6c3a08f7b0e8e191c79f823d08bd022e2f380bd0b9a1714406808b0ac20e240b1817b0bae10c43a387410c8e0e4c1c78381045603bc0ce8177169e2cec55b8203047a246c0c8812712ad05de0bd8389072608ac0bb87430a6a1b6458c89b504062a720cec7470e860bfa077c17b07120e4c11580bd0b9a1714406808b0ac2058c2eb84310e8e1d043238ab316662f1429a89b3127a013c11e80b5114d02f6045880d02f6010c077408b8116179442d408b8bce217440b8679101a05ec2eb85cd086205dc3a387410c8a10dc2f2808b0e061b645c583ef004a1fc47a583a5094602f2045c80d02f6175c2e6843102ee0e241c9822b0e8e1d0432386450e8a1d0c39b85c5071e28e44da8a3d049608f405a81fd11520c540ce846f054207344ee883f106e0b6c19182071fce022c0cc8501145d21762f1885c90b70e4c1c783890702216c2018aa707fe216a42ec03d1569216e0bd8b8b08022aca429cf55035d214633e867b0e1d212e7f384d0908b128c1d148418f6a099a41dc15300c90d461c9838f000e0d4241ccf55036120d60fe83f905ea149437340358a6600d2419c56d0c4920c64b7896501c22322414c43507ed209620c83f6904710d41fc40bd817a2ee240fc2130379206e100877082f7206c0bd8024903b0a0c0d7481b901a1d1c3a185d70b9a) (ReplayFast.packedGroup 6 0x29763d9880104d2123c13c84a101ad296e25283a30fb2200c51c4a59862a07f252bc23904620a9a529c27505c609da526c21b0fde109c03d8062949709f4523c1b104d229161008a4385ea07f24a9c5ed1339230e1ab81c112a61d9a3bec4710ce62054339877d1186127251fc4b31fa528e6252848e943b19bc2a384f1072e1f3c24d4959896a139c24c48f58b261e4a446c52f10f3123c3e5cf950dcd1efe447859f07f1157611e87e685b70694030406d8f7e121c2e785c700da156c2ae819f03420c6c09f406d808e0fc451d806d089e011a036ca1d0f7e14945118929111a0ed424385d50b8e06940cf81a1034604fc17a82db152628e427c8a9709be23d47b18879153e1f2c036823712b128e60078a3885b7288c0d0819f027e0bd4494888d00720b6c0078a3e85b700e41da84870baa171c27c8abd09be0b6c7b14a1d943a11240234a1d808e0fc451d844f1439288e5118039007e2a6a511ca9300762b024c0c2f504d1255611b86488f9706940cf81a300d6038c43c424b89b63d8a05fc5f516d9011e1fb83fd012a011c3b585df0bce178451487bf090e17542e784cf071a06841c381a30a4a02fc5c68add007e2cd449482a101b22bd409cc4a5124502fe2e7838708d61efc24385d5099e171c1c681a10bb2068c29289c70f962e245a0803f164615644948b9113020a84381827f01b202fc576404787ee0ff43df84870b8e173c292866d0abe011c09c81a5034200bc7c78f8d0026121c2ea85cf099e068c0d083870ce20e3415080d9000e26040cf824b07860f1409f82f512aa2e345768b41050228b24aac9c716962db45218a8c8497121c2ea85cf099e068c0d083870ce20e3415080d909b6092a09cc5250f7e0fdc1fe8671034a06842e785c7090e19b42af8047005e26041a18955027126065bf89c716e925562ee85d5071a06940cf81a10bb20e44007813f0006017c1f38f8f03ee07d430886a70c9904e624385d50b9e06940d0802f099e0e1c23085c7071a068c27c8f8f054203644aa8139171a2e445818b8915da137c38184a7148d04e64e38b1102722bd24aacba517562e0c5cf8b430946233613f88998e063e0a125c4910ffa3d547a5824b171a2bb480a8b4084970e9439184a315e9011e33883f707fa23340cf81a1001a00444468047152e092c09f82f51ec609ac26d87b7078640641e283d507422a92125c2b500262a7a023c039157a011c15a8a4c808f00e455e8add090e17542e3838d034a067c0d085d90b9e0dfc0d1895509b60f0c00983d5059e1f2c267824b0946011c44c4955833e06845118f62919b19c424385d50b8e067c0d089550016223450e800f09f2233401c8abd09be12444038659148a0b6e0d2819f0342068c16d48cd943a2a4c54b84870baa171c0d2819f0346036c26f84f9092223344038659149621e406e806f1301292e0cf81a1148b288c1354a1d955200e4567495592aa2aa401c8a29159d255633884870baa171c0d2819f0342068c2fa8a9f16a600e45628009027e13e457e82f509be0b6c7b148f589be0ad47b1488d954600e456442db85b6011c43c47bf8f7e003450e47bf91ea1efc01d803912a91efe44688f5152600fc3df4a1d911a291401f803b143a2a4a522c88d11ea1efc522803912aa002c52585551481292e47a888d0f7e00e44aa800b149317d45b24a45948a2e6a50ec00b143928a60d2819f047a113c046495595ae1554560488d91ea28a444689550aaa00140038a491482223451480071492001401f8a3f8bea2b124aac1a1034a017c1008a291f1e067c56b8b47007e2cb44948b7b12aa28b4511c2f5027d25560d081a304f209f40688af0911b292c51488f512aa06940d08f8f147e288c56b803f165a156444649a38e0612ac1418686911b2efc1c385cf08d21124446801316c922365438bb7168e0e340d283910386075c0fa888d0e0602545dd488d934601bc4464a23949628fc51488f5034a06847c78a23007e2b0c538844907ee0ff427881a503420f0c00983c500be2b141008a42949b004c5624a2391ea15545258a3f034a06845268a23163606940d08f8f14f22c5c1fb83fd1f1a290c1e28a4f89e20f0a526ca4b002628fa525ca2911ea06940d0802f0baa171c2ec85cf0f962e1c01f8555164528fe5148a490baa23d40d281a1005e17641f389551f1e28fc56b8b47176e2a1c01f83cb165a1564030805f177e0ff410083a111221f5c0ea856d0c4a189c32787030c1e178c5dd4a3f945229242ea88f5034a068401785d907ce25547c78553147e00fc5618ad914e22b841e5806100be0ff410083a111221f5c0ea856d0c4a189c32787030c1e178c56e4a3f8aaa154c2ea81a5034200bc2ec83e7162e2cc459c8a3f00c2017c1fe8201074222443eb81d50ada1894313864f0e06183c2f18b34949323d45678b9b007e29162aa8b24945323d411e8a289487075c4484a418bea2c6a3dfc38d070e0e441bf87bf0aaa2a6a51fca3f0aaa2e6c1e58a86947f2c941e58a78947b06940d0805e947706940d08060945b1c7413448f591ea06940d085d90b9e28ec01e8041152628b456b4a3b91ea2ebc5698039155a06840d285d90b9e28b63378fc10ed610ac03048f5834a0684516800b001a018447a803d143928e62fa8a9e91eb003400588f4946f09f41344a2d8016)) (q (ReplayFast.packedGroup 6 0x42c3af890a817b19e4053819f0342028448a81a510fa068c45e838d070e180c303891311f20b8433e8019049a03b447f810b034e02ec15440a7833e068c0d088bd0a16143448286031225028e04e819f013604cc09681a101422454190873b034a21f40d188bd00e606542da846308da2424482863d0c82180c02888fd12260d2c12182e10f51027604d819f034202740958902813b04c404dc19f034202744b8809b142e028c1aa835300a218fc4e040a383420274498819f12e2026c50b80a1017a0cb42ba81a311c2029c50c850d05c203040d288a100e6065405180510b361a6c43a88771042081c2318243141e19044e040a3834a22840cf8971032a18fc31e89c1141e090c2cc84630559026e0d1809d11c2029c50c80c1034224c40d288a1033e25c40ca83870b9e026c43580bc8137094428682e1065a026c0b9817102da0ddc0648371056d026e196857508de094428682e1055a13f40b7816b0306028c0a5809a814f030404e81a311c2068449881a51142067c4b88073032a0e1c2e782f9014e0b7416a82d9133e27bc4eb86050d5a285c028846f0b3606dc2358609017a282c2ba850b064506de0d188e1034224c40cf8971032a19e4349868f142202f42b785070fd5030604e819f12e201cc0d083870b9e1cec53688690179029e04e832505f20bec0d188e1034224c40d288a1033e25c40398195070e173c1c883771fda0304064837104c240cc1588a0b069e267c00c82d714220d2423580bd0c0615d40db81dd142e069c237861b014e26c4022822a869f027419282f905f60daa192c19f12e206841aa834f00a21ab44f742f983420274498819f12e20e1c2e78325065a275c17c80bc86d7068c47081a112620694450819506ee09843048a0a84c30dc4064850b04c10d2633c868d017a15d434442fb834a22841268251133e181450b42f98d1e11aa130c01b08da042c0a580a6813b04a404e416989be124204ec1a1013a2534050c5cf070e21aa04ec19f0342243c1a4836b064202744a582e10a1a1cec0d081a5110601cc0cf81950332213442c8fd9040e090c128891f129218fc34a8050813b1c041b5809d0df601cc0d081a51106067c48780a11522006c00c893b0c122462050c00100062b840b48b14813b067c0d0890f06d601cc0d186ad0d56249c07f80dd0e5e2c52039c19f03420e1c2e781a30dae11a403980a10d4e1ab435580ff013a098417e836b05f6049405e8947124e038c17c42fb833e068c07f85cf070e1b5c234898d12d2261c07082f9961a2c043818271152a2c42130c19f034603fc2e783870dae11a44b88a1b142a27bc0718b0d0e061b34588409d8dae173c1c38469033e06540d185290a6614b417c82fb0b2e1cec04e812709c220c44b7850309a216e4271409d8e76067c0d180ff034a06540d0890310fe249449780dd05aa0d3c28184e3161a20447c2870b20460984257809d02110be60cf81a10bad028603985cf070e1b5c234819f0342028417c85d7826604b436e891485f306940d085d705f21384093887f08de118c499863d12590be617c82fa8baf067c0d08975024e24d22cbc19f0342194a270c1a5033e2214237846312e618f44b642fb833e06840d188c1024e232217cc52d0a52065405242b78146052c08340a18dae01cc2e7838708d2067c0d080a105fa0be417d84e1056e252c092898a856f0dac0d2819503421cf4170850d0332213442a88590e961a8410385d7014a1b6c09285990b2e05b44418943128e0adc12186430d6a247236dc1a5033e22245028243131218fc4ad45d7834a067c2eb81251112281423189890c7a260a2ebc1a50342220c5028463129218f44a144e18b9e0e1c36b8469033e0684270894d0e0a1c2404a8bc089c304942ba898c86d7067c0d081a3119e049446240a58e7a0b84286884b033102860d2819f032a06840d189711142286c49888e114321cec2ba82e10a1a066442a88570d42281450b863d141e1664231882080e7173c1c386d708d206940cf81950342068c02887390db625dc4b888a1143624c4470859b0aea1b7c128824d0486285c4cf85d70c0a181c3208a191416283c286801b08da01cc27080a506d6052c05046df834224c42e783870dae11a450d8575065a067c4b8859b06aa1ce40ca86df040e21dc7d046df833e25c42cd81a311c206944508739032a0b74170899f1432181450b846f0c120734505883d0a16208236dc19f03421b7c36d872892ef067c0d086d90ca7194c4bb4a89834a06841c3839100c208aa506cb291536100c598430f858e19c41398671058e1cbc50686b91f4a0bbc5468a890dee0c3c5458a8e952b1a442ef4a8f8b3a0bbc28981d30026003c11a85df09f20a9c348849311ce179c1544a8d8e5e0b1c3388a89061e283435c868f1516074c11a8fc1054e173c3c44a8b858e19c439786b90bfe177a544c2c7200528361828a0d067609c2061c0c307492a16129822a92fb01940308005041a25f253fcd1b14ef17d468a4a6f94de364c2528e8e94e715f44574a6f8946129c6c64303860609d2535c30104e929a62ce84f8823f0bb4066851b023d299e02e81648173096c05c44c78a36133a260c4c1098e0e5a531c41707f1298611e81fe94bf0fe423883fa92730c54147826f04ea17741ba81fd037e094c1af82111271) (q (ReplayFast.packedGroup 6 0x1d61fc83f700ea019a1e9c55310ca013c1e7c41d0f150dde3e784ce86e314541e1436b87ee0fec1fe852512450d561fe83538e360e921a7cd1b05ba348a1a6c4a3094a339a17dc44909e20f0c1fb876d07f611e450e4047863e011c17d43479ace2b841a040478bea0c9c5678449008e0fea193c31f0bba0c9c1a3434b86020a9c15e8272869314cc3e58a02868f0c7c2ee81ff03fa09c411d821706450be62ee872f062e1be40fe814d05f10bee05a85dd19de345456282fb1a5e0d06045832784e60c96185830106470af4153431f841a08cc0fd42fb9a660b746958d330bba066c69a85e10e5e0c5c37c81fd05f31bfc2bd872a85bb11241fd83f70a4a0ff44e3419b8946137c24685e110021ff4698856d10be3d547a585050e060e8c1d286810c420f1430e86c10c9e0d040d64073833601ca016c19b005902960cd80a485af17c446142d586b2265a15bc3d107a504262388108856319a43bf42ad882e1efa130c5e510cd0946007881680a7143402940978bde025a126c3df147d092610a8952848719b47d242078cda22ea0eec2370c9904760d1811c839b0cf453341b78bda28220c8c369032106762f5885a832b0bcc43841838b0a222a0b9c5f3075d05c62c4824882df0ff41fb416d867e1604234416b8cb61832084c5cb0ba211cc1d783ad0bde134a060c30114ad02f62b285bf0ac502d633882c904e5028e2bd846081370cd4376846080eb11dc05b80b500ca001c1224051870e173c7e0846a803300740d2819f032a06840d1890f10fa22f405e805100ea24542b5809b0e762424231858f09fa408c00c80a51225006605e819f0346068445e81a510fa1ab43558901121a0b5407081090032006c47c86091209026e0cf81a1121e00740288075122a15ac05e81a3117a069443e81950c7a244439f825108de190c47e809b0bbe028c48986ad0d56240407f890d05aa03841a6858d161a0ab4386832716221a4447f409b8e7e067c0d0805100ea24542b580bd034622f40d2887d032a1bc433286af0d62243448080ff0b1a0384588809b0e062c52051c19f0342177c0d188bd05c2069443e801d121e014431e891108de094403a8915017a073441e883706e23f9c35285e50182006400d88f90c02241203ac3870b9e1bac234405385c20662028c19f0342069443e805108de118c051891080a3067c0d08053122a15ac39d8617017a069443e819500a218f4488809b0b1a24343578fc080a3067c0d08053122a15ac39d8617017a069443e81951212163c028816a80a71bac0b640518342067c48481a3117a069443e81950c7e23f4046824300ea299402985df0de205b40408ae10d621a9c48a8add0e0e1c144808913069a0142029c1a1034a067c43e862b0c5223ec033890700a62a4a0b6c3870b9e2024230416b813624420a5c66d1f81050e13f8805091904ce2f0865b0c1504b639786fe8217190c37d401d833e06840a181ff047a00740a68a2281db196c32340a78cde3eaa050c6711f81027622783fa81370944237865480a314343b9404f883e0fe200ec01d014e067c0d0814300a2027404d81a5070e173c1008067153603b4027893d1256028436b86dd08d224fa076c19f0342050c02880a7034a027404d889f114e02840d283870b9e1b5c36e8469115102860cf81a10286014405381a5166208040338a9b04062c5c05083870b9e03b200ec19f0342050c028809d1652069400e8b171f1e00f454d40ed96721bf4365846a803b029c050819f0342050c0288b31013a026c1c385cf034e00742358b350dfa2ce43818a89136900760d380a70142067c0d0814300a2027404d801d0dfa2ce454489b3136a1b744d740c98bc61b3430540c38bc61b34306401d814e067c0d0814300a22cc404e8b29013606941c385cf03461c042348627105a20bc80c8f7500aa2c8c3c683a1035a06c425083c503aa09e401b80d914f22b8c00e80c31101029e2e7809d0bb210ac05385ef0142177a053c1a10bb2173c04e8431034a017c100819f028601445988f8f162e028404d8387034611ac59a86fd16721c0c313882f10563dd42ca901515c6239c25085b101a102860cf81a10286014404e809b16522cc41c681a5070e17642e7839106fe19b433286710cde11a459c8b35163e1ef4381852f146a10c47c78b170542067204ec1ff07f6067c0d0814300a2112411b8a32813706940d083fd141a019c7c78a8880e70b84286900a80a306940cf81a100e6026c04e8133025a21f4050891104a211bc05380c900a20d2c34d88730d420732064c0a70342026c04e8133034a067c096887d01422444237873f032a0e1c2e780bd140a20f4410856b0ace2454485829f08d502f60d0819f034622f4281850d121a1aac48940a78342026c04e812d0266067c1c385cf014e0c8418f891511fe11ac34b868a814f027404d8133025a067c0d0859100a2163c484864311fa0d1c0d188bd0b1a2434355891305c2069443e80a1122211bc12881951f39028604d809d025a04cc0cf81a1014216442c78051014718f448440a181360274099812d014e028c0cf81a101422454190856b0e76069443e81a3117a01cc0ca882109fa134443687a3204616dc34480bd120a006c1e783990182244c302803715221cbc37d40c18cf2067c0d181a1117a17542e782e10cf6) (ReplayFast.packedGroup 6 0x128456e84ab0a5918a61ec85f9072e18762d086448b73040406a446f887a104c1fb434b89ce126a193c31701150c9625a86b2864708044d442858aa621943be83fa808f1784023405184860c244ea8206808f11bc02385dd063e18a402884a106460c9c1428d570c563592142c4a10bba12ac2968325069617742dc82850c5618060088cf8850b1774315852d19c634f413f8137056a1ebc3908f550402010c0d781fd107e34340eb8307054e0a145f145b99a72354c66f889d093633d406a84db0b710d2e695862b1a5d0c9e2508d510c56356a191c4a109460d346af80430d8a3442028c32700a2355c56e8d6907fe1e343eb87f306463594278861d0683010c68843238fb2200c2ee848f0a4a14bc2988d6b0c023442028c32300a20d041a38d551a7e09fc1a581370d210d2e3d78f55035e075c0038be4868f1e343ee86590fae1fcc1ff83470d1a34e40088cf0868f196409b8ac91a7a34e402184f10c3a34121a0c34b1a61014618f85dd00a219ec1a3867d1ac62b641a0467d8bba0ffc3c687030fae1f642b6885f0b2a189c34082010d8207f417a86e70dc614d43928d0d1e8e3422191c31f0bba19f419186891aaa34fc3478691802233ea347c1370f6e0fb680c8f6b074a0fb424746898f1a1f6440187dd0cb20ffc24785250a5e14c4344868d84fe1c3c345c1c504cd1a262ee8d430c02341209bc27f026d0c8e1258309064519f62ee80510cf619f43c680431a1d19f63ec8803091e010c2978d128cf70c5413a4051863e0c240284327863e17745698d511abe34b46ae83271ab60d0469d827f002233dc0038653856a2f8413384d783ae214c3d743279abe135c1938d3a89af09fc0088cf7056a099c39087b70f5e4064282865307490c9e569832689ab135c2e484d48cab0a0c7aa8505202a194e30f87ba8c53177468e8d1b1a46348431484a10946347c315c4f1093518a630d8d1f09e20ffc561878d0fae1fcc30e80431a0118762ee849b093e15dc292854b07de10dc1e187cf07ae0e5a30dc3ff138e1774292852f0a62349468086018e5e0c6c37f446f8bc211ba2ebc7250dd116462b387d888df14a4023846f14ee17d42c8432584e60c947f445b9856a09fc08086c68acf17743da85950acd16d60d882710d0d16461da85911a5d16c638186268b2334c45628d2d0bba0c7c1a584a10956227466c849b093a035406b84ed002a044c0ad815302ba0a9c2b0846b0e620c4c37c434b863e0ffc2ee878d0fae1f743ec856d0cb216541a58d350e5e0c240288d2704fe159e34386850e021b0437c86b905ea0aac132434b958a177438186270d0e080413f81fd107e0d2c693446f8a5211bc184831f14ee17842ee85f5064509c62ca879280a31cbc2ee831704e2014437c4323894634b45628d310f1a1f743ec8659100609c4693827f04ce123415584db048509c67d4831704760c8c138446f88de14a62fa8d3288df17842fa824a879f34ec1ff8d3e869f33dc1ff8cfa849734b469a8d310a5e01d61ff89c6808f0d3c023824b0b2211bc2cd827f0ace177403a872f061214a41e983cf1aa61504224800708d60fdc7d18be307fa17ec2fb81d7133221444cd40758496166c237804700e9166e6ab8add05f6359203ac0750b22159c13f859900ea16442b385dd094212ac296859b07f60fdc3b68413137a16c42a3839709ca126a2d8cd671aa6358c67180110e0633e415a80d513a6270c4db459b887a11246a98cdf0936127406b84e50d6516662cb844907ee001c1fe83a50e1e1f640eb859517ca26ac5f445979ab20b746aa4591959234f417d8d388acf2b1469582fb1a5d15962f08d30869f0ed42fa834e8a5b068c0d080d91571142e15586ba89c7136c242c2ab0d821aea1a7c24b008e177468a8ac51a6634bc1e9834f094212ac44e8cd90936035406b84ed09ca0054011815d072e00ac21e84130cba12121e9c72f07a50d3e693827f00ea34d469882dd8e061a1c4238843109240642b6885f1eea0e94310861d0361092e023852d0ace1cbc1e785410a4a0c7c2b282dd061214a4285834f05ea0c4c27184a31aae2b7400882a719fa1b4c15a824b040d138e1e785410a160bd429284e28acf14b402382dd00ea0d3c2b384a109460d346ab844907ee035c0ad81530b1f102c2b7c1fd0ad720fc18e4075863e01d22b3c5670a4a0fe41fd83fd08920e946ab8d591aaa1f6413f87030b2a1eea2b3c48f0ffa3d2c1d283fd07ee11246ab8d59119a355216ecd4105ba34e22b2cd3305ba34aa1e7c04f079d158e1fe83a48a5b011c0cdc5f50335138e2718f6d04fe2b72294c14d06861fbc10d86411425138e18485dd079e14942a0848f0a16201c17a83130cb209ac15382ab0da61ae21e7c5dd079e0fe2231c3cb03ae0e3a03ac41f029a1fbc027821b08c601d41ac813b0639066e18f85dd1a2a34cc69384a304fe138c13f84a3033633bc0018bd907960e8c3ee87d90cb2200c2ca8f53091e1b74343450b8bba07f40a687648613085c1844507883a0e5a281c1fd042e0a9c7fa85cf0a03157c00e44fd84fe1382271cd350e5e138c12186b909b61b0424685010d09138e13f8ac50556270c390826704021edc1848f6b054e123416084df19dd138617e85331ed912be12b805e88df346c56182fb1a3d11b667184ab1ac9118e1c283310666)))) (q (q (ReplayFast.packedGroup 6 0x68406844858fba1f6432c859504ce121434245b184ae02da277c6db19ce09f46a043cf8aee13620e7cd690f1a357a033c5e100ce011c2d885dd039e355c3528d41000a2f9c1e583a30fba196411b81fb03fe080417a80f506bb09ac0ea83258556074a0e7c1cf00ce011c2d88325078e176c38683cf001e177427786850d821aec35c84e5046e074c0ff81e7023a0d7406881a112a10f3e1e7870f0e6308dc0ea81d28e1b09fc1e783a5046e1f740e981fb1eea202a192c5b1000a003c3f883c70bb61c3413f83248de313942378396864b0c94207c7dd1eea1bc2192c3a507460ff41fc83f710ca103c4be859707962f945f4870308de0c944f2470d8732177469c8ac91a7e1eac23783d30746350c3ec87030b2a1a0436086bb09da17fe27283968bb7001400782cb057e07440fd896b03fe08347e685db01a1073e02380670b62177438681cf19ce357c2f08d690d4a1e341ff8d410fba09f432c870f04ce0754155834e839f1784386804700ce073c2d844ef90920b6e7ba8659148d073e0e783c70db613bc00283990bba1aec16d825107fa10ac38781d50e7113be2ff834f846e074a16dc005001e177435d82db09ca046216dc005001e0e642ee86bb0d721394128819109b2276c46a895f13a203741a741cf87320f1c36d82ab0e621a1436081cf03a20afc16585dd09de197416d8815085513be32486470c261ccc27742db83a20c7c39481ff0bb60b6c153473f835e1cee42087928e73197423c86128e63211c42490190cb21cc2207c57b081d1cc61d28267079d1ca611b896a8e170c04385470d808e019c2d885dd0e52339c3528d4104fa1c32394c0470e52019a385c2a7045e1c2a394c5b1078e1b6c386c23712d607ec10081b10f2a40641d283fd07f20fdc04c897d0a760582385c30103f61c2610682a68b63348c68d85e11a42188468e83ff000a2f5c4bf87d7008615b411b8d0103f61f9c10085b11a4918862f08d211a4617741e98d25000a1c0c5eb83cb07461f5c2b6885f0c411c1e39286b88c4308dc31081ff0c9e0bd432387250dc5019e023801300cd1b6e13f828319b504163cc83a280cf011c36d85dd00ce35942f08d63020a356c3c687dd1eea1a9469e827f0de308dc1c081b0820b17846b18d650732177437886a5001e34f413f81050d12133c2878519040e162c6b382ab0e06099c382c7570d0d04162ee86a51a7a09fc36281051a1a1f7432c8f53025e25144af46f19aca338c378879520320412378d015064308044b141059aa60e8c1e5800517c5019e02386db00ce041419046ed8e5e1ae2190c5dd0bc20c846ab8d511aaa1e343ee87d90cb2200c24785250a6234243528153028a34e417a8f52864317841908d5f1ad21e343ec880313ee0eda190c5dd0d4a003c2f083210d8e09fc1f587b7108e099c34282ab0d82162e2ee86bb0d72143c2c546c7879e33c4295c40d07490c8636283eb0f2a1edc423852b04fe3d4c0d781b10d0a1eec1338321048e1b0439e82ab068a01cc46a869b8bba1aec35c85150b17169c27c452b9a76010c682440d8fb2200c4fb41058db617840828d571aaa10141e38d38880b09fc20283a50fba3dd432c8407836229147a9440587fa0fe4292848f1f061ff430f883885a709fc2468143032f1ff47aa8f4b0362187c1d24105801e065400783990bba041434484cf0a1e146c28c8517032e0b4c13f83eb0f6e142c13343eba0323dac34d42d38bc217746788d3f09be27dc10386bb0d6e1ffc40087fd1a86103c15587251fae217c7a5870301ce0e9452a86e1080a101c29580a4832f1774139827501a20ae42ed81cf0cbe184a082c00f0bba1b1408284db09be0ee43528ceb19e209fc4ec84e10bfa081c67f4105801e1b140e1848d0ffa201c7aa8f4b0cb20e941d183fd07960fe41fb859f031a0f1c082827f0286099c13481af0362257c39d834506420b4c123819707d50f1e2ee86a4820b0e6400287aa80cf011c36d839909aa04142f0806719c2337c672878d0fb2200c4fb800f19a5019e2f080671abe355c6b483ff0e46137c1dbc00f19f9019e00782830bc217740338d511aaa33d41ff87490caa1c8c3ee87af0c321a940628d3901c2099a033c2830d423dd480a8201078e1a8430c80c702920314391848d07fa15cc3fe80671e9614141d18685076e119405289e10b1611dc22c4105808e1b6c007810519be334c26f848d0ffa3d2c1d183cb000a2f4a082c39909aa04146ab819599fa137c24687fd1e960e8c1e5800517cd04162f085dd0506041426d840d078e33d43528d390caa1ebc13382ab01c21aec0ca88d48cab3d2c32a83a48b771964525440d9aaa137c67d43c789b60a0c2ee86a109be0ee430c865914b6031c363812b19e219ec6754105850617841f48723091a278c1fe87fd07f21da47a585050caa29a406380c507461a146aa8cfb09f615cc08283c7033210342dd88548db71b6c0e1879e8dbf1a2426746db9a361a5e68f86970fb2200c246800f09be33b2365c2f50a661c0c43c46c78bba0a044f1826707720aac4ec85fd0d751a9616382728d43201c3ee869b891a0ee41d1469787460f2c0028bd68d2b348c2518d1e8d27010c681469187960e8a347c1530d12133c346c51b01a11a262bb857f07f119f61ff83ee85e70f5c32e8007023a3ebc17986128a5b) (ReplayFast.packedGroup 6 0xf041a68011000e0efc0e883eb0c421c2c150837b05d60bbc1718613049e18fc38f815301a601842bf847b08551c7e0cd831c8c7f17740ff863f0d711c2e145861b0d370c7c15346218b9e188230dc5dd061609dc1af81fe869b0f0430d84db04f217741a682a50ace0aa417582ef05c61ae41df86130c7e07ec10081b10f2a40647b5848d1ac61e346ad43c1902e1c2c1e083fb07ee167434d82a1071a13a4283469b8bba0a2c38f86f11252296418a869b06e91c7e2ee83170f821ad413b470b902e177415282a905c609dc18b831508921bc61fd83f70b3a15e42af46c79a66128c6974697888e141a34ac05f0ec201920cac2a10672034a094c047032a04a2187c1530ac1081631c824f00c5074617685151f5d06560ca84a10de220bc473830e832b178437881d10732065400780050fe21884417828b0e16081480e46218bb20684128436f8bba347469083ff074a1f6402185951a021a1c3818d250e5e0dba1f5c339066e1efc31042dd8b8a268a0e8c6f103a22b74187882e83a31bc41f5882f0bba074416e4621870a0ce419b80b700bd101e28784d887d706543108d1a832b06541f5840715ae0c3c1a6440f87f20fdc2cf855e87d706541f5840788da1a5413c8817046e1c7c150840583ce074a1f5c4a3069a2b74187c5dd05161faa0cac5e1032a09e41878d1b1aa20fac6aa430f832a09e430d800f061e358c6ad83eb881e1e32187c30f1abe35a467e840d0f190c3e18786c707d61e543db8406861f17742028cfb19ee1e34163830f0fae09dc67f885f05ea14bc2c8461b9a46347c68e861b1a41165e16381d2880b17744fb83eb0ffa1e544238f4b035e1a141d181d50d820f1416386b913f2184a125c52f113106562f0824b1aca355c0078194849709e42ee86971a362b3c6a98597049620ac20246978d2e1774184882103a30c5c0e88fa884971774184824a8b6b1c0c2da46978d2e1bc416e882f902e208615081e705c60d3a40bc337065e07f216ec2790bba0a2c16e8ad90fd71c2c0ff81d183a209da16ec2dd15c22394385c30b0e151bc615285670552079c15c834e8acf0c042b2c33703f90d064fb83cb13f9092e15282a9062e0ae413b4129808e04a412584a10682159468d8d570fd635442b385e11aa9159e1ff85670f92010c6844567959e09e42b38d588acb17d42b246ed88fa10aa2c8c7030dcd15961a084a11a2a34cc69684ab19b215941ff85910f921a4a2c8cac504f234d42b3c7030a5a080441f831f03fa0cbc15382ed0516034c0a9831c8a5b06c41e9c627068f15b43c843418bba128424d849d0b3a14ec1a08acf0de10d0625085dd093612742ce853b0bea2b14378424b808e04a424382790496346c6958d57068217846a88d1b1aae35543c687dd0fb23dd42ca81b10d0e0d1c100870303fa0c5c6ac4341959e09e414285e10b2d092e023824b14ee178413c88170bea34c4696878d0fba1f647ba859503621a1c100870303fa34d418b872f0ace349a125c1290bc2011c13c8a770bea34c469985dd07a60b7469a412982521e8c12585f51a5d092e25185288337177437641298bc2011c0cd8a7f0252205c13c8341049634ac6aa8d391aa21e341ff87dd0e1e1964345424b8bea34c41258d2d1a4e1cbc2c8878c8683205c13c88211aaa35443c687dd1eea06c4021820114b234220cdc52d008e29fc0948341033610166ab8d55080a34e21a0c2790bba20bc6958d57159e20ac1a0482f84f217742fa83eb158a34cc698884710561a1c3818d3490570a2c18b8fa903fa1a6e13b865586be0092296c047054a1a6c53f8129102e09e429688211aaa354432a87490ffa1f7451c8f750a6214bc0d88d091ab208040bb48218bba17d412583170e5e1f0234dc69b102f34cc405c5f51aad1a6e02382a514fe09e434d477387960e3a34dc52d02521a6c17c85968d3717d41f58d31108e0be44d18d348a5b33642fa8cde868317d42cb41299a5e17d46a940678bea346a023c04700ce178429684a10bba04a436283410936127406a815d0a2a16743b983968683004c1a043c782b6085c02f43418d2a128409486c5078e0d042518d0d0086356a1e3c4a101aa035c3d186c5001e00141e3846d101609fc38f869b10231b443698fae9017359467e8be709be0f2c405840b12c5202e1fc83f70a4a10dc2488f7707750d061a08d5e8f47355c2518d5288db34f42518d4082531e8c23683c702511fae6ab84ab19bd1e7e2e8825188562032094c34d0942177424d82510f3e12842ee834d093613bc094849c8f9711cc30941298a5a04a438f823711ca074c18881e712a11c7e15581d107021c7a094c34d09e616741cc87eb11be158418481610f960804516812f025223fa402c13b0efd1fae66a84ab1a211f2e0fe87cb0efe10ac03247cb83fa1dfc3dfc06508fa017a3d4c357054d141e20985068f470d3425085dd093a14ec2aa849b0b3a14b4272839708260fdc23b8061115e018a3cfcd410956336a236cd230956335a1a6c34d08d91dfe19981608ddf1bbc19a84608efb0fec52f88be8ee711bc32e85610e5e3cf23b2c26701c203123afc5bf0b8213623abc72f0ded1d2e3a5896101ba235a3a5c0e301c2231a1e7c49b079e127a128c00504a11c3608c88d48db70d940c94067808e004c033415d8972057406b45db8346)) (q (ReplayFast.packedGroup 6 0x3b0a30ec0810e9a004c224848702420e643d1844907ee0fec3788579078618741eb89270cb610d23d1c4870242003427e82fd07ee1bc41fe89d907860ad41e2826b0f6e40641d044fd85fa280c01f88070cb209ac15a8d1509fa34ca3a6c4870e9a27e40f1800b135e00fc3d149af89c209e47fe474d85fa14cc3a685df141223f450184a3007626ba47ec0db1002201c42f865904d60ad447e85911d91282632d841a940b00ec64f441b842a07f431b86350836026a3a6c2fd0a66121c4f782b504d61edc3d98f6b10be280c01f874d0f4527f674984fd1e4527e600589db09fa27d601f8d1a93df39c427e8ec893c7199449e899b04f21c0413486e790561b9a4f0c03b18c1276e01f8d5693b3128c2438ec9001a00fc36349d7801a34b24eac4e104f206fa4e9c0131aad274601d8c509383199451849b7900e1f744b449b38e0226ca4dac40b07f126ce100863a906f137c41b849093633a644d7cba51396331a3ccc5f51c611d9601c8c6a8e4f143c35d45738a5e1e62052c4a505021c9c3b2876309ba1edc3d785bd2032141406380c507461a142b98465014926a646b87b68f331e643c6499f889e1bd23a6c23d089e1d34374499b8cca1b3434e48fd91fa380a30ec3f10c3a157a4ccc5331e49265e020898d807232ba10cc21913170c1c0fe425f84be02da4c4c65b0c1d1a2e345885a930f086c20f86368deb12941fb83fb07fa149437a8a3893071004652470d89561c32214c21b08511c3605d80db002e040c386497d808625de01f8d5a92eb09fc16d49739cc2010468844fd894613f24b8c533020914061bf85cf070e0c74280496f8502138241cc839035925b6141889892d312941ca49618cb204da39dc73b10b5216613c885892b72b144e58c5292a708443ad494d94fa272c5e543f58b96170c23c855f07e9252e01e8c7a8ecb12943b249498082251e01e8c529287199473c493f8cca24f636686a292770bd40ff493782b2203249ac213038124ce33289318d9a1ada3b2c2810ec924be36681c102db1a8c0b6869e925b0a9c52b831103f124ae14089aa924f272c1098a3c82df10dc0b749258bc23c8248fc5e11e4d233e2f388ce923b0a0474c40d98346173c1c381a1071a175457a84cf01b118560cc86150799224e449806b12bd15d614184ab080215d248cc1030189244e3db81369223178c6a0490f8bc63bc2486cd310bd234ca485c5e10bc635a2484c3fd0741114e2f085e31e59110e2298443072d241e2f18f28920b15640274903808e3182480c55907f123fe0238c5a81b30a8406c48fd856a3b1a47dc03b18b51c26081870891f30cfc37c48f58d2e15342a082f891cf00fc69c48e18bc636e246fc5e319cd1d9639183a50fba186432c87648d2f0fec34b83f891af40647b58395874a0e5424748d58bc63c8a467c5e31d312336253848e9193137c17f48c786260b3a462c2f51459230e69985ef1a51215e2f28856918317040c948af8bc222ba45fc5e70bc6389a453c5e1114d22ee2f088ba917b08f43f748af8bce22ba45dc5e31db522be2f18ea69153178444048a78bc6385a450c5e10bc63702375c5e11cbd18862f085e31e6915d63758f5a865b17d4739414f8aea0cb4310814e913f178c6c4488d85ea2982445c03f190922262f085e31e0522162f18dd4910717842f18e6a9103178c79c487f8bc6399a3c5c4150f1521f625189f690ef1da43d74875867a07f2439c9c305d20b3a438cf5704d121b625389f690d71294350479787fa1e5a434c5f51ce913ae36884ea90cf0a0c41048659092268a431c55907f5216e13e81ae90b31c0429645bb9eea16ea379c44f14c208f41fd86f30c99215e2f185e11e39214e194814e90a30ad4135484d8bc617946d9484b8a4a3db20f6c1ed052a06e2420c7030f7513ae2758206907b12ac41042d389460b4a082c4a3020920e61a38624906f1ffc7b18fd7025f04bc074483385fa14cc418cf531056164207ac4a301e90f8626183e08fd70a0c25387ea905f0a04062482b8cb2218a410c70313c90f861f083ac8e5b1cb440e47eb818a23d440e47c18402166a3dfc3cb126d1e261e584a308191d861e584a5081b10341d1470b862e07f2384c28309560314375c9f507491a6e41987d68c57128c2528db88c43407c029459b847a07ea2ccc12b018d161e1fe8922895f1774535436f8dd61ae2112c05f00c6161c0b04129841a07f2023c1290026011a0e7c59f0fb5011e09480470bc208942ee81cf094218aa17dc15301a50be6283839708760fda0e7c2250bba0bec1b7800709e2126c2cc80cf039e083425781fa839f09e434a8201092e06c43ca81cf20321b041d282f91f2516662ee82a50ace0aa417782e31efd0dbe13c85dd1a4613c424d849f0aee1e241b742fb844a09e43108487076a0bec22483fb0aa616642cd42fb958a0bea310cac305f50d366af84a31ab5073e3ca87932032165434281ce844b0d342ee876104490be612780b707ae184a112c399000e1efc1f582a1044a18843854225800e1efc1f582a10c360894494870914b1089630d800707d60e6417c8317044a107434d85d50a07133c47342f98c3607f410682f90a051efe1a682a50bba159c154876185de0b8c35d471f8e062232112c22507ed18fe2e5857f10190f0600383ea877f11241fb434d8732) (q (ReplayFast.packedGroup 6 0xfdc23d854313891c1e0f981a7119e1b940d38665007226c2363c1f308920e641fd83f700da15e4346c2490bce1a3234bc1530d291a364e585df086a11e423d83c30d5e19120f9c1c30bea07ca023c045008d0fd623983f485e7174417943c1801a0f022c5c5e313810b662f1899a84bb19bc352416b8bc205aa0f9c2d903e6005c12e844907ee0ff41fd852500da271c1fb83fb006a1a342a7858a86e30dc4069458b87fa14941cc83d90786136c2c58711012a29ba346c0951c4d195e0a9868d0d8916e632b854f0d2d097601a80db1c3e0054227823d14c20fec1fb864912d607ec41a813d04ba08ac02d808c869b40647b583a1069a12421b8c51f06e10d3626d83c507850b660f982b503ae0c8c13582f503fe07f411682010f0207220f9c1f305b20d3473842d985b2001c463809518350b6646380951d9107ce15a803505b207cc003800d17fa29ec5eb844907f60fdc292854f07b20f0c26d84911ec61ffc01c82f51fae2f240fe80e900ba1b1a1ecc3d90411162e2488711100e12842dc41f385b20ad401a80db090e387c5a18c130002346c16d84a3014a00e46c78c93063e1a3c0a982f5060e0c4413582a70f6e1b4c0f981132032034c06883a305c60f142c5861085b7233c0408e9885b30b6c0038707006a0b6426d844907f60fdc1e1857907ae0f6403682090c52153c2ef86651815036604a80d885b30ad401a82d90942129422483fb07ee14942488f630ffe201c17a8fd70b7207f40748beb039a1b1e0b3813e85b71c1c36382da8d1f054c0ff86c9027e08ec2a7819285b71c1c01a86e50f4600e404a82630732331c16d8395136e128440b42db84c6121c7ba865905b6292c13c8db90d1e205a439c153027d205e6dc81530d8a034c40b883785da0a823d1c0951cb11b9604a8d568d8f000404a8c388caf1a5c2a182f88b730ad432b865901ce16e413342d9872a27fc38886570cb21194073826705b209f4016423384660a9a0b7c23d0fde327a097c3c5121103660038be6806b05bc06c8043006a1e8c36385e30cca20dc1e58761081a128449e800b025e0a7401f8ce0825f00d436385e302de002c0978fc90dc904be01a816f0016010c01f812f1a391b9602186e4825f1b1c2f1866501b200d40b787a3106e0f2c20684a1127a09e426f83b50732221c0978806906f010c01f800b17c11b1e3d1816f01b2010c01a800b0d8e002c02188728d8f1e2427ec03f17c105be01a80d909be025427e85e7000a078c4e7800b02de128c3c4803f13aa2fa227ec035012a03643638fc90f46002c41b89030f1213f2481c03f1a4520de463803f0076240a3d1c00500691b1e01a80d909be002c002816f0f12231c27ec03f17ad05be01f8be71ad60f2c0b78886825f1b3433285e30cae3dd432c81af025e075415580c30c221aec23f851107cd00d604a80d9006a1b1c02184df09fa21f43c487ff100e20dc60b46c7806a03642fa86c709461e2401d87a3181a179c4a646c781b217d401a84df090e274460d83cb007e1b1c0b788870de63b7a2dcc2790b7105be3ff87fd1e8a3d2c1dd816f0741274626f89f70ffe1ff44038fd71e9619641d1812f07960ad460d48379fae196415a812f825e09aa01ac0d9006a010c01f80010bea34b227ec0430bea3b4201ac0d9000200ec01a84fd119200fc1fe83f90a4a20dc15a8d150bce256a27ec0d9006a00fc69188ff18c100d646381a709be13f401a8fc9007e240a01ac03f090e1b1c6b582b5006913f60d3803f13a213f40238fc893a31e8c2fa8ca68647075c3d887af1e823d540e483230ee11c1e251870691ff179c49344fd807e13f46b548c789461e8a1a6c0071819065e7d785c902c50366021834d01b2065c4638fc90bce178c01d8c95001a00fc02348c79f92178c0d3800d007600fc47f4873807e357a0cbc34d01b2036c13188730bce23544928e9309460b4c0cb84db0a4a231c00589af807e3542463c66d0e5e081c12186ff0da6231a439cfc90699138e251827f0d0a1234271826681b321cc7e489d901b123d64d782ce81b3036400685e7007e2b0c47a89d081b303644ecc4e90da2081a4d7c2e50c25036600685e10bc6179c1318487073226bc25284a301b223d42248fa307f60fdc32e85410869275e13c80d6935f00fc3d18add11ea2782439c77710e526a622683fa91fb40642b1863a90e73f242f3887309461e8c37989f490e71bcc4ed419784fe123c0cb8f828f4709fc16d8395900e1f741ca4707935204da270c6b50c890d361a684e10e0e3c923a6c1f11ff91c1e00686e5807e3582270c09509c2003437284a3007e35aa372c4490242121c1fd83f70de214941fe83c3091e0f141cec39d0ff9138679884a309c23b2c005861c89c3138417a8a610c3b00fc6ac44e1856a26a4135434d869a179c2f184e113fa004c4d744e18bc2178c2f384e10892004c3d144e18bba0bf429980db04c627e447e89ef110e0ad426d826b0f66217c37487250d7e21cc35b434d85fa14cc30e834d0e9a1b3433282fd0a66280c2708801100e09e442f8659138209ac38082ab0e0e1b923a6c4a113c50d363a68013090e275c006803f0699275e17e8a03007e201c32c826b056a275a4d7c9af094600fc0068d5e935f003427e474d85fa3c8c4fe84a31406138440382790cb209ac7fe82b503c6) (ReplayFast.packedGroup 6 0x2c5ac81a916ee02fc58282b5139e0e441918b42872302fc58289cf012a2d0c09b8ba483530c5c53040df801629f42fa800d150502fe0d480bf001e000c53e40bf817e003c49481a9163606940d080df16ae010c5af802f0012288a06fc1a9001e037c1e5801116b106a600885f51031037e06f88ca81fb17d45ab40df817e24a40cf81a3059219c407f800304ee136c18b80fd0fc6200c0d48a7901be221c54841a9833e02fc08f800912520e341c3839106fe06a43de803f15ad06a60cf80bf023e068c16480ff09b619c413b831701fa1f8c40183cf0fbe3d5400480b504f224a421c8a23017e24a40d281a11f1e28f458b8201035110e6443803f15c10f3e05f800f12522c6c5b2888716e103f62e385cf017e24a40cf811f059219c413b83170abe068c07f84db0012003c1dd85f5086e0fec07e41a983ae06a205fc0bf00222ddc007891a81fb10e45af40bf817e067c0d180fd09e603fa07ec0bf092a175407e889d0cde176c04a83ce8bb719bc131838d070e12fc2ed87c70541135e13e873a892b02fc2f284d7109612542ef484b803a098c1c380bf0bca0dfc3b98f7906391dce0cf81a10281135e44e80be8367105c0d9412790be038e17a8590817f02fc465800f149102fe04a826311c6038c42580be824b128c3b940e3871a0e1c2ed80e30be60a8205fc8e30006003c05f80951196098c2ea838d070e173c26982a309ae129c1408127024a290226bc38d070e0e441bf8ae914ea179c573827f09ae3d4a471c00f017e0254465838d033e06841c3839106fe238c09f814105ea149449085db024e17d457441278502049a490c263071a06841c381a304f20a8c4f68f6c91c7098c070cfc901c102fe04a88cb001e02fa46dc06d0281232e0088819833e06840048acf00da00fc40c484b85ea140e036801c8a030f547e94127833e0684253813f02820bd44254125833e0684490895f024e04947b640e38baa173c28140e18b8e140206fc4f3150d03760cf81a301ba236c46580e311c5037606e89f101be259a06ec0e101ba25ea507c1e303a5224e2fa8b04887310e4562481982822c92317c5c7033e06842e78141027e0c6c2ad44d9873217642e789c504020ff40cf81a10c5e2064036801d028200040038a15141e0e642ea838d034a067c1c385cf142e13641548a19007e2b8c59a82830956224a50ccab915ba1d3e80a84ab0e9d285e0d081a30bb6034c13c84a120592066002862f903201b43174819873217642e78819085518be0cf81a102820e642ec85cf138a0804317821b013a285c538803f14f1285e1fe819f0342050404e83fb0892007450b8a15086e00741cc85d5071a06841c385cf06fe068c2358757063a19c450c83cb07421f547a283bb09b60d4426780d3055209cc05a82c7002928663388b9f16b22d0c5d28bab058e1c0c13982790a591d5e3368756942f17d4592803f159d28561c3837f0eee0dc418e462f873217642e789c5070e0e44115862f003a067c0d08141070e0dfc7e48a139f120c72508d01912fd283e59e85f51685283608884c501a5282e50487550f9a0e5a504c4c309920e5a503c51b023127fe2bf84d29173078414488b9037d26662f2861091731774139453d88ba11ac29e858112b91a9628a851b0935046e28d811a8b6719c435245398bce4122182c305117114d629a8e5313323c7a29ac4b11e5614d472a44b18a6214bc72d4287896216cc29c4057867a015c14385cb02c50a1e02b828693fb000c0c949f9842607e24f7c20b03d206f24f1c31103fd27862c184d2819f09b44ae80cf02891ea617187a88cab0b8c38586551f5125be253896e895f159c25749d9857a0a2c13949d581a203542c1816293a309e448c49cb8aee16841cb4759856a1d624e0c23503ca074a08dc0cd023508ce11d8232936326c44e085310a663c524e0cf1b0a6a3c424d8ce511c9614bc724499b92ca191a4c7c98f1c52388c2978e20931f3a9429a85331d3925ae7678eb9081232824aec67709391d76344875c823f227427982c9016a000c08f80fe927b24f405e487590ea04fa4a6c7b91d763afc2538d968f7325343dc8d9c929b12ac2528ed6927b157c2bc83f6922308440fe49098cee09ca16bc20b045e07ea148c66b052209cc16b8274920719a424d85ef08d9235e334849c9037078c7fe407d80c211dc03e880c902f178432d86370c660cfc2c084608edb17947e4475d8a1e1df2351c5770a1e16741cb446d88da0ec2346c75d0d451a0e4ae841502fa0fea236c3b312ba12721a6c3b1075e143c4c742f984e21a0a06cc0d908920fec036836b0946128437a800d03e6121c1a6803f05f22444040846c869b112417c834c86e3178c02c42f988920fec3b6846f0ce2177c31483c309d213d417c434d812a39146d585b902a60dc206cc007001a11241fd83f706d614941fe84a3069a1e5406c803b007e205a06cc44907ee0fec2bc81f3073201b434684a311ae00e4251800d090e036404a846d1a46206c68848d7812a32cc5e88c991912206e40d8a58902f025463047a383e2281a3b3c2791ed91c1e25183948d8f0a743b341f38bea1b1c0f982b50e0e128c46b879d0f6e099c135827905ea07fc11681c903aa3ff23c0ccdf0072319a383c1f3034e00d41cc88cf0bbe1e8c3838a29047a113c4ce864907f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae445c4a1d8ba23f72504c67514110aee15d828b04dd171e19785c69437167c23881a2806312040184a1984160d9c0d0444387aa1794278866f07861404221849e942f1b34332893f0b021a7a50ac357038206fc17283968e4f1464393487784ce21dc48c4a0b884e06d2504c31713e309d44f88276930f1fbc4c38641068516e6337849d093614ec27281a2836712f47cd85dd07f206cc1d8434b896a0d2a1d3c5ad06d90cce0a38141066605920d9c3a70b721262041c0830b61042602783430b3e107c0d985eb02121fb428b8ff1034527c617181ff03fa270c01242c385860c2c13749ed92a606fc0e08259034126564ca823303f527ae1d783b108e218a2407c3ff101d06560ca80d493bf1024101852c939705042d78144937f054c364800d0b5e050207cc0f9028d25ee0fe81fb06220c1c4bd462d8c5a1be24ddc38507160a824d3c409134d26e67ba8a1f0d29269e101880e934315644d3499d9d2a09fc794478b8ab22404397878a92bf17742aa895f093d2626055806092f708bc0d047838a7e1e0a0afc15f01a5259e0e880d292bf17742aa85ff0939145628a80d292bb054c03e49518aa612724a0c59f048a0eb41d984730bba116424d853b02f920561a885ff12b904e61fc866f102a04e207dc74101f6047a49cc27514a60092496c675202e176433d436984ae27aa0c7c369031d048e197835702451d4e3978646804f120401380b681ef03dc3a9492985e207d2490c0091021246e22e833f1375245625b89150765245e2fa8e56922b12dc2ee849c92070cd40d048ed86260682471c66911b712fc24d48cb87be3f4a458c00303210eae2f283aa80630e0c1c280311f62002405b45af86b6064a0c7c5af031d224e0158fb0910f15fc23c81a2817311f405c48758cde13b424f484b865e0d640d048198cb619123e9c88f0bd6298c12081b28f7b218c3f385590636042a3d4c3f704820fe22edc4b30a3e1a942ee83b0897712ec2ed477d8bc226223b9cdaf1b6e35d46d380351b01110622081a28edf1f4c0d8475d9b7a09f477c47459b5a09fc6e1446d897a11b2067c557202e033c38944438b3e15dc2598443034609043b74741823e13cc070813d06a11b662d185a906a11a8e18a82768d070c1c43a412d8cda04b232ac4710c6b0f741d741cf8936073c24f43238bca0ebc21083228c5f0e0c17589d488db11b424d429188de15040d1401980320a42236c01908d908ce00c8232869b00641a6462980322822311c019141517fe00c875c8bfb00643be45db8032240a2ecc0190ca9175600c89ca8b9f006435145c780321ea22dcc0190d050f6600c83d88b5700642dc4549803224b2221c01908850a1600c82848a0f00642834503803218a2028c01900a1130600c84c08183006406044d9803224e210ec0190439087e00c821e8493006412444958032295a225c01913bd10b600c8950879f00644d04397803225021c6c01913390b5600c82d4870f00644df42b780320ada1bfc0191371009600c8024864700643a242a780321522104c019041105f600c817c848300643a041a9803216aa0d2c0190c45068e00c839683430064153419f803215dc1cb89cb0b3e1adc2fe83c28273006433783fb14be127c22685fe8263006409c81311f2104e620883f682631a8c1fd40e18592400a05cc05b017101b62f780808033125400c401d8ce21daa00cc01d1f12179400c401d80da0e1c2e7801901c217ac2f7846b06fe00743ab831c81c328bc070412b8cb618d200cc19f0342236c00c40598bd2016205fc09b0c69006605f806d0032027451140df8ce63f0206ec52f027100661c68018817f090400c85cf0bb20e342164019817e14940cf81a101be068c05f85250482067c0d083870b9e00ec01f813102562a945658019122e107c06e846917221b6448a41a3817e14945c2862f048217542e3819f0bb2173c3a1842c81fb09e44ea40df82822c8a05fc0bf01be2b2a05fc4d9017e2e1c2ed832281bf00345c1800b01f902fe0cf81a100da02fc0a081a8817f01b424380df017e17542e381a50bb2068c0068b8309f2137c45888ed00022a041f3801b144d090612083cf08962404281462f80862c8a225c241170a28ec01e8aa48483112c3de862f103209041e7462f8f7a1dca120c19f03420904317477380da00f43b98b288fc7120c01b47bd879e0374090838d14450f3e3de87e3079e212c1c680431559212e42587e3079e00fc4fd8a9290970e343de43cf879e24a43f187bd10330e3454d47e38fc6206401e803b1651206649483ce8fc7067c0d088db13f6011451147bd879e24a4281ca3b154a00ec59143cf892a0f3a26cc0411709112e03683f8879f0dfc1c3831d0a05037e05f80df1612136454b806d00720fec55e800b08960f3a26cc0bf01be2c240d281a1005e2c0c1c6c4d91475037e1f4838d001a02fc58280bf01bd136626c8a3c8e771c0c29645db8aaa1dca24ac19f0342236a21cc20114590f3e4498afc871b02fc55e804116110c8e01f8b2283532c8c01f8aca81bb00040068323017e037406fc00b079d037619180df01ba0f2c005866d0ed603f206ec66d087202fc2ea85c70352037427c8f79047a1cbc0cd85f70c8d06a600580bf071a0dfc0d482ce887317542ec876b07cd0f3e2fa8afc87230c5c80e432381be) (ReplayFast.packedGroup 6 0x94c11686db03921a0c09f81d500ba3ff411546e190c23c0477e809509d23bfc0d1870308f61b8439286448f6700e46514167877e059a2a6c5471431059e0b3801103c237e20b3c6a702ce0efe22483f7089213c41e183fb0a8e0f620b3c44907f607841df80131d76150478d800d1a921534292890b114e059c3af8ee50f660bd449981fc8ebf153c2bc875f1f111ece15a826b0f66217c2c880951e31229e22480131d76153c06d800d12f20bd418a8ee5056a09ac3d88fd7114e03a24bccd4903fa07fc11d8193126704fc0e68153007232e22a6c00d03c21532485c1e11e2d22ee01c8cce915f341c01d8c56914f136c45348a19ba200fc67c454d9142392a2a0c44907f615341fb8541114f0f641e1454188920fec2a0854d07ee229c17048a9807200fc63148a788f63e8a450c03f1a91216601f8d3c9033075c0d746a78892206442c85e107f60fdc2ef83d90d4e04ca42cc4490b420fea0f0c3d50bca0ec4224813083bf077c0f081a085b31bbc42c82d891130ffc313482b905609aa441ce0509463802440c3b113fe0eba42bcd2900723272425ce811c423a7401a8dde8ebf240c504855e847317744bc42318d12145c0d14025846208e4012884b03f91c6e01f8c528dfb010c0208c4e8c430a0448c45978f1a0ffc38d453d8b4224cc3af44a98cea1bf2182c53d06760c12216cf89046e177416385971f0e09dc175830b08590c0e1468302879312a41e483a288a7178471a422f845e18845438041121508be1178883007e2a22117c85712be240c4548889045e001400188a6845f215c117895f115226dc4508453151a00e454444539102240c444895f115208bc3ee8857144e0ff41d083cb08a6004c00888a7917607cc453422f845e242c0068453151608bc005890a845f2a441178889151e2962440c5e30bc23122117ca8f045e22ec03488af10ae00fc441803912be2a340fd81fd05ea29ac450883b088e107c12b88810d2e07cc00188a6951f3dd44578857073208040d88279007e2a3c441422f845e2a4601f8882845f22bc42b8f75045e08040d8827907322a3e4af8903111209f44508039151a1b1406886890a36178c267422f80d222bc0fd81fd045e0bd401c803f1106240c4448a6b11422a340028696951b17842f18cd0951717d445d4a8992162a1e005800d117617d422949398a62248a481c5dd0c3624e21acc3591205291e23e8a468f4b085c0fe405b80b61e92318c33f0c622a12541c2ed00490b9617282eb1211072e17281ca816711f40594a818a2213e23bdc5e10ef5027604e89fb089e298411e88b5017307ec05c808c94ff177417382ed04e529f62f385e11d2d29ee18589d9034129e6711803f1a3d29de20c89fa94eb11340d14a739a06010c6964a7185ea2892537c4a71ed929b642f86e290e309f4438885a94d709f41c9472d8e5a2332534c283103a1e54533c5bd1ed6129c532c5991199295e1178694947f129c43b4a1b87160e0c115856e92cf259c06b4a198a76068a270c4e10785093e27483c283eb003412741cb84aa072c0fa422584a6095c1124a1783fe0c2424a4a1584ea28547c3447f8d9a178c061861108fe0f9a4cdc153137e05042d68f908f1719b43c5419f8bba067a346c4c50d19051e2ab814692a3084450c4051863e01420f4c4a703d10a462a682908fc31f8434e49458aaa06ca49fc5e3142d24c633989508cab179432a49118bd63d92443c22f13351cf618089108ddf178c49f469d8af2286a2eac517110d173e2bd86ee8a07002c4a243d787ae140a2d3c6cd0cca178c34e833b127d120628b866f09e20f5c49885d5093d083e117820e80671204019825e8a2b28fc2e7450f8b4a169c32642f98a1e1452039c73d00e506ae13f82f903550b8627481a282eb247477881751cfd041e170810694ab35746a5840118bd247648e827d04fe36e248ec91d1b1d14362868d2e94930d640124a478af216740d1460f84ae0682286cd031a4e33bc01a8d2888cf0794307410780a6143423381068e0b1c141344a2584fe080c38ec71d1ea517662a581a28acf0f8c3ba874d03e2033401b426d85c609b42b3823303fd0e461c885d9064d24e618a8375127207f24d9c2cb057e06824b3c96709351a662ab87c90e260c6434c488f84fe1c147a942ad8bd6105c44782ad077925ee51a89b303d10ef61d983af08e618a20f4c3bd2029046e01b82ed023506e60d0821d03d206e216ac5ed029a0b543f7494f8802271a3fbc76f03620ee43ca8f6b0fed23a6338872b862a27c2305c31504dd14661c1821712f5111e0a9805e88770f542f2860b0a32140215bc447087618a44f582b707651bee0fe86fb0b0a1caa0a3c31b0fce051c0428365129d1f862e085c90fc122b651288e9003622b2520cd1903ae2f7251fc5c30ba213e251ec411034528ee2f2846c81a3054c06843538812080c1a94a35894e0a0c7c14a338be60a3c50a827292db129c4b64a3180c229cc0314981818e05244c081448cff1c0440187b50cda1cbc3ab86f90a4a0bd433f848e887f10fc1fb434d88f60d32514c5dd093521d62a58874944f25741fb444188a21102041c4770105288e1478fe8943f0fac15045b3851e16ca1b0c35706c204fa11fc23f03a5058610981fb02ee0c24112807b04ae1a5405b85cb02c122e60f581bc8573)) (q (ReplayFast.packedGroup 6 0x1ac729849b094203a46c1827d023e392415884b3054a17d4718800f1b9e046443b82ab0e96063c35f411f8d22118c3ee8e310c32003c31c40e9804239743378e21003e01ac72988e314763984724827f090a1a42073c06b0c8901be1a888f70592047c1218540804314f471f401f9cba19bc3e38e21064e01bc26d806b1ca6397429e80051c7e30140108e6104fe13cc6e7873f04ce1ec47a28fd7001603a40738d0b00ee007c1dd40219cba008425d8e4880df01bc0e8ce5d032b19bc3e3415d83c61b3423f899910de030a037c06f1c9228ac72e406f9c420aac29e8e3f064e01ac7298005180a0f2c0108e6104fe065403786eb134e320c1c78e5d09e6373c2728327000a30140e88e5d0cde127427684f3064e00140ae80d50ac220440cd41d18e1a360a0cac53d1c7e397427984ed1c42398413f806b1ca630141e5832703a20a9403786eb134e320c3f88195071f1284398838e832b0a9472e866f093a06542b082ef033501be5178e5c80430c9c00283990a7a38fc26d806b1ca63974272847f03aa008413c827d0dde12fc6c14021800a30141e581af0f1e3d1429b83bb0042002c0378d0a8d37283c52484328a7b10b4193c06b0f32394a035ce5d00d6110c724406b8d36397429e8e3f00d6388433b87c680d7397429e8e3f0cee00446e781c3073213c40538007093630142bb8327096a11040358a4e8a7b3974337853d0d571f1c710453d9cba13c40038c050a7a09fc0088dcf0d361a9e0eb82b50e7d1a6e0098e308a7b3974730853d0562392229ec007180a397473080111b9e238c1cc8013064f360c7188e5d0d4e164c19382ab056a38fc47b890909422742193c1d71b06397426b8e3f11ee0d44250869b0a7a0c9c3ed46a79c62075c3c9881d012a398234dcd8304f219846e789190b261e4c40c4661802219162fa8e528c7324646e746378be2249a2fcc295132516e633c88be8b63003468080d900823882070c31501c115ae2fa8eea8a831b643ed453b844e1dea19fc33f13ce0fe2041c08307ed145e32086388a2319bc2dc854709390fce1f9843d14e91436380863282fb143425e817d0759028e2f5891114c6028c31b447388e606a2051c33f0145143625e8a29076513a628b851111ed134e2df85c109a511e629d891488930fdc1fc843d0a990fd62f9881e87b33bec3818ef687a315e42bf8498879f19dc4f843c188fa16c21cbc4b30a990cee0c1846906762d42199c281056a21da185c419128a0cca172c67713e20b94180830b072e0f3a1dfce0d1c161c0c70743b1896e1d52191c3d506450b862e585d109a60b821cec1a10466198432442e187a20ec2129c4f505c1093e20a8a3c845b129c1408f8282b719bc23641078a860fea06cc0110a82006c0ad844907f603641fb83d90786136c2bc84870abe0ff417f810708920fec1fb8013001a025411681e19a66059e01c8ca6820f006c0f0816681b3006c0b3844907f614941fb83fd0026056c1cc8487001a16742a783c3078a041c1ce84a301b2143401f80951c6d041e224810707f5059e22483fb07ee093c12984db0786059c2a783d884a7056c127844907ee0ff400d800d05fe094c01c809519f9094e04a8c76849f11241df854108920fdc1a189bd07f614942bc83fd02b6006c243800d0abe1bc42d083c30c9a19141e2823b0c9e180c1298371073a128425283db078208cc18e829903fa093c6bc439d873a123a129c92304a6128c6ea42539246128c01f8cfc83c303640adc1e10036121c2a08449001a004c1fb83fb127a1bc400383fd0af216841e181670c9a19141a1882506d208ec32785f911fe094c01f8d291a9634645208839040207f402f8f890efe056c2b542539806094c10081fd00be1dfc0ad8a1284a738b47268e1d03ae20e20f0c01b0892003400983fb07ee14942a7854303c20fd427486a7086a11e41e184db09221ffc4038f410cb223a434d80391a52094c69b469b993a094c65544e983c20fd4638800d007233ca1fac449077f0fec11683f682cf078400d84870a8211241e183f507f60fdc2bc86a70869006e22483fb02ce0efc1cc844907ee15e400d87cf012a133a270c5dd0c21093e10081c8845b11242a785ab07b2093a0e4c69b0741006e00d81c908920fdc2bc83bf0a821d7c2af41c980361124083c3f70af216741e1806b87ae3e2200dc6a708920fdc2bc83fd0022004c0b383bf07321504006801b0b8616742d0854f086a0f0c32688ff078a08b453c88a107421f7432c87d51e82001c035803f1ace1e6c69e82fd10a101ae7198e41180e075c15a81c88037150422483f70af2004c1df855f07b20f0c00d879b00721e74651401b88920fdc1ec83c30a821a9c4de8579000e00440b383bf001a006c70a8cf917f2384404a84e91c26141c0d18a470e0631d423d82f3115a024432284ab10f61aac08388b6803711241fb83d9078615042bc83bf0abe1a9c4de800700221494006806b1ace358c5f18d3d056a02542748d650346291c381847b05e613844f9889b00362372035c44907860fdc370806b077e13a428380b3807232c2035c5d308920f0c26d8167056a03a422483c3000e0fdc1cc800d00ee01ac3ce8435016611ec27088968f3b13a42d546e188920fdc00883bf0a8200343ce87b70dc2094e15a826b04ce0bd413c81fd03fe) (ReplayFast.packedGroup 6 0x7c2fa819f03ca039c71e806d064e3962073c01f0022001c04a846300820ac4073800d17a9039e13f86a701cd0ac60068d0483cb10ec70f419f803a01aa073c00d19d501ae00f831700d6067c00f82b107a6025421c852f01ce17d471e8e5904fe128c4e385731eda100472b82f5029a3202073c01f03ca004423184a30ae6404c7b080e688c700344b941e5803e14bc23189c707fa10040f2877b04361bf2231c1e512e5115613f84a31ed90f4e00f80a1012a10e422a83d3094615cc48b4455812a10e429786710bbe11541ff8573138e129444f89d9007a0d4464444558ce2177c11789c70802321c020800d008d10e621c8041001a344a1e9c5f51cb10b3625285728563121c00f898f0562199471389c707fa0ffc2008e2518f20b2e10d877a85633f0471283ff138e22fc2ef419f80d60b2c7258e1d033e38ec16682b0870309f413342cd802213c46e58007056a300c0eb86a709ae09fc6bf88e31c9d067e0cf82b08597007c0358381059a388c0618e691cca0ffc1658e4108aa19941e9445587fe024c1e9ce6704fe1c0c296820103f608f41a742cb9cd200446e886711cca0ffc1b88e670e06177c165867103ae0f4c642835113b21c246c243d384060f4c0d64351863e12bc30d81a0859b0e040358455059a0d4400f89170bea0ffc3378e5b1c7a177c2f18e5904fe1c0c020852d0f8234221a8c66f003e245c2fa8e5b0bbe178c72c8703008200f46848c8114c208f418f84af03f629ec1008d810956165a166c66f002213c4003819f06a213c43378011039e126c0068a4f0942120416643519c86374c60482b503ae1a9c26b827f1b0e236c735419f89e219bc1a888f7039e1f6c3e785c3033e177a22ac26d003e10ee020800d1a010e061c0801e887317d472d43818702030c1c7c66f1f810e062f085df0cde07941a7c0411a1901ae00f806b062f0ac4020800d1a0d0b2613c80b4840f1654271406b859201ac336801f02960d3c3bb85f51cae39641ff84a3138e1e3429287dd0fb204b432c88030b2a0c5c103434f803e3f243bb800d05ff010401e80470df9081e71e84e31cb101ae70e801f0cda3f04712806b1c4e282470d84a307fe0bfc3c684db0fb2081c2ca867f0d821a02037c4f300dd0b263bb82c91c46399c0618a091c8209fc0088dd10d4e0b2e0038c0685931ddc16482cb003e17d472c83911c7a0c9e13f80411a120c8e530823d05ea10e40fd42cb803e1ddc164866d002213c424d800d09420b2c1c882cd05b3010468342cd803e1e343ee804112e61964682813719d50b2e00680df0082343a164c5b104d90b161828f7c85870ffc16c84a10b2e40b438082790b150ac62fa8e4684db17d470f423f89be1fa20facf6b2025079622a823d1069074600f818d801a0104681415d8dc604be42f8842824b1df4097877a823f19dc7e040e79cd6374c09b8e42818717d472a4071878a1b04099406b8b723f1a010c6b101d9007e010807100d6039c165811f03be007c1088b50803f01c401080e70596047c0ef82cd1b9e0b1c71f82ab018639840028c05003e09e414d8a3f1b05047e01080e700d601c42f9898505ae26ca073c02100e2078c1a7802081870084009806b00e20084332800503c61b34130815c80d7008400f8e4900d639840738e53000a301400787891b9d01ae724807101ce394c0108005180a0f2c00f806b001e10346e7407180e23884010801f0bca030c73080e71ca6047c72f8fc91cc61c0c0928e3f04fe08dc0078dcf09be050c250900507fa0e042964125885a008208fc0710042039c08cc00b0cb608dc4aa826d0caa1162061c06d00e338840108e4901863984038800f1b9d01c60738e53003e128c010834100e1030e72480e71ca6047c3328021003e1b3406181e703ca04647ba86a10942169c4d981a10e6a1ae208fc1d501ce394c061c021001e373c00f80c30d9a178c30883c5081a128425285a70dde360c14c865f136608fc0d0411980420c840d640fd84021dea073c013004101c60028c04804338c40738c0503a2397c07e8d830042047c2f98e31003e121c08c8e63024a398438185f51ca600441ea85010f0a373c503800d110215fc26981031a16063421d87cf067623440fa864110f601c446941258042047c2f980808233047c7d3802081fb007c010811f031e38fc2f98e310232373c15a81250bea05cc0a88e530afe128426184411f22136c27a82530ca20c8c179895301f909b639980ec83a3092408f418f8ce228cc511411f9c62039c08c8dcf1c623884602811f1c7e0254730817184fe1a9a092c0211c620f54322411f803a008208cc6611c6103a614782c313d90086718802101cf001c32240219c62008432285e7124e320c00680391a1501ae00f84a1094a1bbc14e8d828043007c0108c051c9238c471081d700d6398413f81250d4e394c0088dce80d738847188021180a075c035873f09ae09e46c18645127e162c3bb880908d205c400883831f6901ae366866505560ad435d8dcf09ee1912010ce49180a38c471f867100423984355867100d60b1415e8fc11cbe09b47f4801f09460c5c1808e6303421c0c18f8353190501ae00f84a30ce23e1c13c88190f2a1e4c7b585950d0a1b043fc86ba80430dc471f401f83a2007c07380051c61007e602802104c639743378e21003e))) (q (q (ReplayFast.packedGroup 6 0x29a330c0111bc5197e01f801e8ca30a540d041cf93d2184403240a781b2029a067c5551029029e05381cf019e1944009830484e309c44d14651814e19dc395853e814f004400980a68c8b09fc38189de8c7309f46cd43059a5a0c1468e447788ee28c2278c2811cf10f5e6c5827f1b41033e0ca80ce86c70a547fe40cf87ae0fa41b180cf0ac10f5e1f48363039f13c433b8f890e56073c1eb4443807a3142110c221004d0d8e22181c30022029e33785df09e2001c33780a7093615dc1eb87fb08821b4439386b706c618f447a43d7814e19bc278849b0aee0f5a30ac7031111101e1f4861482b3056420344438026110a318cd29007e38b230ac04114e5110e22185e7007a01044ad4565807e38d2162c673058914262848614867f19942b2409b8966026a0c1c183067d0e163d483ae8147105c0514225870a0892317c67114291616178862e8837177420d433b8b0a0cea185c555061501be3a0806e88f3105423c4515807a1bf2249c4930a29147e28f88aa8c2315f440245f78ce227621b7c1a706dd17163328ef88b73129c4bd45b189461fda2b2c5e7125d0d361ea85e5069a1e12221c4430ac90ac638182b08acb004c0208d2903ca19bc2ef8047128d0aa62b282a88b4f19dc3954583920614fe01f806a8933068c29f84990b06272a2cbc03d193509462e1825082b316fc0ac853f1395163614c88928b1308f43f385608b030c6c035436f860a15741b7457b9eea20622b4c65f04550dbe1b7801b0ac3010c035436f8bea0dba2a8c27f0e390dbe2b0801b00d60c14000803b001a30cc660823d14c20c7c0fd82f50aa20804516877104f209fc3c988d51e461ed433386d504d61a7c155836e8ac3006c035830500862824006856a8aaf075c3964551861223b450b45418bea36da29ec03919810f760ce842707ba203229bc03d18b90c6618d83190fcd148e252827d07da1e543db868a89ff17d478f44a98d9221cc254852506ca123c54184a105f50a1e80c8f6b074a0e8c2468287091d12a636287a70d910a1e2c6856909fe119414340f98636155c07c87c486331b2418c887288c30c6c3f386c910e615441b289fc8633154436d430580361184035814b02ee0c6c3368093028f19b439788f9096d03e607c8146819f155c34c8713202e0c6406784a905c60aa438c830489ef0c2425b405180a212da1ebc3d7149d0146189805089db001c1f180971e51138e0038c1e89a708cc7e781a0896f1cbc336812d0df215ec23544618bea00fc00d80431aa228243bb80071a76357c5f0827f0d4e1182257c0111bd512162508500890300446fb447f802231ca230c01119ed090e021803f11f5006e142801a8187000404e401b8486030c00d81198bea3a52061c28504860464230826d0036030a230c34f0bea090c08c828500363952121c46104da090a229c3a1074a0f14250852284db24044d0805d02ed090e229824301b209b2229c46108a611a653b822888a7090c2fa845308c60f4c46380d907e5118e06c8e3c88a7098c06c8452813b002404e44618de617d4121834f01b20e52229ca091c7910ee01c8d448873129413e902c87e71ddc72c43d381b2391a1cacc81007234221a7c9010fce05dc31887bc84871bcc12142919d0e00d46ee42438bea0d3a0cdcfc90486066c289829107f210742fe434f823200fc16c433581b23a52098c5e50262140217fc03919250b6606c8d1a856f02540234241812a37ea0c6c4a50b760e5208cc5f5023104c615b81308233036408c818d0de62824120822905b200fc6a242d9918e239a120c77713b508a620c882507f2179412083ae831b1bcc0c641dd807234e20e8c7950f6e292a0c6c03b024f00fc62c4119850a036401f86f31aa5026e1d484b707e501ae0e8809b00d6007c2f281dd0452004c00582370102063408c82ff0082344c6758d0f1a2214bc26f87e91002049c0ff42299456026a0eec00f00d5026e04d806b05b2007a04dc22900d6007c04d81dd0016003c0208d0f19d60ffc464809512e50776035801f001600f442e86fc83a3026c1da806b0cda002c397823703ba221c3a9847508b216942cf82430dee04b419a89b2813701ac00f809b03a10c9e101902c845308a4035801f05ff002c1a74229803e08a403582d980160b62114c06b003e19bc2ef800b0bc60bfa0e8c00b0319067e1fe877a831b0104684409b802601ae00f806b033e07441148e390a5e0634717806d1c6e026c71a80411a0600246e384df0fd220040938a60813717947d9803d18f6109c10d814d0fda18ec2c0809a845307440358a2b1c6507460358e191c5a007c0cf8e3903a214bc0c68e2f064e38dc25189c70ae60ff42008e3508a631ec32d88170ef625ec3198201045235f4230858913ae1fda193ce191c5a38e44048e350ae60b0c25084a50402080c2d386ef1afa31ec14c883f062f0c7c0d042078b7621aa0e8c06b1c5a067c71c8e33071e38d40e88e2f03ca38dc381820685631e342e28686840f007c1ff80411a0600045ff897f0fae15b43e0862683cb19bc049419f80d6067c035866d1c32007c0f287771c6e128c5048e2b029638d43c687dd0fb21964401820683cb01ac70c801f1c660e443bb8e2b1c6e09fc7e480411a061cbc11e864703f617dc10087870335067e3b68e2c81cf109c3f6406b80d6) (ReplayFast.packedGroup 6 0xbd42a881e51b1111de3738beb1ada36146bf8789012a36220bdc4770a7e01ac0bd84bb046e258c0ff820105ea15442e3417b82f6010c670417b82f601b42e3c0431abd14fe23b853f0b0f1b9c66a453f88ee1b9c01d8229189511de29f86e7045222a20bdc17b12f90fce6698ce3006a337216dc6911e25079e686803b18b905ee13e84a703a216f47b58a64802700140bd80131a361dfc009817b1a36079c74a82db0faa0bfa16dc17b00261d4c68d41e782f6004c1f98d1b13ea387c0f38e8708ee00e46498153144e0ff428181410a4a271c16d44779a36363c281823712c612940ff8039192611bc18f87c5016e1494308858700c1079e68d839705fd05ee009817b1a72079c3de424585f620dc36241e783ce004c0bd8d390f4e1f5442841e7802605ec3e08245000a004c0bd8d390dca38f401c8cad02a6146400784770d1e07dc10683110342079c0e985c705ce0342428c03919591b96009817b11cd0916009817b1a721ef4002817b0026369c1f98eed1a721b9401c8cad072e3b8437a8245046e07fc308807c8dcb004c0bd86e51a7200e465688398a061f144b146e5802605ec4738e3c86430c842a8458d899a025c362858d05f505ee009817b046e258c0ff820105ea1544372482987fa14b2402c03b18b11fde33484bf12cd1b860a984bb0dc11f6e2ad85cb0af220320bdc0050082004c0bd86e71b6a1fdc11b896303fe080400782f5145a00fc13c806b02a603443628fb51f6e1f6a3fdc0411e490d763db8795046e258c0ff820105ea0d740d647f99e420da478347f7808214f2379c6690de6235a0bdc09502f51f6e17381d28f8b1f141fc46e784fa08dc4b18201127628b21d3c141074e272a20bc419013105ee009841702f600fc3ea8e590bd308dc4b181ff040217a2254c6e71ea505ee1f98013082e1f6c01f800500260fcc1cb885d123605ec7948e55133a3c9c38184a902a611dc100852d07fa01f41fb44a99e123ca46db82a509aa12ac4f2417b80260fcc1cb885d12361fdc13f88c71c8e3c2c381817b02a612a423b417b854a13540bd8dae8fef3964786818d1b72054c23b84a90dbf09e406886c50a361b7a254c201145a06c417a879503fe3dac254447794ae07ea1cbc419104a1fdc1fc809912821aac23b83968fef106441280050fee0fe403e813b11c91fde20c8825000a0fe4111c07d0b3e088a3edcf3104523c3c4638f2b007e396c3eac0990aaa140c4b187c580ba050220bc039012a1f14009803f1902105c38e8cc286170264281830a882f004c66388c7196a17943ea841714c60ab429285b918cd1f5600988c7196a179413f8cc50e060e141fe83210a591f1600983f30d0300e466445e985ea15422a9c9870bd20d0a286c3fd0a1a1a020acc7c502b21f221eec19d084e0f741ef87ed02a6278204dcf790aa6026c49846578cae141a3d6c41712010fce1f980130f5a1f0669c87bd80823baa3d6c3f3002634e438687a7807e38f23c3c0411e451d7e01c803f19010fce1f9875e8eff0104749475f8026346c11b87e70ea700fc70f43f380260fca300c03911150fce30083f30ebe1d4c1148c588ebf1c343d6875387d21d7a1f9c60107e600143a987731aa6337c5ef827d001e33d40e885bd123201542538d568ee700fc3bf460187e6180438687730f3635123b9c2850e1a1dcc0c687871aa51dce142870d0ee518063008d4500823c1a300c3f30dae1e9c3a986011e3e2e4c5cb8d51094a00fc14381d08c031e9c0208d530c0207423a9c7550ea626ba3d3cdb50eef010466f4773801e1dca1f9c0130eee0fcc00787a718b20c646848043045235423d3c00f0f4e1c343d6c03f045232023d3c04119821e6618c853e8eef004c01e875f807200ec3bb8d50887700e46a943f38ebe10ec009879907e6351465a800f06321e6e01f8e4687e71e6c01a877f0e1a231c1f9479b8f361c340078cf50f3b00fc6e6479b801e37fc0208cf48f33354c661800f06321e1e01f8e5488771d7c01e801308751dde3868d08887710ec01c8d531aa2231c3bb8d568eff255c035475f8ea61d540538285135d1d5607c828500d51d4e0538041008603e4684474b808231623a0c8831be91cfe0c4855a84e309c480a4107820e20a20b2c16502891cce1428e928cf7129c41742a9862a19ec52982a88dc312f43708f508e6301ec223443f882610fa31ac4210c69110e02084428e3b155409c46ab897a11e40d989410a8e209435546ff8582068237dc66b0e55199e37d86670dfd1c6611581ff06fa0c721b4c427033a086c3f7836900c51c4e2e485c10ab51c36136834e8dfb345401c8c8c8def0fdc1fd854f049d1bce2ff849e8de315540a9895902820e9c28380988dd713cc7cc46e3888e01e443946e185f60bb450f4109855a042236cc5ef0cd211b236ac4a712551aee20c895d10491ade18a814c86870d0c0a645178cee1a9425a828b01a90d0e1a1841f0fde013c10d85cf0a2d1aae1fb815f0bb6093a34fc54d096a1442345c425126d180625283ec8983029c30080410d150eae26083aa8c031a7c0068007014e01045f180951aca09fc35386008d3f029c009800d008234ba34cc041007a3152345c00d1a3d14de02085368cff1eb44c140a7801a029a278c03b003d0f5e1eb827d09e10e4e17a83928ce700e463d40a7832a)) (q (ReplayFast.packedGroup 6 0x9ac1e280ef0f610ab65fe87891c4d04d601081351d16004c0108135046a003c0028ddb182200fc70e84df1d2208dc394896303fe0c4404a81d307e63a3c648820f110e270412d809108ba3a3435a8703116508d611b872903fe0c4c397888707e5086660a8ea31bbe3a7c6c88ea102061c0c14088d882f71f4c18582370e521c644b14135826a05ec10c803f03a601aa10cc013076a0e5a0bdc13504521dca07ac491091a149425080f507f104d60208021026a04ee01c8c94826b08dc39489630fa605ea07ac8cb07f6113412740b3846e1ca44b181ff0fa608ac17a8259064a09aa010c005004101de01f803918fd0126213834e804304ec010804900ed015639481d312c625544b2822a8093074c34c40218276008403b8d3b0e3a04ec010801317b634f40248d37012a35043c48134809304ec0108d3d1a7601dc02a87d3002634fc0078cf109be01b42f2822918aa080c05983c507be012421b83fb07ee153c10440b38bca1ca44b1822b12ca119a024cd3f1a8635043818c5500260eec3ef88270c4e08dc48d83fd00921ea444a88a280ab34ec02a87ad0f15008603b80b31f82008410c823701e902ce02080b283a708dc394831f01eb07fc18883f28167025409d807701661c7411b872903fe0c441f9831f132d02ce0098077027608d4156895705ba258c11b87290402003c0ff831101ea0fcc18f80b281eb0d7407a8f030f1237ba07ac3cb074237c43a380f505b61c0c1a9876f03aa35c4637827903a6054c15f8fb487431e243b08341007232cc0c68daa86bb3c143c48df285bb08dc39481ff062200e42028caa855b308c38e8c271852307c61284a30e1a30ac3818353179a258c28182370f8a07fc29282f510f108d60368a2b00820ab2010c23500422702156c13b00ee0ab43e983dd13190ab63b6813b05ba3bd4156801285bb0b743b6813b00ee004c4b182370e52246c00781ff06220d7477c83d91bd6137c3b583a1080b0c7c1f9c9b3080a06821d0ccaf0456024412d88870d5e22ca1aec23700260ed41cb817a85bb1db409d8c2300260ed41cb8039179908fe1ef89ea82d300f462b413b812a08fc0b4813b00260e842f48be706ba19bc1c7876b203235a46a683ff12fd08fe02085e9047d0b6e16e87be847f05a409d80770026310411b835d12c607fc80c820105ea00e45168ccd04f21d7436286e109420b6a0b4c07702d2004c09d85e90742359411b835d0fce3dac0078d6b047e33f21d0c5e91abd0d3e40b87ec806300c41e341698bd201dc0b4800f002604ec0208f331c1a0d7439486e71ed636f44fb818d894209120b4c13b00720104666413b80ee1c740b4807700260d3c2f48be71aca35341e5818d046e339c1ae81fb03fe406410082f50d220e8451684a107fa09e406b813b07f10d3e2f4816900ee004c1a783f3081611ac78c440b802601dc0b4834f07e6004c03b8169081601dc009846b86ba140c11b81fb063e11bc80c87c503fe02dc4bf813b1f25102e1ae8f6b0816124429288388817137c20543f3988a30bc28c818d17e2289c122800f07fa12842958bfa869f22ec1f9834f07fa0fdc21b846b079600e41ae87e5001e0eec26f8c7688d700e465e440b801e37ea1a7c039197a28441ae410b821624141a7410b869e240420e88630ab20c243f3831b08d6042a1f9c03917a105a600980770fa605a4156c3b5072e0ab2190c54f13510ab611b81fb0e5205ee1158259110e074c358876a82d3240420c834e81cb1a7c09c4077812a01dc072801300d630040b484771c8105a672281691c761e240078dc882d3341401c822918f9039601f809500ee03940218d3a826b003c67840e580ee004c1da80e51a7a05a469b82ad026905a61428397026b00ec62a40e580ee350400980e50f5634dc4b8803b1a8631540238fc881cb00ec1148c5480ef05ec0098077026a01ac072823712c607fc10082f50aa2079468840e5801e33ac5ea8d0d02d2341c3c480e51a2105a611b89630e5207fc10082f502d21544688413580ee05ec09a83f3064217a436c85c687e704d403b817b00260ed4355832183ca17a46a6803b18c20ab60238a2e826b01dc0bd800f026a08dc4b1872903fe080417a85510b8e14fc0b4c00f012e13342f7805507660c74205837b1126034a09ac077001e04d411b896303fe080417a8551012a161a09ac07702f6003c00982ad07e6003c0b481350bd233f20b4c5e91ac904d601d85d312ea201c0b481350641174e1148c608b0f35346b2803519f901de01f807708ef1d5411b872903fe040618e83671386191c0e985fb145d01de009803f00d611dc0bd8077001e039611b81ff05ea258c100867906ba28b47b5827901ca221404040e58cf2039443f808081cb137c4fb8491094214944da80d680ef003c11b896303fe080417a85511c9e399c6ea8c0b07960d04250800f12c6080411b81ff05ea15446ea84df145a0d7413c87e50ba603541dd810100ee039223bc17b001e00fc03582ad07e600e42f4822919110fce04b84cd0bde1ea47b8841500aa286c449815e82f7003c0bd847707e601ac29f823712c607fc100804305ea15440f28d5e8a7f010c4be8cf7006a351a1f9c4770b0e11dc0bd800f0dce0fcc142896319d2080417e8a2d03ca13ba23bc17b001e004c01f84770dce08dc4b181ff0402) (q (ReplayFast.packedGroup 6 0x180c35e41c7807a33120c7c0411aa504661858021012e046409dc23d027617ac41a80ed08ae195411f81a8823317d474b409785c2046430b809705e6063c30b85f312a61174071833506760b6416e84950bea0d3c05e853506ba3c8c38181c686bb17d40e38703124e0d5601e8cc6838f070c4e481c714020b3c1ab8a60869f038c2f9834992a60cb20f5c81f042607ac2a442dd85b20cec0e182dd00290cee07185f312a6004400485f51aa2249c1968514866b038c2f9895305b217d4792832d0086396a08cc02101860254185811906160cec2fa830b004200242f283350a5e3a646ee8a611f120bd473f8591056a20aa19dc5f51d250cd62fa8e9a8617003401042e180d20084170804105b20cd418582f309fd0c2e03480210c2e17cc4a980e3124e08cc179832d003e14cc17e830b0416068439a864d0c8e11d422c817f02e60ecc30384a10ece06fa19ac18f05e615aa196c233132a07fc192c20b06270c440d0430b8be62652182c92705ff00f465642e180820b642fa82e085e7038c2f9895304660dfc1c3822b12a2113432642e19e4a0dfc20c868085b3038c2f985010986132416c42dd836a14e402d856685b717cc49342d992a608cc220899512a2193204bc4cd012e1b1c1cf829d0c120cec1ed42bf873219fa156c0a705c1063605383768217172c34540f5813639d2071c1ef06c5026e005801280cf20541e7852501c5008604d80131a2a008468f80a700cd008604a809b1a46004c68a802100360c140858d19031a348407a8074831b052c010410b8eda008604a809b002634542fa809b0042335c69184a71a4a346c16c8d1d0a5e404c3fe87691e96042c68c87a1129e34840c68c508217026c3b58007002219c45eb8ced0c42345a010c0950136004c68a85f50136042c04d80131a2a019c04d8d250a5e348c0108d1900ea34840218443000e340409ac31f04361a5a010c09b1a4a14bc1f48d23090e010c2218d0100923484381802082170b6468e409b826a042c0208e9d01360cd2128c5bf04a1042e009810b013639c402080d91ce504ee2f5813a8217025408542218022054c068800705ce3ed20cec3090636204c25b4147833a109c0a98061044220ea085c09b028e042c00d877e828f0ab4085801b00823a2409a8a09028e00444254147863605dc336872f1f9218b40a342ad8eda042a11cc0110f31042e020810a831b02fc7e040ef81de3e22010c10111d2091425084c910f20bd4364802110e504ee21184c9076504b6080818c8217026c085812d0276036474082198b063e2209dce991d363a1c73f84a31f1223a43388a7d1c3e1b2c4f8412d825a036400e8e80825b007473f410b8216026c0968e931d423a8c74480111bbe0ad40528d9104323a7c7e080bf027508666ef82b50946026c7498007007e01ac3818039192a0c7c0a98697040208643db882d04ce189c13c83fd01a20bcc4064219a0323dac1d283a3091a0ff41e284db12ba0f0a096c0d904c6026c09a8e991d363a1c25181f31bba0bfc1a1846f063e000c74b891b016e1c0c1b5803f1c3e04b426a82a5123a2792096c44712ba08041aa410b8136042c749812d009204ea096c0110bca098c003891b027614043c284250842094c7c884510882188c28d82a50431042e06c809b04520bfa04dc0950135040618387a4813717d4009809b008239cc085810081eb149429885810259026e04d8135002603d411c85f51cde39ec73a8e79055a0afc1a180031cee375c381803510fa38643fe85050daa1eec36f8d8a857f004c37e42ad8136004c09a85f51cea39e411c8e6f094639ec07a8c0d007e0dac1e58e19089a1bf442283430fb239dc40185950e06123c36a87bb0a4a362c13c865707f108e607a80130bea08a437e42358b82113437b409b826a004c04d823510d217d47378e6d1cf639e473b84a30ce223a438189f11c320bd41a44235802617d400e8e6c813708d41a180a1013508d602080a11d0108ae2088415041f18a446581a283a719bc2ef81d30a221744208844883a712cc1d484488147196c051417b894226aa09ac0a7026a05ec38e875282f704d4053877e826b19bc07a85df0bea004c4af8101807e386207ac01300820cb2077c5f706a102fe32d85dd029a086c21480be816714bc19540ad815a111a009c42d002501562d181928043168c2ad401380420154059802100aa345c009871d007e386a059ce810082345a009c02100aa3a0c009800f000a376460780b31cfa1e2404a8e848167008402a8d170166010474040b38026008402a8d17076a1db41cb809b8072323a02ac0210136015468e804300d6074c221409b80aa008404d8d19046e1ca44b181ff0166347c142871d0cde28bc18e8fc10bc60df4023822a81670154010809b1a32003c67680ef0025026e02a801300420ed40598d1f01360e5c0bd40b38026008402a800f19da0ed426f876d072e02cc3db8f6b01e901560808013046e140c09a83b50cde003c2ef803f00d61a0c4b181ff06220e3c1f9805512ca221c12c89c1143a08e435686b50f961262080c237026a08d40ff87290e3a040209ac013004204d41078a7903a600e464b420f801e03bc01f8dc503a61d92077c23703fe0bd400289630e5200d426f8095055a0c441f9820f12ca221c12c89c100aa1ab415584370c26) (ReplayFast.packedGroup 6 0x49c0e382ad09e20bfc14084a7069a0d3c2048399001a00e452a42ff844a003401c8d3a855b08942538357195e0ccc23f41c7812217d401281950232049c1568cb7001a00e46a34127998208947758281094e273c79282491e421c0c01c8705111a354208cc195012217d46658f1f0163003401c8d5a812323fc04880b1007a00340208c60816302c4048c03d139e08940938091023212940e3828105fe0d241a7c215069d0d26006804118bd0bfe252804307fe15cc1a68c8a838f003434c4127812204642fa8225139e129409381c70802253c1a684b0838f33242b9852f198a271c10a819e824f32b4779852f129d024647f8091024e00f465e4127832a009415680b18bea0d52048c249139e0bfc1408119094e17d40ca8025038e13542178349012200f465d4091800e0a04253824b197e30c400685e7024e100c6a780b1012222921a4cf0f04963c2a0e3c195004a0ab42fa81c70502129c2fa824b007a332217fc195044a0d242fa8025055a0bfa08cc1950232003429b41198bea04621abccc1000e2f3a1a7c1fd05ea1c1413487010f6e1e5c4d6434d850212ac1d289c70fba149430c865913010d2601e8caa867f138c770433b8be624d44c8810105450cd62ee892682b3000c0ac4305801a338217fc2ff044b179c7c4422384261cf449389030c3607ec12c822504450c0e18a814485e714cc00f42d98a5e404c7d683ee855b17cc15683d50a021e14440857f0a3a04cc2184289807a319a12ac0030002046a121cff10ab5088e14481a083f3240c18a873d13221a8c4fc81f906be06820dac4ab0d0d046e0f885390e9a0f8c0da877500b6046a105c52f119906e60b1832481d311bc0724025832a009205ec0ff022211241e881a280ef11ec325402580ee1e8c0124077804a179c07440258bce00940008076804b01dc006802500ee09244a985f5044600bc78783351e16038c04e823d037226c400480bd1e0e11741ae402580ee17d4006802511fe027408cccc3007a3c7a03bc92700ee0cd408c40778416249c017833500ed082e4938335004a079e06c8242832f12842b940e9851e096426c895303ce03a40cb41f9841606f412a81f884b3179c49a4197832e27520f3c2950b0a06fa0b1c211131500960b185e70002254c12485f5044606e40f389270ade00940df89d50b0a27b424a895103fe0d5c1814025844600bc13c8295004a07fc04e82f50a6a002412c83051dd509667b684a30e8200d472c41e792a6038c17941638bce09643a6833b0bf208fc4a98279053a000c49382330e6a027c3238475086e088c2fa824903fe0bd40f3853508b216fc0b182d91dd63bc44a78cac85b30b6452e8f6d0fe6128c33e8f22867717e41a4425992a60cd419d8935037e07044ea82590b0a0684119873503fe0d5c2908faf0c8e1814361433b866a254c1118279053a0a5449382330bea09240ff82f503ce14d419d82ff85fe3baa19dcf6d09461e1c6ab41e78bea079c2318ef11dde3bcc29984a31131079e134865903ce1c1c3af8c60866b254c071832c864b08cc17042438486145400f43038a424082179c49505c307fc19281fa83730a7419f40f1851e1774139827506ae054c18180d101e229fc0dc8fb485bb00340208d3c836f089c0db865b11e1065e0cb8fb48447179c111407780ee22ba16cce03006a395a11fc95313de17e40d0422392a6038c09384d283cf1c1c01c803b1a2100be3b6802e831f130c3e6415b88422622098c18510e5048e213853a813f08cc32640978b421932017c02f0bca056a017c02f012e17cc4a980e3024e068424a800d001229844ca895106ae1934323845713d62a0411f4097805e17cc4a980e3024e068404b88ff0ed60cb4119809f0e6a03b4323864d0cba11640bf85a502e6181c30181bf0d7a048c0ff4127841622e204bc02f06fe106412481a7012e04c42fa8cc50072355208cc60103cd00be08c80c30232063c0938419104a0fe42cf802b0b9602bc2af8153005d00ae2cf83e10c521acc1d6802b01a5049e08c8223024e04620c7c119031e088c093c0d90bea049c115c03900763422093c1271901088e11a85e503eb08ac1c2418f883220941fc86bb044505ee18880d1022606820b8c8e90ac1046604a8171023213fc04f876a823317d40b8811902f6063c1f18775000e13b42508f2b1c020074776899d026e1d643d786c10a0a04cc34387031e4d063e0bd81710ed6046400e809f1c0230d4776899d0d4d05ee0b880110012063a0b8c76b0232027c0b885f5003a3bac7918f2504fe05ec6ff86a7026e30cc3d783e30eea141425086850d0e1b0438181331e4105ee7758f2304fe0e6400480031aa230cc0eb81af007200fc3c98cc100d616543fc810102f609120b8c5f50ed6046400e809f03ea05c408c800105b21dd425090130082201c69c8cf512c2355a16cc00105b105c60e18171027600520b8c01d0bca05c429782dd047a29840fd82f504020b843b88c21187220c461b42e18f2a1e443fa885f0dd21c94326843708ae0fbc1fe83bc85bb070c00a41719de63cc470381711875027e28084c3099211047c884f50d520d3404f41f58232007416e8003001200440fa804117bd07d60eb804300d607d401e874a83eb0c7c0808697048a080425081ad03ea1e5216ec00900220b660208d58847f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0288bd91a521794242818f19b20a040088cef12321da47e487fd202634d20c7c0431a0625241ea8fd3099217941d7818f002218d41298f910d3a266a212c2db129101460f1832d1a6a0adc69784a3029634c41ff803d0e22314c26d830900a1067601e8d03033a314a211c0d91a590ede15b8d2f094a15cc16a8d30865b0adc697852f00ea00f46988c53065a0b54010432d856e34bc01e8c530a5e271c1fe86790732069c1de832d19b2101c10d883a865b14bc4e383fd0b7103f615b8d2f0a5e271c1fe80751a6203f42d840a1856e34bc0f180a11a6219c425183991f121f1c1de802118a60d4c3818a091a690b6604a81e2846b025469381e3046a0b6401042359a4e078c15b8d2f0bce249c4ad823506be34c40b18409064a0d340718cd885b30adc4638d2e858f313401e8cf684bb19dc12e809303c5097612e82b70cee029c16385f50e563422163c6770ed619e412e82b7004a029c2fa8d451f12011c402425d84ba004a0f1c1e305b231820f1c2c7004a34cc19681e307e90b6601e8336858f004c699802106de35ac196802f0bca0cdc1638d57014e0f543c285011aca22041fe84a10f9e10dc16c43379abe0cdc04d8d3301b2202a19bc025046e34ca196c32d1aae029c6b283371a6600940088cfd0042001c5f381d7084235341db8d5f08463e242ef8d41006a0ad426b8d1119ce00f463080bf0765108e19b8d33076e357c0128d4d008e00f463043b7865a03646ab433793a60cb66a684231aca17d469983b7000a2f9c009876119ce16cc071881b0bce10cc6a08337006a0cb46884423832a0b1e0098528854717cc19a8991126a11b40fc82a28573405401042b7856e065401042b7945634a40d3866f05720adc1af42b9834e19bc38e8d2d12920ade15b85de84bb0ae4163825d0d364072210c02506de008220dcc9b0072349a0b7c00d02dd0f7e2f083de882b3b144e38ec883bf17b40ef428d84fa28b2045c301051a022a1b3c269145a1edc10090190ac620ea11bc09b12c608dc22581fe813f06841b3809e882318f430942e58cee0b9427486a5006d102e067803f1cb50db61b68555013210f44e5815508690a1e7b585bd147212942cc8286818307ec06081fc8037009400d440584fe0c8a201c3d71459077e0ef821f0eb50fce012836f00420fa42c443e18042003474b43df825623ac3bd42f7812a001c1cc83330bca00bc17b83e100220f7c7c48dad0e8a1a9a17bc2f7000e03646218007008200345f442f780220bdc00680d91ad6010479b42f78666075c1f987eb0206003417b80d91c1d0fce053800707320ccc1f98f3b188e385414181d7103a1e542de848512310bde0208cfe84f70bdc13d826887e736fc0178f1a87c330c40178bf287bf35ec0178dfc87b30094743836f1e1d0f46395801e878730cc0018dfe877b011c69443ad949a0da211cc1a7075a34b411c83279da232844b5827f09460c9a1d9c0a70022054c12887db137d0eb605384c11d990ea60a6821b05ea223c7a9870111fa1eda1d3c6d50b7621221d0c2fd0a6612a21cfc2fd09510e7604a8ede872f09f42528f6d007a0bd40a68c9e870f327c1bbc0391a550d8e6cc85b91d910d7e1af86731a050d7e01d871a84ef17d4338872b06de0094035876b1e0e09dc78f853506be33040778db514721ff47aa803f1aa2166c00082010ee230ca1afc6710ed63c1c7c4892511aa10244e342778bea19c43b58f0706de3c94395802500d628bc49288d50e0600ec66080ef06a236d415e86d3134609dc35c884305ea1c94536435d8ce23e244f883010c3617dc072843d07390d5e04a8f0c869f00942b04349906a15a432443478e561582199c0250615067e100819f1ddd0c161a3861485ff054c3788555074d0bce0a9800100121fda055c079015617640a042ad8cb620d4076893f08e6032214bc02500d50a2629782f283e7040c0eb87ea83df3e8c32e82a6837700340208cda820f17c414b81ef037502462f886650b36024414b86cf02d900964e680248123166c108832c804b041c06c88ff004a041c04881f318d200e418241f3807a009404881070082003462541078bce249c2f38107004a024411285f51b4e0a2415682ff1b5e07cc0018d7485ff0954156c091004a17d46338289004a024401c809d19bd0a2601280910bea0a246da4107804a02445178540812323fc04880d9049217d40488107198e030c01c8d56820f17d40488349020e030c11541078692089404882ad0bea0ccc17f82810bce030c0b1832503de1b4c306865d020e19040ff82f504d2196401c87071a890d261128091055a17d4253833305fe0a04012848709aa32d466289cf0e0e246c664865912de1c0c3b18c8113ca07140b182a305d6269217fccad05fe3b82199c091055a179c2fa837f070e0ff41008333069200ec1a78e571f92396c36a87030e2e210a1a7c1c701210d264e781c7199225bc6404333812217d41128cad038e00ec71e42ff80721bd42278d38855b024411285f5032a3ca46618eed046a273c1408f271e561c0c1568f09095610242e681b4855b071c130c03b1ca908d62f385df0cb6106a0e3c38704220dfc192823503de1b4c130824e824f2404431855906361f9c32186668233151c4d4409191fe02442fa8119199a3c8c00680391abd046604885f50232) (ReplayFast.packedGroup 6 0xfc09f40b5800e01ca050c0a700e73b0c038c09500df02846f1807100e601bc76640738142378c1da82b680e33b441da8ead04fe01c4766832301f901c60388073016a3282039c07300e2080406240a180e2080476880a100e6056476680b5194203167688ead04fe069c2cd81fd00a20bd401f801f025a0d9a05ac203071e3b3a050ced1076a028476684a3043e08d2050c07300e2047c767820301de3282038c0711d5a02847ba81b104f2031405a8de2818b01c47688ead0142031400f81590b4e3b320acc3b509460d040ce823480e33b4413f80708143201c0d68de31da221f476680a11d9e06ac6cd81df02b106ae768887d1d9a19dc0d583d0835b0b2403841ab81de00ec65040c59eea00ec80a8ca101de366a050ced10142128c766807104fe047c75640a19da202843b7827904fe3ab405a8de3081a047c76640a1878a178432d877d0266075436081ad0f2a1e4c80c85950a1a0e92038ced103621e543c990190b2a02842f08a2f1d9a128c42280710d0902860d887910ada1e3c7a280731da2069c76780c50942128c766866f0936127426d84e501420e6c10783bb1da610dc0f740a19d9a189c31287030c9e3b4c0508fa3054e1114092c03f00a1031676781b10f2616543da87951ed63b443b7868707721c043818ed30cda1cbc3ab86f90a4a0bd42458f531d9a0b1475640739da2366c255828300e63ab406283a3078a049480a87931eea165443586851d9a1b040998ecf134605661c88ed2824b3b446cd84ab00e63ab406283a507fa0a0c10081250f2616540da861f0ef63b3a092c2011da2366c25580731d5a03141d18691182e0e941e48283073206bc0ea81ab0d0a211c1dc8f6b0ef204947668ecf12d6077c0008ed302b207020d5c24705be06660ed837310aa0662062c4ab05061f743ec8f750b2a06bc0d8868503aa0804360816b1d9e268c3858ed280e73b44255828303561f743ec86191eea19642ca80c5018e06bc0d8826904ce1a141948247068a01ca0d5ced109560e8c1e283a507fa0b4c2f0877b0efa04cc32d820103aa1b04319870103550b4e76884ab05060e94186826905ea0e8c1cc8ecf12d60ee41698ecd03be13dc769430d89561ebc7aa8505035e06c40da868503aa187c360816b1d9d0bc660b80951da20ed43c482f0837f06fc003800104690bc66f182b7801203f210fc00d0002087c76142ad80720142137c5bb1ce5094e11e82ac843b0c8c02841c18002197c02841bf8006378a078c153051e03c40df80d103820bc410e830d06c209ba07ecec3046a378c0288039194200fc00f810101fa025476888ff1ce623a4756827f040e0c7c6cd86a102a6000c4dc423580a23b0c01c803f1942007c080823501fb128425184a51da2366c362829904660c7c07e423589be1234403865911fe39cc04a88e91da23ab47a982d305ea0534767421f8682305a107c3990c2e25ac1fe86d70942128c76680a70cde227424e849b0b3a139410780010fe20c3c3e1420f80a200fc00f815305f60054011806083bf077c14181951ce5077e0ef8ead0cee28ac75c8703014e3b0c0da884720321efc60b800100a200fc1e841df94563ae4255870305021c140da82f510923dd40fe8195040206c473941bd9232378a0dbc00100a106760008c16831f328401d801f007201440ca859b14c208f44748ecd042a084417a831b05c23ab476780911da6038c7688d9b0e06129c1408704828f328401c813f801a014202ac14500aa04fa08dc6391d5903f64f181a081933db477040a180d63b343e48ed280b317b47dc821f03be06f2028c0511a6a052c08d405180b2349c08d861701b634a40508d2d0192094c028890d0101032615b8d2f014234b429780591a4e036c6948d2b0192336451c87fd1eaa00f462983b7004209f452d885b01fa0f140ea8a2103c503260508d2d128e046c10d80db1a520adc69780c90946078c0508d2d02361b34099816b0066111c34940c9856e34bc69580a11a5a046c06d8d2920261ff47a5865b028e078c06483c50745051e08d85e10dae016469380db1a5202846968679036e008413f80fc80b3046c02c80a11a5a051c69a80db1a520cb40f14147814234b449684068237051c08d8080828f0adc69780a11a5a036c6948d3103c601d42978d350086067208dc11b01b6178c2f383bc8237314c050803d1a59036e04a81e30142046c06d40a1828e34a411a83710141061e0a986c501a2146c26785bf0b96150c3a180eb1395051e0a3806d03c617942348f890146314c6938d31070a0ff40c38a250042071c01d8d02830f051c69a87030bca3e2469382f505fa07f46818201038e008413f852c828f2824336876b046a34a208dc003000e34ac677801d1a4e046c1cc88c3021702040f140db9a5a0adc69786790bca036c66c84a7028e34c4085827905020a0c693862f0041051e15b80431a060f744a4410b856e34bc125842281b7063c695801d1a4e042c06d801502370adc69784df01b6179408d877507c60084250827f13ee050c3fe85051f921a1469a86c10e0604cc698410b99de000c15b8d2f1a5a007469385e5028e34c41d78021007a010c6298d030c6a042c7e4820f1a6a061c297870310e60bd425444239f9234d21d7c4251a59051e0218d03028e25220c7c18f0845094e15b8d2f0cf2)) (q (ReplayFast.packedGroup 6 0x5ec06687e2830b06140fb8872830b1b6c2e1821b0855059e04784b5097203cc02cc8750345009e02c8027004a048400f413581d6061432880d0804f023c25a84b9097a054c02c813504a2068c07980a7002a12fc0ac811b01a226ec7e182ef09061ce432e8061004e184a08dc10f01d621cc19880f9841a0c4a02cc013000a03e402c822706fa1a5a07cc0050026023c25a84b9097a054c12881a3042603ce223847d1075023e0ac808f023603e417d88e301e619a4352811d0d8a0bb44498a20811f1b140a982131f1e023c14d833505aa20ec15187830dd905660a98315060621cc2d18a5903fe083410b80850db60d9415d81a0828f1b1426380d0828703ac0a98447021a01e434a8faf06fa2302043c0870c9104fe8168ebd0e763b0209dc5c90b8204b62ad89ca823f054c030825b1075008e0a986c910e6168c2ad85c90aee15e417d806101d6008c3e1411b8d8a0bec17682f3048a3f0c19786e2821b008c22340fd83f607f4183823281f309140a986c505f60de419783eb021a0152074c15306c20b3c17382e301a10306021894a8117022c40a843f0a9a145c0d0820d018103162ac88e91d6902ce02081b68143028400f81210142007c074811f1d66049473c80b31dae03e4530859b05ea08040628e37145a09e41eb84bd0d8903e6050801f01fa046c75f800d1d9202cc76b800118360f2c08f8eb301f23b7c0928e790142007c5b583ff0ea21f7432c866f001229842cd831f1bca0bd41888307040209ac13481a1080622440e4827b05560abc15982790da61b140ea81d90c9e3e74393861308b60f9a059c1251cf2047c75980a1003e29842cd82f50402086c76d80b31d7e28b4201804304f238dc18d86c5032e3b7a059c1251cf2047c7598a6105ea08f40068ec90142007c0628e370636002476f8de509be1fa405988070e4a19642dd864d04d2368422b844504f218a436241258426166a090c04100a1047e06288e91c6d046e45e8eda81fb010c71b40f1807a007a074c03d194d031605080b78086007a05ac041003d028605080c3016e0782050c031032a39e2018c0311d66030c05a805080e700fc026c0c300a100c613181a70062368406c8ec900e63b5c13e832300a21c740504031834e031476b804d01de00c2062c0e9006300c476b80c50e3a38da018c1a700620136039804c8063329c4748030817f02fc11140c58076329a05fc28f04b102de02880d91d923b5c47f8073016b23a4050c03f1c6d01ce03983b51d66121c73c80c300a2028475f8039040e329c6d0846f063e005405b83c7016a0dac1fb809f09420b04087824501a6066c2c740b581860ed400a831f00a202d41f8803f1c6e1a5c0c386c9040209e446240b588de030c1fc880d144e15f435984eb081d02861568229194d01ce061805100e60e240b34073890e0ed475980731cf2030c0288ebf040e36840018de5006a38dc1908039194e04042378153030e09144e582a105de0b8c17584a1092608c41b584110d7901ce000805111fe059a037c0c30559013606c8ec8806300ec71b401f803e3b340188a2b1d7100c6039801f01423b3200fc04d0062031400f403180620136026876b1d7100c60378ead023e39cc04a8ed104fe013475c85e5090e00c46f180b5194218d4001800907ba3b3c18f80b71f923b4c38183a71b36054c34b8061040220a205ac04500de3ab404a8ed1006202fc6f14073823e39ca037c04d003a3ae2026c11f1ce601bc090807100e63b440788d9b050619840df8c1712321c242c985bd07fa1e4c42381b1036a0034100861f009a1c047678205194101ce1b8806e80e33b0c08f80711ce501be08f8e7300e601bc6cd84a5023e39cc08d80b5182e3ab433089190b7a0742037cead023e39cc05a8399012a3b440378ec301fa007c0088de3027e3f040068ecf064e08e41d9412189463b442528d9b09420a4c377411f91fe063a07ec0f11d5a00d433040f181e239cc1478121003e04b407e40f1803a3ae4251801d1d72047c0a380c501e2007a08fc11f04f203f2090c121028e03c411082728243007475c84a304f20a3c739811f028e03c600e8eb90cd603c4739806f0275031606286711d59031609080c51bc60024092412d824219c475680c50cc102fe6508009055900c605f80311d86050c0968d9a828700c47618007182e040c253882f0b2616f40a387930f6e0cd45258e72818b007c01880c51d8502fe0188ec3017e3ae209fc031027702fc7614031876a00c475c823500020bc2018c159076a04fc26f8e730cca19b4768803119420ab409d8a6114e23b3a018ce731da23b4c13180491d9e1c0c0a183a10942007c7e9824500620bea0acc335031d04fe7618d9b0cca19b47688ed310da1ff440385050daa3b3c124826e825b00747568011000e051c19a8e73063e00340288369012a00fc7678ed1003e09fc18c8101048a1a5c76984a1040216d205fc1470732001c05f800d0022014401f801f063204d41d940bf828e029c7668007182e0cd473985dd1b3619947688283025a3ab433a8ed3027e211c42080bf1d9d04fe0538ecd094a16f400881bc825b0a0c2528b6116ba0ea40e885bb1d9e2194143411f873204b408f8fc112d640b2096c007001a014401f8a091f820ecc00f411f9942080c7e08ece81fb09d418a801f018b) (q (ReplayFast.packedGroup 6 0xa449040798732185c0938ecb00e2366426c8eab000a084403f8a5f00f227140fb81550d120b8414a80d680ff0e64032861700e2366464f8409090e14942a18415124610d414e86c70942174406a83870012047203cca5f028a05544e2407180ca327c20480bb094a01c449181fd0a4a08440b283f880cb002c6cc863700ca0ff410981cf07f100160fe81fb05ea0924763838d0be20284251870310f21c14292828107f636640028c9f01120ab203bc40100c101c625283a50fba196417a806501760c54755826900622734738406580c201c424380a1082a0d342928eab07f20c5405d8145039a07f2030c0651d560184090406581ba24b4765406180be018400080bb01ba058476540619ce210e406e820102ee3b2a02fc03d193d016e00681208067026c6ca40319b3209f4755402d8be62644109881f02e6018c032803302ae07aa015c59b00a1009e1008a58802700f4651400f91d203bc719803b1945002e0138153000a002c009802b0992003c439814106360c442ad85c30062002c009802f000a026c01640239d62164475a400f8016004c01780050046003c016c01f0082036a011c0130016001401381530632008c18885af0b8600b4018cf8f0be60fd411f825e805b004c002802700160c6401185af0b5a16a41838191005613340ac809b01d200b401882a102860342018c013004e0014011830702a60e2c34a817b05de1af2016c013004e001418c80cd004500ae005815905f61b14176802b01d6147c0a1858d02a2085c122402b85f61b141768873060e0c4418b401380160014013815300020024009802d028200ac38984c90f8500b600280270016004c0118307001216340a9815b02b2062403c86291f1e0912015c02b004e004c002815300ee0502015c005004e004c01181f70e61004e3f3831b010a21ca005c005004e054c009800b05f6034401583190fce0c24409831b092a1b2443982990a8a01fc26780610ba210aa015c00b01a20bec002815902a600b4018805f060e0c4402d85c90afe15dc265883b023e050424181a105de00aa02dc00500160bec018805f06220c1c068802702a6016c223883b01e602a421581a10fde0a6403f84cf0e26050202dc00500160bec018805f06220c1c068802702a6083410d81a10532133c2e887130856050403c8060806300b400582fb0026001401381530c7e00c410d8251025900c6013800b01a2054c01682fb0c7e0014009813b099e0a6407e402d8016034417d8013000a009c0a980010202008c188802d0276133c14c81a1041a02b2016c5bf0aee272a005c005004e002c000810d0226118408080f90045002e0098005004e054c018821b00160c6412889cb0ab61c4c31f87c2801700c410b820d000a009c2ae800b022e016a005c55d005a004c0058031041a24a44088005004e054c3e1805f03ee00ac0a0857700ef156c2cf80968057004c0a987c3031200aa02fc0270d9221cc2bb873e80b71c4c0d083110d9100ae006807900c200ac25681a308f6184a018c013000a054c223883b01e600ac21587ef00f60f02016c013000a054c10982d5107603cc086842b005717242bf87c28017054c04d800b05ae084c0868694802700ac0098003000a009c0a982fb01a200b410682170436068414c80090c7e1e7c267402d85f6000c0028447107603cc2bf842b0fde00241e0402b8026043c0158307062d00ae075887280270c440984005804e05640a9826d00be001402786c902820fe41fd8a5f05ea0d6c18383fd083210742d681a313fa064c50681110022003c0a382fb04f2128418f8695026a0804010902d03621e4c3da80130bea04fc050401384d23b82002c05f0a9e001407b813d03fa07fc09489e9042e1b6c1b281a10026046c00182fb01a2289c2ea849705de141c2708726800b153c2a1802702b2054c34180050006289c35d8507141a0be4088814701fe0b8c0dc82a0800b21cc18886830a86017c1368027000a07ec109820d002606840158015144e1aec2d587e1022e0bec262818c805721cc1888683000a07ec10681a105a2017c1098013004209b43f789e704020bd42a785430a4a009c0ac81530176005c003817b022609e40d282ef05320bec250849300b60fdc03080af0056068c27d802d006206c43c8885f08be3b542c88ed8805b023481681b10ede11943c985950bea14241e6802d0d0a23cc2db88ef1e522e8c5d38e050ae21374268405b80b6175401b400590e60c4417a86830a9e149402f826d004e05640a981f7088e20ec12b83fd0832107c28383c103420be400b8007000a04540bd82d1053207b417d827905de00842508077010e02362fa80c91e11021e229870f0fba1f642fa81c50cb216541328eed1dde3bcc4208ef080ef13ec018807708a640b438787d9048e16540cc868480ef3aec7b68ea880bf09b401381530002002451380770fc2023443980b900f607dc02f402782a6009c2aa82ff00ef05e40a0402782a6023c25c84b5004e02ac03080770312068c23d8085010d023645a8a6080ef054c04784b9096a009c055806100be21cc0a0869d03ee0232013c08f096a12e40a9802700ee01840578058819b07dc326407782ce009c001808f097212f402d8185019a22c410d842b08e201da066c4bf096a05640a9887302820cc42a58209041a) (ReplayFast.packedGroup 6 0x1414280170052033c0338e34800708dc0078003013a001401b855506bd00de0028a5f01c9000e11b800f000a0004014835f00060004062808906d9003e00281e500ba0014142800f0002002c03184b501a6035419c803703f620fc2b782e50a2e183a01bc063000a015c172848307ca00da031c01500090176002800f022a005608c8098801f002c00280a7046e003c106821700ba0fdc03e8063002a19bc279889d019601bc07f89c30dfd01be1fc854703161f42031c9fb00bb02740028237001e017420e8413042e083414288ff0016029c00a80630cd201bc33b81ff063a0d6c1bd89c30232027c15080bd07e217fc06b406f800a08dc0538015001e017410b81190466141c08784b501a5018e1a5854d0bfa127a007c00b050a029c0fd883f001e0f1c031856f0826205433b854d01160d2c00a400f80f60f040414005800a08dc0468eaf001e001411b808d1d5e0dc40028237011e3aec0378ca3011a3abc05f80f51b3a00a476a8a09002e02844a6827113461c0c10088471086406442f87370749023e002823700de0342046c005046e01bc651808d08320dfc07380f4811b0014064808d0bce03d2046c0c9000a08dc0468d9d04c600a476a81a704fa023c38680170bc6026a071c4d5054a246c41040c9800a08dc0468d9d00523b54131806f1946249c07a827d0bbe19b404080170137246c050894d09aa0a94410408d800a08dc0378ca300160232047c005046e02360398e32811316fc2e1854f104501be11b806e8053001411b838f1012030c02883430f65001611b80d901860014504801706e20284046808f05ea0c54014870300a202241a1835e8113023c00283150ac900a625188790a4a14cc1fc8e2f07fa232401482c91b8d001604480ad011a0e6400284870186014404a80a1094600fc20d8e2b0686002c3868eb11236365426a82a510ce005a047c08f03fa080404480ad011a00140618051012a0284383803f1eea106c715901500163652047c67113e10236046801d012d02360028ea9000a030c2f283850832106a044c22511fe00140378c9a800b022412480f901c6022400280d90be6249c046400581f2038c04480c901363b1c002808e81f30ff41fc80890bce03e410a863b13ba07ec0fe866306b2041c2e740f98112179c49383fd06fe026c06483f90a4a0424061805101f200e45e583cb012a04140504109993e102476340f98112038c1fe837f0136025405084a307f2149424787fd0a0a0fdc2f3874d03e209e47b6868505ea1b040ff86410c19038e04480e30136095404480e3013603e400480510be6249c0e3803f0ce503e61da80f881c7030c0448109139a0284086835f02c6038a086c05100720d7c1a68c64821323fc04440f98186005204dc0890bce249c04d40e381c60c9204dc0c310ad022605680f90136030c084800b0112215a084c0ad011202b404d80f90e1a005c0618d9710ae154c75e8095074e028204dc0c300a200e404d40f9818602241af8045013601cc71640f380162fb204dc06d08d2069c04d80c301420d7c3868321002e028c2f28ca5074e07d463240e7834e026c0e980d188d2328a066c0c91d6d02264638095014101660448c9e809b328c0058d9c802f01347608017003e032402c40c588f206cc25e89450a8e057c2ed824f02fa0fda00bc0f3018a307407380cd002e0142066c09d018b001c0628eca802f00fc00b80d0818b000400180511bce03140268ec0818b03e476c84df073a1c547b580cd0016368c39183fd07f223fc06281d11cf503e609c8555019902462ae809081ef178409540e9866a07e206dc069004103466d1800b1c7101661f480da802f02d400b8eb5007e23a471c4017802e3b6402c8ecb009a081c7604017802e00fc71c85550dd50166008801781b201a400b8014809b013400f805901a1013602680cd00b303dc00f805901d103de02c80f380de32a202cc5e50c6a03cc12683b100b103ce76c82db01e6032476540f39cf600740798469003d03ce0058da31d6a16ec403804100a20e74004886d1bcd03ae50583ac81d300f465440db9d96007c01e8ca901b6039e47f8e7a81b7007c06d8eb50086010471c80510016000411e859b1b4630743f7820104fa0f2c4078edc81bf09fc191812081b7007c338872b01a3010c71c40cd807e38e2064c0d900b6007a025c04b10a502e674a80251d8902be77a827d1b7502b6061802081570b1c01c804118e502a603980b68133141c2244097818623a4318408f9c5e23fc502408d81860e1a044c03d1d86030c1bb4087801602160218e2e80e301c435b808480e301fc75b8eab05aa39c42a9801f00e23b2c29783971b32002c042407180e202160428e2e80ff17ac21381231ce2021c762810900fe007a043c4bb01be012203fc08700fe38bc005807106c614bc7654087884e17ac073829f043618ea042c045007e05bc695407f890e042405b404f809e007c33b80430e5638ba027c04f11fe39c2027c04f00fe38ba027c00b0aaa026414284171b32013c37983fd1d963adc76380a1095617344d1407f80863b0c01f80c31a5501e607a80a71ce101c6409855d070d01961858e948053128c2e687ba800b019464f84090c2e121c0938ecb00e2366426c8eab000a060c03c83f90a4a1054491829d0d8e128406a83db070e)))) (q (q (ReplayFast.packedGroup 6 0x17d4053871d0f3a01a400a801f01f600fc00940158cde007c2ef895f000600642fa80a70ebe00fc00a8dcd002e139c368850a803f006400180690842009406d85f5014e37fc792866f01f622742ef8eeb0942249446a870304fe1a1c1e1857b1091006601f8019000601a4210802501b617d4053806b1e4a19bc2ef85e511d2249446a8f071dd6191409b8cc10f5e002c28289a31b69006600180690842009406d85f5014e006400986770e560f3c40a840b0bbe0bd429285e5071e07941ae8e471cae396402b8d808033000c15a8a2f002f000c0348421004a036c2fa80a70bba257c72d8093071e04e472c8e570a4a1c0c3908a450951004e00185f50e3a118a007c0030bea09dc7754005932e1a6469d4003846e000c00f80b30006007c09080270032001401180130cf2013c1da800f0006007c0148e6d0aba298411e801700120bd42978dd709be0cac7b189430e4a0aac35f86b90a1e144c27c4029804e006400280230026013c001801f00121574530823d0b36005c17a8201005200b401e8019051a00aa016c52f09be1fa419587ff1002201c3928f450fe619643268a37086e111422b803d07760fbc01983c507960ff41d58058805314bc6f084df0fd20cac01e87fd0e4a00a47a580ed1d621d240368ea8804f004c00c8003003e0104028859b042a024200cc003003e0104028804301820494035400580260064009866b0e56000c0024023801e000c00f804900261bec0078eaf0006007c01e80430082328c7198051009a008c07a827d0645008e31b80138046003c0098ebb006e00b2009c023001e004c07a80a10006007c0188d9d0f720a0c0138ca3006e3abc504801705623b5410d814d06020f7a01bc023001e004c07a80370141009e011800f002603d405082830006007c2ba84011c661d3c1d28201004e1f740fe83931d5d00c605d8023001e000c00f8031009a01260218e328027008c0078003003e23fc009402d803a3aba011c02d0046000c00f804901820494203404981523862016c003003e00f401180a10006007c016805b191a017464e80490be6329402f8fc9002d017e253852f0e06092c11682790c5e326a02ec4a70006007c4a483ed105a166c2ae8201042a005c30a8ca480b700b40118003003e016c02e82130b36048202ec003003e0084737859b0aba017406e801680b7028401684a70176008c001801f0092017c0108e7714c2157417a871f002d00b601180a100b60164016800b1b16017e074833a805b00b401180a100b60164024804f076a003c001801f191a3194652817f0be6254c2448061002e090c297805f0e060104250805102a200240158a8109be2942030c023139e3232016c0230142016c02c8049005a323465281810942017c4e7801680bf000c00f852f0e06010443c888d00a100b6005802d1b150126124814b0092323202dc003003e016c1fe805d0ef60ffc15f800b1b3d016e001801f138e14bc00b804100b500ce0798bca8053326c00580328047069c001801f0ac2008c014805b8aba014202ccd9700163272015cd6f001631b2011c003003e028400b80230a5e069c021806b008201442cd8405040201640f4802a80b323a46f0402b834e00ac001801f01c2165a015c00b006619c415440238006007c05081a7009e010c020803d00d6014401184a311920d04015840514c2166c18a80628047000c00f8017009e137c3f4880110be010402881a70142010c035852f007a101453082f5062a326c75480eb0045013e001801f00b6013c02c806d0199016602c8d99001e3b14001801f094a017c7638071193e100403b89391c5d017e1ff804300c238ba02cc003003e02140058058809f000c00f805f001e3b14001801f009e3adc05b8e2f0016366403083ff00e23b1a027c00f1d8a0284001801f00fe3b1c16d8e71009e3aac50480170a5e25b40438d98809f028416d80371ce100c600180f0801f000c00f8121001e121c0338079014e000c00f803d0086327c717804f00163aac018832280cf166c00780a70006007c109805e80c7086c64d405d8006007c1ff805d191a085415f405d8426086c73b402b87fe000460c4029800602d2007c19503ca0284014800f0042166c1c782011cee0004001801f07fe30344bf80430fae1d542b68615002d003e0f280a10052003c001801f00560e3c01b8eb10242000c00f83ff0b3608043a78d950016010c71540378006037c00f402b83ca02840078003003e048420285968053003c5158003003e3aa40f281950142037c737400f8006007c33b872b0bbe179c2b04005815201aa001c00503a608dc0028003012a028414280170052025c75e8ea9032a1c0c38e81391cde38b4292839e8007001411b802b0cee000c04980a08007017400280630aaa00ac33b85df0bce030c0108003046e0a1400b80291c6a35f401b800e80bb08dc039402b800a018c2aa8003046e0a1400b802900ba38ac7588d95032a025473680a104e2080401f802a80bb001411b805d000a018c2aa8525000608dc14280170052019c6be8d9f05fa1c0c0ca84a91b15019e00280630aaa08dc142801700520a0403387031c6a065473b803f0439019e14084ab000a1c140da82f5109207f45308a2f1eea08042f382b880c704e4002405d83ca028202bc591006f04bc4d1400f846e) (ReplayFast.packedGroup 6 0x148c001801f0022008c003800d005609fc01b402b808200aa01bc003003e008c020800b04c613bc46f808080470044199836f00460364003800d006e09f401d8bf70156075c40c88710f26025417a85951c1a05341df87ba807709f415a86a7014a0254620403784c6002c5f78d770d4e09fc04a875c806b07141c0402381b2000401282630016008c74e401f8002000c01282630032002c00f84c100ca0364011c007015e004461e86a71c11007e001801f00460364012800b1b62001c6168e8904fa00d2011c00d0006008c01c80d908420bdc0128021000e098c0058011012a00dc01d86a704fe1d7201dcbef179e31041b483a7187d00de0558d771c1a0da41d38e0a8047004400180250042002c011827d000e036401280210ca633da011c0d919c1007e00182630016001c199801f001a004404a8023008213bc015c00b19a61a9c5e9402386660dbc17b852f012a00341ea800704fa01040f184a704961cb40ea81d70efa2f9200fc0030666007c1b78041001a353a00fc00700160ccc2978011003e008c13f827d109a02046d94023800e1a9c020800d17b9007e5fa8d7303ae1cb412040198bea000a005c237003e002c06c80270006006401180951e2600ac0038ee3185a09fc01ac6a7090100ae0068d470006009410c40238082003400c816900060094011400b80060094015800b007601ac021802b0016000c012803b00d600dc00f8011001a03bc01f8cf7006a34ea01dc0d9003d00de00f802b006e0364000800d0016000c012897700d500de006800b000600941f484c100d603bc00088588057000400f8003004a00ac06c8037199613040b88cb0806f007c015803d00020364058402b803e009c00180d9001a00ac003803700760124023803917c1011e02380048093001c6578bcf008f09fc3538011015500ee00f80d900760254666403b803e003401c82d8806f007c06c802b001a009c01b804105b100de34c80110946000c1f68913015500ae00f800d00060094008802b000e0c541ba8a590476015419e8a8504660a2c30582e9039605aa015c00d03cd009e1998002803f00640138003004a17d40158037004239fc0618e93003e002c70f8009052100de024803b0402000c1b785f5004e166c01b8d39007e38f400580fd195a0e0c10183df1ddd00de01d82010b360124001836f005617d400c80371e1e3cc46ac88c70ff500de01d82010b3601240158003008e013401b40478bea14bc0288057008e0d5202bca4308a901462fa801900ad013601d82010b36000c2fa8019009a351401f80391c8e002c65a40378bea00946a8803f006e01aa026c04d0055012601d82010b3619e4024403b800600ac2fa8027003200ec770805106ae17d400c8f07080a015e0208d4480a30f6404a8f0d1dc2030c6a28039196a002c2a983d310663c2a01dc00306de00ac2fa802700763bcc0278eeb018634e401f8e3d00162142027c52f009e3bc44a789c700ea32b41fe82cb1ddd013e16186cd1dde04cc0b583c503aa00f44488cad07fa0b2a01dc02b0076013646380c30093000c2fa8049012a331c01c81e280930254023c00b1cb200fc0f1403b8056000c1b785f5004a00ec020803d008601ac0058c5914c210142cd823d06460c1c6638349002609e449f86ef088a13140d4403b9e4a00ec51682790aa23c8c33285e30b161bbc3468701094221e4144800b198200e41a98d5104a63c8201dc2f505fa29840358d51006f002c29e40339e462354040402b8002000c2fa802700323bb405c836f1e5600ac661800b1caa0bf401982010aa228b4794890704f21994366821b02d900ce00085f51dda00640158cc30016395401f859b1aa500c60218e5480570004784802b0402166c21d402b80020dbc79580250056247c0408f29133a06c43c987b5026e3804004843a805700043228f29120e0202013c003004e00ac131802d807a003a015c0270bea009407788e90ac23302013c0030bea23a401380c301de0e52013c8e90076030c013402981863514474879a804f17d401380ef18b1009e2fa80ef0ebd008e0058560803300bc001401782ba1a1a00ac5e70bca3a1a009c0ed0ad2191a000c0030bea004c00a8023004a029c00b8001013a003c00c8e7f01de007e01e8c928033029c00a80030bea004c011801700020274007802f003e00941a3800306de17d400980150046166c100801f0bbe029c779890f1dc230841c78771060a3bba007c0030bea00940078e92802f000c2fa8013002a008c00f80a7002e0064061800e8047029c12e8d38803f1774517401980320fa400a80030bea0094053876b068e3b8200cc019071e000c1f480150bea009405383471ddd006600b85df0b3608041f4800306de00542fa8025014e0d1c779890f04e2369a00bc015000617d401280a7004239fc06186770e560d3c7494015800617d401280a704c600540108a610cde0e3c2ef82f50ed60f840f288cf1d0e005c0ba8d8f04d212ac3db870520321c0c3c687331d35005e00185f5004a029c00a802100020274749803d0086324c0058296802b000c1b780130bea00940538015145e17942f085e3064635640f18d451aaa011c3228c58802b09fc13e8a2f0026000c2fa8025014e178c47081e30002027446a8043007a01ac0058cc68027010400f80030032)) (q (ReplayFast.packedGroup 5 0x29bc74c4017803a003a009c001001e179400a8f891dd9003e000800f00263c7c00a8eed11d23954061803f1aa5004e000800f002a3bb4338872b0061003e00f8003004a0054009800f0ac200540058003004a23a473f8da706de12947798573009e067c06e40138006009400a8013003e006c05680c30aa6008c01480171de623a472d40178002002c00985530006006c00a8025002e3bbc04a8ef102ea038a00bc00b0aa6000c01280ad11d219c47c48d811cae27c41a8809505ea1b4c15e8e590d720a0c3818725002d00a6011801b07d2002c30e8a03007e1ff466f8d550a0a02544d183368047002c04a862a8027007c0118029000600546568a09199200940058c670ce212943958c810a6600fc5018c591002166c530823d10be0bd418085d7002500a600a802d002a030c0ee88e90455008e00080151dda330c00088e904c1007e00a8ee10006009400f83e902e1007e77080291e0d005611b80098002005400c801f0016008c0048db5012a36e46db80c30f0211a44638dae804700d40198f6b0b7a008c00a827d0012000c1b78019003e00ac7928095136e3cc41ec84a714ce233423480a3018e396c2928cc91e5e052453881448057005413e8323005500d62dd80148067074400a402b804600540048019003e16ec0e88807109216f40198035006e177446a89b70ed600aa01bc0370072042a01bc081198d00d6011801504fa129c4b788cd0cf6031c34286870a4e014c36e884f0aa23e7c0254033802a09f401181d10b7a16ec42487dd100e002400f8045006600d4253896f0cf6031c342814f0d0d00d600c8035045e00da019c015004616ec3ee88070012007c00c83a7006a00ca01bc0811e4500d64b48469005700641ab40238002005413e800900060dbc00f802504c600640058f2b1e3e025479482a50046354c01c8cc3068608a4793891b09aa20f478440238002007c00c80951e52101400a40098002005400c800b003e00246db827d00820c8c6a94009812a002c00c801f001236e400a84050eed002600a800300121ff44038f550cb200d442d400984c6006400f800b0006009404a81750082008c29780151472404c10584a11e1a078c3ba800918721a9c70240238032007c001801506de3cc402084051ab1005600c801f004600540408001003e000c01280190016008c00a8fc91d3602e40158e930a5e363c01082631d3205d4253888d1ed900ae00180250159008e0008003004a0064005801f1b1e008405c8023133e3a4a011c0010032007c05c8003004a002c6c78021007a324c1f9859b1d36086c1668e96803f000c012830b0006009400f80230982) (q (ReplayFast.packedGroup 4 0x14bc001802f001e001c0208cdb03c6155c5ed4011800600bc06c800f000e008c008876b002a17146118da903e637aa007c003004a004c06c802100260364006801d000a010c01f8d46800b009c002801f0006009400d801702e2003a010c8e900d5003e00b8003004a23a427e806a800b009c00181c30012000400180250032003c00680d9000e008461180051849009e00180250032003c185800303860024005802b004e0064002800303ae00ac0138019001e03646d480951df21fac08184ae800b000c0e180090016003c1f4802d001a0012016c3e90006003c01281bb008601ac001836f001a0404016821b10120f7a016c02d059a010469f402d8082350a015c01700060094474806b004600fc00181d7004e005c00c800f004a23a40358043001600346708a6905b1009e00c800f01b200040018019001e070c013800900530b7477a40278002000c3388019001e0094006872b12fa01aa011c019004e003a00fc0070025006e00c800d001d005e06c80138032003e007806d002a000c007802f002e00940ba8ef100263bac0618d39007211a465640138036004c001800f005e005c6d384a706de3bcc297824b146a07a47778701040203da00dc0170026000c007802f004a00840568e931cfe363c53083f305ea3a6c297806d02ea) (ReplayFast.packedGroup 2 0x80030386001c007800500160024772400b8006070c0048095001e001400380231dce000c1b78ee9002e3b8c2978019067e075c396800b1b49001e009800303860024000800f000e0364014400780220034001802306de070c17b80950012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35323 : (runProg 6 (evenMask 217) (s35323,get4 s35323 0) p35323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h85 h116 h119 h123
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s35323 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3701,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1095,Z5700,Z1095,Z1095⟩,⟨Z1931,Z6782,Z1931,Z1931⟩,⟨(R u116 Z2670 116),Z7363,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z335,Z4759,Z335,Z335⟩,⟨Z1317,Z5990,Z1317,Z1317⟩,⟨(R u112 Z2074 112),Z6937,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7514,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z5061,Z565,Z565⟩,⟨(R u85 Z1497 85),Z6250,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2248 48),Z7068,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,Z7717,Z3158,Z3158⟩⟩,⟨⟨Z749,Z5286,Z749,Z749⟩,⟨(R u96 Z1647 96),Z6524,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z7193,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3451⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3762,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1137,Z5751,Z1137,Z1137⟩,⟨Z1963,Z6830,Z1963,Z1963⟩,⟨(R (R Z2755 u50 50) u53 53),Z7403,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z375,Z4854,Z375,Z375⟩,⟨Z1355,Z6052,Z1355,Z1355⟩,⟨Z2136,Z6963,Z2136,Z2136⟩,⟨Z2995,Z7543,Z2995,Z2995⟩⟩,⟨⟨Z618,Z5120,Z618,Z618⟩,⟨(R u32 Z1523 32),Z6308,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z7090,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3208,Z7771,Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5389,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6584,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z7224,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3842,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u119 Z1193 119),Z5816,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2009 119),Z6860,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2823 119),Z7437,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z475,Z4910,Z475,Z475⟩,⟨(R u123 Z1396 123),Z6110,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2176,Z7001,Z2176,Z2176⟩,⟨Z3052,Z7596,Z3052,Z3052⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5164,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z6362,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,Z7125,Z2329,Z2329⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5537,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u67 Z1809 67),Z6678,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2473 112),Z7284,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3871,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1247 96),Z5871,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z6898,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2876 119),Z7465,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z522,Z5007,Z522,Z522⟩,⟨(R u32 Z1432 32),Z6166,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2211,Z7045,Z2211,Z2211⟩,⟨(R (R Z3126 u53 53) u57 57),Z7688,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z720,Z5241,Z720,Z720⟩,⟨(R u96 Z1604 96),Z6419,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,Z7151,Z2345,Z2345⟩,Z3394⟩,⟨⟨Z1017,Z5625,Z1017,Z1017⟩,⟨Z1859,Z6740,Z1859,Z1859⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7321,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3708,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1121,Z5707,Z1121,Z1121⟩,⟨Z1943,Z6788,Z1943,Z1943⟩,⟨(R u116 Z2674 116),Z7370,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u67 Z345 67),Z4779,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1335,Z6004,Z1335,Z1335⟩,⟨Z2084,Z6943,Z2084,Z2084⟩,⟨Z2978,Z7523,Z2978,Z2978⟩⟩,⟨⟨Z590,Z5065,Z590,Z590⟩,⟨(R u85 Z1501 85),Z6262,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2259 48),Z7073,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3166,Z7734,Z3166,Z3166⟩⟩,⟨⟨Z765,Z5303,Z765,Z765⟩,⟨(R u96 Z1651 96),Z6550,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z7199,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3813,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1141,Z5785,Z1141,Z1141⟩,⟨Z1970,Z6836,Z1970,Z1970⟩,⟨Z2772,Z7410,Z2772,Z2772⟩⟩,⟨⟨Z382,Z4874,Z382,Z382⟩,⟨Z1359,Z6066,Z1359,Z1359⟩,⟨Z2150,Z6970,Z2150,Z2150⟩,⟨(R u123 Z3028 123),Z7578,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R u5 Z626 5),Z5137,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1533 32),Z6318,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2305,Z7097,Z2305,Z2305⟩,⟨(R Z3234 u59 59),Z7779,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5417,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1755,Z6592,Z1755,Z1755⟩,⟨(R u112 Z2434 112),Z7240,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3849,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u32 Z1215 32),Z5842,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2015 119),Z6875,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7445,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z497,Z4926,Z497,Z497⟩,⟨(R u123 Z1402 123),Z6126,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2180,Z7008,Z2180,Z2180⟩,⟨(R (R Z3077 u52 52) u59 59),Z7602,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z671,Z5183,Z671,Z671⟩,⟨(R u32 Z1575 32),Z6384,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,Z7130,Z2333,Z2333⟩,Z3318⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5579,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1820,Z6717,Z1820,Z1820⟩,⟨(R u112 Z2477 112),Z7296,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3616⟩⟩,⟨⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5934,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6909,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),Z7473,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5040,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z6182,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2223 123),Z7052,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7696,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z735,Z5253,Z735,Z735⟩,⟨(R u96 Z1608 96),Z6432,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z7164,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3412⟩,⟨⟨Z1027,Z5645,Z1027,Z1027⟩,⟨Z1871,Z6747,Z1871,Z1871⟩,⟨(R u113 Z2553 113),Z7343,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3724,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u85 Z1126 85),Z5733,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1951,Z6796,Z1951,Z1951⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7378,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z354,Z4812,Z354,Z354⟩,⟨Z1342,Z6026,Z1342,Z1342⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6949,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2987,Z7530,Z2987,Z2987⟩⟩,⟨⟨Z595,Z5069,Z595,Z595⟩,⟨(R u85 Z1506 85),Z6282,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2273 112),Z7079,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3180,Z7741,Z3180,Z3180⟩⟩,⟨⟨Z774,Z5309,Z774,Z774⟩,⟨(R u96 Z1655 96),Z6566,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z7207,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3491⟩⟩,⟨⟨⟨Z185,Z3823,Z185,Z185⟩,⟨(R u85 Z1177 85),Z5806,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1974,Z6847,Z1974,Z1974⟩,⟨Z2780,Z7415,Z2780,Z2780⟩⟩,⟨⟨Z400,Z4889,Z400,Z400⟩,⟨Z1371,Z6076,Z1371,Z1371⟩,⟨Z2162,Z6985,Z2162,Z2162⟩,⟨(R u123 Z3038 123),Z7583,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨(R u5 Z633 5),Z5143,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1547 96),Z6330,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z7102,Z2313,Z2313⟩,⟨(R u123 Z3250 123),Z7795,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5459,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6604,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2456 48),Z7249,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3555⟩⟩,⟨⟨⟨Z262,Z3860,Z262,Z262⟩,⟨(R u32 Z1221 32),Z5855,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2020 119),Z6887,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7452,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4935,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1413,Z6136,Z1413,Z1413⟩,⟨Z2184,Z7028,Z2184,Z2184⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7609,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z697,Z5189,Z697,Z697⟩,⟨(R u32 Z1579 32),Z6400,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2337,Z7137,Z2337,Z2337⟩,Z3331⟩,⟨⟨(R u67 Z979 67),Z5591,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1845,Z6728,Z1845,Z1845⟩,⟨(R u112 Z2481 112),Z7300,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3620⟩⟩,⟨⟨⟨Z308,Z3881,Z308,Z308⟩,⟨(R Z1302 u81 81),Z5958,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),Z6922,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7492,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R u67 Z546 67),Z5053,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1456 96),Z6206,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2229 123),Z7057,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3144,Z7702,Z3144,Z3144⟩⟩,⟨⟨Z739,Z5263,Z739,Z739⟩,⟨(R u32 Z1632 32),Z6446,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z7177,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3424⟩,⟨⟨(R u116 Z1031 116),Z5666,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,Z6761,Z1899,Z1899⟩,⟨(R u113 Z2557 113),Z7350,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨Z158,Z3758,Z158,Z158⟩,⟨(R u85 Z1130 85),Z5744,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1957,Z6813,Z1957,Z1957⟩,⟨Z2748,Z7398,Z2748,Z2748⟩⟩,⟨⟨Z360,Z4842,Z360,Z360⟩,⟨Z1349,Z6040,Z1349,Z1349⟩,⟨(R (R Z2131 u73 73) u97 97),Z6956,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2991,Z7536,Z2991,Z2991⟩⟩,⟨⟨Z613,Z5083,Z613,Z613⟩,⟨Z1511,Z6296,Z1511,Z1511⟩,⟨(R u112 Z2280 112),Z7085,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3193,Z7751,Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5349,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z6572,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z7218,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3829,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u85 Z1188 85),Z5812,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1990,Z6853,Z1990,Z1990⟩,⟨(R Z2784 u117 117),Z7422,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z405,Z4902,Z405,Z405⟩,⟨Z1388,Z6102,Z1388,Z1388⟩,⟨Z2169,Z6994,Z2169,Z2169⟩,⟨(R u123 (R Z3047 u115 115) 123),Z7589,(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z648,Z5147,Z648,Z648⟩,⟨(R u96 Z1557 96),Z6346,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,Z7119,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7824,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5505,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u51 Z1773 51),Z6636,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2462 48),Z7262,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3561⟩⟩,⟨⟨⟨Z288,Z3864,Z288,Z288⟩,⟨(R u96 Z1238 96),Z5862,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6892,Z2025,Z2025⟩,⟨(R Z2866 u52 52),Z7458,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z511 u66 66),Z4989,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1425 32),Z6150,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2188,Z7040,Z2188,Z2188⟩,⟨Z3108,Z7617,Z3108,Z3108⟩⟩,⟨⟨Z706,Z5229,Z706,Z706⟩,⟨(R u96 Z1600 96),Z6414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z7144,Z2341,Z2341⟩,Z3339⟩,⟨⟨Z1001,Z5610,Z1001,Z1001⟩,⟨(R u116 Z1852 116),Z6735,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2485 112),Z7309,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4745,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1307,Z5970,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6932,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,Z7498,Z2946,Z2946⟩⟩,⟨⟨(R u67 Z556 67),Z5057,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1476,Z6236,Z1476,Z1476⟩,⟨Z2237,Z7061,Z2237,Z2237⟩,⟨(R Z3153 u117 117),Z7709,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z743,Z5267,Z743,Z743⟩,⟨(R u96 Z1643 96),Z6500,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z7183,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5679,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6772,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2666 116),Z7355,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3703,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1114,Z5701,Z1114,Z1114⟩,⟨Z1934,Z6783,Z1934,Z1934⟩,⟨(R u116 Z2671 116),Z7365,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z336,Z4763,Z336,Z336⟩,⟨Z1327,Z5994,Z1327,Z1327⟩,⟨(R u112 Z2076 112),Z6938,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7515,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z567,Z5062,Z567,Z567⟩,⟨Z1498,Z6254,Z1498,Z1498⟩,⟨(R u48 Z2249 48),Z7069,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,Z7724,Z3163,Z3163⟩⟩,⟨⟨Z761,Z5287,Z761,Z761⟩,⟨(R u96 Z1648 96),Z6534,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z7194,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3763,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1138,Z5760,Z1138,Z1138⟩,⟨Z1967,Z6831,Z1967,Z1967⟩,⟨(R (R Z2756 u50 50) u53 53),Z7404,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z377,Z4866,Z377,Z377⟩,⟨Z1356,Z6058,Z1356,Z1356⟩,⟨Z2144,Z6964,Z2144,Z2144⟩,⟨Z2996,Z7545,Z2996,Z2996⟩⟩,⟨⟨(R u5 Z620 5),Z5125,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1530 32),Z6310,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2292,Z7092,Z2292,Z2292⟩,⟨Z3210,Z7773,Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5395,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6589,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z7226,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3845,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1209 32),Z5834,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,Z6862,Z2010,Z2010⟩,⟨(R u119 Z2833 119),Z7439,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z478,Z4915,Z478,Z478⟩,⟨Z1398,Z6114,Z1398,Z1398⟩,⟨Z2177,Z7002,Z2177,Z2177⟩,⟨Z3068,Z7597,Z3068,Z3068⟩⟩,⟨⟨(R Z668 u69 69),Z5167,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1572,Z6366,Z1572,Z1572⟩,⟨Z2330,Z7127,Z2330,Z2330⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z936,Z5540,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),Z6680,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),Z7291,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3872,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1254,Z5872,Z1254,Z1254⟩,⟨(R u48 Z2039 48),Z6902,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z2879 116),Z7467,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z531,Z5015,Z531,Z531⟩,⟨(R u96 Z1440 96),Z6174,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2212 u59 59),Z7046,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7689,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z721,Z5246,Z721,Z721⟩,⟨(R u96 Z1605 96),Z6420,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2346,Z7153,Z2346,Z2346⟩,Z3395⟩,⟨⟨(R u116 Z1019 116),Z5632,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1860 116),Z6741,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7324,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3710,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u85 Z1122 85),Z5712,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1946,Z6790,Z1946,Z1946⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7372,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z346,Z4783,Z346,Z346⟩,⟨Z1336,Z6012,Z1336,Z1336⟩,⟨(R (R Z2105 u9 9) u33 33),Z6945,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2979,Z7524,Z2979,Z2979⟩⟩,⟨⟨Z591,Z5066,Z591,Z591⟩,⟨(R u85 Z1503 85),Z6264,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2260 48),Z7074,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3167,Z7736,Z3167,Z3167⟩⟩,⟨⟨Z771,Z5304,Z771,Z771⟩,⟨(R u96 Z1652 96),Z6552,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,Z7202,Z2401,Z2401⟩,Z3462⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3814,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1147,Z5788,Z1147,Z1147⟩,⟨Z1971,Z6838,Z1971,Z1971⟩,⟨Z2773,Z7412,Z2773,Z2773⟩⟩,⟨⟨Z383,Z4875,Z383,Z383⟩,⟨Z1360,Z6068,Z1360,Z1360⟩,⟨Z2156,Z6982,Z2156,Z2156⟩,⟨(R u123 Z3031 123),Z7579,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R u5 Z627 5),Z5139,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1534 32),Z6320,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,Z7098,Z2307,Z2307⟩,⟨(R Z3235 u55 55),Z7781,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5430,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1759 u97 97),Z6598,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2435 112),Z7245,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3854,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u32 Z1216 32),Z5846,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z6884,Z2016,Z2016⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7446,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z498,Z4927,Z498,Z498⟩,⟨(R u123 Z1404 123),Z6130,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2181,Z7009,Z2181,Z2181⟩,⟨(R Z3078 u52 52),Z7604,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z676,Z5184,Z676,Z676⟩,⟨(R u32 Z1576 32),Z6390,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,Z7132,Z2334,Z2334⟩,Z3320⟩,⟨⟨Z967,Z5583,Z967,Z967⟩,⟨Z1822,Z6718,Z1822,Z1822⟩,⟨(R u112 Z2478 112),Z7297,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u5 Z302 5),Z3877,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5942,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6918,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2928 113),Z7480,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u67 Z543 67),Z5041,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1450 96),Z6184,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2225 123),Z7053,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3135,Z7697,Z3135,Z3135⟩⟩,⟨⟨Z736,Z5257,Z736,Z736⟩,⟨(R u32 Z1627 32),Z6437,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),Z7171,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3417⟩,⟨⟨(R u116 Z1028 116),Z5649,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1873,Z6749,Z1873,Z1873⟩,⟨(R u113 Z2554 113),Z7345,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3733,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u85 Z1127 85),Z5737,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1954,Z6797,Z1954,Z1954⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7380,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z356,Z4831,Z356,Z356⟩,⟨Z1343,Z6030,Z1343,Z1343⟩,⟨Z2110,Z6950,Z2110,Z2110⟩,⟨Z2988,Z7531,Z2988,Z2988⟩⟩,⟨⟨Z605,Z5070,Z605,Z605⟩,⟨(R u85 Z1507 85),Z6284,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2274 112),Z7081,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,Z7745,Z3181,Z3181⟩⟩,⟨⟨Z775,Z5311,Z775,Z775⟩,⟨(R u96 Z1656 96),Z6569,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),Z7212,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3493⟩⟩,⟨⟨⟨Z186,Z3826,Z186,Z186⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5807,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1975,Z6848,Z1975,Z1975⟩,⟨(R Z2781 u117 117),Z7416,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z401,Z4892,Z401,Z401⟩,⟨Z1372,Z6084,Z1372,Z1372⟩,⟨Z2164,Z6989,Z2164,Z2164⟩,⟨(R u123 Z3041 123),Z7585,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z634,Z5144,Z634,Z634⟩,⟨(R u96 Z1548 96),Z6332,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z7104,Z2314,Z2314⟩,⟨(R u123 (R u119 Z3254 119) 123),Z7800,(R u123 (R u119 Z3254 119) 123),(R u123 (R u119 Z3254 119) 123)⟩⟩,⟨⟨Z920,Z5476,Z920,Z920⟩,⟨(R (R Z1763 u66 66) u97 97),Z6612,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2457 48),Z7254,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3557⟩⟩,⟨⟨⟨Z263,Z3861,Z263,Z263⟩,⟨(R u96 Z1229 96),Z5859,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z6888,Z2021,Z2021⟩,⟨(R (R Z2862 u52 52) u55 55),Z7453,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4977,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1418 32),Z6138,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2185,Z7037,Z2185,Z2185⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7611,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z702,Z5191,Z702,Z702⟩,⟨(R u32 Z1580 32),Z6406,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2338,Z7138,Z2338,Z2338⟩,Z3333⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5596,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1846,Z6731,Z1846,Z1846⟩,⟨(R u112 Z2482 112),Z7302,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3632⟩⟩,⟨⟨⟨Z309,Z3884,Z309,Z309⟩,⟨(R (R Z1304 u73 73) u81 81),Z5960,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z6924,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),Z7493,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u67 Z547 67),Z5054,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1458 96),Z6216,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 Z2231 123),Z7058,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3147,Z7704,Z3147,Z3147⟩⟩,⟨⟨Z740,Z5264,Z740,Z740⟩,⟨(R u32 Z1633 32),Z6448,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),Z7178,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3428⟩,⟨⟨(R u116 Z1035 116),Z5670,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6763,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u113 Z2558 113),Z7352,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨Z159,Z3759,Z159,Z159⟩,⟨(R u85 Z1131 85),Z5745,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1958,Z6815,Z1958,Z1958⟩,⟨Z2749,Z7400,Z2749,Z2749⟩⟩,⟨⟨Z366,Z4847,Z366,Z366⟩,⟨Z1350,Z6042,Z1350,Z1350⟩,⟨(R (R Z2133 u73 73) u97 97),Z6960,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2992,Z7538,Z2992,Z2992⟩⟩,⟨⟨Z614,Z5093,Z614,Z614⟩,⟨(R u85 Z1512 85),Z6298,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2281 112),Z7086,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3205,Z7753,Z3205,Z3205⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5350,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z6574,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z7219,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3830,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5813,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2004,Z6855,Z2004,Z2004⟩,⟨(R Z2785 u117 117),Z7434,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z459,Z4903,Z459,Z459⟩,⟨Z1389,Z6104,Z1389,Z1389⟩,⟨Z2170,Z6996,Z2170,Z2170⟩,⟨(R u123 (R Z3049 u115 115) 123),Z7590,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z654,Z5152,Z654,Z654⟩,⟨(R u96 Z1558 96),Z6348,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z7120,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7831,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z5507,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6642,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2465 48),Z7265,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3564⟩⟩,⟨⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5865,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7460,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z512,Z4992,Z512,Z512⟩,⟨(R u32 Z1426 32),Z6152,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z7042,Z2189,Z2189⟩,⟨Z3109,Z7624,Z3109,Z3109⟩⟩,⟨⟨Z714,Z5230,Z714,Z714⟩,⟨(R u96 Z1601 96),Z6416,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,Z7145,Z2342,Z2342⟩,Z3341⟩,⟨⟨(R Z1014 u52 52),Z5618,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1854 116),Z6737,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2487 112),Z7310,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4749,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1312,Z5974,Z1312,Z1312⟩,⟨(R u112 Z2070 112),Z6933,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,Z7500,Z2958,Z2958⟩⟩,⟨⟨Z557,Z5058,Z557,Z557⟩,⟨Z1482,Z6240,Z1482,Z1482⟩,⟨Z2242,Z7063,Z2242,Z2242⟩,⟨(R Z3155 u117 117),Z7711,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z746,Z5271,Z746,Z746⟩,⟨(R u96 Z1644 96),Z6506,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z7187,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5686,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6776,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2667 116),Z7359,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3704,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1115,Z5704,Z1115,Z1115⟩,⟨Z1936,Z6785,Z1936,Z1936⟩,⟨(R u116 Z2672 116),Z7367,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u67 Z343 67),Z4773,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1330,Z5996,Z1330,Z1330⟩,⟨Z2079,Z6939,Z2079,Z2079⟩,⟨(R (R Z2970 u50 50) u57 57),Z7519,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z568,Z5063,Z568,Z568⟩,⟨Z1499,Z6258,Z1499,Z1499⟩,⟨(R u48 Z2254 48),Z7071,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3164,Z7731,Z3164,Z3164⟩⟩,⟨⟨Z762,Z5297,Z762,Z762⟩,⟨(R u96 Z1649 96),Z6538,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z7195,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3764,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1139,Z5772,Z1139,Z1139⟩,⟨Z1968,Z6832,Z1968,Z1968⟩,⟨(R (R Z2757 u50 50) u53 53),Z7406,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z378,Z4869,Z378,Z378⟩,⟨Z1357,Z6062,Z1357,Z1357⟩,⟨Z2145,Z6966,Z2145,Z2145⟩,⟨Z2998,Z7551,Z2998,Z2998⟩⟩,⟨⟨Z621,Z5127,Z621,Z621⟩,⟨(R u32 Z1531 32),Z6314,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z7094,Z2295,Z2295⟩,⟨Z3211,Z7775,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5401,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6590,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z7238,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3515⟩⟩,⟨⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u32 Z1210 32),Z5836,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2013 119),Z6866,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7441,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4916,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u123 Z1399 123),Z6118,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2178,Z7004,Z2178,Z2178⟩,⟨(R (R Z3074 u52 52) u59 59),Z7598,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5177,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z6368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,Z7128,Z2331,Z2331⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u51 Z945 51),Z5541,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1818,Z6688,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z7293,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3874,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5883,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2041 48),Z6904,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7469,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5028,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z6176,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2218 123),Z7048,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z3128 u57 57),Z7690,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z723,Z5247,Z723,Z723⟩,⟨(R u96 Z1606 96),Z6422,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2347,Z7155,Z2347,Z2347⟩,Z3397⟩,⟨⟨(R u116 Z1022 116),Z5636,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1864 116),Z6743,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7329,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3716,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u85 Z1124 85),Z5724,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1948,Z6793,Z1948,Z1948⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7374,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4797,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1339,Z6018,Z1339,Z1339⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6946,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z7526,Z2984,Z2984⟩⟩,⟨⟨Z593,Z5067,Z593,Z593⟩,⟨Z1504,Z6274,Z1504,Z1504⟩,⟨(R u48 Z2261 48),Z7075,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3176,Z7738,Z3176,Z3176⟩⟩,⟨⟨Z772,Z5305,Z772,Z772⟩,⟨(R u96 Z1653 96),Z6558,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z7205,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3816,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1148,Z5801,Z1148,Z1148⟩,⟨Z1972,Z6840,Z1972,Z1972⟩,⟨Z2778,Z7413,Z2778,Z2778⟩⟩,⟨⟨Z391,Z4887,Z391,Z391⟩,⟨Z1362,Z6070,Z1362,Z1362⟩,⟨Z2158,Z6983,Z2158,Z2158⟩,⟨(R u123 Z3032 123),Z7580,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z628,Z5140,Z628,Z628⟩,⟨(R u32 Z1535 32),Z6322,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,Z7099,Z2311,Z2311⟩,⟨(R (R Z3236 u55 55) u59 59),Z7788,(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5453,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6600,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2436 112),Z7247,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3858,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u32 Z1218 32),Z5849,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2017 119),Z6885,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7448,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z501,Z4931,Z501,Z501⟩,⟨(R u123 Z1406 123),Z6132,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2182,Z7013,Z2182,Z2182⟩,⟨(R u123 (R u116 Z3080 116) 123),Z7605,(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨Z694,Z5185,Z694,Z694⟩,⟨(R u32 Z1577 32),Z6392,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,Z7134,Z2335,Z2335⟩,Z3326⟩,⟨⟨(R u67 Z968 67),Z5585,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1843 u52 52),Z6720,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2479 112),Z7298,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u5 Z303 5),Z3878,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1281,Z5951,Z1281,Z1281⟩,⟨(R u48 Z2048 48),Z6919,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R u113 Z2930 113) 123),Z7490,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨Z544,Z5042,Z544,Z544⟩,⟨(R u96 Z1451 96),Z6194,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2227 123),Z7054,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3138,Z7698,Z3138,Z3138⟩⟩,⟨⟨Z737,Z5260,Z737,Z737⟩,⟨(R u32 Z1628 32),Z6438,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z7173,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3418⟩,⟨⟨Z1029,Z5651,Z1029,Z1029⟩,⟨(R u5 Z1880 5),Z6751,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u113 Z2555 113),Z7346,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3735,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u85 Z1128 85),Z5738,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1955,Z6798,Z1955,Z1955⟩,⟨(R u116 Z2680 116),Z7382,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z357,Z4837,Z357,Z357⟩,⟨Z1347,Z6036,Z1347,Z1347⟩,⟨Z2115,Z6951,Z2115,Z2115⟩,⟨Z2989,Z7532,Z2989,Z2989⟩⟩,⟨⟨Z606,Z5071,Z606,Z606⟩,⟨(R u85 Z1509 85),Z6290,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2275 112),Z7082,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,Z7747,Z3182,Z3182⟩⟩,⟨⟨Z777,Z5312,Z777,Z777⟩,⟨(R u96 Z1657 96),Z6570,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2406 48),Z7216,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3495⟩⟩,⟨⟨⟨Z187,Z3827,Z187,Z187⟩,⟨(R u119 Z1181 119),Z5809,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1976,Z6849,Z1976,Z1976⟩,⟨(R Z2782 u117 117),Z7418,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z403,Z4900,Z403,Z403⟩,⟨Z1374,Z6092,Z1374,Z1374⟩,⟨Z2166,Z6992,Z2166,Z2166⟩,⟨(R u123 Z3044 123),Z7587,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u5 Z638 5),Z5145,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1549 96),Z6338,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z7106,Z2315,Z2315⟩,⟨(R u123 (R u119 Z3255 119) 123),Z7809,(R u123 (R u119 Z3255 119) 123),(R u123 (R u119 Z3255 119) 123)⟩⟩,⟨⟨Z922,Z5479,Z922,Z922⟩,⟨Z1765,Z6620,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z7257,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3559⟩⟩,⟨⟨⟨Z267,Z3862,Z267,Z267⟩,⟨(R u96 Z1232 96),Z5860,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2022 119),Z6890,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2864 u55 55),Z7454,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4984,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1419 32),Z6140,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2186,Z7038,Z2186,Z2186⟩,⟨(R u116 Z3093 116),Z7613,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z704,Z5207,Z704,Z704⟩,⟨(R u32 Z1582 32),Z6408,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z7140,Z2339,Z2339⟩,Z3335⟩,⟨⟨Z989,Z5597,Z989,Z989⟩,⟨(R u116 Z1847 116),Z6733,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2483 112),Z7304,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3633⟩⟩,⟨⟨⟨Z310,Z3885,Z310,Z310⟩,⟨(R (R Z1305 u73 73) u81 81),Z5962,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6925,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2937 113),Z7494,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z548,Z5055,Z548,Z548⟩,⟨Z1466,Z6222,Z1466,Z1466⟩,⟨(R u123 Z2232 123),Z7059,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3150,Z7705,Z3150,Z3150⟩⟩,⟨⟨Z741,Z5265,Z741,Z741⟩,⟨(R u32 Z1636 32),Z6494,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z7179,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3430⟩,⟨⟨Z1036,Z5671,Z1036,Z1036⟩,⟨(R (R Z1919 u69 69) u97 97),Z6769,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7353,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨Z160,Z3760,Z160,Z160⟩,⟨Z1133,Z5746,Z1133,Z1133⟩,⟨Z1959,Z6817,Z1959,Z1959⟩,⟨Z2750,Z7401,Z2750,Z2750⟩⟩,⟨⟨Z372,Z4848,Z372,Z372⟩,⟨Z1353,Z6044,Z1353,Z1353⟩,⟨(R (R Z2134 u73 73) u97 97),Z6961,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2993,Z7539,Z2993,Z2993⟩⟩,⟨⟨Z616,Z5103,Z616,Z616⟩,⟨Z1515,Z6300,Z1515,Z1515⟩,⟨(R u112 Z2285 112),Z7087,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3206,Z7760,Z3206,Z3206⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5362,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6576,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z7220,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3831,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5814,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2006 119),Z6856,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2821 119),Z7435,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z471,Z4904,Z471,Z471⟩,⟨(R u123 Z1390 123),Z6106,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2171,Z6998,Z2171,Z2171⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7592,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z660,Z5160,Z660,Z660⟩,⟨(R u96 Z1559 96),Z6350,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z7121,Z2327,Z2327⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5508,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u67 Z1798 67),Z6644,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2471 48),Z7269,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3566⟩⟩,⟨⟨⟨Z293,Z3868,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5867,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z6894,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7461,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z518,Z5000,Z518,Z518⟩,⟨(R u32 Z1430 32),Z6158,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,Z7043,Z2202,Z2202⟩,⟨Z3115,Z7626,Z3115,Z3115⟩⟩,⟨⟨Z715,Z5234,Z715,Z715⟩,⟨(R u96 Z1602 96),Z6417,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,Z7147,Z2343,Z2343⟩,Z3352⟩,⟨⟨(R Z1015 u52 52),Z5623,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1856 116),Z6738,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2508 113),Z7311,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4751,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1315,Z5978,Z1315,Z1315⟩,⟨(R u112 Z2071 112),Z6935,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,Z7512,Z2959,Z2959⟩⟩,⟨⟨(R u67 Z558 67),Z5059,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1485,Z6242,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z7065,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u117 117),Z7713,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z747,Z5283,Z747,Z747⟩,⟨(R u96 Z1645 96),Z6516,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z7189,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5692,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,⟨(R u116 Z2668 116),Z7361,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3706,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R Z1116 u21 21),Z5706,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1941,Z6786,Z1941,Z1941⟩,⟨(R u116 Z2673 116),Z7369,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u67 Z344 67),Z4778,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1333,Z6002,Z1333,Z1333⟩,⟨Z2083,Z6941,Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),Z7522,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z588,Z5064,Z588,Z588⟩,⟨(R u85 Z1500 85),Z6260,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2255 48),Z7072,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3165,Z7733,Z3165,Z3165⟩⟩,⟨⟨Z763,Z5298,Z763,Z763⟩,⟨(R u96 Z1650 96),Z6542,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z7197,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3810,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1140,Z5774,Z1140,Z1140⟩,⟨Z1969,Z6834,Z1969,Z1969⟩,⟨(R (R Z2759 u50 50) u53 53),Z7408,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z4871,Z379,Z379⟩,⟨Z1358,Z6064,Z1358,Z1358⟩,⟨Z2146,Z6968,Z2146,Z2146⟩,⟨(R u123 Z3026 123),Z7558,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z622,Z5133,Z622,Z622⟩,⟨(R u32 Z1532 32),Z6316,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2301,Z7096,Z2301,Z2301⟩,⟨(R (R Z3233 u55 55) u59 59),Z7777,(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨Z883,Z5414,Z883,Z883⟩,⟨Z1749,Z6591,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z7239,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3848,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1212 32),Z5841,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2014,Z6868,Z2014,Z2014⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7444,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4924,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u123 Z1401 123),Z6120,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2179,Z7006,Z2179,Z2179⟩,⟨(R Z3075 u59 59),Z7600,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5178,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z6374,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,Z7129,Z2332,Z2332⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u51 Z954 51),Z5558,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1819,Z6708,Z1819,Z1819⟩,⟨(R u112 Z2476 112),Z7294,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3615⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3875,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5918,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6908,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),Z7471,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5030,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z6178,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,Z7050,Z2219,Z2219⟩,⟨(R (R Z3130 u53 53) u57 57),Z7694,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z5248,Z724,Z724⟩,⟨(R u96 Z1607 96),Z6424,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z7157,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3399⟩,⟨⟨(R u116 Z1024 116),Z5637,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1866,Z6745,Z1866,Z1866⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7331,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3719,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u85 Z1125 85),Z5727,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1950,Z6795,Z1950,Z1950⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7376,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z353,Z4798,Z353,Z353⟩,⟨Z1341,Z6020,Z1341,Z1341⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6948,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z7528,Z2985,Z2985⟩⟩,⟨⟨Z594,Z5068,Z594,Z594⟩,⟨Z1505,Z6276,Z1505,Z1505⟩,⟨(R u112 Z2269 112),Z7077,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3177,Z7740,Z3177,Z3177⟩⟩,⟨⟨Z773,Z5306,Z773,Z773⟩,⟨(R u96 Z1654 96),Z6560,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),Z7206,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3489⟩⟩,⟨⟨⟨Z184,Z3817,Z184,Z184⟩,⟨(R u85 Z1175 85),Z5805,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1973,Z6845,Z1973,Z1973⟩,⟨Z2779,Z7414,Z2779,Z2779⟩⟩,⟨⟨Z392,Z4888,Z392,Z392⟩,⟨Z1363,Z6074,Z1363,Z1363⟩,⟨Z2159,Z6984,Z2159,Z2159⟩,⟨(R u123 Z3037 123),Z7581,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R u5 Z632 5),Z5142,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1546 96),Z6324,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z7100,Z2312,Z2312⟩,⟨(R u123 (R u119 Z3248 119) 123),Z7790,(R u123 (R u119 Z3248 119) 123),(R u123 (R u119 Z3248 119) 123)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5455,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6602,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),Z7248,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3553⟩⟩,⟨⟨⟨Z261,Z3859,Z261,Z261⟩,⟨(R u32 Z1219 32),Z5851,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2019 119),Z6886,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2840,Z7450,Z2840,Z2840⟩⟩,⟨⟨Z504,Z4932,Z504,Z504⟩,⟨Z1407,Z6134,Z1407,Z1407⟩,⟨Z2183,Z7019,Z2183,Z2183⟩,⟨(R u123 Z3082 123),Z7607,(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R u32 Z1578 32),Z6398,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,Z7136,Z2336,Z2336⟩,Z3328⟩,⟨⟨(R u67 Z970 67),Z5586,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R Z1844 u52 52),Z6723,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2480 112),Z7299,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u5 Z304 5),Z3880,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5956,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z6921,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7491,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z545,Z5044,Z545,Z545⟩,⟨(R u96 Z1452 96),Z6200,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2228,Z7055,Z2228,Z2228⟩,⟨Z3141,Z7700,Z3141,Z3141⟩⟩,⟨⟨Z738,Z5262,Z738,Z738⟩,⟨(R u32 Z1629 32),Z6440,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z7175,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3420⟩,⟨⟨(R u116 Z1030 116),Z5658,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6756,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2556 113),Z7348,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u85 Z1129 85),Z5743,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1956,Z6810,Z1956,Z1956⟩,⟨Z2734,Z7389,Z2734,Z2734⟩⟩,⟨⟨Z359,Z4841,Z359,Z359⟩,⟨Z1348,Z6038,Z1348,Z1348⟩,⟨Z2121,Z6952,Z2121,Z2121⟩,⟨Z2990,Z7534,Z2990,Z2990⟩⟩,⟨⟨Z607,Z5072,Z607,Z607⟩,⟨(R u85 Z1510 85),Z6294,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2279 112),Z7084,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3184,Z7749,Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5339,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z6571,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z7217,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3828,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5810,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1977,Z6851,Z1977,Z1977⟩,⟨(R Z2783 u117 117),Z7420,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z404,Z4901,Z404,Z404⟩,⟨(R Z1383 u59 59),Z6100,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2167,Z6993,Z2167,Z2167⟩,⟨(R u123 (R Z3046 u115 115) 123),Z7588,(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z647,Z5146,Z647,Z647⟩,⟨(R u96 Z1556 96),Z6340,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2318,Z7118,Z2318,Z2318⟩,⟨Z3264,Z7816,Z3264,Z3264⟩⟩,⟨⟨Z927,Z5480,Z927,Z927⟩,⟨(R u51 Z1771 51),Z6634,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2461 48),Z7258,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3560⟩⟩,⟨⟨⟨Z287,Z3863,Z287,Z287⟩,⟨(R u96 Z1235 96),Z5861,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2023 119),Z6891,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7456,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4985,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1420 32),Z6142,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2187,Z7039,Z2187,Z2187⟩,⟨Z3105,Z7615,Z3105,Z3105⟩⟩,⟨⟨Z705,Z5213,Z705,Z705⟩,⟨(R u96 Z1599 96),Z6410,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,Z7142,Z2340,Z2340⟩,Z3337⟩,⟨⟨Z992,Z5603,Z992,Z992⟩,⟨(R u116 Z1850 116),Z6734,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2484 112),Z7307,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u5 Z315 5),Z3886,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5964,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6929,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2939 113),Z7496,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u67 Z555 67),Z5056,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1473,Z6224,Z1473,Z1473⟩,⟨(R u123 Z2235 123),Z7060,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R Z3152 u117 117),Z7707,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z742,Z5266,Z742,Z742⟩,⟨(R u32 Z1642 32),Z6498,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z7180,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3432⟩,⟨⟨(R u85 Z1070 85),Z5678,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6771,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2665 116),Z7354,(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨Z1134,Z5749,Z1134,Z1134⟩,⟨Z1960,Z6829,Z1960,Z1960⟩,⟨Z2754,Z7402,Z2754,Z2754⟩⟩,⟨⟨Z374,Z4850,Z374,Z374⟩,⟨Z1354,Z6050,Z1354,Z1354⟩,⟨(R (R Z2135 u73 73) u97 97),Z6962,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2994,Z7541,Z2994,Z2994⟩⟩,⟨⟨Z617,Z5110,Z617,Z617⟩,⟨(R u32 Z1520 32),Z6306,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z7088,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3207,Z7769,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5368,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6582,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2429 112),Z7222,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3832,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u119 Z1192 119),Z5815,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2007,Z6858,Z2007,Z2007⟩,⟨(R u119 Z2822 119),Z7436,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z472,Z4909,Z472,Z472⟩,⟨(R u123 Z1395 123),Z6108,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2172,Z7000,Z2172,Z2172⟩,⟨(R u123 (R Z3051 u115 115) 123),Z7594,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5163,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z6352,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,Z7123,Z2328,Z2328⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5520,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u67 Z1800 67),Z6650,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2472 112),Z7277,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3869,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z5870,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z6896,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7463,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z519,Z5001,Z519,Z519⟩,⟨(R u32 Z1431 32),Z6160,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,Z7044,Z2204,Z2204⟩,⟨Z3121,Z7631,Z3121,Z3121⟩⟩,⟨⟨Z719,Z5240,Z719,Z719⟩,⟨(R u96 Z1603 96),Z6418,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,Z7149,Z2344,Z2344⟩,Z3393⟩,⟨⟨Z1016,Z5624,Z1016,Z1016⟩,⟨(R u116 Z1858 116),Z6739,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7312,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3642⟩⟩,⟨⟨⟨Z334,Z4757,Z334,Z334⟩,⟨Z1316,Z5980,Z1316,Z1316⟩,⟨(R u112 Z2073 112),Z6936,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z7513,Z2965,Z2965⟩⟩,⟨⟨(R Z561 u73 73),Z5060,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R Z1487 u21 21),Z6244,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2247 48),Z7067,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u117 117),Z7715,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z748,Z5284,Z748,Z748⟩,⟨(R u96 Z1646 96),Z6522,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z7192,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3439⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5697,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1930,Z6780,Z1930,Z1930⟩,⟨(R u116 Z2669 116),Z7362,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3699⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35323 ok35323)
