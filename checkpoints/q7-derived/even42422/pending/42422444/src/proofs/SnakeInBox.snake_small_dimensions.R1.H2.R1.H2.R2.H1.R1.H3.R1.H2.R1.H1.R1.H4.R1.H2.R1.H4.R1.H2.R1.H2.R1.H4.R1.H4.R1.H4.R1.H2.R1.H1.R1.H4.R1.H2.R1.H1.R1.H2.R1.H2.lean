import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s15957 : Store4 := (node (node (node (node (node (lf 1138821) (lf 12416622761) (lf 8523833403) (lf 945833994992893966)) (node (lf 954862087519273109) (lf 5302198343) (lf 3293535) (lf 8707745990788493377558)) (node (lf 99517145063557) (lf 1679505) (lf 7305586267904576503816) (lf 882795695105933348)) (node (lf 91277957943850287122137102) (lf 15503777959) (lf 882795691481792524) (lf 93466676609066))) (node (node (lf 319511) (lf 4094124085) (lf 3547567) (lf 738671710668357652)) (node (lf 101165338640532) (lf 15638012103) (lf 3457393) (lf 1062931983351250966)) (node (lf 57727112241189) (lf 14295916693) (lf 8560027915313891016712) (lf 7231889380094826070054)) (node (lf 8781505959783715651750) (lf 1639371844329504812) (lf 945863679390810124) (lf 909835984299442246))) (node (node (lf 11476787339) (lf 8523341855) (lf 3326235) (lf 8560235087493820203028)) (node (lf 981886983818403978) (lf 8634058124478159274122) (lf 8043555118842196099096) (lf 765696606967513114)) (node (lf 8560118009301034123400) (lf 120410684874907) (lf 882780301943144456) (lf 891803993872318502)) (node (lf 1491124) (lf 8855513644349823500462) (lf 130850071887884) (lf 1071967769908330570))) (node (node (lf 927837190414786698) (lf 1515697) (lf 3440961) (lf 8560027923010472411158)) (node (lf 87421577519247) (lf 13893198023) (lf 945830694041518088) (lf 1071941381629263898)) (node (lf 97318390292645) (lf 1892547) (lf 1044909888528777224) (lf 882798993640816682)) (node (lf 12148056213) (lf 16980582613) (lf 738668412401909774) (lf 12148056213)))) (node (node (node (lf 13221568645) (lf 16711622809) (lf 16980476092) (lf 1044913187063660558)) (node (lf 118209782161559) (lf 127008023109831) (lf 3408225) (lf 8707754997987748134934)) (node (lf 1026915284316102788) (lf 1728595) (lf 675614719083724808) (lf 891802894360690724)) (node (lf 97318524477583) (lf 9150666052579048063176) (lf 90168141053964) (lf 945863681806843972))) (node (node (lf 92918464454789) (lf 12685107381) (lf 3293453) (lf 8560036929110215540756)) (node (lf 50031738724379) (lf 15638012041) (lf 3424633) (lf 82471560331286)) (node (lf 128104447402149) (lf 14430126278) (lf 6272640657369000624136) (lf 8781415882289246978086)) (node (lf 7583703087) (lf 9298240007368016167084) (lf 1071965570347876364) (lf 8707908146763358076998))) (node (node (lf 13624500363) (lf 17114325179) (lf 3227941) (lf 1062930883839623188)) (node (lf 33537051025421) (lf 59928551710733) (lf 7379517370382741323804) (lf 7748524308352129875994)) (node (lf 163831125213227) (lf 120410617757850) (lf 891787500929466376) (lf 945847189400862758)) (node (lf 12416622757) (lf 62129856946281) (lf 6051207674188580175886) (lf 1044950570190569554))) (node (node (lf 10035244966473436872712) (lf 1663171) (lf 3342661) (lf 6272640665065582018582)) (node (lf 104464276209806) (lf 13893165199) (lf 6051171642093026263048) (lf 7231871364596804927524)) (node (lf 130304007577765) (lf 15638241477) (lf 78073512968204) (lf 8560199070791429079082)) (node (lf 12819292311) (lf 138555109966004) (lf 8781415869095107444750) (lf 12819292311)))) (node (node (node (lf 882795696851320965) (lf 67623924883483) (lf 2089150) (lf 1071934784827932686)) (node (lf 117659959230615) (lf 1035945575865442498) (lf 3195245) (lf 8707773012386257649686)) (node (lf 3154452519) (lf 119860996235458) (lf 693629117324804104) (lf 8781596025174830497828)) (node (lf 96218744414351) (lf 15906726059) (lf 1044926379994693644) (lf 1062957272387125316))) (node (node (lf 92919001391241) (lf 12685058221) (lf 3457297) (lf 747678910191550484)) (node (lf 1270064576834289691) (lf 181425459019851) (lf 3375485) (lf 738675009471676442)) (node (lf 128104447402121) (lf 8120901657) (lf 8560036922513145774088) (lf 8707745999584586399782)) (node (lf 16174686383) (lf 9298240007367613317292) (lf 111058862293004) (lf 1062958371898753094))) (node (node (lf 1171471) (lf 12819226783) (lf 3195179) (lf 7231817313704694988822)) (node (lf 103364630364308) (lf 130305886871749) (lf 8855211861385427648542) (lf 909811795312066586)) (node (lf 1053937981860438154) (lf 6376087631) (lf 909801899707416584) (lf 1062940779444273190)) (node (lf 12685058197) (lf 132507192074417) (lf 675618017618608142) (lf 1071972167954841682))) (node (node (lf 46732801187861) (lf 178126521434181) (lf 3293515) (lf 8707610882799672016918)) (node (lf 270361) (lf 131405532717199) (lf 639585921796259848) (lf 8707610890496253411364)) (node (lf 1062952877965025450) (lf 15906676901) (lf 891795194289242124) (lf 945849388155682858)) (node (lf 3825655861) (lf 8121147447) (lf 882783600478027790) (lf 3825655861)))) (node (node (node (lf 581641) (lf 12819325099) (lf 3252619) (lf 675621315885056020)) (node (lf 84122774184073) (lf 40136939708425) (lf 3211631) (lf 945838393307840534)) (node (lf 126455515512999) (lf 48933972254741) (lf 7231862342004387381256) (lf 1062939679932645412)) (node (lf 105015105872015) (lf 1071986469458493610) (lf 91267652698124) (lf 7748542346939895201862))) (node (node (lf 900812294115631236) (lf 16980091053) (lf 3424537) (lf 7453376399873705295892)) (node (lf 120409073901723) (lf 120410416439435) (lf 3473789) (lf 747682208457998362)) (node (lf 128104984289417) (lf 67626072694811) (lf 765686711362863112) (lf 8560181054193896308774)) (node (lf 11879653521) (lf 1648379043718479918) (lf 1062977062656868364) (lf 8560235117180634153034))) (node (node (lf 113809185431691) (lf 1564857) (lf 3359023) (lf 6125057705276382412822)) (node (lf 1302559) (lf 61028197556295) (lf 91268123148326) (lf 1044919783864991770)) (node (lf 24741897609229) (lf 1892581) (lf 945830696458010632) (lf 91267653353510)) (node (lf 1482901) (lf 1085498367919587504) (lf 7305649321597894688782) (lf 127551537070184))) (node (node (lf 117108525670533) (lf 8412634141899923931268) (lf 3473749) (lf 7453250300183650320406)) (node (lf 160532187643941) (lf 1974479) (lf 666607519828967432) (lf 7748398213060121411620)) (node (lf 25841409253391) (lf 15638257863) (lf 891797393312530444) (lf 1044928580226449450)) (node (lf 12416639157) (lf 16712007864) (lf 909805197973864462) (lf 12416639157))))) (node (node (node (node (lf 13020250244) (lf 12416622745) (lf 2072701) (lf 945833995261329422)) (node (lf 954862087519248516) (lf 5839069255) (lf 3318163) (lf 882787998256103446)) (node (lf 99517413499013) (lf 1974473) (lf 7748308125674411048968) (lf 7748524313849688014884)) (node (lf 97318524510375) (lf 1071984270166769830) (lf 945846087204503564) (lf 891820486278299716))) (node (node (lf 581655) (lf 4094124061) (lf 3178765) (lf 6272640663966070390804)) (node (lf 101165338640520) (lf 13490512009) (lf 3506545) (lf 1062931983619686422)) (node (lf 57727112224777) (lf 14295802005) (lf 8781388844198808289288) (lf 7305676356389798494246)) (node (lf 8781505959783715651726) (lf 1639378441399271468) (lf 107760327360524) (lf 909835984567877702))) (node (node (lf 13624270987) (lf 12819325111) (lf 3490077) (lf 945837293527777300)) (node (lf 981886983952621706) (lf 1679437) (lf 7527028272577902870556) (lf 765696607235948570)) (node (lf 8560118009301034107016) (lf 120410617757850) (lf 7453376393276635529224) (lf 909818392113397798)) (node (lf 1523892) (lf 9372026984762365821102) (lf 8188248076) (lf 1071967770176766026))) (node (node (lf 927837191354318991) (lf 104466222612656) (lf 3178821) (lf 8707601875600417259542)) (node (lf 105014031999119) (lf 16040714443) (lf 74774709633032) (lf 1071941381897699354)) (node (lf 130304007577771) (lf 128658297356482) (lf 74774978936840) (lf 7453376411968333201450)) (node (lf 12416639143) (lf 16980582581) (lf 747675611388231694) (lf 12416639143)))) (node (node (node (lf 11074183301) (lf 1531963) (lf 69827243729007) (lf 1062927585304739854)) (node (lf 118209782210711) (lf 963883583378350274) (lf 3473761) (lf 8781541974282720559126)) (node (lf 1026919682362613892) (lf 6107603027) (lf 6125012661583527231496) (lf 7748542328248197529636)) (node (lf 131403519221927) (lf 8855486620552901755048) (lf 765703198936973324) (lf 945863682075279428))) (node (node (lf 110510650499205) (lf 12685107373) (lf 3326221) (lf 8707610881700160389140)) (node (lf 1270046982769180699) (lf 1663051) (lf 3449251) (lf 7453223280784909303834)) (node (lf 97318121824393) (lf 14430126230) (lf 7231871349203642138632) (lf 765703204037279782)) (node (lf 7583703057) (lf 8855504637150434525356) (lf 108859570569228) (lf 1044943973120802886))) (node (node (lf 1206988891270283277) (lf 12819292335) (lf 3309861) (lf 1062930884108058644)) (node (lf 51129237069837) (lf 59928551661581) (lf 9150485866255372320796) (lf 891797396534116378)) (node (lf 163831125229611) (lf 8389369941) (lf 891787501197901832) (lf 8707908129171172032550)) (node (lf 12416622741) (lf 13577380161132323209264) (lf 6124994650483552600078) (lf 1044950570459005010))) (node (node (lf 9731956873) (lf 1728707) (lf 3162443) (lf 7231871356900223533078)) (node (lf 104464276177038) (lf 16040714383) (lf 6124958618387998687240) (lf 7305658340891777351716)) (node (lf 130304812884133) (lf 15638241445) (lf 738672804676943884) (lf 8707773023381373927466)) (node (lf 12282290327) (lf 138555109834932) (lf 765690009897746446) (lf 12282290327)))) (node (node (node (lf 122889) (lf 11585104751533025091610) (lf 1056893) (lf 78073513820174)) (node (lf 117659959279767) (lf 1646665) (lf 3244397) (lf 909809596020375574)) (node (lf 100617059377319) (lf 119861130453186) (lf 693629117593239560) (lf 945846089620799524)) (node (lf 105015105904783) (lf 16040943819) (lf 1062940778772611084) (lf 1071964471373447236))) (node (node (lf 110512261243017) (lf 12685058205) (lf 3490065) (lf 7305676346494193844244)) (node (lf 102814874558603) (lf 120410416455883) (lf 3391869) (lf 7231871359099246788634)) (node (lf 128104984289445) (lf 1794139) (lf 747672312853348360) (lf 8781532975879558823974)) (node (lf 11879686313) (lf 1957999) (lf 1044950569250865164) (lf 1071965570885075014))) (node (node (lf 2080514063) (lf 17114325167) (lf 3244331) (lf 7305604289999667413014)) (node (lf 10537353364) (lf 15906480325) (lf 9371729702649489375262) (lf 945840592062660634)) (node (lf 1053944578930204810) (lf 8523603999) (lf 8560235080896750436360) (lf 1062940779712708646)) (node (lf 1548469) (lf 16175194289) (lf 693632415859687438) (lf 1071972168223277138))) (node (node (lf 1243022086335823893) (lf 178126521466949) (lf 3342667) (lf 747680009434742806)) (node (lf 270353) (lf 131405532684431) (lf 639585922064695304) (lf 8781397866791225835556)) (node (lf 1062952877763674276) (lf 1876165) (lf 82471291109388) (lf 945849388424118314)) (node (lf 3825655833) (lf 13798732086666477617206) (lf 7748524301755060109326) (lf 3825655833)))) (node (node (node (lf 188431) (lf 12819325083) (lf 3350935) (lf 675621316153491476)) (node (lf 101715094462601) (lf 13490512069) (lf 3285391) (lf 8707908120375079010326)) (node (lf 126456052383911) (lf 12544200349672429731860) (lf 7305649318299359805448) (lf 1071946879187402788)) (node (lf 131404458746023) (lf 1941613) (lf 891806189405683724) (lf 8560199086184591867974))) (node (node (lf 900812294652502148) (lf 16980091037) (lf 3162395) (lf 7748524305053594992660)) (node (lf 837756402579759242) (lf 8043708269824413548682) (lf 3506557) (lf 747682208726433818)) (node (lf 6789194545579406164104) (lf 67626072629275) (lf 765686711631298568) (lf 8707755006783841157158)) (node (lf 16174686377) (lf 1648386740299874350) (lf 129750291808268) (lf 945866980341727306))) (node (node (lf 113811198697611) (lf 1564849) (lf 3359035) (lf 7231862349700968775702)) (node (lf 52228882915343) (lf 43435743043599) (lf 738665108095467528) (lf 1044919784133427226)) (node (lf 59926403964965) (lf 1925349) (lf 945830696726446088) (lf 7305793452179133595690)) (node (lf 12416622757) (lf 1007735) (lf 7748371179367729233934) (lf 129750560325740))) (node (node (lf 117110136348821) (lf 8412670170696942895236) (lf 3539285) (lf 8781415873493153955862)) (node (lf 160532187676709) (lf 1695889) (lf 6051207670890045292552) (lf 8560054952304818077732)) (node (lf 61026049810471) (lf 15638257831) (lf 84670314397708) (lf 8781713122063677227050)) (node (lf 12416639145) (lf 8523849851) (lf 909805198242299918) (lf 12416639145))))) (node (node (node (node (lf 10000343173) (lf 16711622837) (lf 14020102025499227422780) (lf 8707908115977032499214)) (node (lf 30238650343447) (lf 118211393167559) (lf 3342687) (lf 882787998524538902)) (node (lf 810742502202318980) (lf 1646737) (lf 8781325793804024987656) (lf 8781541981979301953572)) (node (lf 97318524510351) (lf 1908841) (lf 1062939679260966924) (lf 891820486546735172))) (node (node (lf 581671) (lf 8389107771) (lf 3244301) (lf 7231871355800711905300)) (node (lf 101165338624136) (lf 128106595147913) (lf 3252619) (lf 1071939182606008342)) (node (lf 97318121824421) (lf 1761367) (lf 738665113598590984) (lf 8560054953404329705510)) (node (lf 8781505959783715618958) (lf 139104127639757) (lf 909835981346619404) (lf 945864781318471750))) (node (node (lf 11476885643) (lf 12819325103) (lf 3359007) (lf 945837293796212756)) (node (lf 1286173) (lf 59928551710789) (lf 8043537106642709839900) (lf 882790197279359002)) (node (lf 1400875) (lf 14698561690) (lf 7748524298456525225992) (lf 909818392381833254)) (node (lf 1523894) (lf 9372026984762097385646) (lf 666610818095415310) (lf 111058862653514))) (node (node (lf 927837191354310794) (lf 1614019) (lf 3227973) (lf 738672810179985430)) (node (lf 87421510402190) (lf 13893197967) (lf 74774978068488) (lf 84670583586842)) (node (lf 103915460059301) (lf 15906709733) (lf 945833992576417804) (lf 891806192627138602)) (node (lf 12416639127) (lf 16980287669) (lf 747675611656667150) (lf 12416639127)))) (node (node (node (lf 13221666949) (lf 33539064422427) (lf 69827243663455) (lf 1062927585573175310)) (node (lf 100066162573463) (lf 1035941177416278210) (lf 3514795) (lf 891795197510860822)) (node (lf 1026919682631049348) (lf 120410953392339) (lf 6272586614173472079880) (lf 909817292601770020)) (node (lf 131403519221903) (lf 16040960235) (lf 882796790993436684) (lf 8707908145663846449220))) (node (node (lf 92919001325701) (lf 12685107357) (lf 3375377) (lf 8781397857995132813332)) (node (lf 1270064574955225115) (lf 181424653697099) (lf 3187075) (lf 7748371185964799000602)) (node (lf 128104984289447) (lf 14430027926) (lf 7305658325498614562824) (lf 765703204305715238)) (node (lf 11879702701) (lf 9298240007368015970476) (lf 108859839004684) (lf 1044943973389238342))) (node (node (lf 1207006484530069517) (lf 12819292319) (lf 3326245) (lf 81372048703508)) (node (lf 85837127663781805736280084) (lf 13758980293) (lf 8855355975473992138780) (lf 891797396802551834)) (node (lf 102816082665643) (lf 6241820701) (lf 7748542312855034740744) (lf 1044926380934758438)) (node (lf 1515701) (lf 132507192107241) (lf 7305586271203111387150) (lf 1062964968700084306))) (node (node (lf 11879456911) (lf 1613893) (lf 3244363) (lf 7305658333195195957270)) (node (lf 270367) (lf 131405532717255) (lf 6272532570977943535624) (lf 7748380198661611896868)) (node (lf 846773498580123812) (lf 1941733) (lf 747680004065902604) (lf 909820591136653354)) (node (lf 105015642742935) (lf 136354744402100) (lf 765690010166181902) (lf 105015642742935)))) (node (node (node (lf 188425) (lf 12685107371) (lf 1056889) (lf 6124994653782087483412)) (node (lf 13745439023113) (lf 48933166964805) (lf 3309933) (lf 909809596288811030)) (node (lf 127005875314855) (lf 1744981) (lf 6125057697579801018376) (lf 945846089889234980)) (node (lf 131404458746027) (lf 16040943787) (lf 1071947978161569804) (lf 1071964471641882692))) (node (node (lf 756688309946753156) (lf 16980091061) (lf 3522833) (lf 765693308701065236)) (node (lf 120407060603019) (lf 129206509478091) (lf 3416479) (lf 7305658335394219212826)) (node (lf 128105521160357) (lf 67626072694859) (lf 747672313121783816) (lf 882796794349125670)) (node (lf 11879686289) (lf 69826572574767) (lf 115456640434188) (lf 1071965571153510470))) (node (node (lf 3154255887) (lf 96718788214909369626001440) (lf 3309867) (lf 693636813906198550)) (node (lf 12617752730) (lf 129756131049668) (lf 9371783745845017919518) (lf 945840592331096090)) (node (lf 1053944579064422538) (lf 105785658223678075989245982) (lf 8707809033486695284744) (lf 1071947978699030566)) (node (lf 12148056213) (lf 16175177961) (lf 693632416128122894) (lf 1062977063327989864))) (node (node (lf 117108257235077) (lf 8412670172896167502018) (lf 3391829) (lf 747680009703178262)) (node (lf 1351717) (lf 1695949) (lf 6124985639985762959368) (lf 747687706016137252)) (node (lf 1062952877965025444) (lf 1876133) (lf 82471559544844) (lf 8707908131370195288106)) (node (lf 8120639541) (lf 13872528070709319761976) (lf 891790799464349710) (lf 8120639541)))) (node (node (node (lf 319503) (lf 12550758555) (lf 3449251) (lf 6125057704176870785044)) (node (lf 101715094446217) (lf 128106595147973) (lf 3309935) (lf 1044917584841736214)) (node (lf 126456052433063) (lf 14295916741) (lf 7453223270889304653832) (lf 1071946879455838244)) (node (lf 131403384938639) (lf 1639378441600868428) (lf 93466407550988) (lf 8707773038774536716358))) (node (node (lf 900812294652559497) (lf 4228341815) (lf 3277083) (lf 891794097999233044)) (node (lf 981871590655615114) (lf 8634004080183119200394) (lf 3383707) (lf 8560054946807259938842)) (node (lf 8560081976655523119240) (lf 104576584825608357357961242) (lf 8707745983091911983112) (lf 8781541983078813581350)) (node (lf 16174686353) (lf 9372026984762366017742) (lf 129750560243724) (lf 945866980610162762))) (node (node (lf 783713206245908618) (lf 1548473) (lf 3350935) (lf 7305649325995941199894)) (node (lf 86440483642843358226989070) (lf 61028197556239) (lf 747672307484426248) (lf 1062934182374506522)) (node (lf 59926403964941) (lf 1876163) (lf 8707908112678497615880) (lf 8707746001783609655338)) (node (lf 103915996881045) (lf 974931) (lf 8560027918612425900046) (lf 130850071953518))) (node (node (lf 810733705035423876) (lf 8412670172895966150788) (lf 3359067) (lf 765694407944257558)) (node (lf 99517413531813) (lf 1679561) (lf 6124994647185017716744) (lf 765702104525652004)) (node (lf 61027123585067) (lf 16040911047) (lf 84670582833164) (lf 1062942978467528746)) (node (lf 12416639129) (lf 8389615707) (lf 8560235084195285319694) (lf 12416639129))))) (node (node (node (node (lf 11074084997) (lf 12416524441) (lf 16980484285) (lf 1044913186795225102)) (node (lf 100615985504407) (lf 127008023060679) (lf 3375457) (lf 8560181045397803286550)) (node (lf 1026919682631073957) (lf 1974417) (lf 675614718815289352) (lf 891802894092255268)) (node (lf 131403519221931) (lf 136905372803241) (lf 90167872618508) (lf 909834885056249924))) (node (node (lf 4899086345) (lf 8389107741) (lf 3260685) (lf 7305658332095684329492)) (node (lf 1269787) (lf 15638012101) (lf 3342711) (lf 1071939182874443798)) (node (lf 92919941079177) (lf 118211661586583) (lf 738665113867026440) (lf 8707628905994274553894)) (node (lf 3288719377) (lf 9298240007368016167116) (lf 945864778902454284) (lf 945864781586907206))) (node (node (lf 13624369291) (lf 12819325087) (lf 3178789) (lf 8707908119275567382548)) (node (lf 15944730714125) (lf 42336231399437) (lf 7527046286976412385308) (lf 882790197547794458)) (node (lf 163830319906859) (lf 14698496154) (lf 8707754990291166740488) (lf 945847189132427302)) (node (lf 1482805) (lf 1974385) (lf 666610818363850766) (lf 8707908153360427843666))) (node (node (lf 1187857) (lf 1630403) (lf 3293509) (lf 738672810448420886)) (node (lf 104464276209814) (lf 16040714439) (lf 5534662808028219293704) (lf 6272640672762163413028)) (node (lf 130303739125925) (lf 1908965) (lf 78073244532748) (lf 891806192895574058)) (node (lf 12819292327) (lf 138555109966036) (lf 7305676343195658960910) (lf 12819292327)))) (node (node (node (lf 13221798021) (lf 34638576050203) (lf 2089198) (lf 1071934784559497230)) (node (lf 117658348617879) (lf 1035945575462789314) (lf 3178861) (lf 891795197779296278)) (node (lf 1368103) (lf 117661972979906) (lf 7231817306008113594376) (lf 909817292870205476)) (node (lf 105015105904807) (lf 15906726091) (lf 891803990382395404) (lf 1062957272118689860))) (node (node (lf 110511187370117) (lf 16980091067) (lf 3408145) (lf 747678909923115028)) (node (lf 1270064576834273307) (lf 181425459003467) (lf 3219847) (lf 738675009203240986)) (node (lf 101716168335497) (lf 5973385289) (lf 7748380183268449107976) (lf 7305793449980110340134)) (node (lf 11879702697) (lf 9298226494919463764140) (lf 111058593857548) (lf 1062958371630317638))) (node (node (lf 1207006484530167821) (lf 17114325175) (lf 3162411) (lf 6272586621870053474326)) (node (lf 103914386186389) (lf 15906480331) (lf 9371927859933582409756) (lf 909811795043631130)) (node (lf 837765199746654346) (lf 8389369885) (lf 909801899438981128) (lf 1044926381203193894)) (node (lf 12685058213) (lf 132507192107185) (lf 675618017350172686) (lf 1062964968968519762))) (node (node (lf 11879456905) (lf 178125984563269) (lf 3260747) (lf 8560036930209727168534)) (node (lf 270365) (lf 113813078204559) (lf 7305550239107557474312) (lf 8560036937906308562980)) (node (lf 1062946280693907620) (lf 15906676933) (lf 882787994900283404) (lf 909820591405088810)) (node (lf 855785096552431766) (lf 138553767657652) (lf 882783600209592334) (lf 855785096552431766)))) (node (node (node (lf 319497) (lf 12685107355) (lf 1056881) (lf 8707538824106122330132)) (node (lf 84628054252200188107210760) (lf 57729259987013) (lf 3342701) (lf 945838393039405078)) (node (lf 100067236446375) (lf 46734814781461) (lf 6272631650169745866760) (lf 8707908128071660404772)) (node (lf 131403384971407) (lf 15772246187) (lf 91267384262668) (lf 107760327770180))) (node (node (lf 900803498022609028) (lf 12684992669) (lf 3277077) (lf 7305793440084505690132)) (node (lf 120409073885339) (lf 129207314784459) (lf 3441021) (lf 8707610884998695272474)) (node (lf 128104447385737) (lf 50033349713947) (lf 8560054936911655288840) (lf 882796794617561126)) (node (lf 16174686381) (lf 1648386740367253582) (lf 115456908869644) (lf 108859839397958))) (node (node (lf 5301854223) (lf 1564861) (lf 3326251) (lf 693636814174634006)) (node (lf 12617752724) (lf 1695823) (lf 8855355984270085161004) (lf 8707908122574102265882)) (node (lf 1417261) (lf 12987084340327049003040) (lf 8781596009781667708936) (lf 1071947978967466022)) (node (lf 1482917) (lf 16175177905) (lf 6125057700878335901710) (lf 1062977063596425320))) (node (node (lf 99516339626117) (lf 7822338331541218279556) (lf 3424597) (lf 7231889371298733047830)) (node (lf 160531650773029) (lf 1695945) (lf 666607519560531976) (lf 747687706284572708)) (node (lf 1433647) (lf 16040927463) (lf 747682203089190924) (lf 1044928579958013994)) (node (lf 8120639513) (lf 16712016057) (lf 891790799732785166) (lf 8120639513)))) (node (node (node (lf 581647) (lf 855787295844155546) (lf 3482023) (lf 7748371182666264117268)) (node (lf 828746454143238280) (lf 110514274869385) (lf 3342703) (lf 1044917585110171670)) (node (lf 1384489) (lf 117112149942421) (lf 7748371176069194350600) (lf 90168141725732)) (node (lf 131404458745999) (lf 1639378441600868396) (lf 93466675986444) (lf 8781560015069509140550))) (node (node (lf 10403045515) (lf 4228341807) (lf 3293467) (lf 891794098267668500)) (node (lf 981886983952629915) (lf 8634058123378647646346) (lf 8043483061248158040088) (lf 8781415875692177211418)) (node (lf 8560118005452542083208) (lf 104576584816600607743361050) (lf 882780301674709000) (lf 891803993603883046)) (node (lf 12550856885) (lf 9372026984762366017710) (lf 130849803452428) (lf 8707908148962381332554))) (node (node (lf 927828394321764490) (lf 1548465) (lf 3408193) (lf 7748371183765775745046)) (node (lf 86441664369572614550765582) (lf 61029271330887) (lf 891787497707765768) (lf 1062934182642941978)) (node (lf 59926403915789) (lf 1925351) (lf 1044909888260341768) (lf 882798993372381226)) (node (lf 12685058213) (lf 1007699) (lf 738668412133474318) (lf 12685058213))) (node (node (lf 954848893111279748) (lf 1630279) (lf 3162463) (lf 765694408212693014)) (node (lf 95119098552453) (lf 1974477) (lf 7231799291609604079624) (lf 882795694837497892)) (node (lf 61026049810447) (lf 16040911015) (lf 747687700647411724) (lf 1062942978735964202)) (node (lf 16711622839) (lf 8389615675) (lf 8781596013080202592270) (lf 16711622839))))))
set_option maxRecDepth 524288 in
private def p15957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213c08d824b03f22282496c101023124ae0a8800102320d64084492988120fba493c3970496090c46b492584921042491c3c907412486163826e923f0e540a8491d858e21de43b827292370e5c46c8151048a06bc13149198856125a220c44108e5245e0038127122524561bf819d0239244e08482310215244602482bc921f213c0938359023504160038104806300c4052490d853209ba485c12f022d24261c0811c9207240c246490782aa08ac0a8490580920e5c1c088d7120704640a88243120307ec47c48ff82aa23e40a848fd849a022c07548d9872e236247dc06700c123e60d9822b04c523de08c811706be090c0aa48f583220172479c38105190ebe1af8359075e0bfc1d448f1858a0ab240dc2470172039a22fc32b0642028211ec231103507c611e81f108bd23be03180610116093401f80e6849f093c20848bf85a222fa25ec15d113212f40a348ed846a1022475c377079a0f02474c16302a1239e0a88119023a058c472c1fb04c5238e17782c086870c341a148e18422052a434c03f10d1237e02280c291bb0d1c18848db89120e8246cc04902a5235e024815490df21bc243484f800e213a46ac26f11a7118c227488391060ab2468c15701ed233e1c88362907720ec13748cd8722232e1b68362919310640a441038206070a463c21d02a923160ac844701ed230e093811891830dc41b148bf871e0af245ec1ff07f122ee11b81709173094407440338066081c0524545802e1512280c0170042140245bc2d9055922d6215847291670b1413988b1855e22be18a88ad86660c42455c1d5038522a61bb8362914f075c0e148a584d620ca451c03f0181228611881ad04c5227e1be828c91370dec44d489d85f20a3244dc129023122660ae804c9107220c239489786b20a3224fc41b093d225613983150621224e173889185420a32447c4490fc6052240cc293103122361b9827891170c74187488984de0134443c42b08d122163f882ac9107106c0a3488185360a3214ec379053a0a3243fc17f028d21f600c84fc90f709941b4836290f30264002803a90ef1fac156487586660aba082c1270209077e421812703be046408d824b04c521ce01f80e100b907760ee810c847708ec06b487184160522437c4b3080921b6092811890d70934075481989260a32241c14901f6082c24144bd88521152252c1eb0389126e0a3811f02ee0462249c2d70559122e16482ac8907071c0e1445d840220621fac41507e9033607780cc812f03c404b440588261012220c45d088110ae22e842a8903120c240443f890610fa214c483085111f625e847c887b126c21e4437893610da244c4a509251096252842486af122c1ab448789120d5a242c48706ad0d56242835488ff11fc1aa448189020d5206ec0ed01b901a6079806881bf03b406f414d84560532400c00b1001210e003884284f3099413c42bd84d20af213bc26504ed09f6132827c861f09ac187427584ca09d2147c267051d0a2e133828a851b099c146431184d60c42189c26b06250b0613482c0857709a415d42bf84d20afa405c049101521a6070805e906f038441b44af807e12ba22cc4bd08b1219e006800290cb01040c88064891b0104246486383220472430c04100c9217e1b38362805b00b4046485d800601d4047485b86760ac242cc1eb0125215e070809290ab102c1dd44af81c2019224cc4af0931214e164815d1005214614b826e909f049c084480390060522426c1e9038a091c046482b847610221e5c417079505360a6882a909706d40b8480983fa0282251c26b101112360c881548867128c246843290030dd440044bb84ce002414f8278888712ec24684428fc3099c3f0484984220522423c37d0779211614f80368957001400144618092000a12ac255012e118421cc4ab087111de021800288630224051441f883e10c2222c4bd08890f161e284769087049c25048418132024241fc37507d110d602080028843108421a44a186ea042a1d8c41f09410eb61d8835b075912d60038002896712d4259483d84e620ee234844d01f5119e2418466878b12ac25b43c3878a0d7c1e14839843a071241bc03f018520d607080bc906700fc001429184ce0a42059c0b3000520c60fd8201038120be10181c0895308cc254482d840607f40e0482b835a05c222fc45f04a920a61228827849607121dcc3c9077104ee09d814306f6047213dc26504f503f607e8142895301ec06b441d883a12a223ac4b508e9209638a83370e1d208e0c7815490430e041b1481f83ce071240ec1b3046203f40b6481b8456070a40cc2310366098a40bc26b063a0c4240ac1d90385204e0eb81c09023091410f480f86fa0d8a406c1f903dd202e134839705812026190831088b712f422d480784d6201a1cfc413082e0e7a403c31f062120161ba8362895b113c247c4ad091d200e3f782ae90030784086445782f2052a20dc41b08ad1ffe15887ef029511b6004800288a71294236441988a603dc20c8448889b106c22647fd81f6111c22747fb818e02ba3fcc17b028d1fde0058082888f12b422347f58876108e25684228fe70b1415787f18fd609ba3f7c45508e3120c23847ed855e09cc3f5c46b08c712b423147e982be0b243f3c0c7009d1f9616282728fc7129422947e1864e0c4a3efc17b0295) (ReplayFast.packedGroup 6 0x28960e481c0822b04540e0413b838a096c122884d140a026409d47ed858e1fb2505c2471415288e17d803c94430cb41894a1f8086019250ec11b035e04724ffc12b031204620c5c18b023206ec49b4977845e10221dfc411077d03961b589768123093404880e492f325e420243a786b20d7c1d349d3836a05b24bcc9790961245e05a80029177090c0f7486d83ae27fa412c1b311751ab61c08916817f08b406a407d813201f203dc1bf06260c4403d80bf018200fc47e42338466035a218c1fd08611aae1b0893c86730624436419b833607b20cac9d3028d04e60b4814c80df01bc09c82a90079061e0ca8186866b0ce435886ad066a1aaa19cc82506760ce43854a1b83ce07ac0734823872e012410c88229433079c08b42b385660d1a50bc00102a12856024839702a128460eb8a109427078c50781c094230dd4083492b830624aa406c1c5101a070a42ac49910a9283e0f282030119283605d8a0b849a0712504c1cf038524ae092892a940f039c02e492d82ea0e440aa492b82c224ac1af835b125928160f5811694070874022814e94030864208492b82c2060c49549ff8442070a4fec0a5011927e61af82be84f727e413d42af858e0aba4fdc1f903fe0fa24fcc2fd04f92276150889d071127de1bc885e83bf0dd40ef416580160592422c00910890a3e1bc828e84a309440d2446184d211820c3c18704c5278e1c0893513c500a601489a282cf059c400492d820e24b408449f584ce12aa4f9c391091927c6003810a93df01040a949038082240a0eec2ef03b911de134847685230bbc14845cd803a17324c9c1c7132517fe1bd813112dd0ac619b82b0879b0f341c5417982f217fa401c2c702b2200a4f6c8bd07d9191632283df07ba1e02372c6e507ba275a4f4c9dd07ba1aa24c8c99101ed044607b8111028d07764f4828c82cb05940ee49eb87ba1c324f4c2fd127119361ef83dd0c99279e1ef871c93cb0cec157423984720fa23ddc7bd07b61eea48bc9171186049c427811b021606b4125895104c5278e179819d126e24524f0c3ef07ce08141fc49df87b61d1a4eec69713b70f6c34c49d98fa60f6c3e849d78da61b561ed86d48ee31c4c1ed87148c8b1dc41ed87728c8719141ed8642846f08dc06841df909e230c0d681de882b0c5c19b87ec81e3105407849b193620d941b5866293ab08b406849d3895a0e824d3c9d1134d23c647887eb0fc927061b689c08c0b0db41b3860493a30b1440c49cf82fe052a266c0c709991ea61b687a8939b112c40cc46708e2206413747a986ce1ea24e5c15b1349272646d82728c430f7431043d987b20c0c4e3c1bd037600e24e2c2c90fd222d415749c3848e039a3c6c3730f191c5e1b687168d370db434d474b86da1d2a38bc3750e2d1a6e1b3869a8e970d9c3a549c186ce1dd24dfc36d06ce1f1a323c36d06ce191a4dec36706da1efa4ddc3670df526e60ae804e8e2f0d9c38b49b782ba0522443c887009d1b5e1b3836d0dad26d6165815f009d26ce068822d046e054a4d8c69b06e2198224dc49b12e126be1658850935b1c9c0af858a9357006401184fe8cb3008c32c49a982b60b024d3c15b089611544d2c49b01ed1e361b3836d0f19240e1ad83590322240c4314521852e14824d1c119023a07ec0a1499193220e824d0c7a707b61e9246dc8db08c9140e00c80230a05267e3c583db0f111f263e583db0f9126761ee870693370944073499983c604724cbc8fd017526561ad8219038a092c0aa4993823e03e24c8c4890891263e24783a0931b090c1228908931711a41394989866e0aba4c3c1eb03811f7e10887de851f0a941474981843a070a473c48908c907de1c888e681e303c40fb494f8486253a4acc371130108861ba84a083e308840f8491b8092246a446c2f5111923de0c788f6920b24144844957869e255a09fc37512b104f609f8261027923ae1c688ea930b05740a348f5808223d246fc21d11bd231e02288c691270df4449496b849a25aa4b4c04112d105ce1bc817293070e0414748d7872e235a4c0c39102ce041c0868001000e05444a281c0847308e4204482184ce2082446c2f71119258610a896092ff0dfc0c5811c866306a41e54255884201a20fbc33103ee09524bec38d119521ee1bb887a92f70e341e68377077d25261c6894892bb0bc44ae497988b6084a4bbc1370211220e16e817f110525d6038827292e7085c0e1497182b203da079c0ef01e6012a4b7c191023125b61ca83c092d7022c0734911872e24424b4c395032e05523fec28f05ee0a42160c7fd02910afe15f82f50581259e12f825b0172087a41ac0011069259610e88d892c7001c21a496183260614131495f838607e40e2490182ae082c0a944a18486043448084a092bb0e4c160495b87fe0e8a4acc1d707dd255e113840492ab06fc046495383fa046a4a8c20103f2046a4a7c21704c5253601f80e11297035c05d4173854a0a3201dc035060a00ea0b7c16f04be05ca4a4c365115122261638888928f06ac1e5494583f606bc0898140928325040e28943848e03a24a0c24d01d124fe1af893d823a046c0e081c5048a06bc100893b83a6098a0b4c16b02d2098a49cc04305de0af249bc24f078524d6181889c92670dec1c5493187260bc415e41ed83da0472497c127000e0dac1bd889b0216)) (q (ReplayFast.packedGroup 6 0x113a461c24b0486096c12b892d029d228600a855a90eb0564226841b134921c60f5893e82370e040e380f9023e046c08c81e7031202da437c273107a11940e387e310e2070a436c0fb107a112c18a847110ea0c421a7c0ef069e21ba0c9c21904c506160c28193114214844f7482d87b616d23d4c1b7142e271a3c6c3db0b551d2e1ed85968e2f056c46445a387b6168a34dc5670c0b0f6c2b4459f8d3615ca0c1c183042a098a2c4c59d06bb0f6c2cf420787b6162204cc20703c629e41ac835d1186181404c810583aa028204cc105029a070a03fc09900fd1a6e1ed857480730d64151828d05f600f401c882d0d351b5e1ed85988d3700140504647842a01044748262896b012415f435d86ba12d2302c1270b710fae1b68367038625dc1f545bb8b7616f61ed85bc8b73000401d40b383b202ca24dc12b128d074647f8219091903060e8897280f707140e180c100f608ca076c0ed01de02b220ac4150c0a126c00e874a893710543028a7900361a6a20ac4150e96240c4e08a77137a1c5c3c685b9058e191c3d4849b08ce11c413782810559126e1ac844b08aa126a323c2c706b227342aec819023e115408c8177028d105653b89bd0f1a0d6401287a90b720b1c20a89c1103229ea20aca77137a1e3400b855d0b720b1c01287a900421a6c43689bf008227d432384150dad29ee22a844b0e2e120e0ac8482939b0d644b8c2c7139a25c253bc35b06b229dc3a5801d0c0a077401287a894ef29ec1ad83590036008c53b4a39823e05dc51c455d86ce0db42ae46d7932a1b5a2dcc36d06ce16e253dc69b14f307ac1034a778c0a07743d4499586b601144ca80ce87d7070445e83ea916711a4459420786b224f2018c207006129d622e81c089d7096c2754a1d825e046207ec0fd0381263650e898d12a207024dcc2c9018e26e2539c1e304c529c600c80250a29254e1ee85de90ab0f7437a45cb8032147a27ec21110a9027e4a9809e89d706e450344e789ce008427544e789fa172c00b84e689fb007400d84fc92a7081c4a944fd802613f2275c01b002a13aa537c3df07ba1e5a1dcc15b0771283616e83b88e030f6c380486585fe0e22405c3971016219440d848c911b22f41f4448581de0d3424241fb80122234440413b83d204ea092c1fb0249050612c814081670c8c05949bb84362832126ca2507f104e6122813883170dfc0c5424186ea26ea06fc24101bd03f610080fc810f093404346ad800e1ab2110c1e10441227e10a8a0890cf0bcc44f419b86fe066a25ec26510cd07d614c829703e90d4e16584bc81bf0d4c06f4a6d85d6017a066c22712ae0d3c0664a6b848e02e4074493b848a228207ec1b301f90f161a583c484a711cc20d846b088e056c24140cf808a0874463825302a501760f5803f01c2284c06781c50436098c4a3818903720172067c0cf042e02ea05bc1cd127502060ec81c314520c842518081016e02fa42ac9cf02fe215422840af909208440574a69800e07ca3fbc1e10fed299e10e81f894cb065c0208a6386020182089c1af0496044c0d04a398702046215dc341008e0b8415d499b80be266c03046ef8002127e1b98a38877305fc43f849f077100de000803680ab1ba437782970dd5009e01381a700aa01a252fc1eb127922ae52f88aa912f0b8444b411d943a04744a88520816f0c3405b808094c30c9c0fe4a5f83aa12840e0453b8a760f6c29c4a5d87b614ea52dc35b07d929661ac83ec94af0bdc182805e94ab0b9415e422d8d5620dc11680d690830ca44204a5383b207020b8c91302e129460ea8986947f0c041d5412583de0494131414184b6079c0a04a2583c628920e4c1c91141238e02188e2946f08b405b80d4878b10141e2831a91d30e44474436986d2002451f817293230b1c44249478312045a493c2cb02ba0e8a0fcc1c303f20712059c37307de099400681c3010608bc05980d4921b0b2c48648d985ba0b1c15641f983f2235c46c8927114123961c0811a906b017417d8064817b02f441a80c0908f0f041048846912b0ccc44a483b8596057c41d486d864e28da219c35b07eb0d0402382be84a7070c4af88a0810f021c07541bb837623920d1c25704be068a104c253082107d64a38433149507ce4368812812f07d41fa4085810a07cc04b40a38412028a41ac24701d51aae41a88328a4308a412282628a370dec0f58367127e1aac1b1451982be0b241e48990879b0ddc1b283cc8887146c2908518885f12cc2174091812203a2066c443019902be22a843f015d293e12d816c949b05642c9475d8ed60b1c3ae4a4b835601a213dc00d063e09ea24dc159093529261c087fc83fb023c0fe8092948f03840474a4586f2290e19387fc94830264047412f825604bc1314a3f85ea0a9c13c4a3d868e0c4a51dc9ed038128e618e827a8443002c11046e58dca0f7c4eb498d838a07044c6822904c528de1ac87fc912f0b3444b8a3580020af244bc29b059a225c13c495d808625720fec1fd014928ce004847685b70b6c1564a3185b2216a072c00701c9229e10588a6900b09ac4024931808624c2447c159111e25c203fc00500fd203e1c6880e92b7115424a895b0291051e0ac8146945f099c1ca880e945b082c1604a2b86ca233a4fbc26713ed28a6190830e90f70e5443d4a2787ca0e9a460c38d1181) (ReplayFast.packedGroup 6 0x2da142c737025b0f6c39a40378702297c01b8285025a198400d85dc882b178400d866687c31a7c00d8608850b00dc155812d070224f40f381e31492297c14288f305f60d1c188855f08be00f408f812b025e02dc0e1820b045e223438b8414850b0e0401b812d14be158211ec23d02da06b450e412d91260e0449e81e703c6292452f8145055609ac01c828505ea0be41a3831106ce217c44e838b07320f84096823d07592a0600a84f294ef1a9c00d861092670054278489185f2079c0f18932842f199400a852480730e04448403794ee2a045248285070224f445e81e703c623f452f82fb0abe00dc10b8a83025e00e201bc1c3102a08cc050803701752a0e0f381e3037e085c1f6812f08be00f2540ca770702297c14685618546157e2af83db0d3e00542b0455f8d3a00542af4a77870229dc4484a7d87b617ba53bc381127a079c0f18a4914be0a1417c893386ce24cc0968a7383a625ca532c5070026173a520c5e507b6178a51ac67512db0f6c339429d853a0bd418f4303803e254a179c37d05e6219c0cb830312d9288e05b81c0942f0094381422d803e176a03cc079045927be1638850928f0a8c145480f84ce203a355c03f123d01e641980790d551fe61bc87f886170c2c1394493892605ca0a3c159128e051a241c4550896120a4f4c3d102e9258605b826313f60702088c44d08360442457c657115e2582064c0c9078913fe00b84fe93a300843414543802e150a4c5c0210d252586157846b08e6111c20d8482918b23140a3493f858e013248fc26508d90ac616c82b091eb0b7415648b9858e262a44bc32714811f1e09087c686df0dbc13a454d802e153203ec00500f9159600e85648dfb0bc453289308dcb0f7437e45fd803a17f2371c15f12451b6e0ac84188dab055c363c041032e247a362c52f0dc915f61af88d113dd14be367811b0daa1ac4297838106fe15f436586e105b229ec3628297132215ea2bec11b0daa14bc1bf83810d9e1ac41ed86cd0dc629ec16c86c7052e26442be46d58daa27a451a86d58daa1b4c45c46d587b6285c369c32714791ac632a86db07b61b6232bc159058e21ba32ac11b06f614bc32a811a82ab010405f81550385195601283790bab1b2c1ed86cc848f091c10f45138032142a24ec37304f5046e5398513023625842ea849d0da51756289811b12c21b5424ec31d0939144e08d88810dc9046e539811a8a2304c4152817306ce0be41c541f790a2119422988b682371b944b0811b03ee24fa24eca5f14b10e6e16282dd13a2125424e839d07f60eda0fbc6c512c21b3c52f865511ba0c5400a8511054623cc16b891d0af5046e53b8961112e144c08d896104d6297c49e8a4912d607dc01483db0736195a014c8f5032201044b781b90052000a0fbc6cf12c21ac41ed86c3134e1b7a08dc11b14ed07b61c88191008207b448381f68237046c44b89608237258436786b102360db4135880f0d9e237418a83db0dc6175416e891d0af9046e1ed811a93ef101c10f48ef83b20c841f5406d85d2062403688ee8a27144c4b0889712c224fe3658a5f0046195244bc3db0d9a297c01186568a27275c4b08513148a19544fb893f14fe078c05080150a2204c41528a2302e5144e53b8961112e29f452283db0cae0054289801b026225bc2ea4a7d93ee224c1cc4897912e25845228a7d0d9d29fe1a384a294fb0f6c32b811b0737006c2ea411b8736099c53e811b10320b1c2be411b8896115408d81c3041605240ac857c8ff30a8449c4419824210643fc4a7d8dbe23343614807868e201a53dc347102d29de1ed86c692c32584539c3090dc928b6163881892c328b435c86d313d2258435c4a59865a0c3a52ac26b119928b651683db0d7528b65168a3587b600943664a2d8dca290c1ed8a178042195a358c3db0d61094e0ad82c504a527a601286ca9163057c07d425384a622c443749cd82b607040e281c71459258652188b980421952323c8b901190c8e51281691421061605b81c282ab06140aa40bf92c20864323400d801a076440a8323017e020a4e3c37503ae204c0e1888d048625dc2038959043d226e0948a2503ae28440e18139113522ae00588aa9383079c539490f824e243c49d811692fb0dec49e488186e60c74440493985d20a32368c2e905151b3e36783db0da112860e084a1038505060eb8375102622340a081eb024a08bc0e148978d620f6c35748278012127a160c159058116e624d812f0012000c13182030b7104b6131812d03dd14be35d809187b61ae2047c091011d0a6e1bf897c8393209c0e4427985360b8444b893904f1147e29785530242147a18fc373063a0bdc13a4277801a0c7c17b827684f30d6c13c42a7854e09d249cc001057a0d7c146492987260b8c15e48ed938224e2102c3e707f20974102892887cf296447683e693830d7c14849bf818e02ba4dec8ff02a2241c12d817491f323e40fc491b8086266c182828c91f320c410a821911f2246a4d2c82304c5220614d827505ea22024a3c45508521f9a417c809105e0282496c04314a909f613a827d05ee28d2459c4731165240e023834113f1236e18483df13d1235616588d4908f0b2c4234229838a08a40e0484791b609ba176c2ed06fa0e4c1468303108d221e443826e91ab23544c2458182ba056c2c048c5918a))) (q (q (ReplayFast.packedGroup 6 0x183c2f585d3002e008410887df09e2173c22a87e1112e10fc2b383330ff6171205ec03901d6178c01c80eb0702297c2e780bd006d03ae01c823d07b600e401b80eb032a17b405580210ba106561768611002e008427985d1064e15a4147815908321822075c03700720f6c2f2838114be174400a84f305460b8447940bd85c223cc15189328073007401c407b9282282c1a087e101d500e601c807b0dea00e403d83db0ded01ee01c838114be10541ed838114be012e00d86648073007401b804b06f2290c00d8039146901d61ed867480a70de452183410576011c21982b5062202f417e8865095201ec1fb81c1043607ba01cc2e10071012e025807500a602ac00e89e480a700740ca807500a6012c01b82b900361cac01b82ed0d7219cc10887e108ae0ccc22a8597087e27b43fd862e85730d0415d831105860c54167872b0ea2056c4374195803a01d4025875880eb012c03a80ab07b600743f5407587b6006c0ca801d00a6012c01b82ed0eae19d41938a430fc20c3c481831500ea237c15c859905160564149887f11a609c20cac04b07b6007439640538096014c00e8734815700dc1cb80cf00ea1182029c04b07b6007439b404b806e0bb41c0893d14be21ac2f885fb0772065400d86a50d5219f40bf821111c21154214843f13da18642b98159018e02ac029804a832b0ad41c082ed04ce1b8436084d102fe0b9c36e815b032a0b2c2bd43b98bf60e0452f801b07b6099c1dc84d1871e232a1dcc2ed0d4e19fc34f893515020f241dc815b00ae05bc26845fb870224f40f181f9030624122f8c38114be17c400d86828be30e0452f801b0495023e2fd87c0806f00dc2e3808f064e292401b85f1003a1d0a2f8c08f064e29242f8460b8e1e0f6c38645c78b8e17e22fdc3db0f85023e01b808f0bf2006c34945f1806e0f6c00e87448bdf0f6c3c3408f806e023c2e3c3db0bf5023e01b801b07b61a5203ac327011e0c3c03a801105c2251a15ac4330576208415a82fd11e5158604c86ac89d71c6c1ed871c899b070445d81c288af273c22b8754893f005429f439b801e127a1a7c81303ae0dd40e1824303de097420489fa8283099c1be88c102810b9e36c83c90db90506449881303ae0dd44468977038504363c983db0f29042e0858825021900de0a082e7006e173c19387e10666222c2f7830f062a1fb42b342e7828200dc12783270fc2222c19983db0be20c3c18a87ed0ad100de0108036858b00842e7424f87b6174211ec3db0bc1050600e8037869e15841c0893d03ce078c45e803703ae077c0e1883f02520c8c4bb40378ac20e04521834f11020504506823d006e0b9c1cd8a81058a2a141ed8a770ba2093c33342c58ac20e045218141069e22041558a0d047a29244f6803705ce0e6c49a893d11fa20ac29780d305890e6e34186a90d4a1a841e4839b0b9d0b1615582d515020f6c53b861b0d0a0b142ba423d8702290c4f6882f127a079c13388cd047a0a8c47982f505f60be41d6803d080e04ba173c56107022204266801b09d60f6c30582e70bdd13ae30685e10be213ac2f644cd869e15841c08141126a00dc44089ed149224f447e82ab105614bc06982d50036171c30585ef0c1e17142b382c587920b1426645c785560b542e38a6507b618342b483c905921332532c3db0c2128362b083811486283450e801380262992543c3db0a112a161ed867e8b8f0f6c2e34a83802a14e22a0c3db0a8113e61ed84f894bb005452e4541802a1502009c3db00252a061ed86a2941b006c499c93307b62a02173c5eb04a6177a127c15b1419062e495889f04c505062b0834f070224f40f181e7049e062c0e98935038608bc446835b0281062e13182e703152826504826294fb1dfc3bec3db0ef92946169827493db0c844f64a2b872a033a4f6c8ef14a607644f645618ac20c9c18783150fc20ccc515831d050928ae3f687f293cb006c33949a787b614ca3f9c6d70b2d177610e87f2869f0d3c44d85dc8fcb1f9439647a9858e27921a7c385006d050617383bc825304a40a04227844e0d3a275c381134d0f9e1ac83e6836306c43d441af835e13aa09dca51027505561c88154839307240e1427d859a09f20c1c18f030502661b88098931b0e044c649dd91b6277214dc26b0535237e1358002896b0e5c25a4279859a09e2420c1eb10811d361ed875087c329f42f8424b87b61a1201bc03707c21d32067c839019e092c46343e18702297c1f088df00360f6c30348df87b61a72415c26b043a01144ca88df0176233c186882b13c123d63bc83db0eed1fce41c88c310190a8600a8528806f00dc15085dc8fd7006c33a47e587b61caa150c893053a0a82288c4150a221ac61ed85de8a23006c152c3db0cc90a861bc82ab148a0a8435882a5143a1f942888a808fcb0de41ed851112650a961bc82ab148a09ac00d82a511e60b5c1a38311062a1fcc33f8a770d0a28ac35182c50fca1fac47a47f390b611ac2318a830fca2a12152c379003629141358293054a1fcc009c0130a111fce19d8a830fe62a161ed86a1145619f2541c3db0d0522462f683db0bd50a861bc893d148a0a84448475f87b61d7a50ec5d107b6173a448c89111e51c5e1ed867c806f00dc38b874d8e9e0f6c3a6489d8dee0f6c37a4717806e17765228561946a006c520445f8436) (ReplayFast.packedGroup 6 0x6cc0f74205840a0f6c1ee8714840b1c7c0f7c3df0e2506ce0d988270032149a092c2d10dde04920d9c3db104e068600c852482df006428e41478e3e0844357414187ba0f7c38f4125863e22fa091c0ab017b1c241ed87068157009444e407b87060d8a03ac38f00860b94151406d8e8e0f6c3a44067905a16da014c2c7070200a202dc159058e220a02cc01313ad00e6004829f0026099c4c188f300060cac02d805912120224422402f86fa07ea014c55d12e1004e0098029064e019c0148327061e004c133802f00721b4c014402f80520c9c189802f068d019e177820511d900be01483270026099c4198a47005e1b4201cc0e1007e2174530402980520a7403d802984f2004c4f680670052010446f801100520a1c05581b28053019c1438029007202ac03a80170042141a01cc067005200e403a806d002e141a036c02900ce00e401080748073019c14389ed00520e04036811b042e02f4091867d0d2615cc01c861882472a0c09180150a9d048e0ef82110676200c00a84e2817b127c34140758ce600542994067850e00a4534806704960b8415c80bd13a2262c143852f004215cc03a86a8817b14bc39a87430b2e1d6403ac33b0fda0c5446e406794d2051c1be8029050e0b8403380210cfa199434e85730db61a92033c72b0e6a1d0c37a859704a60b9c3a8402980ea05bc009802900ce02f43fc81b2817b004c0c8898d02460ba450d886080cf004c3fc80670052004c14481230591019e0098029051222940038123007e02f40a081d71026070c4b98243041604940f78a1104c2055c0d082e900c2019c51a82a102921154214893f0dad0a260148289056a00a4055c0130702278c055428983ae0d3c40983750386223412189f68367075c4ac834e817b01d405e81b309fd02f605e8285056a17ba05ec029017a0a144c6818b944a079c0c540bd802600a405e828502470e04512893d0672253c0f38a08817b01d405e850f002a194205ec02900ea0aac0918371101e06cc05e866a836701d42a041238a821a1433b86810ade034e19d821110a501d6534802880a70cec10887fa8053048c145824b00261fe4014816f02460a2c014810f057214bc0d984330516014c1ed841480a70f6c0098267008212ac17980210c361a7c353857502420b1c06385190d46034c4668155051220c44cd8301098500a609181b300a600a403a40538026010417085dd113a0a2c02983db00260bcc020874f0eae1664162828905750b161638267119a20643a984950dc50a2e009804105de0e5c48880cf05150ae610e80cf101a0d7c505882a83670b5414381230366092e18987fd068e08f61af80ce836708f409182c50053004c1338381032226344b78029134625ac0d98a02847b0b84142416f802e08f2091c123002e05bc091823d80422a1a091c279024605bc1ed8527002a199a091c287047a092c091816f00eb0ae400a807485730f6c29a412387b20e040b7806d0572157c09183db0aea25c434a43d982de01b400a82b880db004c1c0893d03ce078c524806d0773253c0c242b993da13e429782b900720f6c2a84039870200e215cc3db09c9092e125816f0a810ad600982ef07020ad448d423d847a05bc52e420787b61dba0b7c16f040e0ee421982b907b20f6c1fb8159082a195c163831510da0c440e383330386082c40143f7804215d215cc2b90025081e0b7820707720f641fb843387b6008433343f7802605641fb82cb04a621bc1ed83150622105402182ef06820aea20ac0210d290fde1ed80210d450f661ed80210cfd0ee60b782d587b6008434242078b460d7410385bd04a60f6c14385b082df05bc1bc814682df004c0b782d50573010c1c782b885ab0b84029816f05c20b5414287e5113a0b9e163865702b20c5443681c706da28ea16ac2e10dad05be0b782e105930a1c02942c587b61cda0b7c26705560b840b784ab050a0b1416382e711660ee4215841b009e031416487e70a5e26ec406820b02921f92164c62304a618720b7c2ab05c2004c000803f0a5e27b40b7886705260b2416282c704de119423384250fc60b541dc80370fce221c05481490c450b5639384830de10b2639087310dd2163431289b90852120a0b7c2ab0a5e0b540b783d905920b1416382e7116610ac1dc87e709ae18a41e4862c877305740af86e685cf1c9c45786f085930aac29782d502de1c84398858d0c4a160416480c701a6131a170c381028d0b162c5859304a615fa15dc06b13350a3e3f48596850f0a3c14342b980260bbc151c2cf05790a3e009890305760bf449c4287850e0d7c009804305de0af4145c30113350a1e00982ef123509e63fc801283bf00542b141dd871e07720a3c013054624e201cc2c712e228e40a34037858e1fc41574013807200dc00981df148a271a009c01309ce29a401c40138072158400989331439004e01c85610036004a11eca850cf9081617e828a83bf0d043f041958d2a03ae1ed869281871d141ed8742817b0e04055c93d03ce28940c5880503be0e640948322807300e413c803680f70dcc440831d11160a1c528820480a70f6c3a240478422273a01cc03901d6177c0758039017a011c05582c4808f02f40758039006e01ec0ca8341008e014c06186070bd6082c090888f0acd065605e8037007203ac03d82ed0c26)) (q (ReplayFast.packedGroup 6 0x12944c3820b0757071c16085aa86e31f341ed87ce840707ac0c182030c8d0d9600c84f086c30f741ef8562869f0ba41a2c3dd07be184a19cc3db0f4d0cd6537899e865707ac46d432983060712193c90d11ce249a181c36507aa0eaa174c60307b61802164c35b04f50ae600c8506856f0f6c3d742b180260b5211bc5b107b616ba11ac37b03a108ce165815f136a246449142318036005427741df8676051a0e8c26b10bd06be055870483231d7c3b04151845a0ac20a1c373063a2784204823504ba0fe452d4141856e0a9a08ac0230cf9033e4c389931409030643a88b880bb0b64245402d802a1522014c0ab0e210036016805d0182033c08a8141007219140a187bb105a00a41ed800d0f11050e0a8800d0f1505060608770822b08cc067c0390285030606781150322050401c80c0832308cc08ac3df005a04541ee87b6822b0764011898713b903f61ed8764819f0174016800d14dd0176067805d046603f408a877102a2191411987bb005220b20a8c7730b6e00a43de411582a203f6016805d019e08cc07e814101830f7c32283dd064e1f1202ec02d022a2684060805d0a050546016803f097a267a08ac2e1005a0b24060c03f09560d844ff893d0182270207ec03f097a29ba04fc3dd0b8502561ed8782805b00b401cc0410322033c01c809506be0dec2468151120e086450381b504c6078c48580fd022d025601c80cf00820644431896f1332079c0d78263042a070c118814e807301040c881eb140a218c08a835f04020742016c0950c8619140a189e3012a27640a1838104660254055802d00b21eec49e81eb13ba00e419d83db05d100e601c878b005216da01cc039114100b61c0802d057227744ff801505a9025632681430466077c1a483030c8a0f7c36282d106520f7419b8095064e1e5a04ac6a9070200e42e1809f0ac605640638095098208dc25f43298702297a0efc143005a0e041ee83df11b624f40f181e7077227fc0ef43278052170a181c14313c602ac4f342e9828e16d2168c3df07ba1f120d9c019004614220a3c159137d050e17382e903660b440f58987038a08a40e68147043e096c0cc814285d30ba44d082e105d3146c16841b383660b9e4d082e187ba0f7c3db42d58ab60f6c2ac41b383660b4601189dc85930f741ef82c58032158a0d9c1eb03650ae649e81e705710aee1ed86188573078c1dc42b580860bc40ce8a6312610aa624d8262854b0aa4035880900790a461b8816907550a264818a5f056102ae1d980ab040a004c05e4279843a1292016c26710660a8c0f580e1005a2392119c381052224f40f5832a83db0cec15784410ff505be1cb834511c504ae27580ab81560a74055803102de250414581eb142607141148219054a098c095828882df20e40f5828a815707b41558279040a00c405582b502de14bc518846b08c6008c32d801909f615ac1638851042e17fc330416f8062033c02085dc815700c40b780aa80ef01041358003043a260407080bb00ee08ca12fc25904bd07b605581ed0c1600c425a88f903f229ac28882a5940a284c0c141ed806207b4305416f808205ba067c191019e20e44c08a0306be079c22e896e84f309e41458279040a00c414e829f94f209ec0f581c51072250c509808d104e029213cc2790062010448f8a7084f300c4020891f02de09e212fc26103ca288a0f6c1ed05ca202a125c2f7007907b6411819103d6285453a8a0483970074376416f82de27cc0c881ed017e2814100811482df07ac0c88863140a0d7c08a8201137903461cb804904ae097c0d28906806300c4275408994a628a404480808063092c152816f05b2081415c80d1015607ac14f8229093605b40f58229038a297c1af8a790556072c10f8a0b048a213450c803100c60bd417c834707560c4418a88f110ee0b1c2c240d1857205bc06880250576006428a42bb94be0dec15d801909b50aee16c827f058e221400c84428287050c50c42b981a21c0437f416f82de0a9615a802305490ad6011866685630d04510416f82de182a0f7c26b03dd0a7e0f58987038a126c22f416f82de092e125801f0bc1092e00f86b082df05bc05581eb130e071424d81cd016e0b942908a0b143d01de0e18077017505be0b7820501a2092c538826594be07ac4818941142602340e580a4849709ac0218003045a004453881cb83d6261c0e28229039604ec10f422d84d60d040f7c0790621051e0f5849b028e038c51141b381c2051e194809281a3051c41380d10032148a0d0c30105ea21a20a3c0d10e22279c068c0d1028e1be441380d10032145a0a3c6e501a3051c41380d0828f03440d98a7b14e209e4151828881a30a7c0d981a1028e034401286ec81a30344011865e81a307bc13f8841045a187c3628583018e07ac3898265130e071411485b901a2092438a83350692102c26741ef8d5608b20a3c14707ba07ba0a3c24b04fe0ad436282b107ba11bc21e8587028e21043104147866e051c3fd42b584ca11b401f830285470174151424b87ba092a151c1eb01c2284c4fe429f83661c2c0d989ea853b007c01185c88517007c01285d68513007c00c84e88343172c1ee81a0850f279c38842798032008c27d424b8046199210bc0250cb107be01286f4836707bc0d983dd04d2085c23685ca842f010c11641ef8e3e) (ReplayFast.packedGroup 6 0xb9c032802502460e040408043000a020c1168171090610a42ea81fd07b618fc06389b500ea1ec20fec63d03fa031c19989b5057e0e3c3d740838042016c20a408182e222bc02b400594a6020c0408a29000a10c20ecc5c107b616fa041c81503b20c842518a3701050516326864282170f6c3c740e384d2042a04fc09f00cd019603280250701028e16982a680cb01940518334812708a40e2809310ae038c10f40a380ca028c0a28a3307c20baa182c0a506c90bae51983d8828b051413ac02505c107f63db81470d95068632a86d8828b02cc1ec86ab004a1e6431d85a70f4e077c36440a380ca028c14e80251339028e14e8a1680cb01940a2408984d60c840ec88ef0102022425580a2828b009403d406b807e01aa03dc0950f0901ae070806b14d9019640b831d06e6019411881250282050a032c14500ca222c40b810f00f60d1c1b9831d065a0684153407b91160dcc18e826b14f60e0c03d89e106c60e9418f836f060a21a41964065904e02cc53d840f0d5600fc0f780e103fa0c3453682eb0342295c183806504ea08241ac835b0779028e05183ec82470a74087812282170d9c08541db86ea076c09a81068523098c1e7829082c310cc0b081d706ea204c0e18219042a098c4bb89fa8867075c40983750812223220ac02500421a3a144c0250511103e012850088170f6c00b855888030ffc4db43f787b613da14ec29d03e6001c1f0c01706c10a760f98007053a005c16a43d9804a151204fc3df013d0f560eb8980875704045084381803a0b721b2c94d01c22552099c1cf12e50406080813312e6098a19cc01306570f6c365416182c204cc508429d94d2009414e4329802618fc189c3db0c790a7600980170211078645381ec82e31e342d64167867600da0b2c8b3085626e2085c393115101ee1cc807a8213152c1ed854881ab001c09b817101c9002e1ba800b02ca059c204810a806b0424489884b0069002e135800b09460a7448b80d482170c840f083ee81ab200414e810b02d60352085c00b03c2042c14e429f804a150a145c46708e20a2a14ec3210fed0a2e163817b912a0aba0bcc17b02f10a2600b854a850f009401085cc830f061c1e1416f802605ba094c127025109f6006851e844f104c113413b84b204ea13dc013144106be09581ae84f30034376404781ea011a006c00d009508060ae895a8397012c0e582010bb6004c14585d88403254c0e5c20104f2012c0e542798096007442a426586e628ba127c985095a249a118c373063a09f2100c04b0026007c00e86ea825f0e4c1fa404b825e011c02585db00261764095837f14be0a72097c04b008e007c00d820103d608c4381812f06fa24f2118c0470096007c00d82010026297c1bf81ae8403197c009865c8097011c4a98047061204bc1ee819b009504be023811781560a1a023c201022e08c4023824f025e0f8413285c7115e1812132c5f9115e159a127c047022e093c13c8890849f011c1958a1c825f004c1444117822e0cac0238941143a07ac50981c50452060c1058a05023e223c34d41178402011c1958941022e28740f58a13011a07141148183140a224453f8219025e029208bca1d022e2242118c04704020ca4118882706c908c610080470462099412781eb04f6071405c881684cb0994118804704020eac50e426584620a7c0a280470402099450e42318402008c009882704610a7e19580470402004c14f85e7104e0c4a14fc04704020a7c50e432b80460ca6100804700260b7616e85f48627006427642dd87b617da122c1eb038a0c4c05c8858840f081c3b64183848a060c10f42138802084a023c01f0402011c1bf8a5f0026006c0d142038026068e347805b87b61a32023c2030656068c023820100261ecc009876500b616aa101c32b008e0804009801b0652080c16e87b28653004c13c868c8407080410182ab00262504297885b08d6111c34681eb14260ca4067432b84020cac00d801307b10cae100801302fe006c1008013065609e41c0432b808e006c0d18201002625041c081eb142607140c180cf089611c41ed88d90b59068e100801b03460cac1fb833900260f521fbc013053e1a320d1c01b0402004c0d183d987b207ac4c381c5038e082c1ed8767058216b21d5c94107550f6600983808757209c0f58a13011a201c05241a38402004c0d182010036004c14f83808657004c3c1420380261eda0bfc3db0f69011e10080130036011c02bc32b0f41011e009804700ae240c52f868c80af011c0bf833900261edc34686cb130e08441d540478026011c4818a5f0701011e00983d90406015c0f581c50452082c10f82451432033c08f8449111e1f8c2d685a9008e15e2101c3d9040505fe00981170d19015e009868b0d1e103c4a08653042213f402b817e84cb209c13243d98026045c1c0c3db0d1d09ee41381eb14f2284c046827b01490ce6009876486570f6c3d141a387b61e120bfc17f0816134c26a81a31021080e00983d884030804174801f04020cac00d86970406297a195c20106720e04100801b127a07ac4ed4117872e299c08b420387021e920cdc1eb033625fc511420186560d1208bc1eb03f2261c10183f70402045a195c01f068a0cac17043f784f207ac0248823040623fc08b432b80360e04195893c87b30f6c3b343d58d1a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a6165807080fb007c5204071803214d4011801f0cea290423b80070dee01c40af80750ea500be06182c7003214d4017846508a60ab416d88b700460a0452087570cea02a403886d50e5900be06180190a6a09fc13689ef0e9e008c00f8675148204d401781590e5901c6136807d062a01c42138425087a112423280f701f609bc09a811f038e0a4c06188790c62035c18881c306660d0410587fb0d7501c603e831504da013c062807100fe03ec318844b01ae1f9c23386bb026a0c441a080c280fb09cc41e8465038e109402780c5029201f4318414984e61194212883d038e119c07a87e70d76070c10e82b080e3031418a8071029104d639b82c709b209cc4908315065e04d4225842908e2013c15782ad018a0d341a8807f090a18c423e83170fce0cf209ac73712420a4c1638273062a03dc0ba811f084621e42358631055e22b406b402f8e821cdc061802f053214d414980f50b320b1c02081350eae0b6445b891d08d6008c18a8423088e118c33a817502ae057c3a9839105ba054a0bac04f01f603144ba814980fe18c209ac04106ee065c4b483950d8e241c0bc817504b606c41df402f81ea166409a89910eae0b5c1bb80a90e5a01040cb8395005e1b1a054c92108ca1f8c01b8333058e05640a48887041602a406288a30d7504d616c89910b3100ee003803a820304d408041b3871a0a4202dc27f00b5019600e8064826f20545298221000a003206ac13706d60ddc1e6838b07a203520a0c1410e81050e1bb81d08283004c02c4125805a016602c8748805f241c017411b805a14aa06bc749062e1cda05fc74101770f6c39f40a384f2004c375408d83b6086c1d581f280b7103c06b402d805a023405181cd03a60c741b989e1081204940aa823a805b023418e80a303a60e6c41381b306e6004c05d89e10812049453d811b017e016c1ed802c817f0c7404680bb0366028c0e9837313c210240928a7b0736209c08d802307b60ae205dc0bf024a29ec05d80a3039a074c413849d003e062c182831d061e004c19640d9804625b206bc02310f902fe046831d0146074c1b9840913c102ee04680bb024a050c11840bb94f60c7424e80a303a6035c37789bb061e02fc0e2880d011602ea05fc0a3038e0e6c0d98013041602e61ed80bd02e20b043b240b193fa0cb2052c0c300561d8a046c31303fe028c0e6831d06220ccc187839b104e06cc24e8013065a02940a0884d016e06fc0e2808d0416036405c8a6b12ce14bc43d80bf035e02c40128019134d02c617580b10876108c00b829f09be1fa42a341bf81460c74187831100260cb424e814103a6035c37781bf011602ec1a342eb85d6030a0ffc3070615028e18e837307de0fb40e181c112ee07fc05183f886270c7418780130a360cb2185c827093a0fdc0d9411d86f60472183c1b3093a004c00c831285fb0f6c31742e3803e062a0d9c2e3104e06cc009868f002a152a171c2e30dde247c1cd811b10e208c453d42e385c61bbc0098741123e0bbe00c853482830dcc18e814104610bae39d858f0c4e271437542e38026209c14442dd84be02fa169c2c70fce22d43d442bf80321372158c72d09061bda153ca310fde21220adc9ad02b62932146c15d1245093609586ea849328940f58987121e07120fec8130252079c191418b8492290402581fd0316204a124c013004a0b7211dc37311161bbc18e849d13c229ec11d8839043a265a0fec22d03fa2902116c04b1136075440981d7049a079c0e1883f043e101c4bb41fd805622420eac81303ae25cc44d81e7086604a419141c983d6204a01dc4a1144a00ec4278127140a24ec0e4403b944a049c0fe81d5007508161e4815d059627220fec12713e1064e15a804a830f012446b88e90325046e151804a81d324ac44f8a251349026e12c81e5013603a4046409d84d62522033c52f00ce046a01ec04903f2085447c82e312520bf418082ff007a07f4417809d030d07f610a809b030f28040c3417992f609240bc416f94ce05ba055c0ab0de5028603a804a8077028401d40398072012a0eec03f00c105e6208897a8223004c00e81110c0505ce00b836900260d842ad4123804a2682033c067004a0df44d0837d04ea019a041c44d11a21b1a033c06707be019c1bf805881030f7c02c406786fe01b2032c01f003619b202cc3dd0eb100be47589e9078100ae01581110056019400e801305d100ae0328081005e019c01583df07ba020c17682ef02e601640ac87dd08321f62041c3dd07be0164241846708e21f14163830b055d00ae032802f00ce0194040801301060bbc0b9805902b2048c0ee828d0526010c23b84830056119c030826f02ee0b2c3e388c481070194040808302b2048c0098483145a1eea091c01306f20df43e4841913b1020e02c806480cf0f84041402f80ca020401783e103fa019c088c01d0689019e0048a3304ce20cc02c8159053a0f7c1ee86c5022211cc1b984bb058626243e240598026027a017c065010208140098335005e004c1b480590bfa05e409088c50ac9016600980b300120da41338a3310660164033822d02461f2c32081df0f71019e009815900cd08b60908419119208443e94205810601920fec013066900be0418013005e0cd2091c0130b420da42d94083802e0ac2040c065053a004c1024065804a) (ReplayFast.packedGroup 6 0x4c17c832d05ea289c18740bf83aa012c05f80b500ae011440e81bb03720774009832d05ea0c3c1f283ac817f02d401f81c5016f20d440d827a816b015c4c381eb0546038450782290551015e10d881e808f011c0098056808f011c00981fd0179011e03a8046813b004c05f406d80da01f2046c79d0f3608143cf407f83120664131407b802618dc145863880ab12bc17d8872802b01140188015039500f613584ab0642128c05a807e801f003c12f805506ea204c53481d703d2070c01e888d045e249413183d312ee05a40d98a1105ea25141e1403d801e001402a8a6903920a74061807b03ae070c105802d102607a412f8013013a02a4046803d016e00642c740b7808a004c00c87230c4e1cec0b286b4811b0ddc0f9881306ea04cc080808d04c605340db838b05ee24da03dc29d005a072453480b700d50156007802d03360154142802d00aa0114015819080d70114009875b00561cba02ac045001e066c009830900aa0294032802b00f6028a032c045002601ba02ac02500aa0114007819b0fc90156002800f033600ac06180650d8a015445787f280ab00ac0cd802d04d601140358949002601542bf816705160ac2035c02b0106187437881650afd0056016801480cb00b400f818b002b22940358010801f020407b802b002a03a405480d90056003a00ac02b002629a40ea80650cda0054296406583aa034202dc01300b6019400388a481ef03dc022801300de009407ec0450fc903ee0168045032103de074829d010201140ea866914d20a82074c37f009606744cc8915010209ac419802d000a079c1dc89ff00210346534805a816f0064295406580ca0a1c5204087804619a2041c02b115e094c2c940818026296413d8343147901f602280130612028c391872f00f722bc2c74077808a004c015806f81fa1d9a036c045004a085c01186690cd622bc2b6404580060094022802d00de004c0d18013010e01b40098081000601dc0e381c100f60794090817100e201f4041838080ef004c0368003053a020415580770d8a021c09080f90896113423880b70f0a01c42d640b787b61e0c3d48170810f1eb41ed87aa80fb02041558013000601b4002829d00ee1b14087838300fa02dc52a83db067627143d740778006004c135823d132a28ac467808700ee0e02043c06d00de000c04080130d161a2434381210a3215c2022c02d000601b404082ab053a004c02286c5010e001412f807d016e0f6c19d801d031605543d789c502e102de0408013000601b4002807d0f0a00740b8818b00e2031c0aa842b136a1ec2043c06f0405011603780130346000c00b8013000a0114084406f8042000a036c003053a004c03680bc808b08740228981107201dc0e981e9129602dc043806e8103000c012801300ae0014001809b0dfa020204dc0e900ea03dc05d80e904d22334001810f053a00b41c1811b01f6000c08780d101d20e5c16781250606026c07f8186824b0b3c48888f9105e0bec125411b8022118207fc0e902c6000c0878829034903ee001810f01a203a4024839712ca0874463816304a2252a074c0e902de03a407bc013017702ec1a740e980da0b9c01c806d00060a740d780e901ee03ec25a81f90666082c07f83db0b5600b406387fb02921e0a07fc5ad018e1fec144843b1466108c4da878481f70adc3d840f781ee01b4533832a81ef01b453386cc81d301b407480bb0bed03a61ef806d0176062c2f940bb803a000a040c01d031501f6009807d00da18fa03ec01307b618f4036c025000500e6001802506520512001c03903e6000400180391256289444f8263031e086447b80ff029d00e601c8002807b14ac26e850b03da13d2001c08100da02a4001800f802602ea001c01900fa000c08d8041123e0a14001c005001e000c1ca8142801f09ac00f8a4100061b1c0ab803d01d20b5c07d80f70a62258c011800e81ef000c00f8a410d8e055c0cb8041007a030c14c80f70b2103ee01e80c3003e29040208003032e1b1c0ab82970fe603de47d888881d300f4061801901d214c414b899109b903a6011826b003e290400186c702ae00f40618963001e0a5c4c887f281230f6c054400f81861644314866f058e01c421587e700d614ba005c0a9005a04b2001c00b0006087441c8045003e290446180771019002e1ea8003801e000c5348512800709ac001826b007a030c00f8019148202a40058963057e078427a400f802600f4126852f012202a40168733007a030c2ca80710856003a048c013049a00f429780c3015228c42358423001f001401182fd003e29041ed896d007a030c12f8155051e1d42001c01f0032290402089630006003c295403d81d203dc0098141007a093425a839707ea07e402480fb024a04d4199820b0152247c17e809107b6165c39a8751018e1fec0a4c7f5136900f601e8134828329a409ac12501ee03ec230802d002207e410a8160824b001407bc0f701d201b207dc0f701d201b400980e9015201d4520801f017503a6074803881ef020418480e90019035e2c782cb0e7502a6054802f14d21bda038c2c708e611a40bd402f824a1cdc02c80130e8201c401785988153016400982ef0e8101c606b85990282049439b8071058602a43a9838f057a007c1728a4081af0504021807c818b0b2416682770579)) (q (ReplayFast.packedGroup 6 0xa0414189b70742122c11f8331067e03741da847e804f0574013844f003e123c52583a0804f009c4c2403382ba0b2c01d889900660e8424b841b080100ee2148455080100ce209834d01de0b2c0d58033121a09bc14a83ff136e114420d84990046007c140828300d207d4216841f07fa0fec222835707760d540be80dc806711943f184008037057416582731392119421287e30912226402789b7124e06ac1ff89570972107c00f801900d1001600d8005006605741658019007609cc4e48465084a122444c804f124e06ac02d403b800a011c01980190596057400d8309062a0c441878333064a00ec46a888704de211c0d48465084a122444c892700b7007c034842f12ad00ee00c82cb02ba0a5414b803b092e129c49383a1073e0d2c02d8427085210dc21e8455130a26dc0d4820f041a0f1420280c7096212dc25980ad01da007c0118445083a10e406f806d07e6025c078807280db07c4042807280b71f9c064804e80770574215841b11321f9c0278985034e032c18d801f04aa11ea019c03b0066006c00080230d45014e01186908067011c00d80a70002011428d81eb045207143eb8077043e060c14b83f90276213450c89d50c9600cc06384c907e2132a023c01b058a001400d80010076011c3ed804d808a297c0f5824906fe273401840478036008c354403b8036001401580a8800b009400d80450152001403d8778800b006c0228025015200043bf89af08ca109400280230c6a19fc06381c9136a016a00dc0250046011401d87170076006c16387a908d6118c428804507b623d428d872a8077006c16387a908d6118c428802308de10f406988af00a6015400086170cc626c4455401b804a011c01d801b07b6013202dc12b03361b9a026c0450e561db428d81eb130e1ddc0e382971076204c03a4047808e00ee00d802b007601341ed848300021c640e48750809b00ec108843f08ce016c14b8271062a013202dc03b0056006c02ac3db00a9015e000874c809b0c4419987fb0099015600087510a361f52026c00107b60014324403b84220c240ae82cb136e1154227841b0852119c24780f3009a013c3f389af121a09bc139839f07420d3414a831503560c3c188831b064a0ccc23d847908ea10841d8848714960f2c16f80db081a0d5200dc03b003601140128086808f0004022877c803708440158309008e057416589b708aa113c2148467091e22643f3804f121a09cc13783a1069a0cbc18d847b000a108430a801b1495011e0158001007f008c338403b8046001407582bb008a09ec1998717018e051c057807502ae04a45084001808e01c40028001053607f4095807f007e1b1402b803b115e015410882c1038e261c011819480ab0014000829b008e07f4095807100ae00ec457807f007e006402a855080770014000829b008e07f4095807f007e1b1401d807100da006402d805509c901b603f823680b7084451882d907b60cec23587ff088e008c0bb80cf0ae5015e0028001008e07f401f802d00aa015c4d5403f800a00fc0004055800a000403f8045045a02c4040403b80b6015400280010536023c002800106da00ea02dc005000207f414d8047025601c402d88af03b1016e0028001053600b40864055800a00040fe829b008e015c00c80230a09000603f800f00e200ac00080ab018602a402a88af0e950156038802b0015000602d807f008e07cc4098a11000201b41718045001e044c02a883512d628f2036c1d700b6284441884cc80b7011c022806d03e6204c0b58103048605a410f825f00b501b6038802b00fe030c016806d00fe003c038802b02ae02a40238045012606b4050805505c5028605580c30d8a1d2c0ef82a70c59024e049816d04560612049c257149d01fe1c78047059e24b4171407784b2097410f895e807700ec0504075832604aa038c07101260244023801f031601d4023801f031601dc03f80b5016101fe023802300fe024a058c045049207ac52f89870452126c0b683af07ca2372049c047008a024c07d80b10f021ddc14b801f0046062c33e80b50b3a1b040b380750ed902c602280710e55024e038804501261cac0498047008a146c08a409387b601c40238045015201ee28d80230cfd01de03880450fca07f409b805700ee01ec03fc045150901ee011804680ef011403b853880af012c151805680ef00640234071804a011a031c04500dd011e03b804680af012c0228013130e07ac049825f03a6071412380b0808f027402382ab007e015c0fe86c5026e00b402382ab007e07f402581c1038601140f3821f045608bc4c389c30416004c1b6800f14b222341f481af062a0dec031811902ee01c43b3859b0c6607b43ad40718026011c155814b08aa05c403d80c103be1e12031c113070e0eb418082f500c5015e0e981c7013a00fc02382ab008a004c01681fd001e1b140d78057023e03e4226817100e21e143ad82110171015e05b8045045a073403f81fd06da004c02b8a0514320d7c52c826307ca0f5c1d440b7808a08b40e6807f03fa004c40e89d302da015c5028a19036e296407383e5074e018c159827a80af012c08c895100fd00fe02b803f04c2078c511403f94e6075402580b5007e015c131807f017e02dc0e140bf83aa012c05a80bf02320d641af80d103ba06d40de8a3e81a3) (ReplayFast.packedGroup 6 0xbcc0208267095600e414e802f00620b1c51683db119a1f443e6815f1162071c24a892305a626040d040338846118c4ba89b48063000404f402f8002000c012800b003e010413384ab0072009c011829d06be08f4362882d05a624040f6402d800202ea013c00100461eec1688023803e000c003804913ea006a00fc3610009006e176809a8033004c00ac0170005004e000864480230004017800f87be277a005c2e100022682003c2750002048a002c2d5000300140128000800b0194015800180220004520801f0026004439f80110121000600080250026018c01580018016006400380010022003c3788593008a1c9c00580c30152257402183410666001435b8147018a18aa007c02d00220a1400d802302ba001c008800b008a004c18482cb002a01f405180a50906010c0978429001e1f9c04486268047006c00880070016000402280130b1a163c2bf808302b6030c498804305e20b0c18089cd10de008c18a856d061e022c02f401b80220114009801b0e45003e00880130aee1acc00a86b4800f002c013800708ee003a002c0110002004c39d85930e62001435b40278016004401380c31262257418082ff06820bc40218393001601140308077033e06341048263077a073c114835906ee070c4a28139020d009e00580198556003a008c00b0022062c15a800e80230114028822c8017002c00881c50382047401380110382006400080a901fa0f6c0eb812b139a1d42008c001005a0114008802b003206442c4801514f900460008019002200c401f80310066002c1c28054806300c4019c011015100c6008802d07b6006439a80150b2d009e01280188037000402287270e4200542c5401180160004022801b009600b411a81370062004200cc027001625f400c40278032006c02580270063002c098851b026e0a92013c0190016006c0258001008a00b411a813700230e6400884768037226c0054019808a004c037802b0139002e016801b00160114116400b8016004c00c817f0f6500660058013004e1e14013801b0032002c0008013008a00c4019803502a21eb43d88077040a057416583f9062a248c24b89c707ce113420d89cb017900d600580130f4500ce000801305160b1c24a87ad051a1ec2018c0130b59009e009801b0032002c0138031016a00cc18a8a588067006400583db0002004c3d587830f5e08142d540318032002c009803106660c4418a8095001600040098339067602342d240318002004c19c821107b61ebc2d588530f41009e0098151012a0f6c00080130f561ebc00983c90656009c0ae8170804f21240b8844f0596263a00dc0190056002c0008013008a01ac39c873d0e760f242c780d702ba08141d08315092a125c188828b08360294054884906821ad200cc045002601bc005c02d0016006c01380310066006429f403387b600ca013c00b0066009c00d812b0002042c4e683db03d6008c34140338016009c00d8035025600cc0008791004601343424033935600040f58987038a071c10589a9006500d600580310392006c4d54033803214f2018ca250002011400381271086092404c81050069002e00d800b0056009e07d801b804e006c0198019004600dc018859e806f00cc01587f2806301340f580311026136a019c0450b3a01141ae403183d62732013c01b000216ea00dc001008a001400a801b004e012c09580310d8a02d401987bf115e1dd2019c01504da000402280330ef61d740fb876a8067005400088af00a500c6000801302a200c436f4027802a001400080270dbe0004018c3db0db9009e0ea801b804a0054000875300ae00561658015062a09cc232845300360014022802705560abc16d805d0666003c2f480230cf607bc35f4027804a006c02287e5002a006c00280230032007c0c5802704f609ac03c8a5f0d9e010c4fc4027808a0c340138859048a07ac4c38a7914161434114849b07ca2582013c0450cf20d0432740158036001400a8311066600dc0194015802a100c14b82990526006c165804500760e8c0ab815f0482009c15580310a6e1bec14e884f0e4900c600080450062003c1cc4031808a09ac01840278596100c01d839d078e0e8c0af815706220014022826b004e00f4018c363046a0ddc018829d01ca14a201ec005004e00044bb835f07120f8c0e1403b86220ccc002849508e20abc0198310802b006c00a8471000a0c4419982af0067011401986c107b61b0a019c0450682081a00ac045089600541d98033038e22c409f803080670fac1f7401580360a5c02288f506220114002829305320a5c0198341061e112c009836707de071c19688b10a76011401e8015053a24bc00787288067143435e86bf01aa038c0334027808a1da41a086bc80370b2c002815d0036009c0278429092a249c1a58455130a26dc11f8225040225e2013c01b062a0b2c002830901de0d340138327049e249c2488495092e126421484670836226413789b7034e0a54111823f0046007c012806905020a0c216841f088a116422d80dd03020c44199803304260eda019c417076a12041ab4027869a05741658033019a255c18c84b90032107c013826f108e119400f842514962262013c95709720ec420f84b108fa1114165801902ba0a5c113802706a62264214842308aa1254235801f0046))) (q (q (ReplayFast.packedGroup 3 0x7400082e8800f004c003800280170cd400980190002000c012800b053a00b417981170002000c012800b003e008c013802d0082099c255803900420a74017831700620ccc19b86c5043a20dc4ee403180021fb404f402f8002000c012800b003e008c013802d0082099c255803900420a74017844b0852027c4ee825f145a055411e83710fd21b12017c00100060094005801f0046009c01682f30082099c255803900420a7401786990b6e1f4c018823d06f21b143e580c7024208cc2be82dd0f9d00c600082c704ce28b424a88cd06e2057c458892300661f242358492805f000400180250016007c0118027005a) (ReplayFast.packedGroup 2 0xc1338009086a0f7c08840058026001c00180b300360a7400a86c5047a07ec001801700090056009800704ca000400c8041123e000c0598039053a00a40538349021e007409e801f002a155c2a9855b09c209f419d80c70a3213142aa83911365007e000854c803b010448f800302e6000420540198006)) (q (ReplayFast.packedGroup 1 0x7f40eb812914220fe411c40078002001414e80590002001414e800e800b000c0008279001a2152001c02b0002002c0038013000a00241f080028013) (ReplayFast.packedGroup 0 0xc00080110009000600380010019001e07a8005800a001c1ba8a251136)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15957 : (runProg 6 (evenMask 217) (s15957,get4 s15957 0) p15957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h89 h104 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s15957 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1450 96),(R u57 Z3118 57),(R Z7156 u123 123)⟩,⟨(R Z508 u73 73),(R u3 Z1772 3),Z3755,Z7357⟩,⟨Z923,(R u112 (R u104 Z2071 104) 112),Z6770,(R Z7530 u125 125)⟩,⟨Z1173,(R u113 Z2617 113),(R Z6949 u70 70),(R (R Z7687 u123 123) u125 125)⟩⟩,⟨⟨(R u3 (R u1 Z102 1) 3),(R u32 Z1520 32),Z3339,(R Z7213 u123 123)⟩,⟨(R (R Z614 u80 80) u108 108),(R u104 Z1850 104),Z3829,(R Z7390 u123 123)⟩,⟨Z993,(R u122 Z2172 122),Z6800,Z7568⟩,⟨Z1196,(R (R Z2757 u50 50) u53 53),(R Z6994 u70 70),(R Z7774 u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1582 32),Z3449,Z7272⟩,⟨(R Z669 u73 73),Z1923,Z4961,(R Z7432 u123 123)⟩,⟨Z1040,Z2339,(R Z6847 u125 125),(R Z7604 u125 125)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z2836,(R (R Z7033 u70 70) u125 125),(R Z7813 u123 123)⟩⟩,⟨⟨(R Z349 u67 67),(R u96 Z1652 96),Z3616,Z7314⟩,⟨Z761,(R u104 Z2004 104),(R Z6724 u70 70),(R Z7484 u123 123)⟩,⟨Z1122,(R u113 Z2513 113),(R Z6873 u125 125),(R Z7651 u125 125)⟩,⟨(R u122 Z1353 122),(R u122 Z2984 122),(R Z7094 u125 125),(R u122 Z1353 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1458 96),(R (R (R Z3208 u110 110) u125 125) u128 128),(R Z7162 u125 125)⟩,⟨Z548,Z1808,Z3759,Z7365⟩,⟨(R Z932 u81 81),Z2083,(R Z6778 u125 125),(R Z7538 u125 125)⟩,⟨Z1180,Z2675,(R (R Z6958 u70 70) u125 125),(R Z7752 u123 123)⟩⟩,⟨⟨Z179,(R u96 Z1546 96),Z3378,Z7221⟩,⟨Z628,(R u104 Z1863 104),Z3860,(R (R Z7397 u123 123) u125 125)⟩,⟨Z1019,(R (R (R Z2236 u108 108) u111 111) u123 123),Z6806,Z7574⟩,⟨(R u32 Z1210 32),Z2782,(R Z7005 u70 70),Z7782⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1602 96),Z3491,(R Z7285 u123 123)⟩,⟨Z679,Z1934,Z5128,Z7454⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z2347 u111 111) u125 125),(R Z6854 u123 123),(R Z7617 u125 125)⟩,⟨(R u89 Z1335 89),Z2841,Z7054,(R Z7821 u123 123)⟩⟩,⟨⟨(R Z378 u40 40),(R u113 (R u65 Z1704 65) 113),Z3641,Z7320⟩,⟨(R (R Z774 u80 80) u111 111),(R u104 Z2010 104),Z6734,Z7491⟩,⟨Z1134,(R u113 Z2551 113),(R (R Z6900 u70 70) u125 125),Z7661⟩,⟨(R u89 Z1398 89),(R u122 (R Z2994 u121 121) 122),Z7114,(R u89 Z1398 89)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z1486,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z7169 u125 125)⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1817 u67 67),Z3811,Z7372⟩,⟨(R u3 Z942 3),(R (R Z2134 u73 73) u121 121),(R Z6791 u123 123),Z7548⟩,⟨Z1186,(R u113 Z2714 113),(R Z6965 u70 70),(R Z7762 u125 125)⟩⟩,⟨⟨Z184,(R u96 Z1556 96),Z3395,(R Z7226 u125 125)⟩,⟨(R (R Z644 u5 5) u9 9),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3873,(R Z7410 u125 125)⟩,⟨Z1025,(R u48 Z2261 48),Z6812,Z7592⟩,⟨(R u96 Z1236 96),Z2786,(R (R Z7015 u70 70) u125 125),(R Z7790 u125 125)⟩⟩,⟨⟨Z300,(R u96 Z1606 96),Z3519,Z7297⟩,⟨(R (R Z718 u70 70) u80 80),Z1956,Z5218,(R Z7467 u125 125)⟩,⟨(R Z1091 u81 81),(R u48 Z2403 48),(R Z6862 u125 125),(R Z7625 u123 123)⟩,⟨(R u89 Z1339 89),Z2873,(R Z7067 u125 125),(R Z7828 u123 123)⟩⟩,⟨⟨Z478,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3668,Z7327⟩,⟨(R u48 (R u32 Z796 32) 48),Z2019,(R Z6746 u123 123),Z7496⟩,⟨(R Z1145 u70 70),(R u113 Z2555 113),(R Z6923 u70 70),(R Z7671 u123 123)⟩,⟨(R u32 Z1414 32),(R u57 Z3003 57),(R Z7136 u125 125),(R u32 Z1414 32)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R u89 Z1503 89),Z3322,(R Z7186 u123 123)⟩,⟨Z593,Z1822,Z3820,(R Z7382 u125 125)⟩,⟨(R (R Z985 u67 67) u81 81),Z2151,Z6796,(R Z7559 u123 123)⟩,⟨Z1191,(R Z2731 u125 125),(R (R Z6970 u70 70) u125 125),Z7769⟩⟩,⟨⟨(R Z190 u67 67),(R u96 Z1560 96),Z3434,Z7257⟩,⟨Z660,Z1912,Z3877,(R Z7421 u123 123)⟩,⟨Z1034,Z2314,(R Z6827 u123 123),Z7599⟩,⟨(R u96 Z1244 96),(R (R Z2810 u51 51) u53 53),(R Z7022 u70 70),Z7797⟩⟩,⟨⟨Z330,(R u96 Z1644 96),Z3536,Z7307⟩,⟨Z724,Z1989,(R Z6447 u125 125),(R Z7477 u123 123)⟩,⟨Z1101,(R u113 Z2506 113),(R Z6867 u123 123),(R (R Z7632 u123 123) u125 125)⟩,⟨(R u122 (R u89 Z1343 89) 122),(R Z2888 u128 128),Z7086,(R (R Z7842 u123 123) u125 125)⟩⟩,⟨⟨Z503,Z1761,Z3712,Z7335⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 (R u104 Z2064 104) 112),(R Z6763 u125 125),Z7505⟩,⟨Z1160,(R u113 Z2604 113),(R Z6937 u70 70),(R Z7677 u125 125)⟩,⟨(R u96 Z1440 96),(R (R (R Z3103 u108 108) u123 123) u128 128),(R Z7150 u123 123),(R u96 Z1440 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R u96 Z1451 96),Z3158,(R Z7157 u125 125)⟩,⟨(R Z510 u73 73),(R u3 Z1774 3),Z3756,(R Z7360 u123 123)⟩,⟨Z926,(R u112 (R u104 Z2073 104) 112),Z6772,Z7532⟩,⟨Z1175,(R Z2626 u123 123),(R Z6952 u70 70),(R Z7739 u123 123)⟩⟩,⟨⟨(R u3 (R u1 Z103 1) 3),(R u32 Z1522 32),Z3372,Z7215⟩,⟨(R (R Z616 u80 80) u108 108),(R u104 Z1851 104),Z3831,(R Z7391 u125 125)⟩,⟨Z1005,(R u122 Z2182 122),Z6802,Z7569⟩,⟨Z1198,(R (R Z2759 u50 50) u53 53),(R (R Z7000 u70 70) u125 125),(R Z7775 u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1599 96),Z3456,(R Z7276 u123 123)⟩,⟨(R Z670 u73 73),Z1924,Z5079,(R Z7433 u125 125)⟩,⟨Z1041,(R (R Z2343 u110 110) u111 111),Z6848,(R Z7610 u123 123)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z2837,(R (R (R Z7036 u70 70) u123 123) u125 125),(R Z7814 u125 125)⟩⟩,⟨⟨(R Z351 u67 67),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3632,Z7315⟩,⟨Z767,(R u104 Z2006 104),(R (R Z6729 u70 70) u123 123),(R Z7485 u125 125)⟩,⟨Z1125,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z6883 u123 123) u125 125),Z7652⟩,⟨(R u89 Z1388 89),(R u122 Z2985 122),(R Z7105 u123 123),(R u89 Z1388 89)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1466,Z3222,(R Z7165 u123 123)⟩,⟨Z557,(R Z1813 u67 67),Z3761,Z7366⟩,⟨(R Z933 u81 81),(R u57 Z2089 57),Z6780,Z7539⟩,⟨Z1181,Z2677,(R Z6959 u70 70),(R Z7753 u125 125)⟩⟩,⟨⟨Z180,(R u96 Z1547 96),Z3380,Z7222⟩,⟨(R (R Z639 u5 5) u9 9),Z1871,Z3861,Z7403⟩,⟨Z1021,(R (R (R Z2238 u108 108) u111 111) u123 123),Z6808,(R Z7576 u123 123)⟩,⟨(R u32 Z1221 32),Z2783,(R (R Z7007 u70 70) u123 123),(R Z7785 u123 123)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),(R u96 Z1603 96),Z3495,(R Z7286 u125 125)⟩,⟨Z680,Z1943,Z5154,(R Z7459 u123 123)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u48 Z2360 48),(R Z6855 u125 125),Z7618⟩,⟨(R u89 Z1336 89),(R Z2865 u40 40),Z7055,(R Z7822 u125 125)⟩⟩,⟨⟨(R u104 Z386 104),(R u113 (R u65 Z1705 65) 113),Z3661,Z7322⟩,⟨(R (R Z775 u80 80) u111 111),(R u104 Z2013 104),Z6735,Z7492⟩,⟨Z1139,(R u113 Z2552 113),(R Z6918 u70 70),Z7662⟩,⟨(R u89 Z1400 89),(R u122 (R Z2995 u121 121) 122),(R Z7116 u123 123),(R u89 Z1400 89)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z1489 u25 25),(R u48 (R u32 Z3280 32) 48),(R (R Z7172 u123 123) u125 125)⟩,⟨(R (R Z564 u67 67) u73 73),Z1818,Z3813,(R Z7375 u123 123)⟩,⟨Z967,(R (R Z2135 u73 73) u121 121),(R Z6792 u125 125),(R Z7550 u123 123)⟩,⟨Z1188,(R u113 Z2719 113),(R Z6966 u70 70),(R Z7764 u123 123)⟩⟩,⟨⟨Z187,(R u96 Z1557 96),Z3397,Z7229⟩,⟨Z652,Z1899,Z3874,Z7413⟩,⟨Z1028,Z2295,(R Z6816 u123 123),Z7593⟩,⟨(R u96 Z1238 96),Z2787,(R Z7016 u70 70),(R Z7792 u123 123)⟩⟩,⟨⟨(R u3 Z305 3),(R u96 Z1607 96),Z3521,Z7298⟩,⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R u104 Z1962 104),Z5234,(R Z7472 u123 123)⟩,⟨(R Z1093 u81 81),(R u48 Z2411 48),Z6863,(R Z7626 u125 125)⟩,⟨(R u122 (R u89 Z1340 89) 122),(R u104 Z2876 104),(R Z7080 u123 123),(R Z7829 u125 125)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R (R Z1737 u2 2) u33 33) u50 50),Z3670,(R Z7330 u123 123)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2022,(R Z6747 u125 125),Z7497⟩,⟨(R Z1146 u70 70),(R u122 (R u113 Z2556 113) 122),(R (R Z6930 u70 70) u123 123),(R Z7672 u125 125)⟩,⟨(R u32 Z1419 32),(R Z3024 u51 51),Z7138,(R u32 Z1419 32)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R u89 Z1504 89),Z3328,(R Z7187 u125 125)⟩,⟨Z599,(R u104 Z1845 104),Z3823,Z7383⟩,⟨(R (R Z986 u67 67) u81 81),(R Z2159 u58 58),Z6797,(R Z7562 u123 123)⟩,⟨Z1192,Z2734,(R Z6973 u70 70),Z7770⟩⟩,⟨⟨(R Z191 u67 67),(R u96 Z1561 96),Z3441,Z7258⟩,⟨(R Z665 u73 73),Z1919,Z3878,(R Z7422 u125 125)⟩,⟨Z1036,Z2315,(R Z6828 u125 125),Z7600⟩,⟨(R u96 Z1245 96),(R (R Z2813 u51 51) u53 53),(R (R Z7029 u70 70) u123 123),(R Z7801 u123 123)⟩⟩,⟨⟨Z342,(R u96 Z1645 96),Z3589,Z7310⟩,⟨Z739,Z1990,(R Z6717 u70 70),(R Z7478 u125 125)⟩,⟨Z1102,(R u113 Z2507 113),(R Z6868 u125 125),Z7643⟩,⟨(R u122 Z1348 122),(R u57 (R u49 Z2904 49) 57),Z7088,(R (R Z7848 u123 123) u125 125)⟩⟩,⟨⟨Z504,Z1762,Z3715,Z7339⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 (R u104 Z2065 104) 112),Z6765,Z7506⟩,⟨Z1161,(R u113 Z2605 113),(R (R Z6944 u70 70) u123 123),Z7678⟩,⟨(R u96 Z1444 96),(R u57 Z3106 57),(R Z7151 u125 125),(R u96 Z1444 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u96 Z1452 96),(R Z3181 u58 58),Z7158⟩,⟨Z518,Z1796,Z3757,(R Z7361 u125 125)⟩,⟨(R Z930 u81 81),(R u112 (R u104 Z2074 104) 112),Z6775,Z7535⟩,⟨Z1177,Z2628,(R Z6954 u70 70),(R Z7740 u125 125)⟩⟩,⟨⟨(R u3 (R u1 Z104 1) 3),(R u32 Z1523 32),Z3375,Z7217⟩,⟨(R (R Z617 u80 80) u108 108),Z1854,Z3854,(R Z7393 u123 123)⟩,⟨Z1016,Z2189,(R Z6804 u123 123),Z7572⟩,⟨Z1199,Z2768,(R Z7001 u70 70),(R Z7780 u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1600 96),Z3460,(R Z7277 u125 125)⟩,⟨Z671,Z1930,Z5083,(R Z7451 u123 123)⟩,⟨Z1042,(R (R (R Z2344 u110 110) u111 111) u125 125),Z6849,(R Z7611 u125 125)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z2838,(R Z7051 u123 123),(R (R Z7817 u123 123) u125 125)⟩⟩,⟨⟨(R Z352 u67 67),(R u113 (R u65 Z1695 65) 113),Z3635,(R Z7318 u123 123)⟩,⟨(R (R Z772 u80 80) u111 111),(R u104 Z2007 104),(R (R Z6730 u70 70) u125 125),(R (R Z7488 u123 123) u125 125)⟩,⟨Z1126,(R u113 Z2549 113),(R Z6894 u70 70),(R Z7658 u123 123)⟩,⟨(R u89 Z1389 89),(R u122 Z2991 122),(R Z7106 u125 125),(R u89 Z1389 89)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1474,Z3225,(R Z7166 u125 125)⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1814 u67 67),Z3763,(R Z7368 u123 123)⟩,⟨(R Z934 u81 81),Z2110,Z6781,(R Z7544 u123 123)⟩,⟨Z1184,(R u113 Z2708 113),(R Z6961 u70 70),Z7754⟩⟩,⟨⟨Z181,(R u96 Z1548 96),Z3392,Z7223⟩,⟨(R (R Z640 u5 5) u9 9),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3866,Z7404⟩,⟨Z1022,(R (R (R Z2240 u108 108) u111 111) u123 123),Z6809,(R Z7577 u125 125)⟩,⟨(R u96 Z1229 96),Z2784,(R (R Z7008 u70 70) u125 125),(R Z7786 u125 125)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u96 Z1604 96),Z3496,(R (R Z7292 u123 123) u125 125)⟩,⟨Z694,(R u104 Z1951 104),Z5161,(R Z7460 u125 125)⟩,⟨Z1070,(R u48 Z2361 48),Z6856,(R Z7621 u123 123)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z2867,Z7059,(R Z7825 u123 123)⟩⟩,⟨⟨(R u104 Z389 104),Z1712,Z3665,Z7323⟩,⟨(R u48 (R u32 Z787 32) 48),Z2015,Z6736,Z7494⟩,⟨(R Z1142 u70 70),(R u122 (R u113 Z2553 113) 122),(R Z6919 u70 70),(R Z7665 u123 123)⟩,⟨Z1403,(R u122 (R Z2996 u121 121) 122),(R Z7117 u125 125),Z1403⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R u89 Z1497 89),(R u48 (R u32 Z3283 32) 48),Z7175⟩,⟨Z567,Z1820,Z3816,(R Z7376 u125 125)⟩,⟨Z971,Z2136,Z6793,(R Z7551 u125 125)⟩,⟨Z1189,(R u113 Z2720 113),(R Z6967 u70 70),(R Z7765 u125 125)⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1558 96),Z3399,(R Z7237 u125 125)⟩,⟨Z653,Z1900,Z3875,Z7414⟩,⟨Z1030,Z2312,(R Z6817 u125 125),(R Z7595 u123 123)⟩,⟨(R u96 Z1241 96),Z2796,(R (R Z7020 u70 70) u123 123),(R Z7793 u125 125)⟩⟩,⟨⟨(R u3 Z306 3),(R u32 Z1642 32),Z3524,(R Z7305 u123 123)⟩,⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R (R Z1975 u70 70) u110 110),Z5267,(R Z7473 u125 125)⟩,⟨(R Z1094 u81 81),Z2427,Z6864,(R Z7628 u123 123)⟩,⟨(R u89 Z1341 89),(R u104 Z2878 104),(R Z7081 u125 125),(R Z7835 u123 123)⟩⟩,⟨⟨Z500,Z1759,Z3708,(R Z7331 u125 125)⟩,⟨Z883,(R u112 (R u104 Z2058 104) 112),Z6751,(R Z7499 u123 123)⟩,⟨(R Z1147 u70 70),(R u122 (R u113 Z2557 113) 122),(R (R Z6931 u70 70) u125 125),Z7673⟩,⟨(R u32 Z1426 32),(R Z3078 u58 58),(R Z7143 u123 123),(R u32 Z1426 32)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u89 Z1509 89),Z3333,Z7202⟩,⟨Z605,Z1847,Z3824,(R Z7386 u123 123)⟩,⟨(R (R Z988 u67 67) u81 81),(R u122 Z2170 122),Z6798,(R Z7563 u125 125)⟩,⟨Z1193,(R (R Z2755 u50 50) u53 53),(R (R Z6980 u70 70) u123 123),Z7771⟩⟩,⟨⟨(R Z192 u67 67),(R u32 Z1573 32),Z3446,(R Z7263 u123 123)⟩,⟨(R Z666 u73 73),Z1920,Z3881,Z7428⟩,⟨Z1038,Z2318,Z6843,Z7601⟩,⟨(R u96 Z1247 96),Z2834,(R (R Z7030 u70 70) u125 125),(R Z7802 u125 125)⟩⟩,⟨⟨(R Z347 u67 67),(R u96 Z1648 96),Z3613,Z7311⟩,⟨Z745,Z1993,(R Z6718 u70 70),(R Z7481 u123 123)⟩,⟨Z1105,(R u113 Z2509 113),Z6869,Z7647⟩,⟨Z1350,(R u57 (R u49 Z2907 49) 57),Z7089,(R (R Z7851 u123 123) u125 125)⟩⟩,⟨⟨(R Z506 u73 73),Z1763,Z3733,(R Z7341 u123 123)⟩,⟨Z920,(R u112 (R u104 Z2067 104) 112),Z6766,(R Z7510 u123 123)⟩,⟨Z1163,(R u113 Z2613 113),(R (R Z6945 u70 70) u125 125),(R Z7680 u123 123)⟩,⟨(R u96 Z1445 96),(R u57 Z3111 57),Z7152,(R u96 Z1445 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u96 Z1456 96),(R u122 Z3202 122),(R Z7161 u123 123)⟩,⟨Z544,Z1799,Z3758,Z7364⟩,⟨(R Z931 u81 81),(R u112 (R u104 Z2076 104) 112),(R Z6777 u123 123),(R Z7537 u123 123)⟩,⟨Z1178,Z2672,(R (R Z6957 u70 70) u123 123),(R Z7747 u125 125)⟩⟩,⟨⟨(R u3 Z148 3),(R u32 Z1535 32),Z3376,Z7218⟩,⟨Z618,(R u104 Z1856 104),Z3857,(R Z7394 u125 125)⟩,⟨Z1018,Z2230,(R Z6805 u125 125),Z7573⟩,⟨(R u32 Z1209 32),Z2781,(R Z7002 u70 70),(R Z7781 u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1601 96),Z3488,Z7278⟩,⟨Z676,Z1931,Z5093,(R Z7452 u125 125)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z2345 u110 110) u111 111) u125 125),Z6851,(R Z7616 u123 123)⟩,⟨Z1307,Z2840,(R Z7052 u125 125),Z7818⟩⟩,⟨⟨Z353,(R u113 (R u65 Z1701 65) 113),Z3639,(R Z7319 u125 125)⟩,⟨(R (R Z773 u80 80) u111 111),(R u104 Z2009 104),Z6732,Z7489⟩,⟨Z1128,(R u122 (R u113 Z2550 113) 122),(R (R Z6899 u70 70) u123 123),(R Z7659 u125 125)⟩,⟨(R u89 Z1397 89),(R u122 (R Z2993 u121 121) 122),Z7109,(R u89 Z1397 89)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1480,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z7168 u123 123)⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1815 u67 67),Z3810,(R Z7369 u125 125)⟩,⟨Z936,(R (R Z2133 u73 73) u121 121),Z6783,(R Z7545 u125 125)⟩,⟨Z1185,(R u113 Z2713 113),(R Z6962 u70 70),(R Z7761 u123 123)⟩⟩,⟨⟨Z182,(R u96 Z1549 96),Z3393,(R Z7225 u123 123)⟩,⟨(R (R Z643 u5 5) u9 9),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3868,(R Z7409 u123 123)⟩,⟨Z1023,(R u48 Z2253 48),Z6811,Z7588⟩,⟨(R u96 Z1232 96),Z2785,(R (R Z7014 u70 70) u123 123),(R Z7789 u123 123)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u96 Z1605 96),Z3517,Z7295⟩,⟨Z703,(R u104 Z1953 104),Z5186,(R Z7466 u123 123)⟩,⟨(R Z1089 u81 81),(R u48 Z2364 48),(R Z6861 u123 123),(R Z7622 u125 125)⟩,⟨(R u89 Z1338 89),Z2870,(R Z7066 u123 123),(R Z7826 u125 125)⟩⟩,⟨⟨(R u104 Z398 104),(R (R (R Z1735 u2 2) u33 33) u50 50),Z3666,Z7326⟩,⟨(R u48 (R u32 Z793 32) 48),Z2016,Z6739,Z7495⟩,⟨(R Z1144 u70 70),(R u113 Z2554 113),(R Z6922 u70 70),(R Z7666 u125 125)⟩,⟨(R Z1411 u123 123),(R u122 (R Z2997 u121 121) 122),(R Z7135 u123 123),(R Z1411 u123 123)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u89 Z1498 89),(R u48 (R u32 Z3284 32) 48),Z7183⟩,⟨Z590,Z1821,Z3817,(R Z7381 u123 123)⟩,⟨(R (R Z983 u67 67) u81 81),Z2145,Z6794,Z7552⟩,⟨Z1190,(R u113 Z2726 113),(R (R Z6969 u70 70) u123 123),(R (R Z7768 u123 123) u125 125)⟩⟩,⟨⟨(R Z189 u67 67),(R u96 Z1559 96),Z3417,Z7248⟩,⟨Z654,Z1905,Z3876,Z7418⟩,⟨Z1031,Z2313,Z6823,(R Z7596 u125 125)⟩,⟨(R u96 Z1242 96),(R (R Z2808 u51 51) u53 53),(R (R Z7021 u70 70) u125 125),(R (R Z7796 u123 123) u125 125)⟩⟩,⟨⟨(R u3 Z318 3),(R u96 Z1643 96),Z3525,(R Z7306 u125 125)⟩,⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z1977,Z5477,Z7474⟩,⟨Z1095,(R u48 (R Z2471 u40 40) 48),Z6865,(R Z7629 u125 125)⟩,⟨(R u122 (R u89 Z1342 89) 122),(R u104 Z2882 104),Z7082,(R Z7836 u125 125)⟩⟩,⟨⟨Z502,Z1760,Z3710,Z7333⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 (R u104 Z2061 104) 112),(R Z6762 u123 123),(R Z7500 u125 125)⟩,⟨Z1148,(R u113 Z2602 113),(R Z6933 u70 70),(R Z7676 u123 123)⟩,⟨(R u32 Z1432 32),(R u122 Z3093 122),(R Z7144 u125 125),(R u32 Z1432 32)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z1516 u125 125),Z3335,Z7208⟩,⟨(R Z612 u80 80),Z1848,Z3825,(R Z7387 u125 125)⟩,⟨Z989,Z2171,Z6799,(R (R Z7566 u123 123) u125 125)⟩,⟨Z1194,(R (R Z2756 u50 50) u53 53),(R (R Z6981 u70 70) u125 125),Z7772⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1574 32),Z3447,(R Z7264 u125 125)⟩,⟨(R Z667 u73 73),Z1922,Z4916,Z7430⟩,⟨Z1039,Z2320,(R Z6846 u123 123),(R Z7603 u123 123)⟩,⟨(R u89 Z1281 89),Z2835,(R (R Z7032 u70 70) u123 123),Z7803⟩⟩,⟨⟨(R Z348 u67 67),(R u96 Z1649 96),Z3615,Z7313⟩,⟨Z749,Z1994,(R Z6722 u70 70),(R Z7482 u125 125)⟩,⟨Z1114,(R u113 Z2511 113),(R Z6872 u123 123),(R Z7650 u123 123)⟩,⟨(R u122 Z1351 122),(R u57 (R u49 Z2910 49) 57),(R Z7093 u123 123),(R u122 Z1351 122)⟩⟩,⟨⟨(R Z507 u73 73),Z1765,Z3750,(R Z7342 u125 125)⟩,⟨Z921,(R u112 (R u104 Z2070 104) 112),Z6769,(R Z7529 u123 123)⟩,⟨Z1164,(R u113 Z2614 113),(R Z6946 u70 70),(R Z7681 u125 125)⟩,⟨(R u96 Z1446 96),(R u57 Z3112 57),Z7154,(R u96 Z1446 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15957 ok15957)
