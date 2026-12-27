import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s11616 : Store4 := (node (node (node (node (node (lf 1106053) (lf 64327135158293) (lf 1157552657113350158) (lf 1106053)) (node (lf 7674638256168252833928) (lf 66528037642313) (lf 16777396244) (lf 7674638256168252833928)) (node (lf 1035927981531652230) (lf 3391773) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4228309023) (lf 9371765739143089799212) (lf 4228309023) (lf 4228309023))) (node (node (lf 40133852274697) (lf 8120901717) (lf 141297579147286) (lf 40133852274697)) (node (lf 84628054252200188107210772) (lf 139654084739278) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11068316686594672459788) (lf 3539273) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1613893) (lf 9150512902146787754038) (lf 1613893) (lf 1613893))) (node (node (lf 13624369291) (lf 14832853197) (lf 1157552657918656538) (lf 13624369291)) (node (lf 85837127663781805736280076) (lf 1144050661371723990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11879686313) (lf 1144021519950659638) (lf 11879686313) (lf 11879686313)) (node (lf 128106595131529) (lf 9372026965513663807564) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 7526974222789667537028) (lf 1892547) (lf 141303754342518) (lf 7526974222789667537028)) (node (lf 270353) (lf 2105597) (lf 270353) (lf 270353)) (node (lf 12416639157) (lf 9371765731446508404766) (lf 12416639157) (lf 12416639157)) (node (lf 1695823) (lf 141296371138568) (lf 1695823) (lf 1695823)))) (node (node (node (lf 11074084997) (lf 1098999269854716114) (lf 10804707348) (lf 11074084997)) (node (lf 221207) (lf 128108608430249) (lf 137453047005204) (lf 221207)) (node (lf 128104447402121) (lf 3326247) (lf 128104447402121) (lf 128104447402121)) (node (lf 12819292319) (lf 7896026214343152943150) (lf 12819292319) (lf 12819292319))) (node (node (lf 110512261111943) (lf 1794139) (lf 17248370710) (lf 110512261111943)) (node (lf 972878685320454280) (lf 68727597867093) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 846773498580074636) (lf 3440993) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 125908377215173) (lf 9298122883533751631926) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 42333143965709) (lf 14967038159) (lf 93469629751334) (lf 42333143965709)) (node (lf 990895282853224588) (lf 113643749955258445145505848) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1523894) (lf 9150404794865009737744) (lf 1523894) (lf 1523894)) (node (lf 8560262142083443753096) (lf 9372026966613175435342) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 25840603766799) (lf 15638241445) (lf 141304023007302) (lf 25840603766799)) (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (node (lf 12550758555) (lf 7896026211044618059816) (lf 12550758555) (lf 12550758555)) (node (lf 5436465169) (lf 1157559253780561928) (lf 5436465169) (lf 5436465169)))) (node (node (node (lf 9597689991) (lf 47834326425623) (lf 91270269943828) (lf 9597689991)) (node (lf 29139004497941) (lf 9150666052579047833768) (lf 13557383190) (lf 29139004497941)) (node (lf 8560118009301034123400) (lf 3391789) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 2105533) (lf 9372026949020989390894) (lf 2105533) (lf 2105533))) (node (node (lf 7379454317793767399556) (lf 138003407855771) (lf 141302814277654) (lf 7379454317793767399556)) (node (lf 50029859676187) (lf 1135043461982748884) (lf 50029859676187) (lf 50029859676187)) (node (lf 7010555477762724118670) (lf 3424633) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8412670172895966150788) (lf 9372062982216054931510) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 95118293049483) (lf 106390194915959185433296928) (lf 1157552658723962918) (lf 95118293049483)) (node (lf 52231030431767) (lf 1144052860663316666) (lf 52231030431767) (lf 52231030431767)) (node (lf 1499191) (lf 9371765728147973521432) (lf 1499191) (lf 1499191)) (node (lf 981896882577490058) (lf 9150666042126304673878) (lf 981896882577490058) (lf 981896882577490058))) (node (node (lf 96217938911367) (lf 15638257863) (lf 1157560358258262098) (lf 96217938911367)) (node (lf 1368103) (lf 3547567) (lf 1368103) (lf 1368103)) (node (lf 8389107771) (lf 7896107275837910876200) (lf 8389107771) (lf 8389107771)) (node (lf 7583965201) (lf 141304022532108) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 13355835527) (lf 999917878962176198) (lf 141302814277652) (lf 13355835527)) (node (lf 30238650343447) (lf 8389533741) (lf 16778870954) (lf 30238650343447)) (node (lf 95669055742090) (lf 3440961) (lf 95669055742090) (lf 95669055742090)) (node (lf 9445588753034933305504) (lf 8855337975369133785142) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 13624254603) (lf 9224371956933029609626) (lf 1157516374034399258) (lf 13624254603)) (node (lf 981886983952621706) (lf 69827109511255) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3288670225) (lf 3391869) (lf 3288670225) (lf 3288670225)) (node (lf 113812943986823) (lf 9150548940839411433544) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 95118293082253) (lf 2105553) (lf 17248633002) (lf 95118293082253)) (node (lf 8191210140627843104910) (lf 1153060609606975676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1107989974287311014) (lf 9372026939125384740892) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 112713566560397) (lf 9372063014101892137072) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 82209907429036952849072140) (lf 1892519) (lf 141304023400566) (lf 82209907429036952849072140)) (node (lf 100617059377319) (lf 3457297) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 9371909852132142661672) (lf 12685058221) (lf 12685058221)) (node (lf 120410953392339) (lf 1157516373229092878) (lf 120410953392339) (lf 120410953392339))))) (node (node (node (node (lf 1138823) (lf 102762974726248130400632852) (lf 1157559254183215118) (lf 1138823)) (node (lf 188437) (lf 66528037642281) (lf 93468823339028) (lf 188437)) (node (lf 89464347826477860678582280) (lf 3440925) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4228243487) (lf 7896134299634698403884) (lf 4228243487) (lf 4228243487))) (node (node (lf 40134926082057) (lf 8120901705) (lf 141298250317846) (lf 40134926082057)) (node (lf 84628054252200188107210760) (lf 139654084739246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 95119232770189) (lf 3391821) (lf 95119232770189) (lf 95119232770189)) (node (lf 117111747322053) (lf 9371900852629469298742) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 13624500363) (lf 14832804045) (lf 1157559254988521498) (lf 13624500363)) (node (lf 85837127663781805736230924) (lf 1144050661371723958) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12550856885) (lf 1144046259834699888) (lf 12550856885) (lf 12550856885)) (node (lf 8560262142083443769540) (lf 9372081008709192351820) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 7527046280383705464964) (lf 15436906690) (lf 17249026218) (lf 7527046280383705464964)) (node (lf 1319071) (lf 2105593) (lf 1319071) (lf 1319071)) (node (lf 1414164371881811994) (lf 9150548917749667250206) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 13893198023) (lf 1157533965012746248) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 13221568645) (lf 1098999269854716100) (lf 17247158292) (lf 13221568645)) (node (lf 679959) (lf 128108474212521) (lf 93468823339030) (lf 679959)) (node (lf 128104447385737) (lf 3424553) (lf 128104447385737) (lf 128104447385737)) (node (lf 516145) (lf 9150404811357684154414) (lf 516145) (lf 516145))) (node (node (lf 110512261111941) (lf 138003542139091) (lf 141300532297750) (lf 110512261111941)) (node (lf 972878685320454280) (lf 68727597867061) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1433647) (lf 3473761) (lf 1433647) (lf 1433647)) (node (lf 117111478853765) (lf 9371909859828724056118) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 42334217805837) (lf 14967038111) (lf 141298654036006) (lf 42334217805837)) (node (lf 17044242358287) (lf 113643749955257345633878072) (lf 17044242358287) (lf 17044242358287)) (node (lf 93091568025198314593222676) (lf 9371765723749927010320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410416455883) (lf 9372062995410194464846) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 43432789811215) (lf 16443547813) (lf 141302815080552) (lf 43432789811215)) (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (node (lf 16845856939) (lf 8855256902879259574312) (lf 16845856939) (lf 16845856939)) (node (lf 5436448785) (lf 141296639574028) (lf 5436448785) (lf 5436448785)))) (node (node (node (lf 11208302727) (lf 65426781003799) (lf 141298384551956) (lf 11208302727)) (node (lf 46731190542357) (lf 9150666052578913616040) (lf 137453047005206) (lf 46731190542357)) (node (lf 8560118009301034107016) (lf 3391797) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 2105529) (lf 9372062977818008420398) (lf 2105529) (lf 2105529))) (node (node (lf 9597722763) (lf 138003407790235) (lf 141303619682326) (lf 9597722763)) (node (lf 102815008792731) (lf 1135043461982748852) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288719405) (lf 3449251) (lf 3288719405) (lf 3288719405)) (node (lf 47834058006599) (lf 9372080996614564446262) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 112710479093899) (lf 2105567) (lf 1157559255793827878) (lf 112710479093899)) (node (lf 86441664369572614550798350) (lf 138555311210682) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 65424633159703) (lf 9372026936926361485336) (lf 65424633159703) (lf 65424633159703)) (node (lf 981897982089117834) (lf 9372026971011221946454) (lf 981897982089117834) (lf 981897982089117834))) (node (node (lf 113810124955783) (lf 15638257831) (lf 141304023105618) (lf 113810124955783)) (node (lf 30239724216359) (lf 3383707) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107765) (lf 9371846801737359360040) (lf 8389107765) (lf 8389107765)) (node (lf 14027448525) (lf 141296773791758) (lf 14027448525) (lf 14027448525)))) (node (node (node (lf 13356032135) (lf 1108007568621101266) (lf 141303619682324) (lf 13356032135)) (node (lf 47830836387863) (lf 7583932461) (lf 47830836387863) (lf 47830836387863)) (node (lf 102266125508746) (lf 3473729) (lf 102266125508746) (lf 102266125508746)) (node (lf 1630403) (lf 9150485880549023481910) (lf 1630403) (lf 1630403))) (node (node (lf 11476787339) (lf 8389369941) (lf 141298653937690) (lf 11476787339)) (node (lf 1286173) (lf 69827109511223) (lf 1286173) (lf 1286173)) (node (lf 7583703081) (lf 3416479) (lf 7583703081) (lf 7583703081)) (node (lf 118210990497927) (lf 9371909869724328706120) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 112711552868493) (lf 9445732885817342951584) (lf 141301338423378) (lf 112711552868493)) (node (lf 999903581619609742) (lf 1153060609204125884) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8120639541) (lf 9150341752166807830558) (lf 8120639541) (lf 8120639541)) (node (lf 990906280989769924) (lf 9372081028500401651824) (lf 990906280989769924) (lf 990906280989769924))) (node (node (lf 82209907429036952849055752) (lf 16577781927) (lf 84664140349460) (lf 82209907429036952849055752)) (node (lf 96218610196615) (lf 3408153) (lf 96218610196615) (lf 96218610196615)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 16980091061) (lf 16980091061)) (node (lf 117661972979906) (lf 141298653839374) (lf 117661972979906) (lf 117661972979906))))) (node (node (node (node (lf 106661890015364) (lf 102762974726248130400518164) (lf 1157560353694859278) (lf 106661890015364)) (node (lf 221205) (lf 62129453998121) (lf 111061009383444) (lf 221205)) (node (lf 89464347826477860678565896) (lf 3490077) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819325111) (lf 9372026947921477763116) (lf 12819325111) (lf 12819325111))) (node (node (lf 92918464454791) (lf 8120901657) (lf 141298384551958) (lf 92918464454791)) (node (lf 84628054252200188107194376) (lf 139654084542638) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846773498580123812) (lf 3391829) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 125907840344261) (lf 8855401025763917086774) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 1155085) (lf 16980353237) (lf 1157560354500165658) (lf 1155085)) (node (lf 990895282853224602) (lf 66528440393833) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1491124) (lf 9150341744470226436112) (lf 1491124) (lf 1491124)) (node (lf 7969930299079227113608) (lf 8855401038958056620110) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 7527046286980976582788) (lf 16443580645) (lf 1157540566243360838) (lf 7527046286980976582788)) (node (lf 1319069) (lf 2105585) (lf 1319069) (lf 1319069)) (node (lf 16845873339) (lf 9372026940224896368670) (lf 16845873339) (lf 16845873339)) (node (lf 13893197967) (lf 1157540562082611208) (lf 13893197967) (lf 13893197967)))) (node (node (node (lf 11074117765) (lf 1761367) (lf 88521021014036) (lf 11074117765)) (node (lf 679963) (lf 9150666052579048063176) (lf 111061009383446) (lf 679963)) (node (lf 6789194545579406164104) (lf 3457321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788214909369626001440) (lf 9150548926545760272430) (lf 96718788214909369626001440) (lf 96718788214909369626001440))) (node (node (lf 110512261177481) (lf 138003407855819) (lf 17248632854) (lf 110512261177481)) (node (lf 1269787) (lf 139104664330421) (lf 1269787) (lf 1269787)) (node (lf 11745452199) (lf 3375481) (lf 11745452199) (lf 11745452199)) (node (lf 117111747289221) (lf 9150666024534118629430) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 95117487743115) (lf 17114587343) (lf 1157533967026012198) (lf 95117487743115)) (node (lf 52228882915343) (lf 139654890217690) (lf 52228882915343) (lf 52228882915343)) (node (lf 16443154597) (lf 9150548910053085855760) (lf 16443154597) (lf 16443154597)) (node (lf 120410416439435) (lf 9150548947436481200212) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 96216999387271) (lf 15369543845) (lf 17249026250) (lf 96216999387271)) (node (lf 125906229469349) (lf 3482023) (lf 125906229469349) (lf 125906229469349)) (node (lf 16845856923) (lf 9150404808059149271080) (lf 16845856923) (lf 16845856923)) (node (lf 7583965257) (lf 141296639590412) (lf 7583965257) (lf 7583965257)))) (node (node (node (lf 13355786375) (lf 65426780905495) (lf 11409825812) (lf 13355786375)) (node (lf 46732801155093) (lf 1024113) (lf 945849390571601946) (lf 46732801155093)) (node (lf 102816082665643) (lf 3359031) (lf 102816082665643) (lf 102816082665643)) (node (lf 2105521) (lf 9371765743541136310324) (lf 2105521) (lf 2105521))) (node (node (lf 10403029131) (lf 8191345281055680184474) (lf 141303753916438) (lf 10403029131)) (node (lf 837756402579759242) (lf 9298276040562678857908) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 3288719377) (lf 3473785) (lf 3288719377) (lf 3288719377)) (node (lf 179226167279687) (lf 9372026955618059157562) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 112711552835723) (lf 2105565) (lf 141304022745126) (lf 112711552835723)) (node (lf 86441664369572614550765582) (lf 139654822838458) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11437260579666835849238) (lf 7896026204447548293148) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1679437) (lf 9372062999808240975958) (lf 1679437) (lf 1679437))) (node (node (lf 113811198697607) (lf 2023655) (lf 1157559260223012968) (lf 113811198697607)) (node (lf 161631833489447) (lf 3408145) (lf 161631833489447) (lf 161631833489447)) (node (lf 8389107757) (lf 8855401018067335692328) (lf 8389107757) (lf 8389107757)) (node (lf 14027432137) (lf 141296773808142) (lf 14027432137) (lf 14027432137)))) (node (node (node (lf 1122313) (lf 1108007568621101254) (lf 141303753916436) (lf 1122313)) (node (lf 47832447000599) (lf 8389238829) (lf 47832447000599) (lf 47832447000599)) (node (lf 102266259726474) (lf 3342663) (lf 102266259726474) (lf 102266259726474)) (node (lf 1663171) (lf 9371846809433940754486) (lf 1663171) (lf 1663171))) (node (node (lf 13624270987) (lf 8389369885) (lf 1157533966220705818) (lf 13624270987)) (node (lf 15944730714125) (lf 66528440148023) (lf 15944730714125) (lf 15944730714125)) (node (lf 7583703057) (lf 3441021) (lf 7583703057) (lf 7583703057)) (node (lf 118211393151111) (lf 9372026963314640552008) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 112711552835717) (lf 1892581) (lf 141302814818408) (lf 112711552835717)) (node (lf 270365) (lf 2105473) (lf 270365) (lf 270365)) (node (lf 8120639529) (lf 7896026205547059920926) (lf 8120639529) (lf 8120639529)) (node (lf 990906280989769868) (lf 1157502079175065608) (lf 990906280989769868) (lf 990906280989769868))) (node (node (lf 7674638256168252850316) (lf 15503777959) (lf 11408687124) (lf 7674638256168252850316)) (node (lf 127004935774343) (lf 3424537) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228341807) (lf 9372062974519473537064) (lf 4228341807) (lf 4228341807)) (node (lf 119860996235458) (lf 1157533965415399438) (lf 119860996235458) (lf 119860996235458))))) (node (node (node (node (lf 9463472261) (lf 990910679573217476) (lf 141304022548494) (lf 9463472261)) (node (lf 679957) (lf 66527500509225) (lf 137449288450068) (lf 679957)) (node (lf 128104447402149) (lf 3359007) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292335) (lf 9372080991117006307372) (lf 12819292335) (lf 12819292335))) (node (node (lf 110510650499207) (lf 14564384981) (lf 11409825814) (lf 110510650499207)) (node (lf 118759605141657) (lf 2007157) (lf 118759605141657) (lf 118759605141657)) (node (lf 846773498580123788) (lf 3424597) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713432342661) (lf 9150548930943806783542) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 24740957921293) (lf 6375989279) (lf 141304022646810) (lf 24740957921293)) (node (lf 8117414157133615939724) (lf 113643749955258445950812216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1523892) (lf 7896026197850478526480) (lf 1523892) (lf 1523892)) (node (lf 8560262142083443769480) (lf 9298122896727891165262) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1171471) (lf 15638241477) (lf 1157560357452955718) (lf 1171471)) (node (lf 1319065) (lf 3350935) (lf 1319065) (lf 1319065)) (node (lf 12819325099) (lf 7379517376979811090472) (lf 12819325099) (lf 12819325099)) (node (lf 8191291231262545068174) (lf 1157552656710696968) (lf 8191291231262545068174) (lf 8191291231262545068174)))) (node (node (node (lf 13221601413) (lf 65426781003847) (lf 141297579147284) (lf 13221601413)) (node (lf 1946361877) (lf 9150666052579048063144) (lf 137449288450070) (lf 1946361877)) (node (lf 8560118009301034123428) (lf 3522857) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 2105535) (lf 9371909855430677545006) (lf 2105535) (lf 2105535))) (node (node (lf 110512261243017) (lf 120410684874907) (lf 141301337702422) (lf 110512261243017)) (node (lf 32437673631771) (lf 134705544077493) (lf 32437673631771) (lf 32437673631771)) (node (lf 11745452175) (lf 3408249) (lf 11745452175) (lf 11745452175)) (node (lf 8412634141899923931268) (lf 9372026953419035902006) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 112709673787531) (lf 778321) (lf 1157540564095877158) (lf 112709673787531)) (node (lf 34636696838159) (lf 139654890217658) (lf 34636696838159) (lf 34636696838159)) (node (lf 1098981675520925860) (lf 9372026932528314974224) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 927853687049044106) (lf 9372026969911710318676) (lf 927853687049044106) (lf 927853687049044106))) (node (node (lf 113809185431687) (lf 1908967) (lf 1157552661676752978) (lf 113809185431687)) (node (lf 125906229436549) (lf 3514795) (lf 125906229436549) (lf 125906229436549)) (node (lf 9224227824150619963546) (lf 9371765736944066543656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5436416017) (lf 1157559254048997388) (lf 5436416017) (lf 5436416017)))) (node (node (node (lf 11208351879) (lf 9076798002144061571270) (lf 17248370708) (lf 11208351879)) (node (lf 2080579607) (lf 8389533773) (lf 115462278299730) (lf 2080579607)) (node (lf 102816082649227) (lf 3359035) (lf 102816082649227) (lf 102816082649227)) (node (lf 2105505) (lf 9372026952319524274228) (lf 2105505) (lf 2105505))) (node (node (lf 11476770955) (lf 9224371956933029675162) (lf 17249026070) (lf 11476770955)) (node (lf 981871590655615114) (lf 2023543) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 3288702993) (lf 3506553) (lf 3288702993) (lf 3288702993)) (node (lf 179226167328839) (lf 8855401035659521736776) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 95117487743109) (lf 2105561) (lf 141300533116998) (lf 95117487743109)) (node (lf 999903581619609754) (lf 14020102025498824769596) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 16577388711) (lf 9371765730346996776988) (lf 16577388711) (lf 16577388711)) (node (lf 12249052440094493409292) (lf 9372026973210245202010) (lf 12249052440094493409292) (lf 12249052440094493409292))) (node (node (lf 82208726765350394861289480) (lf 1892551) (lf 141304023285864) (lf 82208726765350394861289480)) (node (lf 161631833538599) (lf 3440913) (lf 161631833538599) (lf 161631833538599)) (node (lf 8389107741) (lf 9150548923247225389096) (lf 8389107741) (lf 8389107741)) (node (lf 1728595) (lf 1157509776159227918) (lf 1728595) (lf 1728595)))) (node (node (node (lf 22541666230281) (lf 8120901719) (lf 88521021014038) (lf 22541666230281)) (node (lf 13745439023113) (lf 15503843503) (lf 13745439023113) (lf 13745439023113)) (node (lf 3020201997) (lf 3457353) (lf 3020201997) (lf 3020201997)) (node (lf 1728707) (lf 9371864823832450269238) (lf 1728707) (lf 1728707))) (node (node (lf 11476885643) (lf 14832853205) (lf 141300801421338) (lf 11476885643)) (node (lf 85837127663781805736280084) (lf 69826975031351) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11879702701) (lf 3506557) (lf 11879702701) (lf 11879702701)) (node (lf 99135754527527676485861384) (lf 9372062992111659581512) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 112711552966797) (lf 1876163) (lf 141303620124788) (lf 112711552966797)) (node (lf 270361) (lf 2105599) (lf 270361) (lf 270361)) (node (lf 8120639513) (lf 9150404802561591132190) (lf 8120639513) (lf 8120639513)) (node (lf 990906280989720716) (lf 1157503178686709768) (lf 990906280989720716) (lf 990906280989720716))) (node (node (lf 7674638256168252850312) (lf 1908841) (lf 13556170772) (lf 7674638256168252850312)) (node (lf 100617059360903) (lf 3490073) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 7896026213243641315372) (lf 4228309039) (lf 4228309039)) (node (lf 119861130453186) (lf 1157540562485264398) (lf 119861130453186) (lf 119861130453186))))))
set_option maxRecDepth 524288 in
private def p11616 : Prog := (q (q (ReplayFast.packedGroup 6 0x8441e940c382ee030a09ec2e505be04f4140815c827b0b9416f813d077902a612b8253032e064c0c780a90022036a069c30701a504ee01a80d8825b0b9417082df025a04ec1ed405b85ca0b8416f83db025a016c002415d850e0dea09ec28306e504ee14d8386825b0b9416f812c80470b94171805905be0f641a9837b077a0a1c01183e6825b0a5c084c29d0709041e04c82bd0869041615584a082030b2c189833b065d038617282e304e6042414740d185c60b8415940cd84b2095c0ca81930052104a063c26905ca0b8c1398107051d023e16f82e507820b8414a83c280df11dc036c2e105be017e0b582ce80bb0c0419d82fa80b706540c88129006e049202cc29304ba0a4202ac1950326043c0888009093900be17282e105be0ecc1d7805505be0b941d782e10766130416f82e3076212d41a8815f01be00ac1ce822305ca0ebc0f68059005e011402f805b06ae0d2c09e84bd05ea0bdc17c82e905d60bb418082fd06360cac06880a2805f016416f82e307620b841d9802f05560e5425a835102be0b941d7802b073a0a0411181ed04b209540ca819103be04a40d080e901d606fc1b7832102760414178830e805f0b7c17183b1096a0d440af82e5075e00ac1ce8281044607b417083b305ba096412a82cb052e0cd41cf82ed063e01640df802f0342077a02cc2df096a0d44015839d003a008425b834a805f011416f82e5075e0b8c1d8802b073a0a0411181ed05ba057c165833105d600bc06f82f706ae01641a5813d00f500be02282df05ca0ebc17183b100560e74140822305c20ecc01782970696016c1cf405585320e02015c2df05ca0ebc17083b300561302016c06d00de0a92015c2df05ca0ebc016836f0056007417083b304ae064c14c8381096e0d2c00f830c805b00ac00e82df05c60ec417283af05c20ecc1a0825904ae09540c9829908ea0e0425b834b005a076c0ef81c9038a00e4022805d00be09fc1ab8055005e0aac1ca84ab0281015616f82e307620d0410f83ab03760012017c2e105be0ecc0bb823d05ca0ebc0f8813d01c20b8c1d882dd032e0b2c197833105d20bac18082f70652030403c8251015a033403380d906c100b616f82e5075e0b841d98299070211d4015801d05c60ec416e825704aa065c0c981910342068c1d182a9044208ec016827f05960cbc1748325040a02ac1a88093097500b617082df0766069c17283af0056007414c83810682096412b8195032606440e38111003609f4080812d00aa049a015c2df05c60ec417283af05c20ecc12c8257032a064c0e0827f05060dbc01581c902260a6414b826d07020e7c07581a3072a0ad415583e880570b7c17283af05c20ecc26082df05ca0ebc17183b103820a0c1b7802d069600bc1a8802b00520574262834104b209540cb81910972077c0ee81a3034a12fc0478381008e0d5c06380410009023e16f82e5075e0b8c1d8828306de0b840ca81910252023c07582b4897f0b8416f83b305c60ec41d182a905ca0ebc0ca819107de0a6415a838101d604a225cc2df05ca0ebc0f882e30762089406f8341008a01ec17a82f705f20ba417582ed06020bf418d832b014603441ab80530009034617082df07660b741298197031e08f40bb82510182063406880ad01ae0d820e0c2df05c60ec417283af05c20ecc12c825704aa065c0c98299052e0e041cf84750382130c0ef804500b6017c1a5835701c204f411e8177097a0bd417483010182030c25c84be88eb0b7c17183b104ae064c0af815d061b02a41a8405580aa00120e0c2df05c60ec41d182e107660aa40e083e707d2099415841c185be0b8c1d883a304420b841d982a905ba0b2c19a82ed061a0cc417582f705ca0ebc14b839f05320e0412c8255032a064426284bd03be04a40d281c101d211d408282b501d60dba25ec04500b60d2c07084bc82bb05740af836f005e0d42262c13b027a0dbc016834a89870b7c17283af05c20ecc0d184c1852e0e7a25fc0ad05be0b8c1d882e5075e0b841d982dd04b2095c12a81970322082c06282a706ae0b2c05e833105320a5c1758381073e0bdc0ef805b069604f425ec1f100f512ee1ab805f01910ce6197833b067112e611280a706a112de12c8197032a016c040408f85c20b7c1d982e307620e8c154808e883b08f40bb80c0883310741628418811f106c16f819104aa065c0648357096a023c1a844b584ae065c0c980a6896705b40a4426b84d60532184c25904ae003c00381c885cf0b8416f82cd0462105a0dac30905ce06d2257c2e505be09741504141828203ac08641f583ea12ba258c2df054503660c7825301b112be0d181c4895b03ec086444b8396079a0dcc19b03720012209c1110036071a073c0e70152095c0cc44118822104c0cc44498892112c0cc44ab80360012054c0e7015112a60ce81d2894f05ac08e441785c20b7c167816b082e10ea252c0850839105e17082df059e05ac20b44a38066128a18ec2e505c612920dbc309036e0b9e173831c875b0b941718285050e0eb2252c285050e0f420d8c19d001e07640d844a3801e0012250c0950835127e013807e87270afc1c943cb857a0f2a0a6c2e305c20534159442d887e02242164417810a105a24ec0110009126e10c82c0884b0b9416f812d054509ee21c80890849055e0ab827b0585) (q (ReplayFast.packedGroup 6 0xd0c002800f001a12d41a982e107b60b8c1ec825704aa064c0c8802d009e09ac15382df05c60b941ec84b506a6057c11282dd04a6065c0ca8193031e001c031811304fe0b2c197833105d20bac180831900ae052406b82df05ca12d41a980df008a0b841ed80ad016610741ac405780260b7c17182e507b212d41a9815f01be0b841ed82dd028603e41da839102e205f40c6813502660d3c02b838480c7003c00384b505ca0b8c12c825700460c240e2827104ca0a3a027c26b0062000425a82e505be0d0c17182e1032a064c1598265000a001c1848113004501361ac823d0122030c02e80a08063065c019813a8027000417282df068600c400282e505be065c0ca818f006e00cc01a8013026203641c8836500d20d3c027804d025a023a018c2df05ca12d41a982e107b60b8c1ec825904ae09540ca819303220034003800f021a008c18481c504e20a3c132802d8416053c1e78105072d004e0198035082e101a000c2df05ca12d41a98001005a0b7c17182e507b2057c11282dd04b2094c0cb8195031e01fc00a8013004e009406d813d00b20d942188401013a033c06582b708820b2419682f3062e117417082df05ca0f6c0b483b502e2058a000c2df05ca12d41a982e304ae09540c98191020200c4000802900c6042c137828d04ca099c04a406385be0b941a78031000200a41de81ef04a600440c7819701b60d940098015003a12d41a981950326043c0318131072201a403883f504ea0272038c2e505be00040098195031e00441a7801d006200a41de81ef0326043c03181310005018e07482df05ca12d41a980df008a0b841ed8123070a05d409b812100f60c4419d82f480070b94258400180620b940ca81930002000c08880fb01fa12c2001c2e505c60b7c0ca819304de0a3413484ad05450006018810105be0b941a782e307b212d41a9815f044a037c17083db05ba09540cb81930322033413f800100ce005c03183c903d201dc1c8807106ca091c001818b026e0e140a08397055602441658359065a031417980ad01a5000e16f82e305ca0f6425a835302be089406f804505ba064c0c7807905ee000c175818100e901de16f82e305ca0f6425a835302be089406f804505ba064c0c7813500f20bdc00182eb02fe01d6198802f05920adc0ac40638002005c0338031019a09fc16f82e5096a0d4c1a7801b02020b8c1ec815f044a037c02282e107b60b7412b807300ea0d941c88183026a000c03c8077049e07ac04f808f01aa07d418383cf05e60aa419682ca80070b7c17182e507b2057c11280df05c20f6c16e819305ee0be417582ed06620c6c165818d055605d41cb81410709000616f82e5096a0d4c1a780310036095c12c81c5019a0a24001800104a606540c9818f0206079c25881d901f604c403181230219040e17282df0541006e001800105ca0b7c1718253032e06540c9818f0032006c06d8111021a0d94138826903760a341e981b901360f2403583f480630b7c172834f0006000425a835301be01141bd801f027200c4011810305d60bdc03d807703d2019c1e481b90349040e09c801f05be0b8c17283d902be089406f82dd04b2095c17e830b0662028c03081c704fe040c16480f1056e0272030c00300020b9416f8253032e063c0dc801907920f7c06d806b06c900c616f82e5069e0dec09c84b506a6007c080800300020b8c1ec815f044a037c02282e107b60b7412c825704aa094c0cb8191031e004400a80130062036c1b2814b00f60bdc17582fd0662028c04e809b01320adc1e9802f05920b1c10c827f05520aac0e183cf072e068c0fc814300c202e4062414b85be0b9425a835305c6096412b825504a6064c0c881eb03d2023c1e481e703b2070c137828f04ca09a404ac14f04160e5c04a83ce82030b7c172834f0006000417183d9096a0d4c0af822501be0b7412c825704a604040a581eb03d207bc04783c9077a06e40de837b003e02941f082ff0022004c17781e708160cdc0ec809d02e6070a0dec00105ca0b7c00181b905c20f6c17183d904ae00a406681f505160f3c15482b10835040616f82e305ca0f6425a835302be089406f82dd032a064c0c78135027204dc1c8837b070a03ec08080a507c20bfc008801505de04c42058337024602740878173856e09fc164414b85be0b941a7800300020b8c1ec84b506a6057c112804505c20f6c12b8255032a064c0de801d0042007c1de837b03820434080806302960a9c15483cf0346082a0a5c26b0835040600e8193032a0b7c172801f06f6070408680e900420ef4066827f05c60f640af822505c20f6c16e817302820e5c15581010295070617282df04a6065c0c7801701f60fcc06d839100d20d920b9c2e105be0b941ed8255032e064c0c8817702e605c41ac8397076a03140a080b3002e03ec1b283f300d20e420dec0df014a01ec17e833305ed027617282df04ae094c0c9818f043a05641e9809d005d06ee17282df04b2065c0ca81bd002a06ec1e4807f077a0d3c010806b07bd06fe2218403019610ca0d2c2df05ca09640ca819700fe0d3c12b825303d207bc0f583c9077a023c0f381d90389042617082df05ca0f6c0bb823d01ba0b7408480c1060a0bbc19f82d682130b7c172825504a602c41eb84170471014e1ac805180a60144084808e82bb) (ReplayFast.packedGroup 6 0xcbc16f82e5003a004c1e784b506a60b841ed823d02ee005c17183d9044a057c00a8091072e003400082dd04b209540ca819105960774047812d025203ac09e801904d60fba00cc001001a095412c81dd011e06440ca812d02520024013401581ba005200bc2e505be095c12981970326063c05680d706ca02bc05883b507ae00c401a4013801a0b8416f82e507b605dc11e82e307b20b7412b825504a6065c0c9818f0552088400980ad01ae0d9405883d7046a07dc16b833d05d60c9c01c820280270b7c17182e507b20b841ed8177047a095c0cb8193002d003617082df05ca0f6c0bb823d05c60f6412b8197032600cc0568013003a00341e78017806a088406e815f01260056052805d017d0036009803305ca0b7c00683d7045e0104003825704aa081c17282df0686095c12981970326063c00580050022005406d821906ca0f4c04d803480270b9416f8033015a004c00b83ce80270b7c17182e507b206540c781910326039c1a9815f044a09640cb800101020d3c17083db02ee08f406e82dd04ae0aa40498013017e0ba418182fb065e0bac05282cb064e008413f8205077a06840e4401785be0b940ca818f0322064c00380e706a609640cb800101020d3c019800d07ae08bc020834304ae094c00c8005004600dc00f837b019a006c1448219002e0f4c04d8364806f0b7c1728259032a065c0008081069e095c1ee8061009207d4047402385be0b940ca818f0322064c073835304b2065c0008081069e095c12983bd0046008400d83e5043205741f1401985be0b940ca818f0322064c00380e706a609640cb800101020d3c019800d07ae08bc00c83bd0042022c1f2401984ae09540d58206801b08a4006401784a6063c0cb80db05ca0b8c16f82570152006400b835304320b0404e400d84a6063c0cb8033008202ec05b80db00020b9416f834304b209540e881d303be01cc006800480670b7c1728257032e064c01a800705be0b940c78253032e035c04b836480630b7c172818f04a6001c0cb80d706ca0b841ed82e307b20b7412b822502be026c04c83d3005e07e410d82b700620aac0a18396806305dc11e82d706720b1a006c2e505be002c0d381ad077a0f3c0198036800f00041f682df05ca00040c88195000e04a41c2811f0845001e006800705d20c9417082df05ca0f6c11e800105c60f6412c825704aa065c0c9803103be06840d183cf055208841028039812600d60538352806300c4006808f001200041f6802780020b9416f834304b2065c0ca81910092012c1a7838500fa009c093803b0009003616f82e5081600e401a83970122003201cc2e505be0b8c1ec813d00b210c201ac031001203a400382e906220b7c172834301d60e1401c8011025a023c01a800480730b8416f82e507b605dc0008259032e065403e834f008e04dc09040358002096412a803d03b900c617282df000e0ba400983cf060200e401882df05ca065c0c9825701560d4c048839704b206540008081069e0ef4011803501d6011c1c2403985be0b9412c8195032e0004040834f05c20f6c11e80dd04aa030c024808f03be068c1de803785be0b9412c8195032e0004040834f04ae064c05583e100420d4a009c2df05ca09640ca8197000202041a7832506020b841ed823d01ba0b8c1ec82550552088401980c3040a01240d0801280670b9416f8257032e064c0498032806b0b7c1728259032a065c0008081069e095c0c983dd004200ce055835280630b7c1728259032a065c0008081069e001c174832305c20f6c11e80310342068c047804903d6075a018c2df05ca09640ca8197000202041a7825507da0124009c1df011d001e17082df05ca0f6c06e800105c60f6416e825904ae09540cb819505f60cbc0038397096a0d4c112815f0146028400e809301020f3c1a7801f00420dec1de803101d60e1401981c90026082a019c1a3006d00c616e8195032606440a7811300270a9c13f82ca800f0b7c17182e507b20bec003800d896a0d4a003c15b01ba089404880a080030b8416f82e507b60b8c1ec8045096a0d4c06f822502be00341cb8013009a0b7c172800700020d0c00282e105be0b9402883da80270b9416f84b506a600c41b282e107b600341cb800700020d0c0028033006a004c0294037853a023a009c091081e032c1f9400d85be0b940c88255032e001c0008343001a001401a80c506b200e4153803106ca0114084400d800e0b7c17280010686003400282df05ca00c41b28033006a06fa006c013001e003400382df05ca00c41b28001096a0d4c17083db06860b8c1ec825704aa065c0c882a9079e08240028035018a0d6401b80af01620ed41eb814303f200bc08383d2806f11041628444805b106420d400f85c60b7c0ab400d8026064c0c880c7029e004c13980c705c60b94170826505620384146800d03460b7c172800700020d0c12c8255032e06540c88005094600dc01a807f018a0494032400d8026031c003800105be0b941a1825904aa001401c805b03b6023a003c2df05c60b941ec84b506a60034007802d054e057c11282dd032a001c0c98063022609fc165833105d60c6419682f3062a0994068803106ca004c0788057005e02640c08154805b0b8416f82e507b60b8c1ec825704aa064c0c8802c806300c400082df05ca))) (q (q (ReplayFast.packedGroup 6 0xa8c097806d032e036409581e1084a00240038478801301541fb400780a2064c0c7815904ae094c10c8009000e016a004c43d08560114065835c800f011c0114001800e002c00680670032098412e825704aa094c0ca8193031e09bc13c827504ee043c0888159043a05340048145029207fc0fd800501d60094014820b035e004400b806d02d208e40ec801d00e6006c1298257043a019c0cb818f01b6064c0ac82e305be00840178001008a0af40d983be804306440cb8255018a0b8c0108027058a0ae4016844300ea0fba010c2bb057e0d8c035834c803b094c12b821d0326063c0ac802100e60b8c16f801d079600ba00ec2b9057e0e82005c27904ee00ac005800d00ce001c12b825304ea00d400e402b801600340338275003a00e40c7800b0326064401d400b84f2001c1738275001611e2013c35f00d60d22005c26f0016006e00382e708ed002e0c782750326002c0b4801a8017001c173800b04ee09d414f8031002b009c12b82530326063c10e815900560052018c00704ee09d4137801904c2096412b825504a6070c10e81ff03f608e40d181ce8017002c13a800705ce11e2005c27700160adc018400b84de09dc0054039800e00de17082df045a0b3201ac21d0095002e005806d08a9002e0378197001a019c00c811d02d2036415b8193031e00d40ac800b004e00ae15f80388017001c130820d03f60034033801905c6096412b81c303560014005803705720af40154037806e03cc1af8069069100de1ad8069068900d612982b704ae087415b82e30326063c0248159006a03cc15d8376800f09dc13c8006806b0b941718034806708cc166402185ca0b841e283c705320e0a003c275000e1184003806d08f1005617180210079001e003825704a6085c0c9818f02b200542598416802b0174137825d05c600540a6803300a61174026845e8067095c12a820905c606540c98191031e1144227845300c6104200ac2e505c200540ca81910249001e003806d04ae094c10b8193031e056402e814905ca0b8408a8015806e0dfc1d282990751001e0c9818f02b2065c0068067003204740b4819504b2001c08c812300fa129c12b8253042e00540cb800d00ce036412b8253042e013c019805908d1013e02d804782a610bc0468420808b011c2264033868e01a41ae400784a6006412a8193031e001c14f8045023605ac0b48237095205641298195032609bc0878257042e017423582e30092019401b8032808b064c0c78007022a006a01bc04508a9001e0c9818f02b2001a010c2e3009e0c7401040078032129c08e8169023209bc12b8253042e0054006806705ca0b7c12c82a503ce0064130825304aa08dc0e8805f032a064c08780070072015a003c007006e0b8c01382bb057e0182003c2e305be01c4013800706e5017e12c82570386068c02f407185760afc1dc405f84ba06540c881b10251003613c800c807b013c1dc828306e1003613b800c806f00f4228400d806e0b8416f805f0019013616283a6801b00dc0068275025e013400c811d02d211cc0468446809b0984026807103fd01d605e835480e71294222407180320b9416f825504a604bc152811d03ca05a411c400d84ea0fe40c9818f04de10040ac800c80b7113c046843880a3014402d846680a30164028400185c60b7c00083d505020eea032c2e505c60f4415d83a480c7080416283cc80c30c741bb405d80b2016e2328213085501661078215085d013e172804e80af11bc046844080ab02341ff405382a610a2028c471042210d2027c375063a0eda013c2e305be000409e8027050a0efa026c25704a60872025c261045e07fa024c2e305be00041ea828306f1011e0a9842a80730b941718039075a0e64141839a808b054c21b403d82a610c201dc16f003500e617282e306d60db41408366801b0ff420282e505c6095c12983f5043a054c10a83a7074a0a0c140800c806f0fec13c827704ea09bc22e801904c2015422b8461032a063c0c9819108920b94171825704a610a410e815902a6085401ac3a500670da414183a68063095c1298193031e08740ac8014804f0b8c16f813d06f9005617182df002a009c15d82b90711009e16f82e3002a00bc15e838e804706dc07b402185020dda00fc193031e006e0ac81488033006412c82530076010c00d801f05be0b8416782e5022e0a9200fc04308d9007612c8253002e006e13b81e68033116401e801705c20b7c0e682cd08c5005e17282df032a063c15282a104f204c200ac38b07260e32009c19f017207fc12580da802307cc225400d836a03d2005c19704b2065424f400781e61142000c2e505be09540cb81910002001c0648358800f000416f82e504b2065c0ca81930322063c003800b0102039c1a783530032023c02483dd013e0faa005c00d0002096412a801501ba0b8416f82e507b608f40bb801d00260f3c00b800b018200041a18259032e06540c8804900960d3c1c2807d0022049c094803b0012001200cc255001a000412c81dc80170034000825904aa002c00ac1dd011d002e00c82df05ca0d0c17083db047a05dc00e8013079e005c25a835305c60f64112815f002a095c12a82a70416064c04883970322053c136800b03aa06bc104800d00020654096843f004e049c1f8816904620b4200cc30105d2) (ReplayFast.packedGroup 5 0x1400a400180021252004c01d0022002200ec01d003300b4020823302da006412682d4803312cc0b680190171007600b808b00370004245401780020214044847c802b020c2414013891a020c2424009811a0022006c00d02f6007a005c03f0056002a008c1e50059002e01f8169004a002c08d400f8462008c00e816d004d0026045808708f500060b581470292058401c803b002e0002002c0430009000e1178009045e010400180148017051c0058000800f00fc25980070051000e0078002800f003c0034005801e0012000c001001f0044007842701061052008c0110812022420640118106021420f400d801a00441158020800f058400d8013094d000e0038227000500b60208233095100ae0b38149030e047200dc16b0235004e0c38000800712a400d8002800f08fc1218012800b08b40038005095100a60b48146804b00fc015400f807e003a00dc01303e612a2005c14702c20522002c1f3000a00240058014802f061c0c28038801f038c07281690169002e11380038492000a003c22d0025001612082430029000600080288007096c000c003033a0002001c459000e066c000c03500020b7c1708003059e11b2001c001006611b4000c02d000e0004046843b0016118a000c001005a001c22d4001895e00940e6800f003600dc12f825704a6064c0c8818f006205bc0f18003005e00040a38149043a03fc00b8005055e03bc0a74031805a001a012c00f095e095c1298013008600240f180030062087200dc041045e004a007c2e5005a001c01280310035000600082e505be003c01782a2804b00b412984af0396095c012403b8086046a01cc043023900d60008262806705b42164031801e00be00082e505be06540c7813103ca0a82016c00105ca0b7c0f182a0805705a408e402982f204fc0cc4027855a0b4a012c21d0011008e11880148043091400a401f82ca051a00cc189003100760b681468037000425840038002000a00cc0e301b5005e0cf81fa802b067c0fe4013833a0742008c2e105b5003617082d88013067c0ff400780020b7c17282a3025e0964150825303ce001c0048043032e063c11781690025002e17082df00650026004800105c60b7c12b825309350026000800702d2109400f400785be000417282a1054604ac0f0842505c6001c16182c102a2083413d8023087a022421540078002096416f82e50542094c151812f03ce0674003826300da109412b81930322063c10e815903f60514157800904d2053a004c009001601cc00a8476801706540c980ed021d002612c82570352070a003c00105c60b7c12b825309360b7c00082e50542)) (q (ReplayFast.packedGroup 2 0x1c00484890902000c04484868013001c0428083091e000c2494007810e022c2404005800a002c24c4005800a004a000c0010012004c0038231001e05b400682d2800f00040048013000e125c00080090026022c003849080130004002c085011211fa000c00500220002002c0190003005c00480010036) (ReplayFast.packedGroup 0 0x80050002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11616 : (runProg 5 (evenMask 217) (s11616,get4 s11616 0) p11616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h74 h75 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u61 := (R u54 (R u53 (R u49 Z2686 49) 53) 54)
  have u37 := (R u54 (R u53 (R u49 Z2687 49) 53) 54)
  have u21 := (R u54 (R u53 (R u49 Z2688 49) 53) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s11616 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2146,Z6148,(R u65 Z19 65)⟩,⟨Z405,Z2645,(R (R (R Z7187 u61 61) u74 74) u75 75),Z405⟩,⟨(R Z988 u81 81),Z3452,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u32 Z1578 32),Z5453,(R u32 Z1578 32),(R u32 Z1578 32)⟩⟩,⟨⟨Z159,(R u48 Z2254 48),(R Z6236 u75 75),Z159⟩,⟨Z588,(R u119 (R Z2834 u117 117) 119),Z588,Z588⟩,⟨(R Z1116 u21 21),Z3660,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1712,Z5684,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2376 112),Z6328,(R u65 Z238 65)⟩,⟨Z695,(R Z3046 u121 121),Z695,Z695⟩,⟨(R u96 Z1238 96),Z4512,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1860,Z5813,Z1860,Z1860⟩⟩,⟨⟨Z295,(R u113 Z2513 113),(R Z6488 u21 21),Z295⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 (R u96 Z3306 96) 112),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1440 96),Z5257,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1977,(R Z5964 u74 74),Z1977,Z1977⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2185 u74 74),(R (R Z6170 u74 74) u75 75),(R u65 Z64 65)⟩,⟨(R u9 (R u1 Z417 1) 9),Z2664,(R (R Z7277 u61 61) u74 74),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1025,Z3506,Z1025,Z1025⟩,⟨(R u96 Z1604 96),Z5526,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨Z177,Z2295,(R (R Z6248 u21 21) u75 75),Z177⟩,⟨(R Z616 u75 75),Z2958,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1147 u118 118),Z3760,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1752,Z5696,Z1752,Z1752⟩⟩,⟨⟨Z262,(R u112 Z2432 112),(R Z6402 u21 21),Z262⟩,⟨(R Z723 u74 74),Z3077,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4846,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z1870,Z5834,Z1870,Z1870⟩⟩,⟨⟨Z308,(R u113 Z2552 113),(R Z6600 u61 61),Z308⟩,⟨Z883,Z3331,Z883,Z883⟩,⟨(R u89 Z1509 89),Z5357,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2039 48),Z6020,(R u48 Z2039 48),(R u48 Z2039 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2204,(R Z6182 u74 74),(R u65 Z115 65)⟩,⟨Z471,Z2679,(R (R (R Z7335 u21 21) u37 37) u75 75),Z471⟩,⟨Z1040,Z3528,Z1040,Z1040⟩,⟨(R u96 Z1651 96),Z5583,(R u96 Z1651 96),(R u96 Z1651 96)⟩⟩,⟨⟨Z193,Z2340,(R Z6272 u75 75),Z193⟩,⟨Z622,(R Z2993 u121 121),Z622,Z622⟩,⟨Z1195,Z3860,Z1195,Z1195⟩,⟨Z1763,Z5706,Z1763,Z1763⟩⟩,⟨⟨Z281,(R u48 Z2471 48),Z6428,Z281⟩,⟨Z743,(R Z3155 u117 117),Z743,Z743⟩,⟨Z1360,Z5001,Z1360,Z1360⟩,⟨(R Z1922 u117 117),Z5857,(R Z1922 u117 117),(R Z1922 u117 117)⟩⟩,⟨⟨Z343,(R u113 Z2604 113),Z6648,Z343⟩,⟨Z936,Z3339,Z936,Z936⟩,⟨(R u32 Z1523 32),Z5376,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2050 48),(R Z6100 u61 61),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2237 u75 75),(R Z6212 u74 74),(R u65 Z127 65)⟩,⟨Z518,(R u54 Z2749 54),(R (R (R Z7666 u21 21) u37 37) u61 61),Z518⟩,⟨(R (R Z1091 u81 81) u117 117),Z3616,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u96 Z1658 96),Z5668,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨(R u65 Z227 65),Z2345,Z6300,(R u65 Z227 65)⟩,⟨(R Z670 u73 73),Z3005,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1218 32),Z3874,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1798,Z5776,Z1798,Z1798⟩⟩,⟨⟨Z287,(R u112 Z2484 112),(R (R Z6464 u21 21) u37 37),Z287⟩,⟨Z774,(R Z3206 u118 118),Z774,Z774⟩,⟨(R Z1411 u75 75),Z5189,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z1957,Z5870,Z1957,Z1957⟩⟩,⟨⟨Z377,(R u119 (R u113 Z2614 113) 119),(R Z6712 u61 61),Z377⟩,⟨Z967,Z3395,Z967,Z967⟩,⟨(R u96 Z1556 96),Z5407,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2110,Z6120,Z2110,Z2110⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2159,Z6160,(R u65 Z24 65)⟩,⟨(R u9 (R u1 Z408 1) 9),Z2646,(R (R Z7190 u21 21) u74 74),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1014,Z3454,Z1014,Z1014⟩,⟨(R u32 Z1580 32),Z5482,(R u32 Z1580 32),(R u32 Z1580 32)⟩⟩,⟨⟨Z161,(R u48 Z2259 48),(R Z6240 u75 75),Z161⟩,⟨Z590,(R u119 (R Z2835 u117 117) 119),Z590,Z590⟩,⟨Z1127,Z3672,Z1127,Z1127⟩,⟨Z1749,Z5692,Z1749,Z1749⟩⟩,⟨⟨(R u65 Z239 65),(R u112 Z2385 112),Z6340,(R u65 Z239 65)⟩,⟨Z697,(R Z3047 u121 121),Z697,Z697⟩,⟨(R u89 Z1281 89),Z4720,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z1865,Z5816,Z1865,Z1865⟩⟩,⟨⟨Z296,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R Z6492 u21 21) u61 61),Z296⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5300,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u119 Z2015 119),Z5996,(R u119 Z2015 119),(R u119 Z2015 119)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2188 u74 74),(R (R Z6172 u74 74) u75 75),(R u65 Z65 65)⟩,⟨(R u9 (R u1 Z421 1) 9),Z2670,(R (R Z7295 u21 21) u75 75),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1031,Z3510,Z1031,Z1031⟩,⟨(R u32 Z1629 32),Z5529,(R u32 Z1629 32),(R u32 Z1629 32)⟩⟩,⟨⟨Z183,Z2327,(R Z6260 u75 75),Z183⟩,⟨(R Z617 u74 74),Z2959,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1148,Z3761,Z1148,Z1148⟩,⟨Z1753,Z5697,Z1753,Z1753⟩⟩,⟨⟨Z267,(R u112 Z2434 112),(R Z6404 u21 21),Z267⟩,⟨Z735,Z3078,Z735,Z735⟩,⟨Z1333,Z4848,Z1333,Z1333⟩,⟨Z1899,Z5836,Z1899,Z1899⟩⟩,⟨⟨Z309,(R u113 Z2557 113),(R Z6608 u37 37),Z309⟩,⟨Z920,Z3333,Z920,Z920⟩,⟨(R u89 Z1510 89),Z5359,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2045 48),(R Z6036 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2205,(R Z6184 u74 74),(R u65 Z117 65)⟩,⟨Z472,Z2680,(R (R Z7382 u61 61) u75 75),Z472⟩,⟨Z1041,Z3564,Z1041,Z1041⟩,⟨(R u96 Z1654 96),Z5585,(R u96 Z1654 96),(R u96 Z1654 96)⟩⟩,⟨⟨(R u65 Z221 65),Z2341,(R Z6284 u75 75),(R u65 Z221 65)⟩,⟨Z647,(R Z2994 u121 121),Z647,Z647⟩,⟨(R u32 Z1203 32),Z3861,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1770,Z5707,Z1770,Z1770⟩⟩,⟨⟨Z282,(R u112 Z2475 112),Z6440,Z282⟩,⟨Z748,(R (R Z3156 u117 117) u121 121),Z748,Z748⟩,⟨Z1380,Z5053,Z1380,Z1380⟩,⟨(R Z1923 u117 117),Z5859,(R Z1923 u117 117),(R Z1923 u117 117)⟩⟩,⟨⟨Z344,(R u113 Z2605 113),(R Z6652 u61 61),Z344⟩,⟨Z941,Z3341,Z941,Z941⟩,⟨(R u32 Z1532 32),Z5381,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2058 112),(R Z6104 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2238 u75 75),(R Z6224 u74 74),(R u65 Z130 65)⟩,⟨Z519,(R u54 Z2750 54),Z519,Z519⟩,⟨(R (R Z1093 u81 81) u117 117),Z3617,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5669,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z232 65),(R u48 Z2360 48),(R Z6304 u21 21),(R u65 Z232 65)⟩,⟨Z671,Z3006,Z671,Z671⟩,⟨(R u32 Z1219 32),Z3875,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1800,Z5778,Z1800,Z1800⟩⟩,⟨⟨Z289,(R u112 Z2487 112),(R Z6468 u21 21),Z289⟩,⟨(R Z775 u75 75),(R Z3210 u118 118),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1426 32),Z5205,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z1971 u118 118),Z5871,(R Z1971 u118 118),(R Z1971 u118 118)⟩⟩,⟨⟨Z379,(R u113 Z2616 113),(R (R Z7173 u74 74) u75 75),Z379⟩,⟨Z968,Z3433,Z968,Z968⟩,⟨(R u96 Z1558 96),Z5414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6124 u21 21),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z2162,Z6164,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u9 (R u1 Z411 1) 9),Z2647,(R (R Z7194 u37 37) u74 74),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1015,Z3456,Z1015,Z1015⟩,⟨(R u96 Z1599 96),Z5505,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨Z173,(R u48 Z2261 48),(R Z6244 u75 75),Z173⟩,⟨Z591,(R u119 (R Z2837 u117 117) 119),Z591,Z591⟩,⟨(R Z1143 u118 118),Z3708,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1750,Z5694,Z1750,Z1750⟩⟩,⟨⟨Z247,(R u112 Z2386 112),Z6344,Z247⟩,⟨(R Z720 u74 74),Z3054,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4796,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z1866,Z5824,Z1866,Z1866⟩⟩,⟨⟨Z299,(R u113 Z2550 113),Z6576,Z299⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u89 Z1499 89),Z5309,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u119 Z2019 119),Z6004,(R u119 Z2019 119),(R u119 Z2019 119)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2189,(R Z6174 u74 74),(R u65 Z67 65)⟩,⟨(R u9 (R u1 Z424 1) 9),Z2675,(R (R Z7299 u37 37) u75 75),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1036,Z3512,Z1036,Z1036⟩,⟨(R u32 Z1642 32),Z5574,(R u32 Z1642 32),(R u32 Z1642 32)⟩⟩,⟨⟨Z186,Z2338,(R (R Z6264 u37 37) u75 75),Z186⟩,⟨Z618,Z2991,Z618,Z618⟩,⟨(R u119 Z1187 119),Z3858,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1756,Z5702,Z1756,Z1756⟩⟩,⟨⟨Z276,(R u112 Z2435 112),Z6416,Z276⟩,⟨Z739,(R (R Z3152 u117 117) u121 121),Z739,Z739⟩,⟨(R u89 Z1342 89),Z4891,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z1912,Z5840,Z1912,Z1912⟩⟩,⟨⟨Z332,(R u113 Z2558 113),(R (R Z6628 u37 37) u61 61),Z332⟩,⟨Z924,Z3335,Z924,Z924⟩,⟨(R u89 Z1511 89),Z5360,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2047 48),(R Z6040 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2209,(R (R Z6186 u21 21) u74 74),(R u65 Z118 65)⟩,⟨Z475,(R u54 (R u53 Z2736 53) 54),(R Z7427 u21 21),Z475⟩,⟨Z1070,Z3572,Z1070,Z1070⟩,⟨(R u96 Z1656 96),Z5597,(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨(R u65 Z225 65),Z2343,(R Z6288 u75 75),(R u65 Z225 65)⟩,⟨(R Z665 u73 73),Z2998,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1209 32),Z3862,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5749,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z283,(R u112 Z2479 112),(R Z6448 u61 61),Z283⟩,⟨Z749,(R (R Z3157 u117 117) u121 121),Z749,Z749⟩,⟨(R Z1381 u25 25),Z5132,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z1924,Z5861,Z1924,Z1924⟩⟩,⟨⟨Z345,(R u119 (R u113 Z2612 113) 119),Z6664,Z345⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3393,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1534 32),Z5404,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2067 112),(R Z6108 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩⟩,⟨⟨⟨Z141,(R Z2240 u75 75),(R Z6228 u74 74),Z141⟩,⟨Z522,(R u54 Z2754 54),Z522,Z522⟩,⟨(R (R Z1094 u81 81) u117 117),Z3651,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5671,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u65 Z233 65),(R u48 Z2364 48),Z6316,(R u65 Z233 65)⟩,⟨Z676,Z3009,Z676,Z676⟩,⟨(R u32 Z1221 32),Z3876,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1809,Z5785,Z1809,Z1809⟩⟩,⟨⟨Z292,(R u113 Z2506 113),(R Z6472 u21 21),Z292⟩,⟨(R u48 (R u32 Z793 32) 48),Z3264,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1431 32),Z5252,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z1974 u118 118),Z5956,(R Z1974 u118 118),(R Z1974 u118 118)⟩⟩,⟨⟨Z403,(R u113 Z2617 113),(R (R (R Z7176 u21 21) u74 74) u75 75),Z403⟩,⟨Z972,Z3434,Z972,Z972⟩,⟨(R u32 Z1574 32),Z5416,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6136,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z2184 u74 74),(R Z6168 u61 61),(R u65 Z62 65)⟩,⟨(R u9 (R u1 Z415 1) 9),Z2648,(R (R Z7201 u61 61) u74 74),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1019,Z3460,Z1019,Z1019⟩,⟨(R u96 Z1603 96),Z5508,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨Z174,(R u112 Z2269 112),(R (R Z6246 u21 21) u75 75),Z174⟩,⟨(R (R Z614 u74 74) u75 75),Z2946,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R Z1145 u118 118),Z3710,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1751,Z5695,Z1751,Z1751⟩⟩,⟨⟨Z261,(R u48 Z2410 48),(R Z6348 u61 61),Z261⟩,⟨Z721,Z3075,Z721,Z721⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4843,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z1869,Z5826,Z1869,Z1869⟩⟩,⟨⟨Z300,(R u113 Z2551 113),Z6596,Z300⟩,⟨(R u112 (R u96 Z822 96) 112),Z3328,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u89 Z1503 89),Z5353,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2025,Z6008,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2203,(R Z6176 u74 74),(R u65 Z68 65)⟩,⟨(R u9 Z460 9),Z2676,(R (R Z7306 u61 61) u75 75),(R u9 Z460 9)⟩,⟨Z1037,Z3515,Z1037,Z1037⟩,⟨(R u96 Z1647 96),Z5576,(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩,⟨⟨Z187,Z2339,(R Z6268 u75 75),Z187⟩,⟨Z621,Z2992,Z621,Z621⟩,⟨(R u119 Z1190 119),Z3859,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1761,Z5704,Z1761,Z1761⟩⟩,⟨⟨Z277,(R u48 Z2458 48),Z6424,Z277⟩,⟨Z741,(R (R Z3153 u117 117) u121 121),Z741,Z741⟩,⟨(R Z1359 u74 74),Z4900,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z1920 u117 117),Z5849,(R Z1920 u117 117),(R Z1920 u117 117)⟩⟩,⟨⟨Z333,(R u119 (R u113 Z2602 113) 119),Z6632,Z333⟩,⟨Z929,Z3337,Z929,Z929⟩,⟨Z1516,Z5362,Z1516,Z1516⟩,⟨(R u48 Z2048 48),Z6092,(R u48 Z2048 48),(R u48 Z2048 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2236,(R (R Z6188 u21 21) u74 74),(R u65 Z126 65)⟩,⟨(R u9 Z513 9),(R u54 Z2748 54),(R (R Z7660 u21 21) u37 37),(R u9 Z513 9)⟩,⟨Z1082,Z3589,Z1082,Z1082⟩,⟨(R u96 Z1657 96),Z5649,(R u96 Z1657 96),(R u96 Z1657 96)⟩⟩,⟨⟨(R u65 Z226 65),Z2344,(R (R Z6292 u61 61) u75 75),(R u65 Z226 65)⟩,⟨(R Z666 u73 73),Z2999,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1215 32),Z3863,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5775,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z285,(R u112 Z2482 112),(R Z6460 u21 21),Z285⟩,⟨(R Z773 u75 75),(R Z3181 u61 61),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u89 Z1401 89),Z5137,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z1946 u37 37),Z5865,(R Z1946 u37 37),(R Z1946 u37 37)⟩⟩,⟨⟨Z374,(R u119 (R u113 Z2613 113) 119),(R Z6672 u61 61),Z374⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3394,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1535 32),Z5405,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2083,Z6112,Z2083,Z2083⟩⟩⟩,⟨⟨⟨Z158,(R u48 Z2248 48),(R Z6234 u75 75),Z158⟩,⟨Z567,(R u119 Z2832 119),Z567,Z567⟩,⟨(R u54 Z1114 54),Z3656,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5679,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u65 Z237 65),(R u112 Z2375 112),(R Z6320 u37 37),(R u65 Z237 65)⟩,⟨Z694,Z3018,Z694,Z694⟩,⟨(R u96 Z1229 96),Z3878,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1844,Z5787,Z1844,Z1844⟩⟩,⟨⟨Z293,(R u113 Z2509 113),(R Z6484 u21 21),Z293⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 (R u96 Z3300 96) 112),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1432 32),Z5255,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z1976 u118 118),Z5960,(R Z1976 u118 118),(R Z1976 u118 118)⟩⟩,⟨⟨Z404,Z2628,(R (R (R Z7180 u37 37) u74 74) u75 75),Z404⟩,⟨Z979,Z3437,Z979,Z979⟩,⟨(R u32 Z1577 32),Z5448,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6144,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11616 ok11616)
