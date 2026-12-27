import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s28152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918823943845543952) (lf 57349) (lf 57349)) (node (lf 846773498580074636) (lf 7895918118056491204636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 9076870023447705403414) (lf 1728595) (lf 1728595)) (lf 69827109511223)) (node (node (lf 7379382255801213173892) (lf 927831144039825438) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 135801968320663) (lf 7822239234749645635624) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 134156391448686) (lf 5973385241) (lf 5973385241)) (lf 1139548161054572732)) (node (node (lf 114910844559503) (lf 963869287243235380) (lf 114910844559503) (lf 114910844559503)) (node (lf 8523341871) (lf 76974940848136) (lf 8523341871) (lf 8523341871)) (lf 8523604055) (lf 3473695)) (node (node (lf 12684861581) (lf 1080980469741125716) (lf 12684861581) (lf 12684861581)) (node (lf 1495245659191222346) (lf 8781325797102559870990) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 16846250187) (lf 3424599))) (node (node (node (lf 1335443) (lf 837759151089598488) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 9297978754052024352796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771155) (lf 137449960325156) (lf 134704738771155) (lf 134704738771155)) (lf 9372063017957968363702)) (node (node (lf 1155085) (lf 900812295390167080) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 9371900844932887904296) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 135254024044626) (lf 6241869907) (lf 6241869907)) (lf 1148555360443678910)) (node (node (lf 14295670937) (lf 1116992774085738550) (lf 14295670937) (lf 14295670937)) (node (lf 1564861) (lf 9076473698983914684424) (lf 1564861) (lf 1564861)) (lf 778329) (lf 3277107)) (node (node (lf 1368227) (lf 1117024659922944112) (lf 1368227) (lf 1368227)) (node (lf 52232104501263) (lf 108861181181966) (lf 52232104501263) (lf 52232104501263)) (lf 140203907735787) (lf 3408241))) (node (node (node (lf 2617319431) (lf 878297595318222876) (lf 2617319431) (lf 2617319431)) (node (lf 11879686313) (lf 9372026939125384740892) (lf 11879686313) (lf 11879686313)) (node (lf 103366625961301253300994070) (lf 7748524314949199642662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1121531563521802424)) (node (node (lf 7527046286980775231620) (lf 900827139401121836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16778756283) (lf 9298086850338686091310) (lf 16778756283) (lf 16778756283)) (lf 999920078253867210) (lf 3482023)) (node (node (lf 100615985488019) (lf 954873083104755784) (lf 100615985488019) (lf 100615985488019)) (node (lf 118211393167559) (lf 134149546344456) (lf 118211393167559) (lf 118211393167559)) (lf 1990891) (lf 3211591)) (node (node (lf 100617059377319) (lf 7822131135164449013776) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717199) (lf 9076870019049658892302) (lf 131405532717199) (lf 131405532717199)) (lf 202317723467824) (lf 3506553))) (node (node (node (lf 13355901063) (lf 1080953531236483100) (lf 13355901063) (lf 13355901063)) (node (lf 12416622757) (lf 9150422816960100646942) (lf 12416622757) (lf 12416622757)) (node (lf 122609976533143) (lf 2048122) (lf 122609976533143) (lf 122609976533143)) (lf 140204578660539)) (node (node (lf 7600770206283894702214) (lf 918829992434565166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16980091067) (lf 9372026953419035902006) (lf 16980091067) (lf 16980091067)) (lf 14832853197) (lf 3326231)) (node (node (lf 14563877015) (lf 1135019267223158860) (lf 14563877015) (lf 14563877015)) (node (lf 14027399305) (lf 90169349013516) (lf 14027399305) (lf 14027399305)) (lf 16712081639) (lf 3457357)) (node (node (lf 101716168319113) (lf 9298239956233342550032) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448841) (lf 111060741341206) (lf 5436448841) (lf 5436448841)) (lf 68727597867061) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 981874338628845584) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 7600815248872875294748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 185823505596499) (lf 91270471270436) (lf 185823505596499) (lf 185823505596499)) (lf 1684415537923153974)) (node (node (lf 7379454317793767399556) (lf 963877533244899358) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1107986675685179542) (lf 7600959370658021179432) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384981) (lf 111063962566726) (lf 14564384981) (lf 14564384981)) (lf 14093884496544365527102)) (node (node (lf 936845489248256140) (lf 1144013272338382900) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12819325087) (lf 78074452492296) (lf 12819325087) (lf 12819325087)) (lf 8523603999) (lf 3227943)) (node (node (lf 1302559) (lf 1144030864524427348) (lf 1302559) (lf 1302559)) (node (lf 114912724082829) (lf 8781388847497343172622) (lf 114912724082829) (lf 114912724082829)) (lf 16980222125) (lf 3408225))) (node (node (node (lf 872488965) (lf 954852741401444376) (lf 872488965) (lf 872488965)) (node (lf 3288719377) (lf 9298059818845317169180) (lf 3288719377) (lf 3288719377)) (node (lf 16443449557) (lf 9224317882944665042980) (lf 16443449557) (lf 16443449557)) (lf 9372058511608756486326)) (node (node (lf 42334217707533) (lf 927833893154439208) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 9298239969427482083368) (lf 16711622839) (lf 16711622839)) (node (lf 6376087627) (lf 135256305746036) (lf 6376087627) (lf 6376087627)) (lf 3162371)) (node (node (lf 954862087250788484) (lf 918836589504331834) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1548465) (lf 9076536749378697986056) (lf 1548465) (lf 1548465)) (lf 1585318752055656528) (lf 3359031)) (node (node (lf 3557105701) (lf 1135043456478969976) (lf 3557105701) (lf 3557105701)) (node (lf 100949364644900102929432590) (lf 134149948997646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773485263) (lf 3506545))) (node (node (node (lf 4764852231) (lf 837759151358033948) (lf 4764852231) (lf 4764852231)) (node (lf 16174686377) (lf 7600815249972386922526) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415315) (lf 8781559997477323096102) (lf 135804250415315) (lf 135804250415315)) (lf 68727731871803)) (node (node (lf 43433863553039) (lf 963864889196724268) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124077) (lf 9298122879135705120814) (lf 4094124077) (lf 4094124077)) (lf 1126021967331868874) (lf 3211535)) (node (node (lf 7895918115861830975622) (lf 981894680869027912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8486466154191170060422) (lf 9076689871766028861448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1089999768120737954) (lf 3342663)) (node (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131406606491791) (lf 90170020102166) (lf 131406606491791) (lf 131406606491791)) (lf 16175194321) (lf 3277179))) (node (node (node (lf 22541666230281) (lf 1135014318951071772) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925860) (lf 9371873817837565493278) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 134153707094086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9372081034555501134010)) (node (node (lf 7600842271574514024582) (lf 954858789453594670) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12684992669) (lf 9298122893429356281928) (lf 12684992669) (lf 12684992669)) (lf 16980353237) (lf 3473689)) (node (node (lf 972878684850667656) (lf 954876383787122766) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 50033081294923) (lf 134149814779916) (lf 50033081294923) (lf 50033081294923)) (lf 16712081577) (lf 3227987)) (node (node (lf 12416524425) (lf 7895918115857467949080) (lf 12416524425) (lf 12416524425)) (node (lf 7583965201) (lf 137449020801046) (lf 7583965201) (lf 7583965201)) (lf 68727329169461) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 1135014318145765392) (lf 1597573) (lf 1597573)) (node (lf 105015105872015) (lf 7822203199355556839452) (lf 105015105872015) (lf 105015105872015)) (node (lf 8929188018558074372242) (lf 111061680865316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905775538359)) (node (node (lf 5033271307) (lf 1134996726899245086) (lf 5033271307) (lf 5033271307)) (node (lf 3825655849) (lf 7822347321140702724136) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 135253218738246) (lf 14564368585) (lf 14564368585)) (lf 140204578889919)) (node (node (lf 1728659) (lf 918834390481076278) (lf 1728659) (lf 1728659)) (node (lf 17114325175) (lf 6051207670890045292552) (lf 17114325175) (lf 17114325175)) (lf 14967070879) (lf 3424553)) (node (node (lf 122606218043535) (lf 1135024764781297750) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027432077) (lf 8781397854696597929998) (lf 14027432077) (lf 14027432077)) (lf 138554170245292) (lf 3514795))) (node (node (node (lf 1122437) (lf 1116982327987077144) (lf 1122437) (lf 1122437)) (node (lf 7583703085) (lf 7822347314543632957468) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 108862791794726) (lf 48934106488855) (lf 48934106488855)) (lf 1693419988130136120)) (node (node (lf 112709673787525) (lf 981877088682983464) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416524441) (lf 7379517380278345973806) (lf 12416524441) (lf 12416524441)) (node (lf 8255135819) (lf 9224281872839343685702) (lf 8255135819) (lf 8255135819)) (lf 3252619)) (node (node (lf 47830836387863) (lf 981886984287633466) (lf 47830836387863) (lf 47830836387863)) (node (lf 1663171) (lf 1114120) (lf 1663171) (lf 1663171)) (lf 1810649) (lf 3350935)) (node (node (lf 774711505958748292) (lf 6420151563962208682000) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405666967751) (lf 8781541969884674048014) (lf 131405666967751) (lf 131405666967751)) (lf 8855513644349823500462) (lf 3277175))) (node (node (node (lf 9597689991) (lf 918841536836894748) (lf 9597689991) (lf 9597689991)) (node (lf 20535787572) (lf 9297915704756752678942) (lf 20535787572) (lf 20535787572)) (node (lf 135804250415255) (lf 9224443984833743274022) (lf 135804250415255) (lf 135804250415255)) (lf 140204713140467)) (node (node (lf 81605370723245044522893318) (lf 1116987276527599660) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094074909) (lf 7822347328837284118582) (lf 4094074909) (lf 4094074909)) (lf 8389369947) (lf 3408145)) (node (node (lf 7896026205551422750854) (lf 1135017070347386952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12101460473106039095304) (lf 9003083039456151584776) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1892551) (lf 3539273)) (node (node (lf 22542605918217) (lf 9371783738148436525072) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 91269531746326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577896691) (lf 3391869))) (node (node (node (lf 79790579942186610048679940) (lf 783715955963707422) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7986405415) (lf 9372026940224896368670) (lf 7986405415) (lf 7986405415)) (node (lf 9076798001593970114710) (lf 130855440597066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675216444)) (node (node (lf 10035389073414974177288) (lf 1116988376039227438) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228341815) (lf 9298239990318203011150) (lf 4228341815) (lf 4228341815)) (lf 16980353181) (lf 3277083)) (node (node (lf 3959676939) (lf 1080977171206242382) (lf 3959676939) (lf 3959676939)) (node (lf 120410416455883) (lf 115458116829196) (lf 120410416455883) (lf 120410416455883)) (lf 136355549855912) (lf 3375445)) (node (node (lf 1351112876781576204) (lf 7600842268271616311320) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448465) (lf 130851950936086) (lf 14027448465) (lf 14027448465)) (lf 139104933028021) (lf 734173610343907344)))) (node (node (node (node (lf 1597575) (lf 756694357796782104) (lf 1597575) (lf 1597575)) (node (lf 855780697969049742) (lf 8043591149838238384156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327403610195) (lf 137449960325156) (lf 64327403610195) (lf 64327403610195)) (lf 136905775308983)) (node (node (lf 9597722763) (lf 783718705078321192) (lf 9597722763) (lf 9597722763)) (node (lf 3825639449) (lf 9371873823335123632168) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 135253487173706) (lf 14564270233) (lf 14564270233)) (lf 140204310388959)) (node (node (lf 12147990675) (lf 954863187500105782) (lf 12147990675) (lf 12147990675)) (node (lf 9371806279240076607646) (lf 7305586267904576503816) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114587343) (lf 3457327)) (node (node (lf 122058542669974) (lf 1080983768276009050) (lf 122058542669974) (lf 122058542669974)) (node (lf 44535523106831) (lf 130851414065166) (lf 44535523106831) (lf 44535523106831)) (lf 62129856700463) (lf 3285391))) (node (node (node (lf 1351813) (lf 878288799225069596) (lf 1351813) (lf 1351813)) (node (lf 11879702701) (lf 8855392004271011168284) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 130853024677926) (lf 65426781003799) (lf 65426781003799)) (lf 16712130745)) (node (node (lf 112711552966797) (lf 1144006675268616232) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 8043618181331607306286) (lf 1531963) (lf 1531963)) (lf 122610245066955) (lf 3318163)) (node (node (lf 10256777044239291965446) (lf 1135009371618508858) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 47834057990151) (lf 108860778528776) (lf 47834057990151) (lf 47834057990151)) (lf 1925351) (lf 3473729)) (node (node (lf 30239724216359) (lf 7822122127965194256400) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 8781596013080202592270) (lf 131405532717255) (lf 131405532717255)) (lf 1974385) (lf 3408249))) (node (node (node (lf 10134610055) (lf 954870333855924252) (lf 10134610055) (lf 10134610055)) (node (lf 4094074917) (lf 6863008537417445982238) (lf 4094074917) (lf 4094074917)) (node (lf 135804116164807) (lf 1720402) (lf 135804116164807) (lf 135804116164807)) (lf 139105067163867)) (node (node (lf 113810124972175) (lf 878301994572759086) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107741) (lf 8855392018564662329398) (lf 8389107741) (lf 8389107741)) (lf 8389369933) (lf 3522833)) (node (node (lf 10330573028832560988168) (lf 963882483530252364) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 114912455614601) (lf 7305550241306580729868) (lf 114912455614601) (lf 114912455614601)) (lf 16040911015) (lf 3293515)) (node (node (lf 11342766245) (lf 9298086833846011674640) (lf 11342766245) (lf 11342766245)) (node (lf 5436465229) (lf 8781397859094644441110) (lf 5436465229) (lf 5436465229)) (lf 16577880275) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 878304192522305566) (lf 92919001391241) (lf 92919001391241)) (node (lf 135802102669479) (lf 7895990182247599030312) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 130855977467986) (lf 8120901719) (lf 8120901719)) (lf 139105067245789)) (node (node (lf 79724190736521) (lf 837768497676632116) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309039) (lf 9372026969911710318676) (lf 4228309039) (lf 4228309039)) (lf 6376087631) (lf 3490077)) (node (node (lf 1270064576834273290) (lf 1144027565989544014) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 8634058124478159274122) (lf 82472901722126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056427) (lf 3490133)) (node (node (lf 103915460010125) (lf 7896134288639582126104) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948553) (lf 9076689879462610255894) (lf 16174948553) (lf 16174948553)) (lf 1117027414004367540) (lf 810737552788455440))))) (node (node (node (node (node (lf 90117) (lf 927831143100301328) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 8855148809891132719132) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9076897045045469675542) (lf 50033618231379) (lf 50033618231379)) (lf 66528440148023)) (node (node (lf 7379454313395251101828) (lf 954852741804097566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855785096552431766) (lf 8855256902879259574312) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901705) (lf 135255903092846) (lf 8120901705) (lf 8120901705)) (lf 2089087)) (node (node (lf 114908697043081) (lf 981883685752750132) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341855) (lf 5534662808028219293704) (lf 8523341855) (lf 8523341855)) (lf 6376054815) (lf 3490079)) (node (node (lf 14832345229) (lf 1117009266760155220) (lf 14832345229) (lf 14832345229)) (node (lf 12249052440094493458444) (lf 9076473702282449567758) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16980517069) (lf 3473751))) (node (node (node (lf 1597587) (lf 878304192119652376) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 9371765730346996776988) (lf 1450033) (lf 1450033)) (node (lf 14564368595) (lf 7748542328248197529636) (lf 14564368595) (lf 14564368595)) (lf 9372063017957968232630)) (node (node (lf 42332338626565) (lf 900827139132686376) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416639157) (lf 8855401018067335692328) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 137453047332946) (lf 67626206978123) (lf 67626206978123)) (lf 1148555360443547838)) (node (node (lf 14295670941) (lf 1135007172595253302) (lf 14295670941) (lf 14295670941)) (node (lf 1564857) (lf 6125057697579801018376) (lf 1564857) (lf 1564857)) (lf 778321) (lf 3309875)) (node (node (lf 1351717) (lf 1135039058432458864) (lf 1351717) (lf 1351717)) (node (lf 61028197523471) (lf 111060204470286) (lf 61028197523471) (lf 61028197523471)) (lf 140203907735759) (lf 3441009))) (node (node (node (lf 4764803079) (lf 810737553593761820) (lf 4764803079) (lf 4764803079)) (node (lf 11879686289) (lf 9372080982320913285148) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 8781541983078813581350) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056315)) (node (node (lf 1171471) (lf 918828892922937388) (lf 1171471) (lf 1171471)) (node (lf 16778772667) (lf 9371873826633658515502) (lf 16778772667) (lf 16778772667)) (lf 1126021967399051474) (lf 3514795)) (node (node (lf 118209782145171) (lf 954873085252239432) (lf 118209782145171) (lf 118209782145171)) (node (lf 8486466157489772093634) (lf 135249057988616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1925283) (lf 3227975)) (node (node (lf 8486322024707362447522) (lf 7379454313390888255504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131406606491847) (lf 9076897040647423164430) (lf 131406606491847) (lf 131406606491847)) (lf 1974511) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1080971123422527516) (lf 13356032135) (lf 13356032135)) (node (lf 12685058213) (lf 9371783745845017919518) (lf 12685058213) (lf 12685058213)) (node (lf 135804653068439) (lf 111063962566726) (lf 135804653068439) (lf 135804653068439)) (lf 138005018534075)) (node (node (lf 7600842263877932630150) (lf 918841538044854318) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685058221) (lf 9371927876426256826426) (lf 12685058221) (lf 12685058221)) (lf 16980353243) (lf 3375385)) (node (node (lf 119307280507017) (lf 1135019269370642508) (lf 119307280507017) (lf 119307280507017)) (node (lf 14564270217) (lf 1146892) (lf 14564270217) (lf 14564270217)) (lf 16711999689) (lf 3359055)) (node (node (lf 12416524453) (lf 8855139800492854706200) (lf 12416524453) (lf 12416524453)) (node (lf 7583965261) (lf 115458787917846) (lf 7583965261) (lf 7583965261)) (lf 66528305913909) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 1080953530431176720) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594819598) (lf 7822176177757792567324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953392339) (lf 9076545771971115532324) (lf 120410953392339) (lf 120410953392339)) (lf 1684412239320891446)) (node (node (lf 1138699) (lf 981874339568369694) (lf 1138699) (lf 1138699)) (node (lf 1107989974220062870) (lf 7896107275837910876200) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384969) (lf 115462009143366) (lf 14564384969) (lf 14564384969)) (lf 14093884494345342271550)) (node (node (lf 936845489248256136) (lf 837769597188259894) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 17114325179) (lf 78074452492296) (lf 17114325179) (lf 17114325179)) (lf 14967070935) (lf 3260711)) (node (node (lf 2080563215) (lf 981902377450422358) (lf 2080563215) (lf 2080563215)) (node (lf 14832738507) (lf 91268994875406) (lf 14832738507) (lf 14832738507)) (lf 138554573144268) (lf 3440993))) (node (node (node (lf 2483101701) (lf 963859940656201752) (lf 2483101701) (lf 2483101701)) (node (lf 7583703087) (lf 9371846795140289593372) (lf 7583703087) (lf 7583703087)) (node (lf 16443482325) (lf 9076870031144286797860) (lf 16443482325) (lf 16443482325)) (lf 2039929)) (node (node (lf 42333143932933) (lf 927848736896958504) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416622761) (lf 9372026945722454507560) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 137455329034356) (lf 67626072694859) (lf 67626072694859)) (lf 3195139)) (node (node (lf 954862087519223940) (lf 927843788759089210) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1515697) (lf 91268592222216) (lf 1515697) (lf 1515697)) (lf 1827037) (lf 3408183)) (node (node (lf 2751766533) (lf 1144050655733727352) (lf 2751766533) (lf 2751766533)) (node (lf 114912858300615) (lf 135249460641806) (lf 114912858300615) (lf 114912858300615)) (lf 140203773255855) (lf 3539313))) (node (node (node (lf 2617434119) (lf 900809546141335580) (lf 2617434119) (lf 2617434119)) (node (lf 16174686353) (lf 7822176178857304195102) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 9224281855247157641254) (lf 119311441748119) (lf 119311441748119)) (lf 1702429936701104218)) (node (node (lf 43433863667727) (lf 963877534184423468) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124061) (lf 9298239972726016966702) (lf 4094124061) (lf 4094124061)) (lf 1810525) (lf 3244303)) (node (node (lf 7896026205551489900690) (lf 1080973872671359048) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8486466157489704943750) (lf 8781559980984648679432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 958501) (lf 3424585)) (node (node (lf 1384489) (lf 9297942718657935556624) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 7453223278585886048278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974481) (lf 3309947))) (node (node (node (lf 40133852274697) (lf 1144003926019784732) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 8855392005370522796062) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 135253218738246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298289549712696230074)) (node (node (lf 1187857) (lf 963865988708352046) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 9298239987019668127816) (lf 16980091053) (lf 16980091053)) (lf 14832803997) (lf 3490073)) (node (node (lf 3959676957) (lf 963883580894396494) (lf 3959676957) (lf 3959676957)) (node (lf 1486230763086635018) (lf 137448349712396) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16174882985) (lf 3277139)) (node (node (lf 6789194545579406164104) (lf 8855193843688383250456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448525) (lf 108861718052886) (lf 14027448525) (lf 14027448525)) (lf 7852433461) (lf 734170311808974864)))) (node (node (node (node (lf 1138823) (lf 1144003925214478352) (lf 1138823) (lf 1138823)) (node (lf 131404458746023) (lf 7895990175650529263644) (lf 131404458746023) (lf 131404458746023)) (node (lf 8929206032956583854226) (lf 115459727441956) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 140204444672231)) (node (node (lf 122891) (lf 1135014319085289502) (lf 122891) (lf 122891)) (node (lf 3825655833) (lf 7896134297435675148328) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 115462277578826) (lf 16711885013) (lf 16711885013)) (lf 140204578824415)) (node (node (lf 14161207443) (lf 918841538581725238) (lf 14161207443) (lf 14161207443)) (node (lf 12819226783) (lf 6124994647185017716744) (lf 12819226783) (lf 12819226783)) (lf 14967038159) (lf 3457321)) (node (node (lf 122608365592719) (lf 1135024766928781398) (lf 122608365592719) (lf 122608365592719)) (node (lf 14832738445) (lf 1163278) (lf 14832738445) (lf 14832738445)) (lf 1957999) (lf 3539297))) (node (node (node (lf 11074084997) (lf 1134996726496591896) (lf 11074084997) (lf 11074084997)) (node (lf 3288670225) (lf 7896134290838605381660) (lf 3288670225) (lf 3288670225)) (node (lf 65426915254295) (lf 115459861659686) (lf 65426915254295) (lf 65426915254295)) (lf 16712130805)) (node (node (lf 95118293082253) (lf 1080956280485314600) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622825) (lf 7822239238048180518958) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 9224317901636362715206) (lf 121510733439179) (lf 121510733439179)) (lf 3260675)) (node (node (lf 47832447000599) (lf 981891933633462330) (lf 47832447000599) (lf 47832447000599)) (node (lf 1728707) (lf 108860778528776) (lf 1728707) (lf 1728707)) (lf 1810641) (lf 3375425)) (node (node (lf 810740302977712260) (lf 7600743184681767469072) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912858267791) (lf 9076689875064563744782) (lf 114912858267791) (lf 114912858267791)) (lf 9372026984762365821102) (lf 3309943))) (node (node (node (lf 10134560903) (lf 927831143905607708) (lf 10134560903) (lf 10134560903)) (node (lf 20535787574) (lf 6715398556030482104350) (lf 20535787574) (lf 20535787574)) (node (lf 122609976631495) (lf 9076897053841562697766) (lf 122609976631495) (lf 122609976631495)) (lf 140204713140443)) (node (node (lf 113809185431691) (lf 1144008874291871788) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389107765) (lf 9298086854736732602422) (lf 8389107765) (lf 8389107765)) (lf 6241820749) (lf 3440913)) (node (node (lf 1253401) (lf 1144024267454660680) (lf 1253401) (lf 1253401)) (node (lf 12101460473106039095304) (lf 6051171644292049518604) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1892519) (lf 3195211)) (node (node (lf 10920724719606218145800) (lf 7822320286348798918672) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8781650092566125265038) (lf 7305658333195195957270) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147) (lf 3416479))) (node (node (node (lf 79791760605869319544422404) (lf 810737553727979550) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7986405399) (lf 6715398561528040243240) (lf 7986405399) (lf 7986405399)) (node (lf 1777753) (lf 134153975529546) (lf 1777753) (lf 1777753)) (lf 1711436586065559612)) (node (node (lf 10035389090457605750796) (lf 1135002774548742190) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228341807) (lf 8855401042256591503444) (lf 4228341807) (lf 4228341807)) (lf 9298154428528259072156) (lf 3293467)) (node (node (lf 6107160587) (lf 1117005968225271886) (lf 6107160587) (lf 6107160587)) (node (lf 8043708269824413548682) (lf 135249326424076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131956832010408) (lf 3391829)) (node (node (lf 97318390243469) (lf 7896026202248525037592) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432137) (lf 134150485868566) (lf 14027432137) (lf 14027432137)) (lf 136905641074869) (lf 756694357259911184)))) (node (node (node (node (lf 1204363) (lf 783715955561054232) (lf 1204363) (lf 1204363)) (node (lf 1071961176731410598) (lf 7379517370382741323804) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327672045651) (lf 111061680865316) (lf 64327672045651) (lf 64327672045651)) (lf 140204310421719)) (node (node (lf 13624254603) (lf 810740302842593320) (lf 13624254603) (lf 13624254603)) (node (lf 8120639541) (lf 7896161319033439420456) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 137452510462026) (lf 16711884953) (lf 16711884953)) (lf 140204310388927)) (node (node (lf 12147990681) (lf 963870386754863158) (lf 12147990681) (lf 12147990681)) (node (lf 516145) (lf 7453160220494521352200) (lf 516145) (lf 516145)) (lf 14966972575) (lf 3506479)) (node (node (lf 122058542669966) (lf 1117012565295038554) (lf 122058542669966) (lf 122058542669966)) (node (lf 61028197556295) (lf 134149948997646) (lf 61028197556295) (lf 61028197556295)) (lf 69826438094895) (lf 3309935))) (node (node (node (lf 1105927) (lf 756694358065217564) (lf 1105927) (lf 1105927)) (node (lf 11879702697) (lf 9298113862040845713436) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 134151559610406) (lf 52232641372183) (lf 52232641372183)) (lf 16712114393)) (node (node (lf 6346382602072256233604) (lf 783720904101576748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1007675) (lf 9371783754641110941742) (lf 1007675) (lf 1007675)) (lf 138003676356819) (lf 3326211)) (node (node (lf 100615985504407) (lf 1135014320964337722) (lf 100615985504407) (lf 100615985504407)) (node (lf 1468216364308684806) (lf 111059801817096) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 1990887) (lf 3506497)) (node (node (lf 1324083581899038726) (lf 7895909104260166680592) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 113813078204559) (lf 9002956941965119864846) (lf 113813078204559) (lf 113813078204559)) (lf 202317723713616) (lf 3424633))) (node (node (node (lf 11208351879) (lf 963859940924637212) (lf 11208351879) (lf 11208351879)) (node (lf 7852236853) (lf 7379517371482252951582) (lf 7852236853) (lf 7852236853)) (node (lf 118211661586583) (lf 1949806) (lf 118211661586583) (lf 118211661586583)) (lf 139105067032763)) (node (node (lf 113811198713999) (lf 837765199141748782) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 9298113876334496874550) (lf 12685107381) (lf 12685107381)) (lf 6241755165) (lf 3211543)) (node (node (lf 1261056277933662216) (lf 981896879892283468) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 14564270279) (lf 9002650696090946486284) (lf 14564270279) (lf 14564270279)) (lf 16577781959) (lf 3342667)) (node (node (lf 11879653543) (lf 8855391997673941401616) (lf 11879653543) (lf 11879653543)) (node (lf 5436465225) (lf 9076545764274534137878) (lf 5436465225) (lf 5436465225)) (lf 16846315731) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 900809546275553310) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015642742935) (lf 9297942731852075089960) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401625) (lf 134154512400466) (lf 5973401625) (lf 5973401625)) (lf 139105067245757)) (node (node (lf 97316511015053) (lf 900818892459933748) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228309023) (lf 9372081013107238862932) (lf 4228309023) (lf 4228309023)) (lf 8523604059) (lf 3359007)) (node (node (lf 1270064576834289674) (lf 963886879429279828) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 1679437) (lf 82472901722126) (lf 1679437) (lf 1679437)) (lf 1925323) (lf 3539285)) (node (node (lf 12684992677) (lf 9298239960631389061144) (lf 12684992677) (lf 12684992677)) (node (lf 14027399313) (lf 9002920917566147346454) (lf 14027399313) (lf 14027399313)) (lf 1135041812513849524) (lf 819744752043212816))))) (node (node (node (node (node (lf 90119) (lf 954852740864573456) (lf 90119) (lf 90119)) (node (lf 26941189316623) (lf 9371657643955939688476) (lf 26941189316623) (lf 26941189316623)) (node (lf 185823237144659) (lf 9224480004834669281302) (lf 185823237144659) (lf 185823237144659)) (lf 69826975031351)) (node (node (lf 7379454317793297612932) (lf 954870333990141982) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1107989974287311014) (lf 9297978760649094119464) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973286937) (lf 137454926381166) (lf 5973286937) (lf 5973286937)) (lf 69827243729007)) (node (node (lf 114910844559497) (lf 1080962877555081268) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819325111) (lf 6051171642093026263048) (lf 12819325111) (lf 12819325111)) (lf 8523604047) (lf 3522847)) (node (node (lf 14832607389) (lf 1135023665269669972) (lf 14832607389) (lf 14832607389)) (node (lf 1495245659191222284) (lf 90169483231246) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 16980517037) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 900809545872900120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719405) (lf 7896107269240841109532) (lf 3288719405) (lf 3288719405)) (node (lf 14832804051) (lf 8781559996377811468324) (lf 14832804051) (lf 14832804051)) (lf 9150697582724241866934)) (node (node (lf 24740957921293) (lf 918826693899681832) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 9298122875837170237480) (lf 12416639145) (lf 12416639145)) (node (lf 6241869899) (lf 134156391448686) (lf 6241869899) (lf 6241869899)) (lf 1148555359906676926)) (node (node (lf 810733705035399300) (lf 1144014371850010678) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564849) (lf 90169080578056) (lf 1564849) (lf 1564849)) (lf 761945) (lf 3326259)) (node (node (lf 29140078370853) (lf 1135039060579942512) (lf 29140078370853) (lf 29140078370853)) (node (lf 100948774286038799349235726) (lf 115458251046926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203907735727) (lf 3457393))) (node (node (node (lf 1543626759) (lf 819744752848519196) (lf 1543626759) (lf 1543626759)) (node (lf 16174686381) (lf 6420223629252828135454) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215052822) (lf 9076689888258703278118) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 69827377979483)) (node (node (lf 25840603766799) (lf 927836092177694764) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548349) (lf 9298113871936450363438) (lf 1548349) (lf 1548349)) (lf 1126021967399051466) (lf 3547567)) (node (node (lf 118209782210711) (lf 963880282359513160) (lf 118209782210711) (lf 118209782210711)) (node (lf 7896134315035445444742) (lf 137448081276936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1990819) (lf 3260743)) (node (node (lf 8486285992611741450374) (lf 7600815242275805528080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609439662223) (lf 6125057705276382412822) (lf 122609439662223) (lf 122609439662223)) (lf 16175194321) (lf 3219847))) (node (node (node (lf 1122313) (lf 1116982328255512604) (lf 1122313) (lf 1122313)) (node (lf 16443220149) (lf 8855337962174994251806) (lf 16443220149) (lf 16443220149)) (node (lf 135804116066455) (lf 115462009143366) (lf 135804116066455) (lf 135804116066455)) (lf 138004481663163)) (node (node (lf 7600842271574581174410) (lf 927837191689322542) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12685058205) (lf 9298086864632337252424) (lf 12685058205) (lf 12685058205)) (lf 14832853149) (lf 3408153)) (node (node (lf 119309428007063) (lf 1144026466477916236) (lf 119309428007063) (lf 119309428007063)) (node (lf 972891882211819656) (lf 111060070252556) (lf 972891882211819656) (lf 972891882211819656)) (lf 16711999657) (lf 3457359)) (node (node (lf 11342749833) (lf 6420178589958019465240) (lf 11342749833) (lf 11342749833)) (node (lf 7583965257) (lf 130851950936086) (lf 7583965257) (lf 7583965257)) (lf 8389566549) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 1116982327450206224) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 9297915703657241051164) (lf 131403519221927) (lf 131403519221927)) (node (lf 120410953375891) (lf 1343524) (lf 120410953375891) (lf 120410953375891)) (lf 1684415537855774774)) (node (node (lf 1006739467) (lf 1080953531370700830) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 8855337967672552390696) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 130855172161606) (lf 16711885015) (lf 16711885015)) (lf 140204578889967)) (node (node (lf 936845489248239752) (lf 900819991971561526) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819292335) (lf 7305550239107557474312) (lf 12819292335) (lf 12819292335)) (lf 14967070927) (lf 3309863)) (node (node (lf 10551960982613777367054) (lf 1080981569252753494) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 121509793849485) (lf 7305658328797149446158) (lf 121509793849485) (lf 121509793849485)) (lf 138554573144236) (lf 3473761))) (node (node (node (lf 2483134469) (lf 981874339165716504) (lf 2483134469) (lf 2483134469)) (node (lf 3288703017) (lf 7822338307344378200092) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269854716114) (lf 9224443983734231646244) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 13872496543863466033208)) (node (node (lf 42334217805837) (lf 954855490918711336) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 9372080988917983051816) (lf 12416622745) (lf 12416622745)) (node (lf 6107586635) (lf 137455463252086) (lf 6107586635) (lf 6107586635)) (lf 3219847)) (node (node (lf 1237015) (lf 954865386523361338) (lf 1237015) (lf 1237015)) (node (lf 104466222612656) (lf 9002758780282980319240) (lf 104466222612656) (lf 104466222612656)) (lf 1827033) (lf 3424567)) (node (node (lf 3557072901) (lf 1144052854756982908) (lf 3557072901) (lf 3557072901)) (node (lf 131405666967755) (lf 137448483930126) (lf 131405666967755) (lf 131405666967755)) (lf 9372026984762366017742) (lf 3211639))) (node (node (node (lf 4764917767) (lf 900827138327379996) (lf 4764917767) (lf 4764917767)) (node (lf 3959873589) (lf 7895963155152276619294) (lf 3959873589) (lf 3959873589)) (node (lf 135804250415303) (lf 9076743931454231822374) (lf 135804250415303) (lf 135804250415303)) (lf 1702428837122097210)) (node (node (lf 81605370651179753903570950) (lf 981879287706239020) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389107771) (lf 8043618184630142189620) (lf 8389107771) (lf 8389107771)) (lf 6241869909) (lf 3293455)) (node (node (lf 7896026202252887867526) (lf 1117002669690388552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1646665) (lf 9002920909869565952008) (lf 1646665) (lf 1646665)) (lf 1958119) (lf 3457353)) (node (node (lf 26940786663461) (lf 7379517363785671557136) (lf 26940786663461) (lf 26940786663461)) (node (lf 8191291231262545068174) (lf 8781388851895389683734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1974449) (lf 3342715))) (node (node (node (lf 40134926016521) (lf 756694358199435294) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655847) (lf 9298113863140357341214) (lf 3825655847) (lf 3825655847)) (node (lf 9076770979996205891734) (lf 137452242026566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9372076526007534436538)) (node (node (lf 9346855575561) (lf 981880387217866798) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091037) (lf 9298113888429124780108) (lf 16980091037) (lf 16980091037)) (lf 16980353229) (lf 3522841)) (node (node (lf 6107160605) (lf 963883583041880142) (lf 6107160605) (lf 6107160605)) (node (lf 1486237360156401674) (lf 108861046964236) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 16711753897) (lf 3293523)) (node (node (lf 1417261) (lf 9297915701458217795608) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 111060741341206) (lf 14027448521) (lf 14027448521)) (lf 139104933028083) (lf 878285499884830736)))) (node (node (node (node (lf 1204359) (lf 734172511369134104) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 9297942725255005323292) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 130852890460196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140204444672215)) (node (node (lf 5033287691) (lf 1144003926154002462) (lf 5033287691) (lf 5033287691)) (node (lf 8120639543) (lf 8855364989270316662824) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 130855440597066) (lf 14564368537) (lf 14564368537)) (lf 140204578824383)) (node (node (lf 10537345171) (lf 927841589735833654) (lf 10537345171) (lf 10537345171)) (node (lf 17114325167) (lf 82472499068936) (lf 17114325167) (lf 17114325167)) (lf 17114587351) (lf 3522857)) (node (node (lf 104464276177038) (lf 1144031964036055126) (lf 104464276177038) (lf 104464276177038)) (node (lf 990906280989769868) (lf 111060204470286) (lf 990906280989769868) (lf 990906280989769868)) (lf 69826572574799) (lf 3211631))) (node (node (node (lf 1155205) (lf 1144003925751349272) (lf 1155205) (lf 1155205)) (node (lf 7583703081) (lf 8855364982673246896156) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 137450094542886) (lf 65426781003847) (lf 65426781003847)) (lf 136905775554777)) (node (node (lf 112710479126669) (lf 1116985077504344104) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622809) (lf 7600896323561772761134) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 9076870049835984470086) (lf 138003542139091) (lf 138003542139091)) (lf 3285391)) (node (node (lf 47832447049751) (lf 1080966176089964602) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 134149546344456) (lf 1630279) (lf 1630279)) (lf 1777873) (lf 3408193)) (node (node (lf 810742502000967812) (lf 7822104113566684741648) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 131405666967695) (lf 7748542316153569624078) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762097385646) (lf 3342711))) (node (node (node (lf 11208302727) (lf 927848736091652124) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 6862999530218191224862) (lf 1482805) (lf 1482805)) (node (lf 135804653068499) (lf 1622086) (lf 135804653068499) (lf 135804653068499)) (lf 140204713140411)) (node (node (lf 113809185431687) (lf 810743601377476654) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094009373) (lf 9371873831031705026614) (lf 4094009373) (lf 4094009373)) (lf 8389369941) (lf 3457297)) (node (node (lf 1261056275853262856) (lf 1144024269602144328) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1477229061658451976) (lf 78074720927756) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 16577847527) (lf 3244363)) (node (node (lf 10920724719606218129416) (lf 8855337954478412857360) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8781650092016033906830) (lf 7453232285785140805654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662547) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 819744752982736926) (lf 92918464454791) (lf 92918464454791)) (node (lf 65424633159703) (lf 7379481348182792060968) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 135253487173706) (lf 5973401685) (lf 5973401685)) (lf 1711436585662906428)) (node (node (lf 10035389090457605750792) (lf 1144009973803499566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228341791) (lf 9298122900026426048596) (lf 4228341791) (lf 4228341791)) (lf 1826911) (lf 3391773)) (node (node (lf 6107389983) (lf 1135020366734786638) (lf 6107389983) (lf 6107389983)) (node (lf 8634004080183119200394) (lf 137448349712396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136354878521512) (lf 3424597)) (node (node (lf 11879686309) (lf 7822320290746845429784) (lf 11879686309) (lf 11879686309)) (node (lf 16174948557) (lf 135249997512726) (lf 16174948557) (lf 16174948557)) (lf 1135043461982863572) (lf 774708755769425936)))) (node (node (node (node (lf 1335435) (lf 810737553325326360) (lf 1335435) (lf 1335435)) (node (lf 1071953480082833550) (lf 7822239228152575868956) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262711230546) (lf 130852890460196) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204310192311)) (node (node (lf 13624270987) (lf 819747502097350696) (lf 13624270987) (lf 13624270987)) (node (lf 3825541145) (lf 8855392010868080934952) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 130855977467986) (lf 1794139) (lf 1794139)) (lf 140204310257855)) (node (node (lf 14295474329) (lf 981884785264377910) (lf 14295474329) (lf 14295474329)) (node (lf 466993) (lf 8781325793804024987656) (lf 466993) (lf 466993)) (lf 17114587295) (lf 3195187)) (node (node (lf 999903581552427150) (lf 1135026963804553306) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 43435743043599) (lf 135249460641806) (lf 43435743043599) (lf 43435743043599)) (lf 1648379043718479918) (lf 3342703))) (node (node (node (lf 1006706695) (lf 774708756574732316) (lf 1006706695) (lf 1006706695)) (node (lf 11879702673) (lf 9371900838335818137628) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907479) (lf 135251071254566) (lf 65427317907479) (lf 65427317907479)) (lf 16712114361)) (node (node (lf 7526974222789667537028) (lf 819749701120606252) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12752224443) (lf 8855337970971087274030) (lf 12752224443) (lf 12752224443)) (lf 138003676356811) (lf 3350935)) (node (node (lf 118208171548823) (lf 1144016570873266234) (lf 118208171548823) (lf 118208171548823)) (node (lf 1468220762355195910) (lf 115457848393736) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1892547) (lf 3522881)) (node (node (lf 1324087979945549830) (lf 8855139796094808195088) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 131406606491851) (lf 9076743918260092289038) (lf 131406606491851) (lf 131406606491851)) (lf 202317723713584) (lf 3449251))) (node (node (node (lf 13355835527) (lf 963877533110681628) (lf 13355835527) (lf 13355835527)) (node (lf 7852171301) (lf 7822239229252087496734) (lf 7852171301) (lf 7852171301)) (node (lf 135804116164759) (lf 1998964) (lf 135804116164759) (lf 135804116164759)) (lf 140204578857179)) (node (node (lf 113811198828687) (lf 900815593925050414) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 9371900852629469298742) (lf 12685107373) (lf 12685107373)) (lf 8389369885) (lf 3277079)) (node (node (lf 10268893321) (lf 1080976071694614604) (lf 10268893321) (lf 10268893321)) (node (lf 119310502125705) (lf 82472767504396) (lf 119310502125705) (lf 119310502125705)) (lf 16577781927) (lf 3391821)) (node (node (lf 12416524455) (lf 9298113855443775946768) (lf 12416524455) (lf 12416524455)) (node (lf 7583965263) (lf 1228822) (lf 7583965263) (lf 7583965263)) (lf 2007157) (lf 3359103))) (node (node (node (lf 110512261243017) (lf 900827138461597726) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505322663) (lf 9371729708147047514152) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 135254024044626) (lf 5973385289) (lf 5973385289)) (lf 16980598973)) (node (node (lf 114908697059469) (lf 927840490224205876) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341879) (lf 9298239994716249522262) (lf 8523341879) (lf 8523341879)) (lf 6376087583) (lf 3408159)) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 44535388921869) (lf 7305586271203111387150) (lf 44535388921869) (lf 44535388921869)) (lf 16846282987) (lf 3359063)) (node (node (lf 11611185293) (lf 6641539521041959993372) (lf 11611185293) (lf 11611185293)) (node (lf 16174948497) (lf 9076707893861119770646) (lf 16174948497) (lf 16174948497)) (lf 2023543) (lf 837759150552727568))))) (node (node (node (node (node (lf 141837671120900) (lf 963859940119330832) (lf 141837671120900) (lf 141837671120900)) (node (lf 61026049777679) (lf 6715371533333206204444) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823505580115) (lf 91270471270436) (lf 185823505580115) (lf 185823505580115)) (lf 1684415537923154006)) (node (node (lf 7379454317793767399558) (lf 963859941058854942) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1107989974287310998) (lf 9371765736944066543656) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901657) (lf 137455329034356) (lf 8120901657) (lf 8120901657)) (lf 14093884496544902398014)) (node (node (lf 936828446616682632) (lf 1116991674574110772) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819325103) (lf 6124958618387998687240) (lf 12819325103) (lf 12819325103)) (lf 6375989279) (lf 3211559)) (node (node (lf 120958896808076) (lf 1135023667417153620) (lf 120958896808076) (lf 120958896808076)) (node (lf 14027432139) (lf 90169483231246) (lf 14027432139) (lf 14027432139)) (lf 16174915757) (lf 3375457))) (node (node (node (lf 1089541) (lf 927831143637172248) (lf 1089541) (lf 1089541)) (node (lf 3288719401) (lf 8855337961075482624028) (lf 3288719401) (lf 3288719401)) (node (lf 16443416787) (lf 9224281854147646013476) (lf 16443416787) (lf 16443416787)) (lf 9372063017957162926262)) (node (node (lf 42333143965709) (lf 918841537642201128) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 9371909852132142661672) (lf 12416639129) (lf 12416639129)) (node (lf 6376087635) (lf 135255903092846) (lf 6376087635) (lf 6376087635)) (lf 1148553160883421374)) (node (node (lf 954848893111255172) (lf 900822190994817082) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1548473) (lf 8781388844198808289288) (lf 1548473) (lf 1548473)) (lf 729169) (lf 3424565)) (node (node (lf 29139809902597) (lf 1144046257687216240) (lf 29139809902597) (lf 29139809902597)) (node (lf 100949364644900102929465358) (lf 130851414065166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507191861423) (lf 3482023))) (node (node (node (lf 2617368583) (lf 878301993364799516) (lf 2617368583) (lf 2617368583)) (node (lf 11879653521) (lf 7379454321087469649950) (lf 11879653521) (lf 11879653521)) (node (lf 119311441748167) (lf 7748542329347709157414) (lf 119311441748167) (lf 119311441748167)) (lf 69827377979451)) (node (node (lf 43432789811215) (lf 927848737165393964) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124085) (lf 9371900848231422787630) (lf 4094124085) (lf 4094124085)) (lf 1126020867820241098) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 963880284506996808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8486430125394151096454) (lf 8781541966586139164680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1597603) (lf 3293511)) (node (node (lf 8486322021408760414342) (lf 8855193839290336739344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 90170020102166) (lf 131405532684431) (lf 131405532684431)) (lf 16175194289) (lf 3244411))) (node (node (node (lf 40133852209157) (lf 1134996726765027356) (lf 40133852209157) (lf 40133852209157)) (node (lf 16443154597) (lf 9298059819944828796958) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061571270) (lf 130855172161606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9372081034555501134042)) (node (node (lf 7600842271574581174406) (lf 927848737299611694) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16980091061) (lf 9298113886230101524552) (lf 16980091061) (lf 16980091061)) (lf 14832804045) (lf 3424537)) (node (node (lf 14563877001) (lf 954876381639639118) (lf 14563877001) (lf 14563877001)) (node (lf 1663051) (lf 130851279847436) (lf 1663051) (lf 1663051)) (lf 16712081609) (lf 3195219)) (node (node (lf 11879653513) (lf 7600770210677578252312) (lf 11879653513) (lf 11879653513)) (node (lf 5436416017) (lf 135249997512726) (lf 5436416017) (lf 5436416017)) (lf 8389566517) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 1134996725959720976) (lf 1335429) (lf 1335429)) (node (lf 131403519221903) (lf 9371702679952213475356) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 108862657576996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204444672243)) (node (node (lf 106507) (lf 1116982328389730334) (lf 106507) (lf 106507)) (node (lf 3825655861) (lf 9298059825442386935848) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 134153707094086) (lf 14564384921) (lf 14564384921)) (lf 140204578889951)) (node (node (lf 1237139) (lf 900827140072210486) (lf 1237139) (lf 1237139)) (node (lf 12819292319) (lf 9002650693891923230728) (lf 12819292319) (lf 12819292319)) (lf 17114587355) (lf 3326247)) (node (node (lf 105014031999119) (lf 1117010366271782998) (lf 105014031999119) (lf 105014031999119)) (node (lf 13758980237) (lf 7453232281387094294542) (lf 13758980237) (lf 13758980237)) (lf 131957100478636) (lf 3490145))) (node (node (node (lf 9463472261) (lf 1080953530968047640) (lf 9463472261) (lf 9463472261)) (node (lf 3288702993) (lf 9298077833243826683932) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1359910) (lf 1761367) (lf 1761367)) (lf 1693419988264353848)) (node (node (lf 95117487743115) (lf 963862690173468712) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622837) (lf 6863008546213539004462) (lf 16711622837) (lf 16711622837)) (node (lf 8255135827) (lf 7748542346939895201862) (lf 8255135827) (lf 8255135827)) (lf 3227907)) (node (node (lf 30238650343447) (lf 963872585778118714) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630403) (lf 9076545756577952743432) (lf 1630403) (lf 1630403)) (lf 1827025) (lf 3506487)) (node (node (lf 99517413531813) (lf 5829855753602429288464) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912858300559) (lf 7748524301755060109326) (lf 114912858300559) (lf 114912858300559)) (lf 9372026984762366017710) (lf 3252619))) (node (node (node (lf 4765048839) (lf 918823944650850332) (lf 4765048839) (lf 4765048839)) (node (lf 20535754804) (lf 8855193846986918133790) (lf 20535754804) (lf 20535754804)) (node (lf 119311441649815) (lf 9224317884044176670758) (lf 119311441649815) (lf 119311441649815)) (lf 1702429936633724986)) (node (node (lf 81605370723237347941498886) (lf 1080958479508570156) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094074925) (lf 9371783759039157452854) (lf 4094074925) (lf 4094074925)) (lf 6241869901) (lf 3375377)) (node (node (lf 7896026205551489900678) (lf 1135017068199903304) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 48933166964745) (lf 9076707886164538376200) (lf 48933166964745) (lf 48933166964745)) (lf 2023655) (lf 3490121)) (node (node (lf 31338833174565) (lf 9297978747454954586128) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781587041621250719886) (lf 9076536757075279380502) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16174948529) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 774708756708950046) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691307031) (lf 9298239963929923944478) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061472918) (lf 115462277578826) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436586065756252)) (node (node (lf 10035244958226898321416) (lf 1080959579020197934) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1564735) (lf 8855392031758801862734) (lf 1564735) (lf 1564735)) (lf 14832738461) (lf 3244315)) (node (node (lf 6107389981) (lf 981897979403911246) (lf 6107389981) (lf 6107389981)) (node (lf 1486237360290619402) (lf 111060070252556) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 136355549855944) (lf 3342675)) (node (node (lf 26941055082509) (lf 7895981166252251250712) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948559) (lf 115458787917846) (lf 16174948559) (lf 16174948559)) (lf 139104933028053) (lf 734172510832263184)))) (node (node (node (node (lf 1335431) (lf 734173610880778264) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 6862999529118679597084) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 135250937036836) (lf 1744981) (lf 1744981)) (lf 140204444672183)) (node (node (lf 614411) (lf 774711505823563816) (lf 614411) (lf 614411)) (node (lf 3825639465) (lf 9298086847040151207976) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 134153975529546) (lf 16711885001) (lf 16711885001)) (lf 140204578693311)) (node (node (lf 12147957907) (lf 927848737836482614) (lf 12147957907) (lf 12147957907)) (node (lf 17114325151) (lf 82472499068936) (lf 17114325151) (lf 17114325151)) (lf 14967038111) (lf 3375405)) (node (node (lf 122056462221454) (lf 1144031966183538774) (lf 122056462221454) (lf 122056462221454)) (node (lf 1695823) (lf 115458251046926) (lf 1695823) (lf 1695823)) (lf 69826572574767) (lf 3244399))) (node (node (node (lf 11074117765) (lf 734173611149213724) (lf 11074117765) (lf 11074117765)) (node (lf 7583703057) (lf 7896161312436369653788) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 111061815083046) (lf 47834326425623) (lf 47834326425623)) (lf 16712130777)) (node (node (lf 112711552868493) (lf 1134999476013858856) (lf 112711552868493) (lf 112711552868493)) (node (lf 9150418326558640242840) (lf 7896044228741662457902) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003542139083) (lf 9076897093423981297774) (lf 138003542139083) (lf 138003542139083)) (lf 3293443)) (node (node (lf 10256777044238889312262) (lf 1116994973108994106) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 47834058006599) (lf 135249057988616) (lf 47834058006599) (lf 47834058006599)) (lf 122060556402896) (lf 3440961)) (node (node (lf 1368103) (lf 7895891089861657165840) (lf 1368103) (lf 1368103)) (node (lf 122609439695047) (lf 8781559984283183562766) (lf 122609439695047) (lf 122609439695047)) (lf 9372022478413690945710) (lf 3375481))) (node (node (node (lf 13355786375) (lf 954852741669879836) (lf 13355786375) (lf 13355786375)) (node (lf 3825639461) (lf 8043591150937750011934) (lf 3825639461) (lf 3825639461)) (node (lf 122609976631447) (lf 1654858) (lf 122609976631447) (lf 122609976631447)) (lf 139105067229403)) (node (node (lf 96217938927759) (lf 819750800632234030) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 7896161326730020814902) (lf 8389107757) (lf 8389107757)) (lf 6241820701) (lf 3490065)) (node (node (lf 1261056277933662230) (lf 927853684363739212) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 14027399367) (lf 78074720927756) (lf 14027399367) (lf 14027399367)) (lf 16040911047) (lf 3260747)) (node (node (lf 92919941079177) (lf 9298059812248247402512) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 7748380190965030502422) (lf 1712209) (lf 1712209)) (lf 16846348531) (lf 3473789))) (node (node (node (lf 92918464454789) (lf 837759151492251678) (lf 92918464454789) (lf 92918464454789)) (node (lf 93696104730989123407757334) (lf 7822203205952626606120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 137452510462026) (lf 5973401673) (lf 5973401673)) (lf 16980599029)) (node (node (lf 10035389090457605734408) (lf 819754099167117364) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8523341883) (lf 9298239993616737894484) (lf 8523341883) (lf 8523341883)) (lf 6376087639) (lf 3440925)) (node (node (lf 6107389963) (lf 1135020368882270286) (lf 6107389963) (lf 6107389963)) (node (lf 8634058123378647646346) (lf 6124994650483552600078) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1958123) (lf 3473749)) (node (node (lf 11879686285) (lf 9298059816646293913624) (lf 11879686285) (lf 11879686285)) (node (lf 14027432081) (lf 7453376400973216923670) (lf 14027432081) (lf 14027432081)) (lf 1135043461982863540) (lf 783715955024183312)))) (node (node (node (node (lf 1597579) (lf 819744752580083736) (lf 1597579) (lf 1597579)) (node (lf 1071961176731410574) (lf 8855256896282189807644) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1531287651155116117) (lf 135250937036836) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 9372063017957968363734)) (node (node (lf 111060205011083) (lf 837761900606865448) (lf 111060205011083) (lf 111060205011083)) (node (lf 8120639529) (lf 9298113868637915480104) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978131) (lf 134154512400466) (lf 67626206978131) (lf 67626206978131)) (lf 1148555360443678942)) (node (node (lf 14295441541) (lf 1080963977066709046) (lf 14295441541) (lf 14295441541)) (node (lf 1441185969646010416) (lf 9002686722688942260232) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 778333) (lf 3227955)) (node (node (lf 1351843) (lf 1144034163059310682) (lf 1351843) (lf 1351843)) (node (lf 61028197556239) (lf 137448483930126) (lf 61028197556239) (lf 61028197556239)) (lf 1648386740299874350) (lf 3375473))) (node (node (node (lf 1543577607) (lf 783715955829489692) (lf 1543577607) (lf 1543577607)) (node (lf 16174686383) (lf 9298239962830412316700) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 137450094542886) (lf 65426780905495) (lf 65426780905495)) (lf 16711884985)) (node (node (lf 7527046280383705464964) (lf 837764099630121004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 137451705696443) (lf 9298059828740921819182) (lf 137451705696443) (lf 137451705696443)) (lf 138003407855819) (lf 3449251)) (node (node (lf 118209782161559) (lf 927851485340483656) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468220762757849094) (lf 130851011411976) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1892515) (lf 3547567)) (node (node (lf 1324087980348203014) (lf 9297861653864642740240) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 122609439694991) (lf 9003083042754686468110) (lf 122609439694991) (lf 122609439694991)) (lf 1657386792661942320) (lf 3473785))) (node (node (node (lf 11208417415) (lf 981874339434151964) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950966136868) (lf 8043618172535514284062) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804653068487) (lf 2015350) (lf 135804653068487) (lf 135804653068487)) (lf 140204578791643)) (node (node (lf 6420178585566483398790) (lf 900827139535339566) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685107357) (lf 9298239977124063477814) (lf 12685107357) (lf 12685107357)) (lf 14832853205) (lf 3293463)) (node (node (lf 12416393367) (lf 1117004868713644108) (lf 12416393367) (lf 12416393367)) (node (lf 13490512009) (lf 82472767504396) (lf 13490512009) (lf 13490512009)) (lf 15503777959) (lf 3440973)) (node (node (lf 11342766217) (lf 9298122862643030704144) (lf 11342766217) (lf 11342766217)) (node (lf 5436465169) (lf 108861718052886) (lf 5436465169) (lf 5436465169)) (lf 68727597867093) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 918823944785068062) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 135802505322647) (lf 7379517376979811090472) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 137453047332946) (lf 8120901717) (lf 8120901717)) (lf 16980549853)) (node (node (lf 114908697059465) (lf 954862087988478004) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228243487) (lf 9372081028500401651824) (lf 4228243487) (lf 4228243487)) (lf 6376054863) (lf 3440927)) (node (node (lf 1279072875734867980) (lf 981901277938794580) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 51132458688525) (lf 7453160223793056235534) (lf 51132458688525) (lf 51132458688525)) (lf 16040943819) (lf 3408215)) (node (node (lf 12684992653) (lf 7822131141761518780444) (lf 12684992653) (lf 12684992653)) (node (lf 8855378520966094717072) (lf 9076743922658138800150) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 69827109511255) (lf 900809545336029200))))))
set_option maxRecDepth 524288 in
private def p28152 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc41bb41c78342071a0e4c1a10391070e0d081c28363067c0d841b5833e06d26aac2e91aa91cfe0298d968e6f074c18f87370e231ef438847338e660c7a39ec31f0e7e1cf2707c557078e0f5602e8d68800b10d425583d5000a30c61b78d2b08110f5621a84ab19ed0f3e1038c3084430f5429783ce843b087419282208e1f013c38747a587d214a43c687a70f4a3612693c5db0a9133260248cc88eb3193c69387588d671acc0034e0d81da033a705ccc30e39382625784069c0f09ac2178dca9a47348c0df46cd8f0a1b32702c43f067d380e25784088d5f1abc00347838eca1e9c3c14e01867e182c3a287b18f321ec23e4c7990f911ebe012811f02911e5e3d7879699a7334c1b74dff812e37f6258836e9bf706fc35bc0070d6e1c326bcc2bb1af1372e0278dca9bf31ebc3cb859e9bef193c68684088f8b0cfc3a0c0070e821f143554df584e21ab26f9c6850b3d1e563e287949b97341c0df4089885e0cfa043c0890012021a376cdcb0dd937c612181088f3716741b58cd10f3537be28786a69bdb14542334deb87fa092c0854de987e6379e27085369bcb0b643394de38a3a0c5c35386a50bae153c69a4de18916144c6efc3ed0a6d37762b385690105376e1f083849bb30f640658da58a5236940c6435188fa0d426ebc47b0262055a0d9c039036537560538dd389b605fa6e8c4d50bd219d26e7c5d50666044421384128dab14a436a81568e1f1c3c0de4dcd86aa1b6636c8dcb8e7e1d426e4c7a90daf1e4436b4dc7846e0fa40794dc58ba236ae2a785489aff0b6426e8d7f1b551be63c886f89b8717442a4434b865e15441a54cc1865e15442a44705865e044c2ea8cc08d8b1b143824d0f9a1e17026e0c7d50d7f1afc3ba841c9b070b6426e86711b0618b26dfc6bf0eea107a6dec2d909ba05fa6ddc29b090e055a389c7a70e2536e618f81590e6e1b9e3de86e69b6f1cdc18f4db58aee16b26b5cd6b063d1f7e2a685708ef3056c07b86d38dce1ef436946c38d861de2394c7df0e5136ce3e086eb8f221baa6d8c22b0b8136be04e805b004936b609f81689b570b640bf4da9822210426d3c52901e61b043c64da58df61e1a36ac6e70f7a1e2a360c6c10da9368e3cf86fb8fbe1bea6d0c54d0b5d36066c087748deb056c37a817e9b3f1c743d6c7c50f5936760278d9b837a36663858721049d365e0ae810f0299365629f856e815f02bc0124d93833e06ca6c8c1230be9363e36286d89b1b099c01c81b48deb1bd43e986e49b171b043d24d898f7e1d363d3874c80eb01d40124d878e961ef43d147158d8a1c526c2c23707d217026c1c7b90fa31f4c3e84d818f7a1f522dac2350b8116ce2da85390b6535fe37c86c30fb219d26bec09506d535ee204876b800e1dac3cc86b29a0b15542d647c38aae35a2039c00700e61aa4363c7c30d8d1c3e3878d05067935e613786ac9aef116c6b44d7580c235a26b9c5190a6d35c627281869adf0c240cd4d578c4e355a6b6c241035e07aa6b5c7bb0e6d35a6197834a9acf0fcc1b24d538a52354c20f4d638a52358c3434d658a521a2c6b1c7dd0f0d358627289f09abf0c346af4a87863e2a1c39b4d5f8476070410c4d599ab2130265cc32b064632e24f2c0c9018e27926aec5d30a91356e16d82bc93e3143429b49e793ce03144f847358e6a0c7a6acc40f0822176c2624d5783d6154c0e44d4d9a9a0c7a313c19f034207aa311c6230a76189a66fc5d70c3d1b6e66f86da950f18bc3ddc6bf0f7529ce543830114e5355627780b9030d354e3c487738fa61dca3c7c6c30f1e14a26a8c52d0799353e1478605063e1a2c6a6c7330fbb1f7c3ee4d4b86e21302614c7c50db5309e61484ad184d35262038d4782f61da4377c7af0ddd35162bc85909a87090417181af04011c9e3de87269a83175c2a44d3f835e34f617182689a770aac0924d398abe152269bc2e304820cb269ac5790a9134ce28884c09a631a542d74d2f860a0af2696c57d1a49065618481949a571d543b44d29800605ec32686f31a4f1e143e54d258aae152268ac2d91a29348e0688d218e121b2e3d786ca9a3f00a45b14d1d8a021a2a68dc5550a9134662a6868d0c511ac636586b10e1206ea1a1c32f0685345e282868a9a2b137418f817f0e6a344e3e986f49a2316fc687c31f0f4a1e9c39c46b5800605ec37886b50eae0dba686c7690f8f1ebc3e3477d8fbe1df2685c79f0ec71f7c3b14d098aaa189236ec7990db91d1e3c287468d73001c35bc6b90d6d1af635e870e9a0f1c3c19f8d058d7a1d22364c7c50d911ab635681be9a07116c03081509a03072c0de4cff8072009267eccf5067d33ee2a6854899f310d467bc33f081233d63a087c50ecd1d563d7875499e709c41294cf184e210d46724cef80a60092676c25119c6101a3b6c7850ed933ae3cc876a99d3013c0de4ce7821e0092672c40904a6338e3b687850e4533860238207037d337e3e2871c8e0f06f4356c7070d5a1c741294cdd807204aa66dc71d0f8a012c38381bc99b332fc38e4cd784aa094266ac25d04a11c863cc872099a7001c3aa87af0d5d333604c8ccc99a31e143ac4ccf812e0dba666c05d0049332e1cd8cc986de0cfc6618752998f02640288024998b02640124cc38f8a1d02660c45b082932fe3e28706997b0e6c19f4cbb809e06fa65cc1a10431) (q (ReplayFast.packedGroup 6 0x3be42094cef806233ba7b3c57f06f1331e0178cc69a1b101c686864c9ecb14341bb4f6383b215ca673c05919cd3d860ec81c69ebf10e46fb4d058d1a34127aec43919c93d6e21b826f19c93d661a681cb0ae93d5e31985f69b6f1b9c6db4f5585b219c27a9c6330ae93d4672482529e9f0aac15181c69d8300dc0fe81b481cf137c2858ec081cb039400980e69e9b0d7c02b83469be301fc04283fb1be13d2e024839d0f893d26042807f1e8f122c1fd85369e8b08dc1f485be8da70cbc19885a307de0f2a238c2a1090e056436980f488db11c4296846c9e87031417f818c9e830a843164f3f8a3a06720cac1950612066c22b851108293cf6248848906913cee2af8063098e131428684531ad107e6295853307a107d60fd81f5065907ce0f981f906593ce618885151e6f18743534f35813a0eec1ba45b39ad216c42d9857d1dc53cce2a985729e6315746a04f2f8afe0f041ba4f2d886e1012795c3fb0ae53ca61f8850d07a53c9e2a981c69e4b00dc1c781fd017d3c8e0eb803300aa154c7298d931d5a3c860e3830d0546398278fc3170a3a066a749c3151d253c7628c8f1b86221a8a783c50b1e0d3c6628b8e869e2f155c2d841e1806607846c94efd80c63bf2789c03303ae3c4a78ac05b0ab208540e44f1383620b8c6c94f1180c635a2787c4ab08113c3628c86a49d2714647494c31895630c2785c50d0a261052784c4bf1c6d3a5e0ef8e969e0f122c6f44f05873e0dba781c30f028a145c0ce4f018a3614742db4eff84820b74196414f8ab6053a77ec55f068d3bee28b81968dc304e419f86e10e913be62448ef78a2614da77ac5550d1a187a779c4bf06ed3bc6184851103313bbe13786b703793bb630c8e409dd715f42a68d5c9dd3044c22e85d908213b9e14d85e10c593b8e28a8ee29dcb145c0a2830f03313b8e188861d0d4533fe0cf8cfe9dc3092c0864edf891612640a64edd830200d4092414f80c211946b4414b829600540a74edb8a7e15c268dc5d71a353b662e1854d1daa3b5e18a85ac9dab15342e185b09da7138427384129da314c40c184250256049c15681689d9f15dc1c982c38b86163a13cc1dd04f2071a160c2c106420b0a766c6050b3d3b2e024833a9d9312741cb83789d8f081c3564d638a120c0c6b14ec586061a22761c7dd0d113b0620584c081f303e40404ebf8542121c31787bf8b7e362c3df4ebd8b7e372407a470f887e09d43874ebb84de093a75cc45b08293ade08f814c9d6b018c0e34df78d0a37da759c06b0ef13ac603183489bb3025c6ec4ead80663ab2757c2711b953ab60eb81b09cb7072c72d4eab8aee1522754c18b01a13a9e14381c69d4b081c02381ba9d47015c01880249d4323d42ca88ee828305040cc4e9f8fa21cea74ecd851b92371a74dc1d71d2d3a662bd809b071e0dd274bc05503893a563b287e49d2716ac353431d8f121e1c36086e701ea0c740ad4e91830e0b940944e8f89d60b7c0c34e8d89be1312745c09d00493a26246856e9d0f0c4c0cd4e85892212241a14e8382261042740c741067539fe1a685729cfb0c3473dc2a7050939e611e810c86d70e6c1b54e779c16093a73ac519079539ce16686710e6b1f4439a4e71819203d2737c309057939b62be8cfa9cd7067c2a44e6984e6094a733c3971aed39960cc80e89cc7099c6c94e6185c608e41964e5f8aae0d1a698c57d042634c26c6c19f1b193976138824e9cb709546c94e598f621c2a729c5531ca5395e02581bc9c5f10e413a8e2e9cab10d47114e5383b207126a6cd4d0d11331601b8cc49ca307941af85729c9f15441a34e4d87361e32725c45b1aee0d241f683491c6e0d6c25d4e498e421aca723c30d043d39163358669062237ba721c02f01093906154864085170ec41ab834685130a2c19182889c7f044421284129c7b12742178e369c7715cc2b782b30c8112ee25a84bb0a6d38e601085489c6f176c20a4e359a56101a719c2ed0cd538c62568c309c5f012c09c4e2d84ea012c0df4d37805634da715c05d00c22dea714c7671c4f30a409c4e258e060c7a711c04f067938863b287889c3f12343204e1d807a2caa70dc02b1655386612e824e9c2f0a1470ac2a70291384e01e86b89c0b1ae4391824e8f731ee43e886709bb710bc1cb8d689bb312b41a38349072e10bc6184d4f845636da69bc03f0d71279e2e986790cd5279617f8dd88f4f01243d346db849e1b6c09b47d384a61ef6392875a8c0f1a0c30347af895a10223d3c39d067d1e6627084c28f270bf46a74791821e1eba3c6c04d1c091e2e4f289e686a30f841a8478589a6376a3a7c2ab1a6d1cc63c8874e8e071e4438146bb8e621aea392c7310e491b8639886e08de71e1437946df8f0a1b7a3b2c7a70ec91d863d387608e331e9c38c47818f7a1e023bac7bd0ee91d2e3de874a8e5b1ef4396475d8fa61d72378c7990de114a63c985288f131e3429447878f1614a239dc7890a511ce63c38528863f1cec18f46a98e720c7a003c6a9000d1aee35d80068d571aac0034e1187ca16d20d9c19f036537461698dd09aef01846bb4da9866636a26cbc4911acd35b61558d6c9a7f0aac69f437586620dd2208c3330821103e199840e86930cbc1a44345865e0d121a3c32f068d104e1998412882b0ccc20a437986620de20e2c1a103890dce198837286ef) (ReplayFast.packedGroup 6 0x5d4734507d821e300a2cec5b90b3916ce2e185b2a0f7008c01090798af2357283bc1ed0b1d41d618582bca0e71adc67050538cee414c7b650718cee17ea837c27119c13c4e35987211e263bba836c1d9036141ae04b8093176905ee0c5817a9c6b12b471a8fdea0d30ddc1c585369ea3012c1378f50a07b156c81e50678efa1112625c4ad18953e9601180211f4935ae6b5862ca0cb1c340de50638a2a1a92693c57d1a4d418613782731899416e04980450316416c3594f21868e3c846b4505f895e0aec378c093008a062c37886b2a07f40fc30f505d9cb6397282dc6dd027141663d88f8e9e9f17447a746c58d16063436287e8a0af043c5bc4fc98b0235027a7c6330bf13c861dd8fc91e693c4e72d824e9d5b18cc30f4e9b89620db208bc1e50366045c7fc41438286071a0ebcf131d36075c75681c71b2608e41868f4f0659394e72981d91b263c840d8505584ea06f281ec6250c3e40f46b450538cce0c2c35345b3878e08542d98f14896f160425b5051807a3dea7bcc57f1ef1413e15d8c18a09b16046934dfb809609bc6fd504b862a16ac7865049821e2f92823c0471ef541161378e049b1318bc6c4835294bf12c452f439387220e4a80fc3c5076614da7fed01f04a53fee256876f0eb61ebc2178d69072e333a08ac3eb022912de7fd84bd096e3ff2378c6f102f53fee1bc8ffb06ed0d76226835d0691410e1868218a08309bc6704c6d857631b281fc625207b0c44786503b9e6a0eec77e8fc91e213f7e04b8fdea07313043364f6b812e0e748098f6aa06f0c240cc4cc9873a332281ac10f17b940ce5ee811318b140c60888c589c4f389c129502f886e1eba102c18b01a2033410280f6a05b04e40ba825286730ce43d7502b8f763ea2814c0491ef60e743ad8d7c86d71d6c1b550278a360662044c397011140960e987150f55408e04686b8a0431b24066501f82f640763798722a03709ac78a5019887e09cc37050178092024c35c4e279c4e1c7280ac2bb1a8d404e0248f7a99fb33f42024ec98e921dbc7645011886a0cf2807c2bb168933963b38ce5185205c409c4115801a006c081900f022a02f2807c015001a040c1f68080a01b1c943e64f2d809a3cb2805c4ad012e3f12804c437009a0cfa796c43719fa3cb2803c3130331401621a833e87270e4c29b50038a1a3a32800c42f1e213ffe22d83489ffb026c1c4853707560dd23ccc37906ea142c3cc4ffb876e0e227fcc015001a0d7c0424ff784d20b940934ff5886e013467b4ff3809a1ae27f8c2db04d13a9e156812699c7060c0934acd99c6101208cc1190181295e1c88103017d2956192832b03b63a9a50cc36101050e36182832c87130e241c64a1786b202024feca17143227f40b78a56943305d450c4a17942e2b340b68a549fdf0de47b78ef69fdb0c1c0e44feb80aa071a7f4c3130b6d3f9e28881969fcb08f40854fe3888e0d6c7584fe1862a1a920ffc1ff03ee0cb27efc4ad06d93de61dc83791ef20dd27eec06106b6113c1a44fdb89be139c1bb4ebb84ba3aea7ecc25d1cb93f5e01a81289fab123c0944ef988961042764c33f1d921022779c4bf1de63be41bc4fd380ae0d7c1a44fd188ca01841a44fcf83963f0a7e6c2530c9e09ac34186289f970aec2578ce4871b0e3429b4fc99e0e0de27e3c23f04313f163b584069e9702547a54eef80963bba370c04d0dc1392e2a88e4a851f0bc414745b38aae16ca768c0351da13f062a68fc0899308dc2644faf84563eba677c10f19dd346e2be8d1a81f300bc07c4fa9890e3ea27c4c54f1f113e1e2a78f869eab13747aa4d058afa34127a0c4871e813ae60898eb89e4b026c7924ed58aee3b5213cc54f04f13b662bb8ed89de716047794d198bae346277ac5d71de93f0e02781ba9a6315646984e518aa23942145c5570515379626e8de49f73017c7dc4f118abe3c42369c5190da53d362a88f4c9ed30c5c7b44f3f862e3cfa758c55f1d613bb62468eec9dc30ff47704d39865e068469c4fc18b8615c27dfc3a3040e372a7c8c32506560a0a1c1c4d3070513261f480f31b923e42263c4c90a56131a7dec43f06793eee2cf87970e113ee62ae828103913ede241862e9f6b138c3404fb3847208627d8c03703fa06c2354c22b0b7d0a3e163828f0d513ebe2cc85be9f5b143c3524fab9a6a1a027d4c2a10c5d3e9e37381589b73121c1508db89f4b175c69a4fa389ba19d2687c23707d2343a7d0c5d11f2d3e7e268866e9f3b025c2568d7a943305ac50c4f9b84e2242a7ccc55d0a9136862bb85c31b413e5e2aa8eaa9f2b176422c84149f270f047b34f91846e16fa67dc57719f53e3e342860c9f1b15ec04d838f06ed3e2e0f281b09f1318cc2b74f878c6615c2757c4351d5d2a1e1508487150d3e163e886729d8b142476246318f7218c2375c31f0dd6055a712c7870f02110a6fec12f052638940c64759812e0aec2588dfd0d0a1d627c1cf77009e1d2419d4f819e7a14da4f3c4e113cd3dfe28584689c870424721810a9efb090c0864f7b81261aea7bcc7c31e0e397a7bbc04f0d7538c604b8e309eeb0d241f68d689ee70bac11c82009ee3175c2bc866c9a8f380c2578d469edf0ddc1f583789edb15e42e986770cd53dae3ad836e8ed31c7c3b48251080e095420b812a9ed314743514ef987d6176c76985db1c6e))) (q (q (ReplayFast.packedGroup 6 0x3a8e087815d0291358620890030829285e19985db1a6902be02b832f005e067c79781e5022e02bc1acc35f00ae020a066c3270556326a05ac1890a3603641f890ef1e3e066c743832106460c94187810b02121cfc05a809b1b420f4205ac3f10216014c084810f016a0cbc67f8358816b0fc4084810f021610bc0ae8031072e03ac1e983cd0afe0cc405a8cef093a43840938d6108961144066435982ba00c4087835903060494093842b04d102d68718377016a049a066cfdf18aa013c19f87430d9603345cb8cf91739033604980cc922f245448b802486b305740188053021e113c75185370a7e0d6486e8a169e4316047904c31812a0e74618514f9a0e3f0a8a6c3ed07f23412008c00f002215228a5c2db06593e4e04e8f929efb02dc7be4741812a0e7402487411d9545262bc8f30a28f156c30f51458d721c8c7344d7d873a35f28a1c01301014506255836ca27f1fec0dc87f69f1715842fa4f2f80663e2a378c4b10de1383604e8f2e9a4b15dc69246af9c1a1aba89ec0490d7144ee2eb86248d6f013c35b8fc2a2730e7c845513794f62a5c0658a508d631ac406751358b0e15ca724ccd500563922899c1d1037544c672482508ccb19946ae512f8bae42ea7b0c0631ec1070e0ec855303853d862af8f609f2f17647cb512d8aee39aa895c1eb0ae544a60f58574936b01bc4da4e8b866201447454e41892e3902893c09d01d1449624784950821448e0ec81b2971b2e3c5c8839b171906be0d785faa24312242748536a23f0c3c0a68196a23b0b9c340511b8332066c02c814c9a131a9468486a2996719547b44cb180a6051a657ccb3196232ba659c4ad096232ca1a9c33706a5446619b83a8a22f1c443d185c0a22b08f410f51138b8615342b9511181360092887c1a10505208e41088230049443617482008e4f090c100425f8faa1c9c12f487990ee21e4012510b85be0af2879c0b521e544261fb858ea20f0a0c143855d038943b61fe90eca0cb06946115023808e41940239022a20b10e42025103813633ba6d6c2a71b590e36151838ca20319dc2bc8f6d0cd2143c26f84c09be3014c018815d1be143fe140805f038d366e0da81b104aa072c6cd4c9b824a04a4275818698a3137c2878536841b08340ed81c282f7024c0bd4c4f989e12b42578c9a989f328c613c4b11925308e61384b1095e308a625cf8107a5312662884b11891311e6258c4f0962311a625c4af1895438e7ed90e2a1fb01847bc50fb88da11ac2458346a1f310bc664502781be409c07150f7858e43c287ac4f1030d43ce2778186a1e30a5c39950ef8a3603640cb50ed84960422875c24f0e3a330c7de50e9861a08fc19650e78b86163c2c582eb09d21a02872c53b0a720ddc209841509ce438e2448feea1c3137c24490df8a1614da86ec3f1068d436e29f90d987da0fbc2b750d78042003c09444f3830613ca86ac3f507e636520b1c16302ca434e2ba90d18ade092431350cf861e0a12325c4ab0c9543367b78d7306f13f7e0d08c2e9a571ebc6958fdea197145433650c98a7e0aac1578574a18f0b9c1344e3b8a7e38ea862cc5b040e30ba706c6cb1c19430e2a88f209bfb0bec6fe49e58a0e27923c9c5010f25332604a8cc894ab154c52a4e4b80c2392a798c1a11e613e660d08f98a09b0cc482641d780aa075a50bc057142d3bce2c08ef294af00bc52b4ed182223b42108c55d04210d762ad835c9f5f0f747d740f980a203e27eec5511fb93f4e2a88fd29fa3156c7e850c184920aac0f550bf8662017474550bd86b637a2840c1372102093a666c32f19993f261988fc8a15b0b7415e4e278cee199a3e1c3b90f8533961af857499b707647d8417784de336a0b9c04d086e09bc8568ce502ee05cc71350ad84de013421b86b31af642b47a8508184aa054c094507f8aa63d347e9835f03be144c2ba848d08d540ee2bd903a9fd7154c0ef8fea82e310e4025908120fe1c8c734817102ee30a43b384089c5f080c1cb8ed482e3012c717817120fd3a8e1978ea2a08b012c82250bb833e34d285cc5130c5142de0f281b29e4302741dd805d1e4142d611f8f869b5f06841988dae87ab0eec1ea503b813a40ea2cec59d1cfd351633b8d44a167170c2b74119801a006c08c50b18cee163267ac15302950cf667a833c9cff013c6618cbf067639fc7e150af86f219742d650718ba641c26cfc5791b3d42b636e817502711dae026876a99cb013421b8ce50811367e01180211a81182e2fd85f504aa18ac1278d9f0c1535062a78d40a14f10d456684050ece1dbc65f8725214e3972855c60b069a18ac2ba50a984de093c85382529e4f076479350a784aa09346c981cb19d12b3621a8acd19e542962448624842309f410881c8a14712ac850c39b1fe9427e1018da08ed7025c3b5902ea13b10d46fb4f578ba23d5a84dc57b1b89426637d818ca12f06440704e538aa6394a84ac5d10c6617d27ccc5d11f313d761398f5ca12707947d85091895a31da658c4af1961423e3868ea4a11b19dc2c550818096420435c508b895a333a08cc38f03fa04647605089848e042a843c5150d3d40f62e8863320794036806864e9cff072c73f4cdb9d823ec412a81cb19b6093a840c439210142161528284a1070c5c35350818dbe1db47178173081141fe21c82730d6635ec36e87210272) (ReplayFast.packedGroup 6 0x140c2848994a1df178c14d862ca1bb0c1473d4fc79f8e16b25e1c54b178539f62a280211cf942462a280210846104283ac2a706220a12801c23b04313b4e24690b29d4f194c2c54e7d8922122c2084e5f82fe005c29f83491cbe144c6dfc3b10a6d31fe01080170342052473e815096d7151401084110a16104a45fc06b00d223ec2b6889a8ebf008400b800f003a24c40b6887889e300840078167024d13be29f849905624342265c2410c4d06164b983371299060e88f819a82ff150c0bf84e709d2060c0c28590868324f42cd88da830705fc2128182830b150c0bf84e909be15141a041838a8600740bf8fdb09d2137c0c185450cd60614498819f209d06162a28543033e19ac6114183830a05fc215825d18b905fe0bf8021001e150c0c1418582fe008400785430996060e0958183030a13bc27886f50b2113ae15d8c60899705fc2a184e709d213ac26f84cb1206210c0b788f88c93067c12086488def067c324c2dd0401191e120858c89db0f8c2e044cb8b2215142a1834185ba0b0483a866685970f641b483a683df068411c821a839f0084007812a82ff0b2c2a2817f09da17d4157875f0a86073c4f382db09c2199c185832d068217342c641cf917e1d7c27086f7059614ac010800f0a8614fc1608b6b01423a9c0e781ef18c2132c324885f014a20240b5888b024e3c7c18b80d901ae1a946df85c70b61132e37b875f09c222fc1608b6b039e07bc2a2817f059613b42fa852b109202943fe89310142008400b800f003a150c29f816d10f23c7c7b4831701ae036430a861703321a942d8911b02ba3b820f7c86b133e05bc49e41cf9d4e1d7c27082c1039e191c3228930839f22fc75382d716d6007401086f70ebe138416085451da605fc16584ed0bba0d042658017001e19c43e787db0fba073c4988849014a05b43fe8879003a150c63f84ad016a0de463b41cf8a8a17d42a1819f05ee3f7c60c8c7f03de400c39e81cf0b1a15a4458500385ee151427d816f0d0e215c13884030c153a9e37b875f09c20b040bf8ea696d71bdc3af84e1058205fc5b58ea790ce24e40b7899c96d73a9c37b875f09c20b04298852b1092217c324839316d53e7e8488c7e9d4f13b42ee8d7e917f1d7c27086f7068222fc0bf875f09c21514276854313ce199c16d9074917f3a9c16088be9d4f23340b7883c86a30cdc1a846f782fe0d04277900289db05fc1a0854309da13bc2c846318bbe18c2276c6f709da067c165800f0042049c156826905b60ca4190817f068214c4295875f09c226744668931072614ac0d0819f1b7e2024052822f02d6222c0cc815d027607ac48e88b105e20a4468a4dbf8a6614ac086815d0332338e0b5888a8ebf150c1a0817f0b211bde276817f0682150c42f84e10b2119e6062883e89db067c165800f0042049c156826905b605fc29985310a56151400e8543093a104c3359069189d0b5649c89370bbe24b20bfc2cb0042003c0cf82e709e205fc753826882ff1514165802109c6104c276867909960d0427885dd0be205fc2a1801d06ee313a0bfc8cd133625fc4ad885f05aa11fc056817f1b7e1bda33fc07d0c4d13ce05280a711850d06279867f068113ce17182cb0042003c0cf8d3d06560ab4671820086830b8c165875f093a0d0427986f486830b8c298852b033e0d041c9820086830b2c86e875f0b0e0d047cf46bf8a7e15ca1a0c2410472090c2a28021093a104c2ee84cb0a7e35fc4c289a3101e23cc1f486bf132215cc4d185310a563e1c74e846701920d044ba4f9f8b0e13bc3af849d0bba0b8c298852b033e0e4c3938201064a08e47cf475fa1de1d7c27784e110bd1d7e1718545059617d42ee90dd0996150c37a818310ae213c2c585670ebe212a877c545059617d42ee90dd0996150c877899d130a13844b0858b0ace253c3afc47d0f0a107c3ba875e8deb150c0cf86f4a1df35fc86ec2e30a56132c2a1819f01421c9c100832504460cac11c824504d2177433f858b09de13847cf90dd1332267440488ed05b20fa433a87d7057a362c4f385bf0b26165c352899ea1bb0b8c050819f04020c94122832b04d219fc2a1858b0716437235fc4f7080611d435f8786a1bb15140108ed30a860af44f38c4e9f3f217c43387ef107e218489d83e91f3e1f5c6c58db08597150c0cf84e709d20b2c05090dd05c61bd62c5824504010b2e21582ca88d701940ac42cb833e048426f90ef09d613a42738543003a3f6c0108017001e16441718d3d1a7e0c8c14682af054611ac37a82cb105a20cc6de86f90fb23794321864922a30afc41146f5933626a46de86f90fb237943218649057e24da165c4cb0a8a150c2439151116e0b2c15e866a859726740d0819f057e24e46118c470596074437a51518a56132c16c8dbd0dea1bdc37c86e70fb2055c6f2812d0c860afc0cc9151123a04bc44551518c8606840cf86491846311c0e8889e88d7132c42f8867102a2194422913b08d61f5433982cd057a2122235c4870a6214ac3dd86e702ae04b4099885b08d617f4317513b8c86192415f8848a1df151471f50dd89ce13a4801c5430b213ffe1848d5a853f0a7c3174f11846e03d275ac55f1e223dd44f84d2d803e00746964e4b80c23ffa311c5511aee116c7258d6083930a04232855b1e223ac403181c91d6a15b489d904b0c45)) (q (ReplayFast.packedGroup 6 0x3af60108017001e00746fe888110f20f741788d109b470b1c169893891f70cac1bf80650216005c0d0801d05660aa415a8327064623ec40f882f1b46456c75e80e8a2b7151401081a1003a150c28b851101ae0af41bc8415105a45543368c4691f718e4195837f00ca042c45f828f0c7a0acc15482b500de23ec2b3915d22b604cc09789450a2e21ea8adc53f002e0d1c2a28021034200748ad80e911ba145c0c885110372251420a8bd2a2b7068419583231d7b170c10d4da3802e068400e832b064614740748c9b8b4a086a47dc5450042005c0d0819f0a7e247c2518d69029a263409991750c0a45dc4d348bf80ca0dfc147817f055e0aa415a832b103a22fc03787f911f6042c24b85371936159c4824c9b89ea23f440e88f70042005c0d085430a7e0cac19185b9046a0f74251814d120204cc64d88d50b6206e42cc8bd89937030c0d0821b01ae164c43985bf05f622c66d1818c8947005c0d0801d0a8614fc19583230a2a145c2d6821b01d10dfe14782af056a0dfc251881d117e01bc3fc83fb11f50dfe159853f19360dfc1fe857286ff0ad415782b311620dfc64d82a911ee0a3c0d0832b064632cc85c821a99370ad415782b311620dfc15488f707ae0a3c1fd83f90ff224141198c9b19671fe447e80170342007446a80e3037203245834c9b83420cac1918cb90436030c2c98ebc9163005c007807f07f60212251c28f002e00742a1853f05660aa415a88b10946326c65c915b07f60fcc1fc80e10b5a18e41268cb300d245ea659c543003a008400b800f1966208a8bdc5430ffa32ce659858aa2b7128c15990b98a7e17242b94c9b9136128a5fdc81b00d21fda251c2b505660a3c19583230342086c15488b109463f7a593c0c9171922c640f915d00d20fec3fd44a3a2aa06e4037806911ba0fec3fb437f8a5e0a3c31e81a1033e0c8c39b84a30c721a9c45881b906fd128e25185350a5e18f40108017003a0aa415a83230c72172444d8e3b19720fec88d80e089472c9c5fd837f83420cac19184a311ea0dfc10d4bfb80420abc15a800f0a6a14bc31e82a9064e0c8c30a86a70b92226c71d8cb907f6030c15e8c9b01422d4412689351d3a1ff25a8c91f1d3a1fea593c19f034218f439b852f051e0c8c10181b91162185444d86a691630aa425189249137150c29f85c90b611cde596825d1645128e31e819f051e0684154828d06560c8c1bf821b1622128c472891505f2089c0dc8b2d04b61cda251c59b0b2a172c477437f8a8614fc2e485ac851f18f40bf8017001e06840cf82b3055e0aa415a832b0646226c251863922f642e445488b10a5e0dfc1478f4904361a9c44c88b90b362c465a88b2691630acc85c88a90c7218f48bd84a3056a2064157889b055222740bf8021002e00742a1819f051a0cac29b84f522fa159c45983dd162245fc0a688af22b611ec8ba81590c0a1b9c45c87870a1e0de445884a517f545fe45988a91032227401081a10a86067c29f85150a2e22e42d68cb110da16540978bd904e245d2588c8b31152206444e8021002e150c29f8b110a2a145c45c85ad028e21b42ca812f163945f627a8819113a005c007808511422c4424285150a2e056c45c886d22ce1b8c17e812f1c861bec061818ca17345ec15782b3113618f429f82a9056a45e485c517b89460abc159889b0c7a005c00782a9056a123424b8085162145e61f6917387de15ca5fdcbfb04ba2f2a5a8c25d16a1459e3f98017001e01fc4548819113a008400e814710da03840978b1f818e2c0a588c8190042005c0cf814d22b62c4412e8b1e894718e415982b51032128c8b988a90a5e18fc157889b0552227431e81a10a7e0cac191828f04361a9c44c88b90b3645e42b988a107fa459a8bcc8991152005c0d0801d07f61fcc07180c9172209c45e0428f913a0c9c19185930b9222cc71d83fb0fe60af411b8f45113e362c147437f915214bc1eb8819113a008400b8543033e14fc191814d115e456c27f847b22ea181445c86a70b2617242d888b31c7632e41fd83f301861fcc45282371e8a1e7c3d487630dae1e3c1d3837f01e5128e31f82af0566226c15a88190552227431e817f0a8a008400b81a1033e14fc29b90b90c72128c6b4814d115e456c8ba8605117245de287841504e22f4a251c63f0c7a18e415982b505520abc44d90b9115205fc29b84f51032227401080170342150c29f832b0646145c28a850b028e21b445c88b1025e0bec25188a10ace22cc2d68595180209c45ec44a390da22a403280170342007429f834d090a01ac1ed85730fe637ac06180e9031a086c38086fb0e06164c3b287390fce3b1425183a6a17305fc29b85450a7e35cc85c8819113a05fc0108017033e14dc6b9851b0a2622e40a39157115e18148bacbcf04ba300a8b9c3f107da45c63f9916f80d62282597c27304de2cba8b6c93f07f6200a8b5c06d104945a648e8903049a24c28b3c06b0fe54596034806f0ffd458e28a8666a2c322640d288baa2bf0cdc657515d913a01bc486515b913a04cc4575157a2ae246c0978886a2b3008400b81470a7e0d1c40f88251056209c40b8337026a2faa8abc131026621d2832c84b10b60cdc4294bd7833e22748a9906512392f4e5e98bdb086a2f5a8aac8190372206a8a9c8bd01662112842c1a1210944ee11a8732a23f) (ReplayFast.packedGroup 6 0x55a338cdc10ce13bfe1838efe896f026c25b438d85b60e328c8c50d07d614da12fc5e904be3742840c4970c811b7636e87212101429624990a49d5b153c7564e3586f638d28c7c321065208628c6c55522c93b2e1ce8ecaa2070cc4881518b8bb2104c20884b3089214da77cc4231df1351e049818b086e351a7f2c0db1fc9462611d81eb064608628c3c2a3050a0c841344e638072398a8c2c7810fc5460e1b080809fef3fdc094518186520cac134517f80c20d1a8bece91024d45ee07f80e0a2f335a47ba8d72a2ef023c01486b2a2eb17542138410963f0c5c58f4fab8a023eaa3d5c5010f5545ae12482a5065942ee85d8200a2cb1a342be85ae9ce70bd4739515f852206e413b515d87ce3af23c9c3db0f251b5626b86d4a04b38440369024a2b71424065859b0d89342e15881ea91633ebc06582ff11610ea61ee85991f5e342c1d4515585f6141c0c6415980d60a4c2428158a2a714341e85151862a1a8a7b9c58b1ee6163a89fc2711c0934b62ab832f0a9234b400b8f78a2333d146e48714a22f1b043c450fd8baa109c6d44fa385b23e8a1f1c59707c63592877c4dd1d3e379284bc47d1aa53f8e17690f29fb718dc29b4fb5864219f435243c58c7614da1a5c365078a0d2a7d5c5ff0d0d3c462f786408c7f0c9c31f4ebd818a3ace11480f49bbf04bc14981589ba711fc8774db587be031c5974c4b880613dc7124b2f8a0e369215ac2b5093605a2590c13b163f14740cc4b0f89ce23de1f98536917f0fdc7be48bd89360ad432047ab8c0a1a1a3d1c3e30b7d1e4e27f91188ef3121c3c747378c2a387a38ac3e91e211c4e1f382991d651c467d586571f6918fe19482e705d607ac01c81b48c73081c5cf437f85b60c1c19642d18e4233ac3e48251080e17a432642bf8b8636d2145c06305163f8c29b845307860d2a0ead0e51ede116c03090fd07760edc2078fdb1895056e0ea852d0c7a056c2a285130042143420a82b5055e2c3a159c4971bbd0a3e8b9853683ab056c0bf853f056618fc8bc853683a745948b587ea82b70afc1bf828f02fe008400b800f05660abc15482b5051a0cac31f86390a6e1de458281d305a2159c042810d0946207c47b890d090a04940ad817d0dd2454c38981a5045a0752251c79304e22c82168c37f0ef20ad415482af056618f414782bf0c7e074c0bf85370a8a008400785430a7e0a34193832b06460b442d68515163d0b460d0821b11f60b440dc88ef046a0f74251911703a9128e0dc88d50042003c0cf9161040202cc09242d1833e23dc48f88d7046a3ebc3d487ab0df21c540ea81a5117a080405b80a122a624441688dd283a70afc147863d002e003c0d0819f05660abc15482b5051a0cac19184a311ee245439b80850ace247c11a83dd03a61c443d185bf1f5e164c10d88d689471de41bf817f0c7e14dc31c82bf0c7a008400b800f0a860acc15782a9056a0c9c19588bf010a159c59784a30212049487980b30b1d32ce47289710b2e25e258fc50f163d2cbe0bf8021001e150c5978b0f09761a0409290f30b152c3e0bf8021001e2c3a597c17f0a8a00840078b1f882a2c3e2168128960b008400b81470a2e053245fc021002e06840858b2f162606440a3477986fe05fc31f85370c720afc147863d002e003c0d0801d033e0acc15782a9056a01fc3bc873711ee32cc5978cb9212e2c4a3bcc2b5002e003c159807f06fe05fc31f85370c720afc2a28021003a150c29f82a9064e0c8c3bc80e1117e145c28e81910a22159c6b482bd06f210543368b150f262454486891b22be24723c9c1a1165d1de614782a9197244fc154828f197223ec15a82b305e2005c007807f06fe05fc31f8537057e18f40cf82af051a0c9c19583df0f26159c3bc88f711ae0324587825d16091de6119819f196606e446e848502b61de437480a10e2608048b081d48f2723ec2a1853f0b621e4c47781b9123d23ee48a81b911c91e4e0cf879311ee235c2cc8b108f27008400b819f196606e4588859511ea145428e814d22ae2c7c43842f1a2aa207a15fc37f051e05fc15982a9056a18fc29b82bf05e2207c41387eb00da20942b3882f117e32e48aa8792917f005c0d0801d0a8614fc195832301c6038410d851d0b591e4e0d085430a7e32e42d88bfb0b3203245c842f186fe05fc31f8537057e22fc147863d0042005c0d085430a7e0aa415a806922ca1fec40186390ace202c17885150a2e128c2d68813028e1fc465c8595025e2fec0dc8bd885e301a43fd85450042005c0d0801d033e14fc6b4814d100e04cc8ba86051026143c28e841501c22f4c65c81b917f50afe195837f00ca042c45f828f0042005c00781a1003a150c29f82b305520ad41468327064623ec2dc82bf103e209c1ee879301d2086c2c985ad05e21a4c8a842f1846a0bc45ebc2c71a211e4e28e915a857f0cac1bf8065021623ec2dc84a3051e08d408688bf0c7a05fc2a28021034200742a1819f05660aa4146832706460afc28e851101ae0af41bc84150cda1a046d18bd71d7a25bc4c588ed133e16643c94ebd988e07446114bd78142249446b892317ae0c0468a42bf8b72128c147823509ea030c31e817f0a8a008400b81a1003a150c29f82b305520a34193832b064603a410d85930b5a1a4c2878681057e0de420a8da31d7a21d448e816d17ad)))) (q (q (q (ReplayFast.packedGroup 6 0xa440dc90248023174c33b85791a8a0044198833302f60dfc28e82650cd6279c260452790b221a442e884d10aa135433784ff07b63a7a132c17b1a8a0044198833306fe0c5c2bc86770b1a174c2fa9071055e09921bfce2709c234ca0bdc5d30cee17d46a285790b1a0fd4008832f06660b5c00c80230a7a41c4157837f02f6149c33483110c2e0a1a293c2db060a43a48b5910686ff15e433b85d302a20dfc33485cd07190dfe18886170ace076c1b6c5c30d4d0b5e24681c71c4e18546f641c789c2437a0bdd0710ba619dc2fa82af1a8a15e42c6801105ae071c0bd42d7866615e433b85d305ae0db433488c10032007c07480e1047a0dfa1b6c33109c20ccc28784c085af006400f8e271eda1b4c16d830b01d2038411e832c838f0ccc197846d091a3dfc30a8e2682f735142bc86770b1a0fd42e985f502f642542e1863b1bce414a0bdc0110666006419783310a7a35141bd85790cee16342e985f520e20abc2ee8643212a170c2b485670b9a08840e3822f05ae05ec5e88b8b031621f44428893111211dc2e3417b8a1e19a415c849d065e05ec5bc8f5d1eb62eca0bdc50f0cd20dfc15c849d065e0cc40bd8f5d04de3d6c46c83cf196908be7138f6d0d2e452a0bdc255093a143c33482b90eaa02541b687570e420942008cd450af219dc2c683f506f6174c2fa9071055e08bc29386691c4e0ae424e84e1212a170c31d85690ace15842e68d35232214dc0ed907b00220dfc00e8017068e144428584bd01d205444a1811b02f625443778b7892a3317c3b4c43904ea246a377c755012a1bba3aacbf719e22ff2377c36d0eaa1da20bdc01702a206842008b8b02f62f4c6958bd482f705ec37787689287005c00e80e90342021472188cb05e2209c3c58b8c9197455c8b381d316291e2e3c589b3135e032c4d845c789aa107c6c0866e8a4f35142bc86770b1a0fd42e985f520e2149c27089428a4f15e433b858d055e149a292c5250a6d08be2bc86770b1a174c2fa9071055e171c2e98579119615240bf8017045e10bc83d84111a8a19dc83889510cd20b6c15e88c11a5e0c246b4862902a2317c5f18969887e31924a8c5d30af2351433b858d07ea17d44a1c50f0789232e2bc86770b1a174c7c548c189c214346a546f997f22ff41ce8b828c2718148c28d1c8b8f389c293cf6d0616099616d8942845f15e433b858d0ba617d483882af04ca08bc7138f6d0616250a292c17f0a9108be2e3847320e209946a285790cee16341fa85d30bea138429b850b045e25ec463422f87ea11cc2708537097a142c28891910a4e14942ee864308fa1204309866f0fae1f6436086f9072a02846de88c1023643cc4f789e913f226dc063822f01e523062b38a248c27159c57445c7a0e209944658d450af219dc2c683f50ba617d42e384e10789171e83882650af219dc2c685d30bea0abc2ee86431c4e3db4185832d0b8e1a9c30a861311821522465c5790cee16342e985f520e20abc4658e270d2e250e2e6832c919715e433b858d0ba617d42ee86430a162304463c5610a9123064bd89912382232216bc8c1128e232c4c9897d05ae135423e86709183230423b88c7066e3192463c97712d2470446348c192862544460847523830b5c26a867083b715e433b85d303b6143c33482db1a5d076e1578e271eda0c44347838d050a17340ed8572a37f3ea42438db39b66055a1a1c55b08b20d0a8dec0611ee946ee0178ccca01b403473451b98c2e3c6a8dbc459076e0eac2ad85370566124c1a48015231545c62ec841480eb026c01b819f1f62046403a8f2499bb099c66e41c184760c340e0821aa2c309c40de436587e6125c1b24a2d82ba28b2803c0e1200e038a7cbc3331f2d384e0158e12a2871f8c3c084448297066c0a5467589aa19d268ec6051a392bb61f3873a94770cdc0638bb2945f287451b8605147928b6005914289b7136c51684d509ae28ba516c4db145a137457644db89a6136426d8a3a9fdb21346bf89508fdb006429e83051fd917be036806f0fd913a62f784e9085917c617385f0918b242447e887322b62352437d161034a21bc46988c522b70bfc8ad516782a645c48b3509787b614144e94e71844e01a47384a7d87c2134c84b4a7389fe140454c49f594e60bf417c8a7c93a7134c23e87890ec21e124dac9f5136a274a4fac06d00d227d28dac20716f1347617e8d1ca30b46142214ec385ee3b0c87b4d658a020bf46b251b38a0235963028d648be30abc2f88268a3630c0c34351af86ea12f41594ed389163b4a234c52f0a6a11a28d6c5151c4d46ae1fa8536a353143428880e89d6f003400482811d6d389e2e985791c4d469e2a682be9f7b01347de51a5813a3bca7f2c3ed07f60382758c3af06e939de1af8b30996305746584e0184ba38126dfc05f1ca533f61e18dbe828701842af81431d61178e1f88fe4880b10d4202433f886a380419f8cfd0bc639da8d1c57d1a0a16dc11f90428423016c10851a18a1613128cfc263065946761408d18a33737ac884810aa33315dc74c838f03fa3c941e08deb0b1d3efe1388fbe9cdb176c1998e6c984f12bc6134d518a6a3542782c0951e0938a613984391c5210228cbc5111d0d4086046803d01da40843555195801a00248c9c55b08b23e0620a8dc1882235a47ba850d09be3e02099c2930266) (ReplayFast.packedGroup 6 0x18ec0d79095072208bc83880110172056417182af0bba14fc00e81a1002e09942b983f30a6e13d430588471daa1b4c071885109ca25d44d1880f124623cc06481b90b322e42369c19f016e1c9a305c66b0a1e19a2272c64309ca1f5c6c5860b100636144b8460b8c8613943eb8d8b0c1608d42f7460b931a202c4c083df0da517be1ee85c089cb149c7d18d5510ad02e631d86770af2162c15785d30bba15943a785491a86028405b839301721a5c33488470bde35fc41f87ef10a6139443045ef92ea268c40788f309cb032474e43918ba605fc67d8390845f0fac8c88d731c4d05662e986770bea18ec84a85790b1606bc838801105c60abc2ee8643045e09942a48cc119f6154c2b18851072217bc3348e27108e35540e3850b07ae0fdc237812d09ca04f4184832d044605643058a9f155a2a3c5428a0d13da11f41498a970a0a1b52305c5271f46282a0acc7d50fae1b9c6c585c1151a27ac4e38159150517be3218de30dde145429b846f07ae0fdc0968d5509cb139428f85ef0f421f443378a970a0e29422f7c5ef0a0e27146c28a948bdf293c6d88a4489cb13945048a89138a2a545488a9709ba11f43d244e58bde13945548a7b116229422f7ca4b14ee22c454e44e58a4e13943e7847d0df6291c53a8f431385099633b85790b1614fc0bf857307e63c1c8d68536845f06bc2e986770bea15e42ee8643045e158c2a488a9115e22dc45688b307ba13fc369422f8ba619dc2fa863b212a15e42c5801120e20abc889839104ca0e1c29b84bd045e3db419290ac84cb174c33b90710af217d415790951e66444c42885730a7e00442ee864306fe09941eb85ef0dde1d545498a4d15162a6c55285070c151d563aa84ff0a0629223aac7550da62a5c5548a8f14f644dc1d4c33707511d565408a4b14ee2a4442c8a9c8bdf09941eb91130ae614fc1bf85d30cee41c42bc85f5055e425479988510b1600442ee86430cd2211c6aa89f510ba29cc3aa8855107218145038a7f0bde2a0241cc839154121765498aa715162a6c55285050c1711f42724265a22615cc29f837f04ca19dc2bc858b212a0e442e990710bea0abc79988510c7600442ee86430a6e13d428786691aaa211c4fa8755072a028442e8a93149a29e4551860b1161217642a8d7f141e18145034855955a18145424265a22619dc2bc858b212a0e442e990710bea0abc0088e271eda414c185852f04c90e462bc85d307210dfe33b85790b1606bc2e98de30cd2389c1bf8e831de12146722884d860a0a12423c3071cc12106050839490230c5c074473594361814515460b84e6182a394c4750a4e1f3c3ee86fb0e521df43438735102204d40c684e5088a457c1cc8ac290232814538881114d11cd656a8a2310222b820bdc23702f503ce2938d7f0fae28cc50989bb1402289436080cb044e0f9c079472d85c60abc19682ef0bba1cb44208af515e62b5c51b8fa3046a0a4416c87348e5b211c148884d0d0e28f45638afb15f20b648af872d1a9d21363f087e30fa21cb48af8a111bca2b12423cadd14ba2acc8ad8ad090830b8c157832d05de17741338201014202dc4208a1d1afe2b6a420c135052227044ff8a6d14d608dc68a475590822a6c5408a4b026a1d52420c8390d0e1f843f387d10e06149c5528a8514a244dc54b813522a920e65538aad15322aac507847510230f7487747559542292c53b915b15211b4e23a84e48bdf11f487745c7831210bc8ab8135103d14ae435883f22b6214a293c4d50cdd139626a852a85af1384260852f072906be2e9867720e217d4157801106660cbc17185dd0c86425431d81af0b0e09142b48567065a0b5c10084e506160c241c687ed060e389c2e385270a16119a2e3c5c70032008c21781510bdd171e442889310fa11f42e345ef8bde237c4518955121e18140dc813517b517be28185ef130e29f44b145ef88ee140c0508d7f0da6238c42888a71226046c05985ef037204d40438b128da70f8426c852b8e761f443374527911225644be8947132e142453e44e5a0e2004417181af048a174c33b85f505ae080405085670b96170c2c3863b212a0ccc19785790bba190c33586690a1e1b4c6f69083078a13947f68527111225644be896d0a0e29f2293cfed08ee149c6bf893b02d6224a16bc26720e1076e23b8aec835f174c33b90710bea0abc00883310a7a15e42c581db035e07d47d8857307e60e5427089e70616389a0edc6770af2162c2e985f50c764254198853d002241c41578755109a076c2b9836105ae07fc1ca83918a56138482942d78ba619dc2fa85790b160ccc1979071055e004431d884d0a7a076c2b9836105ae355417185dd064a080405080b7072613d411786970a1a1444334838d060e20e46bf8987134a264c40884751081076e00886770af2162c6aa85d30bea18ec199832f0a7a41c415785dd0ada1d3c1208d4301420e4405b839305ae13d411786970a1a076c2888669060e3fb441c8d7f130e2694408847d1083135c3d248399072218c420885510ba211c42cc135116121362bc858b0a7a21342b9874f0482350c0f583930fda1a5c334484d865e359a3aac6770af2162c3aa81ff03ee0e4c76c850d045d1d5633b85790b1614f417182011a860c9411c85730b5e3b541f68d73215a279a377c3151cc109960ff839482f7)) (q (ReplayFast.packedGroup 6 0x17f40bf8021002e150c32186690cce0c14887812d0292126c0ac9191034a442c12f81db05ba0b644a78991112225d423b8337228646c216ec83710b6076c832884b236211dc8a141db8a3e076a16cc1a50a7e005c0bf85430a8a199c66f80210c52056c3348305221e052424d8159232217f432184dd04be0b640edc5230a0214140ed894485b314fc66f85430a8a19a43338629060a005c010815b221e052424d815902fe464412f84dd05b2069409685fd0c860abc8d88f850fc10abe4438881052221ea12fd0ad0a86159c2c641a58a7e005c0bf85430a8a199c66f80210c52056c3348305221e052424d8159232204b42fe8995112a26b44bc8503057a42b419482c505b60b7c469890910d61374148895307e619fc25d88b9052e069412f89891d5a10b2148c477066e0f6c833873884cb32cc750859b0b32269a0edc96b110225e423b8d62835f21fc4b288e122b6255a0acc5430a7e337c0ad85450cd218a418281590b21064e0cf8ff082f7152c652416f876a14da0acc2dd03fe1bd2072c75f02de338a05cc01d0a860f4c7b282208023174c33b90710af217d4157801105c606bc05c8245065a05641858e2701ca14341f785610a9205fc1e240e58172174c33b85f50ac202e48388011048a174c33b85f5055e06bc171832d02b20e34184817b01ca0ff41858e270af203cc2c385dd0a9242ec0bf80a101660f1426d850b0326212c42b883f10a621ac422885b07b611f42cd8d64832735fc4c2894f12ea258484b89ac82f7174c33b85f50ace02e2072c0e520e2004417185d30cee17d415780b9048a0cb40d781590616389c2c385610ad2199485d88a5115222b445088b90142425a0acc5790cee174c305863b0ac2172c29240f3862a0c1c33440e58ba619dc2fa907100220b8c05c858701ca14fc00e800f002e008437a8347017a046c0a380f3091a05642378b6b08d9056633b909481e7005c01081470396003c04188cb22b1039605c85d30cee17d40d78579118d02e60d7907100220b8c2e986770bea0abc2bc85dd0c86162c84a863b072208bc05c815904ca15246608cfb0aa6158c42880e50cd619a43058de30dde37bc29b819305de0f5c0ed8ded08de10040968d5501e605ec26b82910db20dfc20e87710eee1bec6c585b514de2b7c8aa80c713c10dfe290847d14ce2bac4588abe8523135c1bf82d91bca0a4433887cf0a4211f437d89cd14b63d0c55841db8ba619dc2bc85f5212a06bc2c583910c7603943058537070e076c335437f85b237943eb87db1b161cf42da8227046627220cac5111add05ee2f78de50f9e1f5c37d8d8b0b6a0dfa079c4e50cde28a44df8a3f142a05ec51040e5835e174c1328cfb0cee42542bc80f301ca389c28a905281cb03cc2e986770bea41c4157801105c615e42c5863b035e42541c8822f108e064c13285490aa633ec4288563198202e40ac85dd0c86071c28586611aaa0f5c233846f0802103409681950a4e1b642f784d701ca04f4240841d0ef61ddc6c78d8b0b6a27845658e7113f51206240847d13ed039607285c08bdf2b9c57b8adb13ba05ec56245c18bba135c2e082350bde1ea4361841d08fa2afc3a789d68b8329bc57589e115960bfc063847d165d149e09684dd1bca1f3c3ea87d70df61dd46c5831d0b6a0dfc20e852108fa275455e8f4314c90dfe5778a6b15b20dfc4ed431d861242b20cac12d0bba1b4c09e8309032a0cb406182230a4e28d451f8a41144e26f451c89e30a0a11f403684d50639149e2e0879f0f521e843ee86d70fa21ca429386d50db11ca64dc89b501e91b565218a2105fa14142ca86888da7177407284e50cde1b644df8a3f0e9e2852337c66f0a4e147c51c8a31142222c44ff44e58f9e1f5c37d8d8b0b6a28d450f8a03137a0dfe063915481e719dc2bc858b0ba606bc84a839104ca33ec07983870a5e414c0edcda9098103ce2e986770bea41c4157801105c615e42c5863b035e42541c8822f108e064c1bf82650a92154c67d88510ac602e40ac85dd0c8614dc27a84e50da6143c25e8d55072a02840ff81f705de076c396872901e5076e6bf8a2f0a4e135407987d70fa21cd46c58e1103b626f2369c6770af2162c2e985f50c7606bc84a83910a6e389c34b90ad002113962e98cfb1bc61444713419387ee090c7be80b7021214dc196839503260144893437fa0e2174c33b85f5055e00444238579212a06bc13285490aa633ec42885630b1618ec1c8822f0172056436c837f0a6e13d4272437f8cee15e42c585d30bea18ec0d79095072208bc83880110172056413285490ac60abc2a98cfb10a2211c36c8cc107ae14bc1c3905306fe198407286d315fa2b2c56f8a6f15fe04d4302915a8da708d436a85c10f521cc4369874f8b32032488c8b9104ce07445c446d995ca2b4c56089d902f62bc2272c5d30cee17d40d7857904ca15242b1858b0c7642541c8822f20e2004405c815909ca2bac4f08afd15ee2b2c23e83db00da08cc06483530db203d2272c5d30cee41c42bc85f5055e42540d782650a92154c67d88510ac633042c5863b072208bc00880b902b2139436ac9d713be273c4e583370372166462144e5846a17bc3d487310f3e1d8c1ee84e50da72b145648abf08ea01b41a944e587ba166406483a709920d9c42042658cee15e42c585d30bea) (ReplayFast.packedGroup 6 0x1b9c0ac881708f604ca0acc0b9112a0564441824b110e068414488750c0a067c24a812110e62f9c13782f71816311412e83511c4e0b7217bc88703420a2443a8605033e09bc21b8c0b05ee097421382dc86a305fc00b853f1eea27c46b4424b82b2220c44a88870a0202e42a28021002e150c321812d18fe05440a4887104d60a9c24a830105c619a43368f11093a223c2ff84791f561f8c3dd87810886067c203876f0e4a093c14d862d04ba305a0acc895110e02e42a28021002e06842a184170822092c0ac866d1116100c17b82891c2a0b8a17bc8870042005c0d0815110ea1814626826f17fd092e44a88870172151401080170a86190c33488910496056c171815110ea0bf430287ab0fc21f8c3e886e705ee17742f4819310e50bde1718875112211d420b854505ba17ec7aa8837023604cc40b42e383422132125c891082e221c2a28021002e06842fa888f0bbe17fc12582dd21ba054216ec1a118a60a24601826f10e9092e01080170342052440b828922ae300a0acc021110e11d444a80b9002e003c0d0801d0c86196c43c82f702b2223c2ff8fab0fc61eec3738dd310e6092c0a488170512455c150815684970b9c0cf82ad0cee09a20acc19f0be221cc010801d002e003c32d887902b2093443a417d9fa60ad20acc021002e02e40d08289029203be33b88bc817315140108017001e007429f86430bfa18a466f815901de02e444388950a02092c441847502fa196c43c82f70d0e1f9c31b850d02fe464429b887f07ae134c3c7417d8a8a150c0be424b81722254443850101de056429f8cdf0a8a18a42fe8543049605f216cc11d0291092e249819f0be221cc0bf8021002e003c00e86430cb614348c888790a6e21fc17b82c707de0fc4343888d0fe21f843f482371a261cf46ea8299106e047440b40b981de14fc66f815b0a8a18a40bf8021002e02e4186910f0292126c125850d056614dc1f7801702b614fc2b98ea30476189a125c53f0a8a18a40ac80b9061a150c336822d85c20af20d2c1a1075a0ebc10e40b981de14fc66f815902b61514314817f0042005c0d0854301720c84170910f0cda0524286849b056614dc1f7857302ba18fa05cc53f0a8a18a469780b90a7e337c0ac80ef045a447c0ad85fd02fe15140108017003a150c0cf86430cda143415983490c6e14dc8c883d707de0fc406f822106ce3c2427481a50b1e090410084cb0142019412591b10fc21f943ae86c11b160b641c188e91d7a201216cc95d1b622382125c95312ca274c4c441a5a23e227c45c88af1132228445688b3114a0bd423b84d307c502e60778017003a069429f8cdf045a02e406f81cb02b61514314817f049634bc7b8850d056615ca125c3f1049618dc1968537060a14347b8422d8a7e170c8b241a581de14fc66f85450c5205fc00b854306920acc28681a4817314fc66f815901de02e40e5817f003a150c110822d06ee46bc2b9422d81de14fc2a286290a860dc40d2cd2f0cd902e600b853f07de159c1a48583017103be29f81590a8a18a42a180ef02fb19b41708d2e81df14fc00b819f19be05642f885450c5217f4010800f003a190c32d817d05de0c84192827f061a03a40778879110e2254440887310e21404343859b0fca362c0d2886d044e3b0a0d2c5691f5e2232077c5430a7e16dc0ad911f01de189c032856d0ad209940d291b10fc61f943a58d8b045a239449f897107ca1aa2116c1db11d6237423b83db06a5069688f899512f223d44a989a701960ea2077d11f0a8614fc2db819f0be206944ca893d12f2242445c88f5058e0a5c11380cb21ee1cf418f86fb0ea21b5c0c6816b026221ac41a8d71056a04740508065131203bc409807b1fc6254c1a88964834b46c43ee81a503b6235444c82dd046a08b447785851175076e065859b1731069649588fd1152239411390f682fb056432d819f0a7e337c2f8815b0a8a18a42fe81a10c86443c096817d034a447c0ed82d9060646c43f387dd0e06063406191a3043a14ac46282ed065a088c16e915b125643dc45442dd91b643dc44c42d98bfa005c00e819f127a25e4484886b11720bd416382ed052e0b642c290e911ea03a443780cb17090b664bc81a11a0a269c89d86fb031a030c065821d11e9076e0d281590a7e337c0ad85450c52005c00e864303b625e443582ed065a45ac11d8d0504ca23d4074825f81962e620edd11f0a7e1514314815b221e04b42fe830323621f943f38d8b0e0606340618d5f0a560bb4196916b0446091c13285bd1016031c4b841a5833e14fc66f81590be2056c2a286290bfa008400b800f003a190c43c8887112a20dc440887305ee14041768687065a1f740d2886d22d608ec1238d0501d2099443887f101922e620d2c22305ee43da0bec017004214fc2a2862919be056c8878149025a056432d819f0be217f4007801d0c8605f40d281db04be140416e887905ee1a1c3ee82d902550b762fe81a10a7e190c18191b102d61f9c495870322b6063446d80c32346087216cc1210ada159c439886d111a08d487b41db82b2225432d81da834b069444a81db82d624f20d2c1db04be0694493816b10f5097e443816b125d06960108017001e007423b81a510f2220417b833722861a1a0d2c477236205ac3f1892b0f020cdc22241598a7e337c0ad85450c52))) (q (q (ReplayFast.packedGroup 6 0x194c33082f5081a10f4219811d0c8609cc49190ef10890bd62fe82f504e23f7a220c54307d60fbc2c542f583420a2400b801d10ea242c17a89151d260fc446b87fb01be0d8e0628b7885eb21d417a81a108822de40658362888321d42818017003a030c7f2818d121a1bfc23b83370f021102156c5fd03420a2429f801702ce3dd40ac84ef055a11b45f14363818e235c3fd8315047b08f410c42ad8a7e005c0b38f7502b21da44b4416786c6120415681618a7e126c0b38160855b005c29f848106920084156815102b202e40bf8545034214dc347850f082a136c277cbd318be10e421f8c4089b705fc05c85370d1e317c05c817f1ae60ab41388875122a00740bf80b91ae6005c29b86970d26147c074850f0042151420a853f09020d24156815102b209c448688d70a420cdc0658769175d12061b18021002e0ab40a88159017205fc0d0801d0a8614fc24c848122f214dc6b9868f0a1e1a5c34990cd0a3e03a426d8875122a235c0658b8d0a42317c3b4843f175d136e0d0852304de09cc830843718890d8e05c817f002e14fc1b1834906b645e21b1c36301720ab426d8159081a008400b84e582a20b3a1b1c02106c638dc84884ba86c70ab440f84e512420a840ac847b10ea140c1b1890d0a7e15d42b782490172136c2068021002e05440d0819f17a6148429684ef122a3a4c2d188d70d4e0f4c17f83230186355c0c680651f4e1bfa290c17f0a6e35cc290436389ca02e415684db02b21034010801702a205fc321848106c6194c330850f0a6e11cc2488523103e248448c892312160a8416684d50c61148e0d082c717a50d8e0ac82ad081a068405c84db0042005c0a8848117a613940bf801d0a860d8c86684910a46149c29584030a4a266a295c9830a4b180c5fa45238a4624721b1c1a117a605fc00b801d033e14fc5fa8271123a14946b98e930a3239d42d183cd09220d8c2b880df21ae0aac1238d568a4f09c45ff452583422f4c0bf85210a6e1244291c91908062fba290c91510ea005c00e86970d26147c46b80e9019646d45c0451f802e068400e851e89cb02e415684db02b21034010801702a205fc2a281a1003a14fc27291790a6e35cc27a850f0d2e1a4c20a8bd318be09c443a891509de24342b3891f1162235c28fc21b043a08f407044ef866e2f7a272c15b0042003c0cf84930c763fda26dc17f0a8a14fc3478fdb0c4912060108e371cfa12ea206c5c722ae205a156c0b902fe008400b81a1055a056c15282a3054e0524144868f0a6e0084007853f0aea0f8e248812885c721c4098881a855b02e4188817f0042005c0d0853f05060a140a4868f0c2e14dc24c816282c313bc2ba4159817205fc0108017034205640a8814906220a9c142868f055a058429b42ad8172008400b815902a206841888149054e0a1430b82ad078a0b8c31343c58a7e15d41fc8eda85c70ca42a1916b04820b7686a858e82fb005c00e817c855b005c7518158820b0684082821a82fb03fc06f4105820a005c00781a1003a087411d8fe50105056629f8545055a05f405c8691221e189448d8159125e221c0cf8643049a24042f8899102d63f7c42d826d033e0b94134832d02461774111897b09aa39ca156c1a10512246c15682cf9fbe0b1e1388be6855b06841448371123507c62a2819f05ca3644134417d910e056449782f5017214fc191832b051a056c4c7817d105607c448082a30556455c45782c7055a0b2416688c9132216142b842c78342089c11a88eb19362632156c4870dd507c60be882b02b6263c1958323110e056449782f50172068416381f105120a942fe868d115e086c4758227150d07c60ac892f049a246a0bec159125e0a9c156891b049a24020acc88701720c2c330898b02da0af416f885a8267105c00840ef84e22f4205cc13301de265416e911f0172151401080170342150c0cf86431fbe09c448d828918fe052447582a705c60a14336892f064a127417b817d12020564607816b009e216c751811d03d610444578c13044e3b0c2cd8cf882fb0a9c171892f023605ac42d4159834202e407782dd1fbe09c448d801700420a240a482a7050a0c942a1854505c619a463f88eb02662654181911f0a7e190c0ac825d0b0a26342d786770b2e3202077c2dd026602e42a28021002e06842a1864302fa0a2463f8149054e0b8c14286690cda0bbc190832501de07c20acc12d1fbe005c0ac81a9112e3a8c313415984ae0b3c11281590e66081c84c41f1802e00840a4812d1fbe447c0d08543033e0d44206811b07c60b1c6b88ea3014207ac24084db078a08940f887170fba1bec0c68f430186081c8cd8ec51025136e2c28eda890323d42ff88f0881b0d440b5886b0bfe21921a8c93d0bfe24da0bec2dd1fbe09c409980b90a8a008400b854302a20ea41c8815b081a124c3208f110cce0d44236917502f911b621a843917bd10362a28021082224640be84350872100c5ef8351123905f65f1843f0b8e05f463243e3921217fc48343c591a617fc46843a98bfe180c4924391935618144904351802e14fc1a4849706a10586010801702c205221c1c49d19950dfe1fe85ac85ef005c29f82f686e309bc7ef42f7869212641a842dd8172317a125c4bb1c6d056612b82591a9904ce05c81a10c86221c44a824b051221d417e87ab0fc6) (ReplayFast.packedGroup 6 0x1ffc3b18cb901861e4a0bec3fd02f90b2e297807d21060c5c01081a10a860a142e480b9163e3c7c88d8105065a19ec2c5853f0342067c1f9857302ba07aa157c2390482226c1f690b88173172429a85430a7e190471d87df01720fb411d85b0855b150c2c7417d8a8614fc1f8817d01ae16c20bec1a10a8614fc1f8823d0b6105a616584cf1c41059e032911882b30ed400b801d0a8614fc07183fd0b6104161da8017003a083c08080e2817317240d0819f0a7e1f7c2b7836103d501f600b81a10a7e02e40ac81670a6a3dd415682af02d2056c03e82890c822fd420682b500ca020c1b0857300f2079c0be83151d2604120bec54305b20b4c34a889b065a0fac33d858a820b005c0d0801d033e08ec0f5917b043101f60b4815b055e14fc00b81671eea056405c81a10d221a3430b807d020a05f417882f506a708ec10d42f587d600742a182d904423a9c7b742f18a3e0b64178888111ca25c411582f506c6200a17ac91511ca0be400b819f01d6091c8b68d57065a11dc0328079058a209c6ef82931b6d0bc628f82d907ae005c0cf82f101920fec1238d57065a019403c82c505ea032c46b88dd103611dc1a986ed1bbd0bd643a8871111a205c17c822b0b320a4c68840c985ea21c406487f085e3068400e854316fa2ddc5c08337073646d45bf88dd07e60dd20bec1670a7e005c7ba82af02d202e4348868d0c2e01f4082800f02fa0bc450c42f58196031c3fb42f1855e05a40b3853f002e3dd405c868d0c2e01f434881051e5505f629f82b51e56005c0d0801d0a861afc7f283ed07e608741ba82f5079e0bc40be806917f6200c2cc880a82fb06845898b1902fa2c6a178c1a105e21e2c5bb43cf8342067c5ec8bcd03a22c7217ac1a1043a21b43f988b3115222642cc80c7170104160d0801d0a860fbc1fa83fd07f2147c1ba8083056a15a408281d316262c6458d8b1d02fb0e6c47d4105a2ce2062041c3fd002e003c6ee407d817205a430b868d0d220abc29f801702ce3dd40ac840d056a0194082817d010601f403c856905a70b4c438887b0fe2223423b82f51102166419b80c917610bd611483d70042005c00781a1003a150c32183eb044221fc7b786530cc2224443c84d9059a19cc3eb87d90d82362c3c780f50f4610ec1e742d387ae00742a18503026a235c48f890d0ff611dc062915d0d9e1b043b1878905a624541f5822112223dbc26c865312450b4e2cc8792810705f403283d7002e003c21e82d305ea04d446b891f0866020c48683f108ee24541a98d871f5d10ce1fd83ed0ff62454062859922310bd60d0801d0a8621d443881b90d7e0fec1f683f30fe222041ba8b2685a7005c00783fd07f2020a0b4c2af0a7e059c05c854505a60bd421982af055a14fc00b81671eea14d40ac81a1051210341e282b102d2019403e8079090204d448687fb1b2a0fbc51d89148903120429f8875111e21ec14a856f07ae0fbc44084d1866e362217ac2af0a7e005c0b3852f0172007417a443d913a04d443642f59fca0b6418a82f50b4a15ba219c2af055a2f9c15781670172151429f82d38d220b4a17ac545034214fc353821b1f22189216cc017003a037c1f880e885a7189488782a507890abe156853f002e059c7ba83d702b202e42a280210342150c321812d02a2052418882a7050a1a3430b82af082a0bd433582d91ab60b4c445899b1206140c23c8ee7053617843e08d830f1e217c26a811d12fd0b4e1eb84d105a610f423c8475086510f626884f70f0e312c3dd84331dce23fc08e816d108510ce4c1811d02da2192169c88f10e611e41698ee70bc21ee217ac3110a7e195486c90d5003a150c7b783d7002e003c28f80e905ea0ff41fc8585017e10cc445896f129220244ad88cd066e031c0548b588867007400b80e90866136c240843c85eb10cc00e85431ede0f5c29083fb05ea11e44cd888f02ea24da17ac2f5003a005c074843d10fe220444687f110e20da42cc80c9176d148600e801701d210cc24082f5087a136e43f887b1102133c148443d887a05d4495443d887a05d446d448188f211dc4a6443d85fe032c6d284a509422ed217ac88b12de266445888ec85b314d41eb85450a8619ac4ce89a91ab613dc23c85f705b20fac1fa851f09b50b660bf8961099e312c2168984855f02e4010801702a206841888149054e0a1430b868d025a0ab40b381590ca60b6417a8481087a14d429783d71bd20fac1fa83f70a3e10cc26d85211106135415745218a4a14844c0852312e114964a088dd127e1ffc26a82ff1b69148629088e911ca148e26a82908a430bfc4588967100613540628da489b722444ba89a3116223ca240c53f0a5e05fc00e8543098243641ba446d87da15ba21ec47908ea260a219c50309fe220217ac53502fe151409085f708590b6605c86610ca6008400b815103420c440a482a7050a185c346812d055a059c0ac84011e123ba417a843305b220dc433850307ae110c3be873909b2435442742d9802e008416c443388f2047443242f5825a14fc00b8f7507ae0bd40b583d7111e224423c84dd1c4a13fc44083eb07de0fc4110887f111a1fc406180a71d390bd643b89371272140c23c84dd1c490ab605c8021002e06842fe82ad02a241d40a442ad8bfa059c1eb81590172151401081a105120ab42008e370822)) (q (ReplayFast.packedGroup 6 0x14dc1168163004212043128b210522079c0f884911e3e17f409684730a8619ac260836705ea030c4c7894d126e26a4166812302ae1b8c37487630d8205541e780d911e220341f3806b1d6505564a68973030a0f6c27f83a482470a6414e8907116a048c26a806502a90a46010800f057a0b7c16d812481f70084007819f01f6431c09240fb82fe0bb4091832d030e241c11180fb01421c4c40641f180fa0c5c29f854502ca02b4053817f0a6e08b40b180210902189459085fd025a11cc007819f1fee17742fa86530522266c4c184cd131e13dc20181f085230a846d98f4083cf01f418b853f0a8a059405680a702fe14dc1168163004212043128b210bfa04b4239800f033e20ac0f384911fee20a42ee85f50ca620b427b8403099a07c6221841d0ee61dfa0f3c317164220c44158f1f02fe14dc2398017001e209417884d50102079c26880b5065a0a6c4138fb5103a13fc0f888330522137440a44d1904a005c00780650102036441383db09a1135629f90d089030c5c24d861722350f8e03e8165015a029c0bf8537045a058c29f83e282c7008400b853f063a058a116c07d014e05fc0568537206e150c2a28b1f0cd20664187822d00fa02b40cc8545163e14fc187862918bd08b658f8021001e067c116814b092617c4094447f922a235c2cd892488e3005c00e82430472038a0aac15505ea1b944d488650fa21374339446d840e3f7a219c4cd18950f8e31b8cde815300840544163829a3b7c24d8162863b0684867422d8bfa126c1c8814a815b01f42a285430a2214740568667061208b20b2c31d064e0c8c053807d02fe39bc056853702ca06620e9c1d30fe645bc40c431d82b601f41918021064e39bc056911b054a14fc2ba807d064600841938e6f015a446c15180a702fe14dc00783e285e314fc2ba42ad81b2390a056c5450a86144428e866c8153003c09340a78b9614fc00b852f00fa00840d0819f0152056c05383fb0ae607b412381eb01fe060a053c07d014e02a40ad853f0a6a1514010800f0a86067c0568387055a0bc42c685f10cee1904314830f221e04ec09242f18a8a150c2c4831d0cd10ab61f983eb014e14bc03e817f0a8e15140108017003a150c15680e30336060c18482f10cd90ab603e80a7075214fc1948572815b029c054815b0a6a151429f82ad0c5210ec32040a5814a02b446142ad8152056c03e8017001e14fc187910f02760ab421983ed010210f626585728877150c846443380fa029c1d4830f055a07bc00b852f003a038c0cd43cf83420f3a1d4c53f0342150c2d785ad076a0c4c1f68219047615ca054c0a70a7e150c054846d0b5902a6053807d0a7e151430f80a90722052c653843307520992219c3ed1b290f3e06e821c87530ca476d439183420c3c73d414b87520e444c740a98a7e052c29f8545014e187c03e8021002e003c76d8353029a460c29781a10a86067c29f856f07da16b419480a9033a0c8c19281ea87530ea44ca860112350d4e187908486530684189835285eb0a848df40a9802e007429f846d01c5029e05380a90c2e172c29f854321aa0f142b78361054a132c2c742d380d211c2056c0a5015a20f20a5c3fb0add02a6010814b0ca60bd42a28415033e14fc05386250be2003c194812a814b02a405282d281531fbc054884e85eb01f417a8f1e870b1fec12687fc86c7247c49a824d12090ca629a84e885eb029c03e814b0a7e1514312815b062e0bb419690f503ee040400e85350a5e003c1c980be85e304746ac42d3900202b627980ad0fe90b2e12086be8297172c2a1814b07e6162a0a5c4410b96150c0a583f70b1507b60d0819f048e01e40f5414b80fa007400b8317014e1a342e582cb01c63cfc297814b02ba07b207bc0f7046e08a447742cb8a8607bc2c641ed8a7e1514053862502b6172c03e83170a8607b419686470d7d07b60ad853f0652189c2b9417d834208fc10d40a780fa14bc84185c900fa0c5c29790830596056c195853f0342150c05380c305e9029e165815b014e26840be8327065614bc03e90830b26151c2a2853f03da234485d80a1099107b6165815b014e26840be807d0a5e420c2c981ed21aa257a0f6c0a90991029e165817d03da1ea436b82d306c6030c1c2852f00fa420c0ac83b506f60c9c195859307ae029c1e780a11b8e25c417884ff02d10f3e1bd8543033e3dca1c2c3270656067c4c68dc7014202a410088c8814f067c23c848708fe2634415897b1b8e028405380a9023a080441e436380fa0c5c29790830596056c195853f0342150c17ac21908da16c2169c17d059601f42979083064e0cac2c985470a8a14fc16982f51186257485d80a10992030c78f42f582b64352169c2cb02b6435416941ed82fa01f429790830b2607b47a2898c83db05f403e852f21060b2c23c81ed0b263d140ad90d512b907b60be82cb00fa14bc84183270656164c0f6837b1e8a0bc62a18ea713310b4e2a1907683db0dec1eb854309ee133c3c4876120ee133c1eb85470a8a14fc7a288cf217602841c2417d859601f418b852f210605f4193832b0b2614d41eb85470a8a150c29f8807101607b43fa90bb0726162c4008653101213dc26782d30f5216ea169c15b101a0f5c3bc87eb05620f120f6c80b0b260f5c2a1853f03da08c42c785bf07d60fcc3cf85b11006) (ReplayFast.packedGroup 6 0x14fc2c58f730176037c07d85130a2a16c41328ba7018b03244408803018a239207dc07d02fe03ec29b8145891a122c6ca40fb833e10ec2a285470a7e150c2c582eb217646041208223064a020c00b8f73003a02ec06f807d02fe0f5c856818701f605140ca823d05320a44446887110e611b4179829717ad0a663f8816b0fdd0a460b58678847b21dc3fe80c511b506560cf85431ee62e14120832b02fe068429f8b0903a20f142b982af17221cdc6f08264828b21b444f816b107503ee00b800f1431039e23688e4815b2efc2a58b88810708f4041807d015a065407d8543003a003c00b817f0a2e05141fb837500423bec073813d22f9065611e80ad01f60654041807d0a2e05fc2a28021003a150c0cf82910a6e0fec1fb83fd06ea3bec78f80e7027a19a46ca85f11fad0a4603e848b091a08f405680fb032a145c0bf8545003a150c29f8efb1e3e112c33484c106ea160c2b7423d816a020a0a2c537091e05120fbc15b0add05160848107048e3d22082c1a104790406244812681f702b403e85170a8a150c0cd8f1f061219b2078c22d025102ee0cf82eb0e4d02b605d8017001e01f428b80ad091e05fc7a484890042067c0f480111fed02ee041807d015a122c247848d091200846ca8ee1045a3f5a056c08300fa145c0bf853707f60ff408080ff03ed029e0aa856e8107020c03e851702fe02ec2478537027a03ec00b801d0a7e15bc1e283ef0b920ca40718144810701f428b817f0176123c29b83d7027a03ec05685450042005c007801d0a86067c15a80650106029c08285f11df6066481b80c3200e0c8433683eb075e039c09590f5014206741c280f11d3a1b444a5898112ba1d743c2419d8ff23a7448240a78a2e0c5c05381618c2a11ba082c07d0a2e15142a18b1f206e19a205dc07d0a2e05fc2a28543033e02ec0b082e5033a056c24685f10a6e3ffc334831702aa3c7c082832c833b03ec00b800f010208b40b040a78a2e05fc29b8e5f014e420c232819c845b14fc86490d282c302ec0b082ed00fa05fc2a280210a8608b487a8fd705220c5c336867701790a4603e851702c2008405d82ed21ea3f5c8908489045a03ec0bf85450a8606640cd8291017a0e4c14e866d07fe10b41da845d21050a4633b8161802e03ec007808100fa145c0bf85450342150c0cf90d7091214dc0b085f702b608b433483171e3e055408281eb217108b6184829082c301f40bf85450a8602f4333866b062e0a4205ec489053502ee07d800f003a058405e80bb0b0e0b2c116418582b610f20b0c07d02fe1514010800f0a8606147ff829922fa12240b0866b0537102c2164161801e067c0c280fb002e02040b0853f05350a7600b801d07de17140be80e28533061407d8017001e02040b0819f0a7e0a6414dc5f10ae90a6603e8517030a3ffc07d8017001e02040b08545003a150c334866b062e3c7c35f82990bea438407383ef07ea0dd214cc17f091a055429b85a502b108b600b800f010207de0d0819f0a7e36540ad912a83e30fbc29b848d0ae9079e00b800f010214fc869416380fa05fc2a18677002235142c68489235505860bf8021001e06840cf82ab09aa07ac8c085f322f903ee07d800f02c201f409e8021024a079c0b1816100fa03ec09e817f0a8a150c86b81871d1e38ca0f3c16302c201f407d813d0a8600740bf8de10a2e122c29b83f306ea0084007818501ce3a420c2c021001e04920b1c16100fa03ec09e8543003a05fc6f08517091614dc1f983750a8a008400780bd017e0ba40b18e6f1fae039c3364163801e007403e851702fe122c29b83f3017e07dc1fc85430b1602f417480a102c6058407d813d07ae37840568017062e194c19682b70336030c07183290b2606140f884c9134220bc4b881e712b907c640687eb100620040f3c48709f205a20c2c809099226620b2c22b046e1fda0b1c0fb0a8600740bf807d1bc2145c245853707e60dd41fc800f02c602fc0ad807d0a2e05fc2a28543087607fc70f87370612117481c416380fa150c00e817f1bc2145c245853707e60fe42a38545002e067c29f858b0b1e3dcc33e90bb01c60c940cd416180fa145c0bf848b0a6e0fcc0b083f90a86067c2f8858a82c301f428b817f091614dc1f983f90a8610ec2c78d3f078903ee03e851702fe122c29b83f307f237842a180fb064a0674238858e82ab185435340fb80fa145c0bf848b0a6e03ec1ab846e828b3bec03e40fb80fa145c0bf848b0a6e378400b801d229a03ec071819681f70684189821a815b01f428b817f002e068400e81451e060c3c7c88289015a37842458537229a0fec10d80e2815b01f40a281a105120c3c14182a50c320bc2053c0170a7e0ecc1a3407d82fe068403e80a702ca02b429b80fb093605541878637050903ee07d80a702fe02b429b816500fa3bd418e818502c205560aa80fb015a01f40bf85450042005c2a18183029a058a0c2c15501f6029c0bf80ad0a6e01f42a28021002e150c24c8edf0306058e58f903702c60f0481c41638a8614fc58f8fe903310556053817f015a048e848853681f7029c0bf80ad0a6e424403e8165015a029c0bf8537045a058c2fe812d08e61514010853f07c60c5c78f84810c4a2c840f381f1092210a409182f501f62532091c07d07c60c5c29f85450c86059405680a702fe))))) (q (q (q (ReplayFast.packedGroup 6 0x144c03c80c901e2150c07b40c980fa01ec064851302fe378429f81f102fe378435f40c98176008400781a1033e03246858d3b03d5032605380790a8609242c740bb814e05fc03e807b1bc201e42a180c90176042c26a85690b1d042e0bf8327030d03f60d0819f047607ac191821a81770324053807b00f201f40bf8021001e150c0cf80bb01ef0fbc2c740bb8a2614dc244848f0175032603e807b0a2605fc6f0853f0192123414740c982fe01f403d8de105e102f62898537089a0f2a053c07d00f6144c0bf8de10042003c0cf83eb0a6e12242478ff7219204a203dc079010601f40bf85450042005c00781a1003a150c0cf807b043a147c0708323060e0c54052866d014e14dc87080b7891e3fda053c3fd221101ee00e8083002e03a403e817f0042003c0cf853f00f6029405380b7018a0ff46f58f470a6e1224246848f0aea02ee0f48ff6816f0074041801701d2067c056cb9b0a962e12053c07b003a020c00b80e900f2067c05380b7019202b405d80bd11ca24541268fdf11fa06e415588a8819301ec05380b7003a020c00b80e900f2067c5cc80bb017a220448a824d11fa05ac13482e510a502f605e888d1342233c48f88ef0a0e0bec14a82c9044a0c7c7ef870304de063205ec599117621c446b82c90462141c1268dfd11aa206c08d816b107d02ee49a88db0b3224aa05bc01d0106005c074807d033e056c39b82650159029e03d80a5010601f40bf853f018a3d1c05380b702b61cdc18c8573048e0cb205bc53f02fe01f403d80a5010603147a3856e814f14fc0bf807d00f6029404180c51e8e15142a18321016e0b9c0538668816f0c9c0bf807d00f6029404180c51e8e15142a18d950e6e19a433680bd05da073a052c07d0a8a150c28590ca80f7020c03c807d0a8601ec05b858f003a005c074800f033e02ec06090ed018a02945ad854b16a502ee0bf8021001e007416f82bd030e0c8c05f819307fa14dc2448fd4816f01ec0bd808300fa05fc010800f0a5a14540ca826508fe0b8415e8323032602dc2b386410bfa118c22a842d0256061c0508fdf003a005c074826f236a06bc47288e911ea425c46e40b788fe151429f86211fbe02ce1388c5e80f705ec03e807b0a2a06542c1826480f705ec03d807d02fe0084007819f016614dc244848f072a02dc15e83231fed02de01082db1db902ce1fa82650616055486a407b810601f42a28021002e00742a1853f1de60dd41bc84bd0cc201ec13283f5038d01ee246848f0c42051c87d4079810601f40bf85450042005c007801d0a86067c05d80c9048602dc05980791bc2122c1fd85370a1614540ca866d0b0a0bac15e843b06460c1c69e80e9021601ec09240a990ea245406588d680f302ec06480a90206003c059807d02fe00840cf853f01ee15cc2b78079091a14dc0ca85f1024903de05d80c90152040c059807d02fe16140ca80f18a6e122427840a98a7e02a407b84cb01e20c8c0ad90b302f903de05d80c90152178c07b80fd00fa05fc29f85730aea161424681950a6d03de0d080f7043902a6064814501760324041807d02fe005c00e82d901d2144c29b8489091e02a2080c48f020102a605980a8828b14fc6f5814481e314fc0fb84ca819301f40108017001e0324244848d091e122c04080f081ef15140d085430a7e3ecc07986950b0a16b2064c08300fa10bc0bf80170342007429f80c90b0a03dc07d816504063ecc76c8677072e378472f8573039606747ef81850a9631a20b2c07d02fe150c29f85b10b5e45946f08d731c760fac21d40f78106005c00e819f0402059407b820308da037c5c240f782ca01f406485850a7e05fc0b78de10ade15cc0ad84cb00ca144c29b83eb07ae072c1cb80bb014210bc0d080f7043a407c0cec19d030a3f7a0cec19f181d0596100807d0192161429f817f02de37842b7819f0ae619dc776815b017607fc17784cb00ca144c29b83eb07ae17c405080830342152c11180f71dfe0874061819d16a2095c1268259070a343c49a40f791de1fdc470816509da372407b4223802e0074101846d01be2e6a100c0c90cee05ea0c2c04f229d05ee0cf817b183905be04181a1003a005c070821d018a03242c2816f04ca2e620b7c0c90b0a01f40bf85150a6e05bc2c483fe82df00740bf807d0192145429b86550106068400b80e1043a03142c280bb01420d841f9818506463cdc0b7418580fa132c76d843b0e6d05be1b081a102b60f146b683631d3a0e143fc40fb81c20f240b740c982fe065429b85cb032a02ec2a183930b1502ee041817f0a8a005c0d0801d0a8614fc05d85870b12065407d8185019214dc22080e10b6203cc7d94185819206120f7c44d0a6d065603e85450a86142c8b140fb819202ec2c480fb032a14fc89a4195833e02ec2c4858700fa15142a1853f0c920904305866904020c840534185817616240bf85450a86090c1fb86f70c1614da0a2c1851b2903ee03e817f0a8a150c1f98f0722c614da064c0bb0b0e051403e40bb833e01f40bf85450a8602ec2c282450dea1bdc88683210c1619ac33480fb01920ff4770853721c213c207dc5a503dd03262a185450cd219ac305808300fa05fc00b801d01be03241ba84410b4614dc1e9844d0d4d032603e817f09820db40bf84490b9614da05dc19f010601f400b801d0a86) (q (ReplayFast.packedGroup 6 0x108c8be8fd7091a0604879807a82470fdc0914467802e00748d44463a1e60402064c017001e14fc2b785750b4e03f4064808088c3124c31a849b1fed117e0bf80170611115e03c817f0a1a131222ac4eb1261113e2a28021002e4494225844d83060522220c5d90826438c8b8437f8ab206841bf443d9c4e146405d443b8bce17ac68643c580924012118c55b0bb2187c11883c4886717648c584b90825108615d8250853b0ebc14e441d9866081c5cb440b8226340a1ffc0791cd90f162ad85d922e2187c00a9178821b0f1479a40b189c2139c2074077848e0fdc058807702190f8e06b8e8687b71a1480643cb84d63faa1e2c53907a90ece2ad85d9236e40fa1c4c35706e70274121837307120eca1dfc03705690ee604e805d200e3d1c1a341ef88be07ba1d9d007021a39e41928e64874b01e42a88d5c855f0c7c2bd82af06ea0eac121438b80f2154450b4385813a3ac21bfc5d51d550db6227853686c7176c29b84bb08ae10521aeceb908b614ec6ba41d78abe10440eb8414861315447ba830906910d2e2ae8f9508b2075c2084327886e3322121c4b904850c7e1c583870a6d0c2e13a819d1cb21832183c27520b5079e0f3802d00522c920f3cb6100562c02039c03d00e503de8bf8d7508c223da078c3b90afe154476a91a70b8603dc183915103ce1944078858b00260e1c1c58e4f06130d6c29b43078772469c19883071ef21f0c00e861b1a490c1e2a883b9234e170c07b857f0662004c00b8f6706ea349485e860f02d503de1dc857f01ee143c3e180131ecd0bd677682a921020d2215ec09d1c1a3e4c1e084e1057a064426142f3886a1e9a0ebc06303ad0bb602282e685d310bc78442e7812a1ae2172c5d9082210542a783331b8a065412086330842168462883610add0b867718f1d1ad10b7e1ce800485bb10d4764429b840e4104690829a859710dc09c42c980f2346a017c02f05690b0e28b813d0331071e24781c6857f11dc8d942bd80b203a215bc57705850ad61989110855f3dbc834429d877e14da14dc093008a3aa214bc097171d0a4614b804b05210a5e14b8b7700822c0a14bc047008a0a5a14ccefb032e146c6b44297807a2c4a148c045007e2c1a147c18b1c5109360158b16816f09bc05b424980562cc2122d0c51725090e2598536848318cc0ca862506223eb211dc51b030508c62488c5082830c3c0a04225828a365c02e822483af137c79e81d6845b45e431442258a5e0d2a111c4750865086e271871083ab044c0ea4219808e1ac2106d1010021081602690ea8403140430941f7805240820f8c57721cd03c629d80f0817715e405d41eb812e3a6a0f3c5811a590776089862283af018c75a41cf8aa63d8a0d7c05b0b6502fe18180be80eb0cc403a419d809641520cac5d11d59064e0888ef8830f0c3c590418589263c420bdc0231c7105be0298ea282d7153485941658aa608320b1c03303ad05562ec9194828b1244587412b8aa63a5a092c05706b903e6025820481e315fc85740bb8ba6414a05cc55303ba18f42b840b784e630f2053c015001a394a052c313061a051a041c017001e14fc04080c90b4e15ba03ec06500d601bc2f184d50fe501ee040822c80f301ec03e80790a1646b203cc07902c601ee05b80a700f6020c03e85430a7e02e405280bb0b8603da05cc07d00f614fc76940b7814e01ec041807d02fe008400785150d2a1a3405b832b05620aac07840b780fa01ec34685150042003c0cf80b9091202da05cc17f017214da078c0f90a6e122409440bb82fe005c00e85430a7e14dc08580f1034202ea085c3b506fe03ea05dc30720050296052817f017614da07cc535210a05fc0108017034200742a180b90562051c07c8e5f08dd03e66f0848b1e8e14dc23780e107f2086478b40a780f601f40bf853f014e378407c8515057d03e60bf807d014e122c29b8543003a37841fc80170a7e01ec8a680831fca16c465c80b881ef144c28a85ac81e316bc1f785b6817701ec03c85430a7e17142d683eb0b1d029e889807b814e0c8c03d82a501760c9c03e8eed02fe14fc2ba848b0a6e0af405240bb814e01ec152807d1dda0f12053c07d00f63ce4776807902fe068405383251f220a1423184510a6e150c2e782dc814f01ec03c807d02fe15140108017001e150c0cf853f01760cb418280a50cd219b407880a701f2042c1a383eb01ed042e78383f90b1d029e29a80a700f201f40bf8021001e00740cf840b1fee04ac0c38a571b5903e629a846904fe119a078c537224202da05fc509031902ee03d807d1dda05fc2a281a1003a150c190910f050a118c09f845108ba14dc05f82e10cda130407880ba817f068403d8321050a01f4887846302fe114429b845d027e3bb42a285430cce130405f80f187ee0fcc0f340bf834201ec142807d221e118c0bf84510a6e04fc776801d0a8602ee1ba8de107e2079a053c07d0a8a06842a1819f23020a8c8c3838d04d21874173866880f701e403e817f0042005c007801d033e01ec6f08513014e02ec05f83f10a6e122424780f11fae3fdc8c082ab1c8503c605d817f00fa01ec6f08513001e01e400e80a7017e0fc429b848f01f21234116807b001e01e400e80a7017602fc010807d0a2605fc1f88537091e12247eb40c98342036c10e40bb817605fc03e807b014e) (ReplayFast.packedGroup 6 0x11a46a88f3d0826071c0738108838f01ec0bf81611ae635447ef8079058209bc0e38ee3018a242a0e3c07b0a32117a0b0c07b015201e40bf852f0a6a0fc41f681c7047a11a40e98cfd04be46e41328161019a3f7a132c017001e020403c82c1004200740738b151046249c03587fc84bf436c03d41d3847a14bc03d845700f2008411081d31f2a1a7a11ec07b0a7e150c1f785af0442115c0e985451d72071c1f880790582080429f85430b5e236c11e893d126a165c5cc42019fbe01ec1cb807905761034073829b173d074e00b80a900f60fc400783ed0102115c03c82c1020224c44168949101201ac80741c7802e02a403d83f1001e0fb404083ef0a5e06840cf853f03360c8c192912a830302847b9416d823a24b2054c07b015205b422b810100f20b0422a416d80f213ac03d80a90242052c7ef8079058205fc0d0893102da14dc1de821d11b606042578639190906060d0841d18f105b605480790582123c24a892f125a100c62c414b8a1a0602090c07902fe00742a1852f09863dba054c07b00f20b040bf854500420684892814b0a6e02a426281a5075a031412288da815301ec0bf8545004244940a5853700f20b0400e85431ede104c05480e5038e05b409088f910e605d448141c780f20b040cf904f18323044258893082db1514010841300f20b0412e816d05760474424416d80f2109c643414b8a8a0084785407b818a01ec00e854302960dd41bc816d070e06020b6c079058224ac0a5801d0a860de40b688db002e14fc010800f0a1e14442db834104be21e20c0c07902fe151401084c3224a14da0b6c543003a052c1bc837500f6068429f821d030216b40b683f5038d0606010807902fe151428784c3224a0c7a0b6c079058224bc010801d001e005c2a1814b06f2465c43c85450a7e0994485862902a204d4167414b80f20b04495807b02fe15140108017001e007429f81d310f2052c26282e305ee143c497893d02da0994485862902a204d430286f882db052c0bf8079098a143c010801d0582003c00b81d3030221e20a5c07b00f20b044988021003a003c00b81d310f215140a58413023a05b4424418580f20b04498854500420684344868b0c8a17f413886011272311c49b81850825074e03c82c108e224c403d81010153151401081d3027a105203dc0790582008400b800f003a150c29f807b01520804234846f0b6e10b44958879068211c44988c85096231c2238c07902fe1444262446f8042005c0d085430a7e08740528fc6885b02a4234807b0a8614fc21685b7081911a603c8021002e3c7c0a48ee3028d10b603c8fdf057631dc5cf863908590806054807b00f2008400b85430a7e06240a4814705c63b8c13285b70402103415d8fdf00f218e40ba88ec885b0e7c47242658342150c29f821d231e32e487485ac840301e416081819256150c29f88db0b6e0d0412f40a980f601e4160817f0042005c007801d030210040e980a9104624ac43c826512621314171850f125e24f4098847b0402236c0658b788403068410e81050b26080448542658042007403c82c103a6003c00b88791256099446d80cb173e12c45ca42658042007403c82c103a6003c00b8879020a242c09781db80f22f84063c4b117d102a60c081d300f6031c07380a9020a3f7c137817510e904160d0826481530aec0738fdf04de12740e980790042068463b8b9f015205d414488811f2a0e7463640e780f20aec5f440c78302074c03d81db16f2039c171896f1116031c4048105019623b2082c1a10a8614fc10e842d1dae0412216ccb90342463c03c82c1033e43a48b48dcf04d10b8e03c817f2341039e5bc8181080201ec03c817f0a8a008400b81a10a8614fc20a8d69098a31b428780e7043a463c65c85930b5a43a4171839d17c10b8e0108017001e00744b5891712f2209c23d820081cf150c29f85b717ca0e8c07341db8302074c03d807902fe06842a1853f03b61314287850b1fbe03347c890430b6e0b8c20682bb0c71103603c82bb19090b8e17188ea84cb3e4482141db8302074c03c8545004206842a1853f082a25bc416888b025e24747c88ee32086267c2db81db11d9074e2a280211fce3bec20a418180f6052e03c84c705820314084c9310203309c03c8f9e818b01e4275407b9fbe04040628079003a150c03d87990042005c1bc817f098614440a480cd0211040603c801d0a8601ec3cc8021002e0de40bf84c30a22052429f850f0a5a151400781a1033e0a247c8861f2086056c2db910f064209040804109802e14fc03c801d0a861e646b4837902fe130c28785450342042410e918f197216b487485670c5204a60a58be6821301e416085430a7e16dc5f291b511ca236c63683a316f1040621682690251031600e854306ea005c00780c501020de40bf807900f6130c2978101048e0e3c08440cda2ae09bc20689f2818b040403c801d0a8601ec010837902fe130c288853f0a1e14bc00781a1033e46242db9089018a2e64132856909aa3a640664101802e003c29f8085020237ac2b94101801e005c0428079003a150c03d879900420de40bf84c30a2205240e980170a7e01e400e85430f3235a41bc849d00f206842758b3916562c5c7ad8b3c80f7150c00e837906ea12e418f8543003a0dd40bf8021002e003c73e90910202))) (q (q (ReplayFast.packedGroup 6 0x5c00e80c901d1020603c82c11fbe09bc485807b02fe00742a1808101060de4261851108ce0326186851e810704b40d0807905823f7c137890b051201f403d817f0a8a14fc14e903f02b6126c887830f01cd020609681a100f20b047ef826f12160a2403e807b02fe1514010853f0822020414e8493207d02060108545082a12e403d817f002e00742a183750246401a03ec079058201f446d80810a26145c28f830d12160dc47ef80790582020428a893d00f6030c010801d001e005c28b8879017e1c0c3f386fd0eba144c03e88db0a3e24ac0418595126a0c3448583030a1624c427a82710d0e191449c858312520f641b484cf0701020e03c82c100fa236c04085130a2e147c186890b0646145449e8021003a003c00b88790606142c498852d0a8605fc7f784f500f6030c0d0818518921f9c1378703017d020603c82c100fa236c03d817f0a7e020429b808307fa0fec07f80fd0ae5020e03c82c1010624ac03e88db1fc224f403d80c30042005c007801d200e03843fe818f065204f40be889f104602f649a80690b2a4462041c17f010214dc1eb8079058201f446d8fe1127a01ec0618021002e003c00e829d1bc20fc41f783eb079e131449387fd126a24a443c8931046e133c2848083104202f46d380e5109211f40b640bd8a86067c0c04083890a01ac2948d8f0e29020603c82c100fa236c247848d0916032400b80790582003c00e802100fa236c7f0893d0102242c0548545091a14fc310848900f605fc2a1900721f60f8c209851f098a0c842318374810301e4160807d11b60c3477280830a3d01f603d80c300f20b040108017001e068400e820300fa3b8c772893d10f20314239848f091a208c49b82a101020a2409680bf0dfe1b9c0ab408180fa01ec00b8203003a3b9407480c501060c8403c800f0042123c244851301be0b640bf8080810712340bf8de10342020c0d28282810712340bf8de10a7e114484285748103150c22480bd09860ddc879812680fb080c03d8079058205fc03e8821091e020c0628517058614dc18b8080818b05fc00b801d01d20b6477b408380f20b0403e88211216080c03d8017003a09bc0dc8bdd113e04f415881ed01bd01f603c82c11216080c03d817f0042005c0a98083028e2c140c79063127a02a429b807d01021314138893118be117408040a980f20b040bf84510896123426189371262180465684af1941020e03c82c112160dc45ee408180f20b0449e820300f605fc0d0807d098a24c462483410b2e24ac1f7893480fb005c00e8543070a0ebc1fb80e280f701e41608021002e003c0d0801d015202040908efb018a208c43c8105121604bc03d821d026101ee054801700f20b04007801d00420314411808102423bec43c8105121604bc03d817f1bc2249c28980cd0a8a068429f83ad0a6e123407788db1972412c041807d0c42128c58940ef80f20b04062812102fe01ec28980cd075a14dc2468de1001e005c00e80a90042208c0408efb10f20414485812f124e06840b080ef17cd058649b85930a8a14fc2fe86210b4624d411580b4820b02a400b80790582003c00e8021018a208c03d817f02423784493848501023bec43c8513019a068477181050512186449e88db0bfa24dc1808509054205842c983ad0d1614dc3f184890f7624b43168dd30bba0b5488e88f882c3031403c82c10102041446d81a10489048604080cd00f604841de8201034201ec0668121077a087428d8081015201e416080e70263236c5bc846d17c9048605480790582008400b8183018a039c0408bdc81cf008400b800f003a04c441140b587ca3afa052c5450a7e18dc3124081815201ec010801703de01ec0bf80811bc214fc8b9808100f6144c00b80a9004204840a3819b064a0c8c0bf8de10a6e0ab424680e6810301ec289801701520084090814703360c94191817f1bc20294007819f1aae02d4040412180f605fc6f080cd0152005c007816107e20fbc090808108ba1afc1528627064a42120b0c07b0a2605fc6f08537089e11442468161034b0a941784161819a150c00e807b0a2605fc03c84c306ee14dc2468de1001e00840d0828506420c9423180e68253013c6838ce881cf02a400b800f0342067c29f80812251029606680a900f605fc01080170342087465c81a5014a0ef40cd85370292051c2288284819b02a403d8021002e0584073852f1d0e03340e38148819b01ec05480e707da0fc40b08fdf0a5e3a1c0828265025210bc06641c79972008400b81a1014a051c142861921b504a603d81a102c2087407383b107da0fc410180a9072e01e4160810504ca09bc4858dcb18d9039e0d08161043a01ec2d3817f0a7e039c6f085131d1214da073cfdf00f201ec0b0904b01520b042a28021002e14fc094851b02920414066862901ce3e6c62f41299fbe01e403d8161209602a40bf8021002e068429f83cd03b6060c1a48c7f05120acc066812882c302a403d817f0042005c0b08fdf038e074c0f7c23b0291074e289836d0799071e03c82c100f602a40b081c703a609bc0628021002e003c0d0801d1046242c14481db0a26146c098c92f026221e20edc17f0a8a005c29f83cd03de451c159834883a701ec22b80790582039c0ed8930838f058403d8457015201e4160817f0a8a008400b853f1ae6) (ReplayFast.packedGroup 6 0x164c03d80c300f20b042a28021002e003c0d0801d0a7e1a0c03e88db042e020c49b861f1dca21e428483030d161f8c3f387dd0f761c0c05f812d05060a3415382a30e66208c47c825b1e81020e034807b00f20b0403e88db042e01ac2fe85930186008400b800f003a056c30c910f125e04b42808083032221e418186c481071a0c034807b00f205fc2a28021003a150c29f8083082a10442628493053a0dd412183f50b59020e03d80691c1e01e4160892f0d0605fc00b801d0a8614fc26189311f2632bc0418537076a042c1d4892b07f20cdc493408382b601ac010800f033e118203ec68300d617f4034859300f601e4160817f0a8614fc101830102b216dc1e083c908ae14dc49884fb0d161f8c3dd863700f20b04034807b02fe0f2429b806b0bfa15140108017001e007429f89370c3e123c7d4882280d701a403d8079058205fc2a280210a86067c29f807d1ed224f404188db1e0205642db83010a6e0f0406c847308ae1ff44988229014a242c772831d125e3584146815b0546308c49b835100d623e2052c079058201f47b4893d00d214fc2a180830b6e01ec1e08457126213ec46d817f1e02056429b8473060216bc2c98fdf04e209b40dc868b113e1f8c2b487bb0c5e24da041c07d00d201ec03c82c10a8a00840d08313010604b414481991216145c288826f125e383c20a84ee810701e4160807d00f6037449580d70ffa0f7c0618021002e003c00e808307220c741a9882302b6227c49b823305a5020e03c82c100fa01ec06e892b01ae3da449e80690b26030c0bf8021002e00744858083200e029429b8edf124e02a44978d1d1d2a1e4a054c079058201f47b480a91279029603c82c100fa3da449e82fd00f6037449580d70ffa0f7c28280690a8614fc2d68593018600741fc83f5124e0dd449484711262133c0b482bf090a24bc09e8820810701e4160807d1ed224f428b80e5125d01f603c82c102fe15140108017034214fc03e893d0106454418a852d0a2a143c8bc892f01de31fc20a890b016613ba041c079058201f449e8021003a003c00b887900d201ec0bf88db01d2037c16c83c10792168c6b984571e361a8c49a84731262242c1918325045613f41b8808180f20b0448588db05fe01a42c9807b0186008400b800f003a067c0c686ff0e021b9c38c820904da06e444f81ed1aae11ac411407d8042007403c82c1002e01a403d817f03421a0c03e808112160a2404180e905b20f2429b80a5125e052424d8350814b05fc034807b079214dc03c82c10782115c498844b189d020e010801d00f20b04007801710f201ec06181a100fa02044858289025a02fc37f86e7061a31fc142813f02b60a8c41189371b7623e2040c021003a01e4160800f002e21e418185090d0601a42c9807b018605fc2a1853f04e6181430080bf125e24dc381848d02b61f9c06280fb0216036c29b850b1ece061203ec021003a01e4160800f002e21e4181850900d2164c03d80c303421a2c3f38703017e04b41448371121501a603d80790582008400b807d125e020403480a5017a1a7c49e80f50106242c0a8860517e903d603c82c1014a02f434f893d00fa24bc07a83510c0a056c18e890a81eb029403c80bd0d3e01a4160892b00f603d40c78ca7127a0d042ca817d126903d60528079017a1a7c160806912560204600819906260d0205ec0a500d2020403c82c100fa24bc03d8545004202f448580f5127a181407e8511032210544988c05095e2ffa07ec079058201f403480bd1216029400b80810042139207ac079002e007428e86a1062a03a2052c06900fa01ec2a28017003a14fc05280bd0c52147434e851f01d102f603d808303220322052c5fd00f20b04034892b00fa01ec06185450042005c007801d0a7e029449e86290c3e020c18780c90276208c07a83e3038205f43fe80bd113d03d603c82c100f601a4052893d00fa24bc49584ff018605fc00b801d11b6038c1a083010d161f943b28793124e0fec24b8536814b01e400b801d0d4a3f84408406980fa01ec03c817f0a8a14fc03480f50c52412c28c8f0d062e0b64052853681eb01e4160807d125e01a448580cd127a03963028c5e819b146434f406b84ba09646b54069810201e4160807d125e01ec0108017001e068400e819f019a037406c830f0192236c3fe8f0d027608a449e8823060201ac142908502b60a8c44f807f126e0d4447c80691b720964594406b80f20b0403e892f002e003c00e8021019a032409d882308f601ec06e88db061e3c3449e83010a0203643fe82290a360204061817f0a8a14fc2fe903f0566249c1f3806b01ea1b3c88b87dd0efa1a1c2218401093e130c49840cd80f20b0403e807b02fe151401080170a7e0394077903f02b6443c0a4849b053a0332077c021002e068470b828881cb01e4160807d125e008400e800f002e21e4281808100f6030c2a281a10a7e0bbc190832306220c340c688db05b2037c37d87030fce03941448149029607b420a893101de126424d857481df01ec0bf829d0201039649e892f0a0601e40bf8545033e14fc2fe903f0d16165c49a8569032a227c1348681044e23e46d190f0810301e4160807d00f61514010812d1fbe09bc48580810192020c066c4571ac20422064c1a10512151429f8b1f061e187c0ad82828107)) (q (ReplayFast.packedGroup 6 0x37601f80dc843710e478742098956334a0e3c099038d037666980dd1af508162178201893a45c20f7c7c51c7a334a05ec45d017907b625a8e3e83c30e5c1a6806a81ef33f407b41db83be339206cc5d501b1074e29b83570039071e01a8024837b11642ec81bd002a40f2044ccbf19861a342be804f19d23f0c13582031a3202242db41c19eee0daa0dec45904823e52036c4010bae19dc036820d1eae0d3415c82550676382c12841a5806a05b2007c00f077d06860078d26833f003c692419b801e0ad20ccc00f237506460078ce6831b003c7cb4187801e3aaa0c2c00f22050606007821a82ff003c745417d801e33120b6c00f199905a600790be82cf003c6a04161801e41320adc00f1f9105660078fa082af003c663414b801e33ea0a3c00f19dd04f60078dc28277003c7754135801e3572098c00f0f2100960078024825f003c2a4412788ba3462091c00f066635042138dcf0cb24252090c7950b3900161cd80048217003c50b410983523812082ced51e3a3682080ccbb19d203fe10181cb1b423f04341862b0c1103f622d8082803b017400e834881f710042e98011041a105c15c8acc81eb018422d8eb902263702077c04705cd03ae20b86dd0e89039e0a38f190299039620b86dc81c3003c83c40dfa0b21d1206ec3972001036e8898e411f81034e01486ba815302a43b340af806607947a680af1ca20d6406990ec81b3003c66040bd801e15742ec833302263ba41409171017a18a206bc00f1b55032612a9122818b00e46df40bd8a1e3a3432f8548816b003c19982e51b8a197c0ca40b384e60812054c04f198632fc7118f590379029602390728107175408980611b821c1200ec01d068d02062ec834a80fb09840f0407b801e0cc484d407985023faa036c00f0a9e285c7e485d70cee18cc7c4820d1eae15d42e6838d05b60aac3108691065901ae0b591a70c56181a017c00f005d01a66ed8d7a8043116c089840e803b111c80f400f80f213ac007401784de04a2007c07b00f20b040bf85450042005c00e806900d6020c03e86990d3601b40ac8537001e24d42d180e9163e11442408d08801f01e4160806b0a7e1514041817f00d201f434c807b00da056429b90a5125a11cc48588db05f217f40618021002e003c00e85430b7208ac2d883c108ae24c47ef826f0372227c05287fd01b2091c43c84fd031a020437f815b05561eec49b8dd311f1029603c82c10106242c034807b0a7e01b42a185b90b620f042a2806b02fe01f434c81590a6e429422b8fdf04de24c4496869b0bfa005c00e80eb07d2409c1118451125d01b603c82c1010601a403d820f00d601f434d86990a8a0294684815b0b4a24d405480d70ffa030c2c980b3113e05fc01084810a6e150c0cf8f4522321ea403686d7124e371c1f981808167059c31340a980f20b04034807d0b5624ac052892f09fe01ac34c854501061a6c684890b0b2601ec061817f0042005c007801d10f20bec09a818d0e021d943c98927092e3f9429b40a580f20b04034807d0b5624ac2d2893507ba01ac34c8083121617f42c9807b018605fc0108017001e007430a8937052a029443c80e10a0e3d1c4938fb709061edc3e087630f1e0e9c1b384a5098a24c2052c079058201ac03e8615126e01a42d5892b0b4a24d41ee869b0bfa164c0108017001e007405482c31d7e208a03ec0790582020c485806b0bfa01a42c9807b0a8a008400b800f003a150c29f893d0c52188403e82fd02b6236c1078217065a0b1405280d7058603743fe8823125616b468b8569113e0a4c3f482330e79029603c82c1127a01f446d80830a8a01ac29f86210c52123448582fd0bfa01a42c9807b018605fc0108017001e007443c80fb0a12036c345892b0fce1c0c7ef826f22a9020e03585fd00d2164c03d80c300f20b040108017001e068400e80a50636020c49b80b31dc63b9449e887900fa142446d868b042e1f8c3f38703017e04b414182a72056208a041c06b00f20b0430b8083127902ce052806b00d201e416085450a7e18ac30f80b32096168c46d822b126902ce03580690a7e1514315861f0d36029403d80790582005c0d0801d0166032414180e9054a169444f8235126902ce03c82c1125601ac034853f0a8a18ac30f8699125e11e405285fd0b2601ec061817f0042005c00e812d017a249c05980a902923f9424c85368167150c29f88db0b62089c2b5889e815301a403d80790582169406b8935046e1ff2052c06b0bfa01a42c980790582008400b800f003a029449e8ee30c2e24bc49b80a9030e208c0598b1f025a11e403580690d3217f42c9807b018601e4160817f02b214dc05a892b017a249c73e84c3057a042205ec4ff066e1e4c3c18444816b2c7c096806b0bfa01a42c9807b00f20b041e085a301b2115c49a87fd12620fa405a8223124e124449640a980f20b0403580a5127a185c49b8ee3125e11e403d80690d36008400b801d0152443c0a480bd01d2037c2d181ed1db502f603585fd00d2164c03d80790582005c00e85ab0b4a24ac070893503da0f7444f87bf053d02a6010801d00f20b04007801710f201ac052893d0c2e24dc771892f0bfa01a42c9807b01860a34153882301ce02a417f88db016716ac2d2892b126a0f7475f40a98a06063437f86e71bad029603585fd00d2) (ReplayFast.packedGroup 6 0x4540918fd31661048e023842f1f3a316208ac0470207008c04b86bb0eb6322c89c854b057903e65d1809301f201940e88e130e1a011c01181230592458464c40f98c8603e40168023167632245b78f4d1fa6045428983d102760a7a07cc04701261ae43d987230e1a324c59d8c891fa610bc6bd8191094e2fb40e6846519310346081804f01f203440c1809702e9060e07c82b482eb0a4c199813b04462e9a093c39b03dd040e06880f907162e8207cc08901a203e4081802b024e2cec0498047028f07a4199822302762cfa093c10301f20344015838b1671040e07c80d10206024c02386ab197e02240a381d122c233a4777826b057e2fb409181271931051e023809301120afc02380930d5632fc19981470276060a0a3cb4b20de051c5a74103812603e406881030716011c3558cbf03a2458411d825d0215040e049838b008e1aac65f85db0666052c0858b470a9e41bc0814123967608ec64a4103969208ec65a40f981a202241568193005a019404985db05720e7408181750246062c13786e1085e10c4208842304960f5c0d58e570e1a1d1c3668ecb1b9a03e2091cbf5024608ae2a58bf282eb0e742ed833302ea0acc11542b9871631520c9c08901a20ab40498047057e064a115c14b17e1064e1618193028e0ae20c9c5db03da0774029815d032608ac297844d08ba3242161c093054b011c084c6ab197e09c4084916082eb0e741388093008e081c3568d23054a05d43a98f0485370e7c14d42bf873a07ba15cc093008e1aac65f86b30e420ccc15c81911d7641042178fd3057b319c09d8c6885730ae41ff8be48573011c04986ab197e41bc5f341478a9e042a081c1ed0bb60ccc0a38193013e08ac1b08103145907b62ed81ec834f10d40d387ae81a303445c942b581122e8a159c18b203105be31981951c0e1882068cc5901a202240b782b28307152c5a6416f805600040db8c57073a12b40e08ff519ee33e42178c5b16622f7462f805302ba05bc39f85550d1a060c28d91a2834f1dbc3928767197e00048b081a71cb90ace15680d118aa00ac11e8b30855b022462b423d80ae0d7c2a88dd8838344e43a98cbf03563a92099cbbd009e1acc3908f770e920e6c0e08cbd1f06334c23b834d07c212a42528e251dde3aec0e5820d1775040667982711c320ae41518bba81a304cc5d28101047a02240998c9320d63d2c217804f0d661c842fe864301a21a3468c819504d6386463d40d18e823d2c23b804f0d561b247bb879d073a31e47b59029040e034214ac34d1d95040611e8089026641ac08040d181a2167c1f084a51ac5040602786b9052a040463e4295809e1aac65f8294854b081c1ce8cc3197e1e543d38ecd19c108362a78f52826708f410680891746013c2a5900b02662ea2106c089047a0a3407d41018f661c3408040fba02e1c8c14f80fb0ba6083433b8c750572335c7ab428d895a3daa090c3a3040e048211ec2a5051a2ebc2a8832f01c208f2152c089051a0a92155c32f033d0a962bc804720d6322c19783a502ce31f463d82711c010a3615280890af22e8c5d0832f0aa20e94146803b008237641af8b0a851b15e40b380970d721c8c14642a5811231542bc832f02ce0e9404980470d6633ac35c87230e1a0aac3d7842f1fa60a940e8916118bd0aae04980470d721c8c63a8fd918e50a8e2e9820c853f152c64b41cd84e241bc8b08cf31cba18340e68ec284b31544070406b8f6201aa0c8c26f20b505862a8816081d740240758f2c82f70274198819081130224606412984ea10fc094408982f6026c04481111de502260448c5882e7172c1e94125872e127467c408982f6026c2c0812502e609640444173809e05cc13784371d921af4124c7251cae069c127408982f6049415182490136013c2c082ab18be2e4c598854f0126404c0e8829f01121aaa155c04f05ba0aac80981d116110a8e04d8331028e2f7212cc035066206445ee417b96c60a8c09282ad011e00b404e804f0d721c8c2c08c59097e176c779903302f6096475d8c5c8563059c63e42ad85460494016808f0b02013c04e8f7705ba317c2c0833102cd0aae02782a785ba1af48b042a397260a8c09242a5966e3f6459a42a384d20cc411a82a50546316402781b7048a316c6fd83a320660ba43e242a5a08e0cc4151829f8b020cc414f816718bd0a8e09d82a18a96317214fc749078a0e8c62d429598fa41bc63c428d973a3f645cd410184e20402141c4351af509b602080471615065e2ad815a824b3154141826d005612dc29680f1036e16041988551026a3f747908197043a04940f4c54b1681049625b8fdd0aa2160419882471fa60494247812f1ff20a240f48f8d071e197432b86630b220c640ff426d98aa09b47908283096e03c414a8b9301260a3214acfdd1fa604942178b9318be0c1c5ee42938a962ea2141c23505050a365988c5b04762e4a141cc5504da3c84141804717250a0e79082690d721c34078815b18be316c8378b9284db154462a4269811e024c5aa426580822c3212fc035033509762a7854d1969096e049823a80a30144018802484b316041bc854f0a9a10f2123c057005d08f62a58bba84770744709908e846f00b45b84235805a2d8a119c053005d08ae0898362845300d40c842239b9e088c87e4227884e0042111c42f0705)))) (q (q (q (ReplayFast.packedGroup 6 0x155c197815f030e317c031855704e601cc00082c1053213ac0c58e6914b21c7417082f51852298c53085ff0271057e0398289016e302470d805705820a64275818b14b102962588ffc810709c46cd4073814a01cc04185d90ab603d45bd408387160294041807316f62e9c5d68bab016315446bb83970eb1020e05280730aae068415585d50aee02c45bd407382be0554041804b00e609bc0c0828d033f07f46cd418182be01cc041826f02aa012c789415f8716020c039815f030206dc1228dfa82bf0cbc2ab8073225a1754041815f030305dc146415f80961ae414b40ff8ab60cbc89740a587160292063c45b21f902960af80a501fe0254041804703020e7c2ad85d901ea031c66941818ab6176407a8bf082bf01cc197855701fe176489640ff8106011c173872318be13ac67940a581fe020c04a826f014a316a07fc32f02be020c62f804701fd057e2ec80730aae44b208ec261036503fe17387b30e1a03fa039c38b023a01cc0de807302930cbc2ea819e823b2e4c2a88073023a0524041809501fa2f1c13780a50551052607e8095010605245fa8ca7040e37ea0a4c09505490476197818700e71544039818d010602b41b385d903ba02541158eef1bf641140d48207182901ce1b3829308b607747e985410162020c0db8d7706ce116c8de83d10a36102c8c39153004201840898149023a057c142830513fa054c13583971c960d340568097008e02947bd8b110eb601cc6ff81d1185902c66bb8fdd0226116c19785c319fa02c415b81f10b160bac0c08020852708ac14d8083015a09bc02580950526029408482a99ea20aec616429b853608ae1158bc881ff09d471680ff03390a6e0568083012a0bb414bc70d04de012c77781bf0396080c8898fc11b423b541ad864107860c8c3514293809602540528cb71c0230aa147c5310a5a111c184428d812202545aa428ba33e06d2143c4990899097628c85a907a107062588dff05761d5c39087c91f9902be0e08c208107020c057825980c6069e01c8e52822f018c7b0855103b207141868a55050e0aa47e0821e815f0e2c04180af006638745c540af822e02bc35d875b0aa22f446bb83971bfe30fa057c367015d045e61f81a7171502be04a82968067045c1978057006602bc01240838716020a125c0f1076509062a78240845b156c11641bd8a9e06f205ac0b522e107560ea835c849308d4606422589220892114c5d92325089e199837e83430ccc0d041ef821e32c20f4c579216101d603a919883b7157487f401d83460072091cf81088e048a099c1331811051e15d87d31bfd020e0a38b8b03b6116c2a88d75072e3f4c0418147187e025425882bb1bfe334c3ab803d0e422c8c66a8b2c83b7051c5c58147186a051c15d86f117a1061e2ea818683a712c41ed41cd8aa2076a0e0c54b1955051e0a3855108b635d41cb8fd303920704145842500421274667875b1726414459841c1872e318462f81938eb2316a0a3c1c10326051a0e0d04f18322e143788bc6828f04440eb842f00c60204199814b012e04540a38c60834f0aec37841938baa0a820a3cc5f18b62f7459882731f1e34dc3d941338a9630ea08aca551fd6391c0954103885e43f2068cb6302ae2cc200ec01d2062040c06882ad003a008c25681a718be043c1648bdd2142316a081c0d1055a007408a810307fe3162081c097004640cc088813281a3007408880d1003a0ab40818c8b0046152c12c8c9e82070054081802b18aa154473b8dd88267012c3558cc318f239342bc82b08247154422981d281533bbc0d4904480db038462e401d8112034403680a918b200ac01680030002007409181471675048e06880a900da3164199815704690076199812302ae2db42a8835f03da0072054c1330152013c0448c57012e049c0c94199813200920c9c6b90e46176c19985790296059c64182711c32089c640416f811e2d920b6c099045102a6054838b026701b462c40a98152152c1138c8e8153322c036c089022a0ab409981a70002317c150854f0bae18cc0368c5b0d1a3bd4310842f04d602a43d7406d873601b2099c115005603440918c55033208d2091c02703ce05b459c4115855a0454027900b082e00441504115855a0344081c09718aa01742a8823d1ff61aec080c041166103ee2bc8d4521620dec2dc879a81f3153c0b740d181a20444068808901f203ec0818101174a415c137902f0ece1dbc65f82488203040c04b80fb009e008c35c8723022a04045de813305922ee208ac04f012e1aec3ad8023095a0a0c08a812302760b245e141239b3e2f0208ac39b2115040e5d180fb81f6315c62c839d009e008c25681c1064e33e4824813b0592152c83e40fb81f60a3462c40fb81f631ba07cc0d1011203e4081812300560452091c097002a045402086bb174215447fd8ba4822b2e845d2823d1615040e068808901f2025c0118015008e04540e8802b0476384c38681030aa245840918d69072e064464e82c9194106460238175812e1aec3ad908a8207011c0158102822b011c068808901f2008c08a817503222cf48198fd303160a6c137842f193a04e409d8c29193e1c7475d4191808e008c25681c1047a2cfc08782c9162e0a3c5a14183885e38c20bac115008e008c64584ad0382043c6468beb0592062c7148c90822b) (ReplayFast.packedGroup 6 0x25477740ef80ba00ec00e8367016e04340e891610e1a1db40778e2b04362eb207bc06d003a02bc1b380b7021203dc5a18cad008212ac2a8809700d103de07b806c821b09b4585809501e903de07b8041012e03d2084c001000600ac07a8b4281fb025401e806980d2334a036cc2f01ee01b4015855100c602bc7fd9051035e2e4a036cc5b18be1544031806d01020d9c00584eb0582313c2638ae30d0a3182036c5510a960cbc03640f786ce02dc59840f582be042206cc0f7056d03367e98feb0c320732063c0472046396c70240b798ae02c611e80af80163162022c7250d7a0112039c1830381011682e916080170114089845b0016017405b807307760f5408683450a760894208407398ae01cc05b800b00ba0114089832f018e02bc0be8097071608a40588b43195a06b402084b10aa2399c66940b180e60e2c02285511aee0e5c2758cf30e4633446ff8c60815f01cc1c5800b00ba01140898229015e154404b84b1057635dc1cb836f0eae1c843e4842119e619342f38ca880e703341c5800b00ba0114089822908b6383c0398c3f187202c461e40c7818e0112066c5510016011422d8d77072e03f41c58e0f019a064c05740cd8016017402281130452317a05bc293008b002c02e8139008902b662b80a581e2316a02bc041162d011600580451c1e114c1e3838b1daa45448d3404598be015c0568271001601742a8804505122f941c5808117d21a140528be880af02dc1c5805718b502de005805d051e15441dd83d51c9e3d342298388815b011461740a585820aec5674081a10e03346b44045801606bc62d8081008a2f72040c55f001601741dd83d5088e114c1dc85331e9a0dca039c00b00ba069a022cc5f008a015e2758c6103a6315a022c5db0abe002c02e811103da048a005cb930016011402b81bd01e20914039855b0bb203d45ee407389d630bc62f80471be9002e03980630abe06f400581170262394a022c0450ab611642ec81bd00ae04447ca8229082212cc25c801304963a14157407382aa002c0318e52808b317c0de80f100ae01cc122812d05120874160804509d63da477d8abb155e181455b4073825a045c005405782c206f2022c21d048a17f405b402187560d5c77e400b801603c40398c1b00e6002c0788149053d002e005802100e62edc0528b888017008402b8155001a002c0138073010230946158045179a04c429d80ad21c901160398c251de6011461640ad89720034004845b089a047c208408180420204052c54b014a3292040c02100e63252010cb9300ae0554006800b010202b40108ef3030230840a280d9179d0516103800d0012002c138906f0e121c2c3cb87b11be63e3c1cb842f068a35a429c853b21ca0dd420884b9028906060c380d9178900860568009001601cc5e58551004102b60568155183e009c006800b1de6011461040ad80e6306a040c057015a077404080d98aa204c2010c45b065e46f46bb83d122a60082056c0ad20821c2c3908ebb030206f2056c0d9015a152c0528c3a815b015c06c80ad030f157c0408131801a0024005845b01ea46f47258d770a820edc0ea828704850366056807301b230da010c0210a3604c206cc0730abe062a056c05702aa01cc0568c37187a009c022800d00163bcc06c40ad80ae02b4013815503e106060528c5c81b3152c0528caa815b0554006800b00e6176c77981d7085e009c0c340a58af6036202bc057181902062bd80d90455011604982bb0089015e62d8111172602b404081bd014a0604030805703362f4412d8b168337091461780931bf50606052832f045200940458c5f054a30ba052c1810336018402b80a4830300040cd8181040e35e20cdc19b049102b61c58c6081033034040855f0a962f7407e8c5c810306f4040857b1a7217540564081871606f4088808083e313ac62f809300890206031832f0102066c01284eb011609240228c5e83bb01cc2a8818a837b01cc62b4045808a45120c5cbed01fa0a7a0c3d05b04e631d209cc111045102de05b818b14a501ce1c58072814b09345e44073827211647e983670272156c2ec80f508b201cc0de80a504c204446d48ed11f2a358421184c5068614bc118856d1f6102960de83670272176422c81111b523e5421284231ac23a341a1852f046215b47d8813908b217642ad81111f2a36a41b38e8d0a1e18a413580f500e6000c0c380a503b906f603981f100e606f40f381390ab6176407a845900060d9c0888ed121fa3e54262850f0c5209ac052822a837b30840158b4482732e4c09c825900e630bc27580030002317c630827103790a3668f8b3082730a3409c829388b63f4a146c073050b2cc40158c0c84c32d5c0148b0a827304e45c941f1961600ac5c341bd896233cc3568ffd0e46032c6688dfe827304e45ee418796be00a458b4139827200cc0c3813900e606f40bb81dd968a00a45ba41bd830e01cc1378003014906b65a1802916e5061e09c818704b230fa0c3c1390066061c5a1807306ce00a461e8b731da2157c03182991e760b04275818b14bd061e039800304e6029209cc13917b9057e0008271035606b46cc9160827304e40398187195a09cc0af41878006062c15d84b1014a1ad4139839f194d060603180571c3504e6039813904de057e0018c61014b062c15d80a48273)) (q (ReplayFast.packedGroup 6 0x183c1018fcf1f8100be35585c30aaa3a041a68e7f02d6080c3078da0805b09c419f402b812a0e7402480cf04321b2c0e58743052a15ca011c16506590086199814a80073b3c7ee80d8800330345c98021010e008c0158c570002152c6308c5d096243e487e40018006000403b8c5b04460a82015c023010e00ac010802d005e324c651839d1fd609ac0a3402f8002315c1ce8c61186212ac21b80e700f22f72016c021004600bc0298c57005a3162029c02b010e092401780b9017900be0118021066a08842bc802b010e092401780530042021c015839d0006316c03f82a080a732541d181ab1e62077c455402f80560154029402d873a38c4086842f015d008e043802b00460924088802e8047021c015805500420cd4052802d004615ec7c6838f1d3214347f58279010209f40ff402380aa026411b82bb1a8e008c048402d814a021c000802b004200b47c68e99093a0e5c073cc5919f2317a016c02d000602645b98237086a0aec7e590151a8e09ac0c481ef0121029619885811e62021c000802b004209240178f8d1d3212741cb8c5f19f20acc81940879726021c073802b004203e462c80ef0a96012435d8749014a0bcc62f80fb18b90296077854b192e029464c80fb83be18cc7e040a580921aec3a4913d0f660292029c053022903e601580550542077c7f5812b00a60c3408a90b5043d03be04a8c5681cf00ac07383310042024c89e872301de13ac0af40ef8ab2038416480bc81cf00ac2bd83310aa6077c7f5812b025e0c3410f832b047e08e42b88f330b1a18442f6908080470574087802281bb1d243da80a4819b3a640928f8c815f46745ee40a5809210d41e281e1202102062c782b702e500ae1428b930042020415080a500923dec3ad80af18ae00ac63040af8666315c057813b18b502be024809304450296010808100923dec3ad8c57073a422c62c40818102021e01082a1010e089c62d40878126040c091408180422cc462c80491ef61dbc3a48331054217742bd8f9918be024c0248283078a404420284a1094e0e641a78d5280570e746ff402180423032011cfb90502039a010cc551726008405b80630abe008c0578b310056318407e8c568043020401080ae8103002c0668fd303be3fac1af907f028604fc0438f33046643b2010c023014a018c630828500422d8c12f905f206900866308b31004203c4031855f014203b4083854b18ba01ec62f80810d0a0aec16089d081b7043c12f40bd83be036c7f540b98b8634c405c81ff03d1008e6068c55065e157c0114091805a2d7a021ccbd18b500c6002803100860ccc8a44043800a04440028031031a010c05e804d01ba001419981570062315c62d839b0492024205ec005006202f45ee40dd800a0ccc08f8042817b03ec0aa80bc813300b45ba404398b600c404c839b00b60014199813106ce02f40e38043009a024604b80f880872c545ae80430121026662b80310aba00142ec8211013a15ec22084b3097203bc3528535089205842194031800a042c0188005013202fe0058c548133026462d839b18c21d6462f409998ae303415080050af60ccc2ea812c80ef15640d0400598b201dc6068099000a0a842a985790546004409a87ed082e42b471a8d448133315c03bc553181a0014198802381c20a82002cc590046001403b8c4f016e043c5ee8c5716620a1404b80dc80ef40ec011c02318aa001462b8c61206a10dc8518fcb2036316a011cc0d000a01dc0118c5b18c231542a5813d18ba317c2bd8f9880ef016c10a85591e2a0f042bf91271e020502002c00518b100c610a81051e29001660680052076318405b81a500e612bc2af805b046a315c598806900da00fc0e48bdc800b31846068031098e030c0db82c100ee00142c982151e2a09ac03984af0576094c7e58ffd15721c8c17f820b0de61db438d81791c121b0c26b84750a96107a002cc0d006201dc1608c61000a01ce04b816e800b131c02d800518ae31542ae85fd01322d9c039854b0ba22da204cc2bb095e030c0db802d03161dac39187cb04a2094c327864d04ae0bf413b872f0e561c0c3e880bf1ba23522002c2bb095e02640028c6718d637dc3428f5f085e2b8c0c88bde800b316c0028c5e8133318c638813d18e901de16084c700b6026401a802509d6313c49940319b5e00d4018807709d6318462a8b3116c6316c257909d0086023c62f8e490aba045c62e41919ed21a8413d81508317025c668876d0d720ce46ff41178662045a0c3c43f21563ef203bc559013a0f0410a8e0d00b6038c03b81c4830307d42c7417d873e06420bac57b06ed00be02a802e821341bc66c8e5c807b00f408440fd895603f20b0c4930c3d057e1e582528123024407c41558666044c02c40f98f8a081466940f7997603e407b870881bf10fc13a80df0f1901ce1cd8072829302440148cd2821302340844145873605d209ec4af0576427209cc39b041104c6013819903cd04b62a9812e8217154c0854059813a016401240fb88ba3adc774407f80aa3fac095827904fa080c0ff80fa80a700c40ae80531fd6077c095827b222a01fa091c04907461f1208fc09d00a1045e2bd813c821b12b4193410980521aba07bc6831bf103be2bd809d053a0c7c1ba406d81ee018402e806d015e0d9c05b810901de2d0c5d58bf503a2) (ReplayFast.packedGroup 6 0xccc0308c2e80ef0cc4199805518ae316416083310666131c25684eb1265018629e806080eb09cc36d407181262e7a035c003011101860b1800480b30cf47874055803a01160018c0c807b013c35d87490b863e247c3834d03960cec71786b6806710fc0ce870f025201ac3854031895a0a0a003c113000d00be0278041166500ae198857b1cd500660478b62802315ec861400788ba175402c84148007000c05f8006800700ac8498011009e00ac00381110666000c0178b9300a2022c2758b6318c2315c25890b704aa10848988019011900be07780c3000e044401c8c57073a079404a8bdd00ee1d1c66887a70f1a0dbc217820118bd004601c802b000e04440bf8b9300060b04275802b000e00cc01c811102fe01f402781b7006209bc0f2802f1d8e004462d4031800e00e4015811102fe01145ee402b8062028c001803109d62d8c146802b17b900c60188007001631540038333007205b40aa804f000e01cc0018c611662315c5b184b1029201d40c6802c806736346e7805503f635c2018c0031726001c0058079007206dc27582c1012600bc62f808700e900be0058c55005e06342bd8245043a00b41108ab4805f0ccc2ec80d6801f012c007402b811e3d42007c26f0e0d001e62c803d000e028c06d8061001d001e01e8003000e31845b1903509d609bc04784af1f963d447ad842f051a3f4c62a40078006318401c800702fe00cc0228c5517ba10dc1378fca800f15ec598828d0082001c5ee826f005605a404e8c55086e3b2435e8725215100ae5b18269018e2e4a003cb3100820a345b1857b066200c41348b9300561aac04080d7005e31540a78465072e001a017c54f024200bc62d403d807a36340fe8c5918ae00f403f84ab04ce42dc5b18b31012e007c03a876f00e23d3a03fc00318c101c620b8406807b315c62c8c5d007a07f47608fb104aa072c0bb8f2f166201040018c610956025c27582d119da023438587570d66106c20c85e503760dbc4f28d2880d70d341cb806a807b00f462e800318ae316462a8b6318c212ac05b8b3109d601fa01ecc5d16c6013c0018c5718b2025c63084ab09d610ec168808d04a21acc00cc0ab00e1003e00c8119001e3a6406a8f248007000c0058c550006044401e8f090b020ccc0b383ff085e469462d8b931f7e317a02bc0d117250156088842719b900f600183ff0006002c62a8003022200e462b8c5b005a0ccc2bc816718be09c402780970106049c0fe828d216e0954127871d0e46330c6688cbd1c7a333a016cc570736316a008d11321023f02001c011005a02c41978039000600f40b680ff02ee015c02a403d802200b40588097007a01d6598828d18be01043558271227e32fc048403d81fe0042001c011005a02c401c826d000600f407f805583fa05dc1638d9a807b025c058803901fe00aa012cb31172600f45b14003802200b401283670072014c03a8ec103fa09540018054804b00b41b38011065e043c01c8061013e0092015c02b16c500b6008802d0136028e0bb8bdc8137154462b8f21032e03c40198269036e09141488c5f04e206fc386828d0d71024612a8d01036500b6008802d021e00e41978061004a026c62b408784e2067a03acfdd00c20cbc2eb814f1fa211940b382c903f20d5c12e822d228e09fc2b681f3036101565c98c5b0212317a016c011021e00e403080ff16c60cbc012808b0066315c0b4802b851a317c5c98271018d007e02080d2803301d474c8f251e523e32008c0530056174c6c68e6304ce079401685790cee00440fa85f7085210ac07985650ad2038402a801f003222fc11780e2805b00ac7318d8d04ce174c02985790cee00440fe81f50bee3d5c21580f30aca15a4070805506620e54016852f05ae02ea015c02b18a9011679781e5030a37c2015c02b012100b62e1857d1b42021c76a8695079a0fac0c0402b98b2317401585c3008a3b548c68397005a317a022c0530072085c10781f5051500ae62e804f0a9a15f401c8b930056056c62f8271214e02bc022802d08361064045809b0e920e841cc878916c639543a680c700520d52015cb9318ba315c1ce802d18be1a3484f802a805b013c016402b8b86315c1ce80ef009e153473f802b0ea61aac6be837b01460adc0fe8b628123315404880a4815f013c02282dc812300e40488579009e316462f8c5b18ba09c4022833f0736315c04e82dc8123175c2bc854f1cd600647d2815b009e316462d8c5707360244135826f17ba060c2a7815b18ae175c2bc8e6b0032007c7d2805300721894314814d0e7e18dc347869103ea05140da828d02360e4c06040918736013c02980391b3607f40fa8097015e02445ee40af831e09fc0a881ef085e0a343e240a5814a31542c0833102ce2e4c62d83a3015d029662a8c57044202945c9839d015f06dc62c8c5f048a3aba052c57902ce2e4c0db821d073a0914473409981ca441204acdf10361024621b80ea811b07ac3de8420810f3b5428c8da080f3011c03c40818052031a03fc2d1008245da03cc04f04c901de3868723215101c680e81788007155c00140598ba2090202ac579211900c61988058800300c4000405383c60472002c005000101262ea814a800f09ac0468029000e1b1c076803d03ee06e40c48cf500e100be024913d0e1a00bc1cb91a71daa))) (q (q (ReplayFast.packedGroup 5 0x9c1a68059085e18941358d9c804f0004002820d21823e22012c00103460014617804f2015008e00080228007000c12440239e460012010c001000a00e48918e5300a60954131803b00b609a462d802104d60a347024021800200140e1821300450036014803f001a1aca00dc003047a1544142817d020212b404b806900ba2e4a00ccc570036317a00acc59000302fc00a8000800f01f4606400180fa020c0248015185e00840038001066605b400c4021972600840498007804a303400e80010102317c00382a0804b000c010cc2f002b000402f802a801f161c03c4001801e02fc0008cdb0029005e13980010aa607646c98255049e1c7466187ad0061005600a800f017e000400b855d02c60a3200bc015001e02fc0008bdd1e4606b4000802703b2364c12a8f2300ea02cc0338b30802b003c05f800103b23c8c2a98021002e2f7402686ab19863fcc3d9803118be063400a826b03863c9c101805b005a009200bc00f017e00045ee804d0d56330c7f987b3002e154c0ec8c5f006309cc0c3402b834e0002010c08b001e02fc000833304d2016c01840178bb21574015401581923812007cc2f002a01ac5ee80170142010c007807100420194199809300ad003e0018c0d00d6318405482bb0356003a021c015185e2f7400b804b00d63184010c003181a0aec59881d1001d005e00c8003008a09240544015817e30bc5ee8043010e008402a804504de316c0168c611662037c62f8061002a10bc1228017009606ac042404397ba315c0448021009a30bc137804503a2395c38687470206010a044c07d011101d6026843f00e90226099808785420112024c54b0666012462e4085985e2f7403980a8804317540104083808a301a03bc04122650036006807680af003402b407f801a0692028c00d00a101be006824680c3003405a404b801a0182018c00d19fd006e04b8030802b174407b400d801a01fc617400d8006303481a826f001a1c2c390801d003500360018c0d003a13ac81a826f002a40c42a5800d1cae074400e876d04a606ac38f87c702e231848188e03095e10bc3278fd30d062d040ca8b42801b003462a401b89d6094a00ad03504de1c8c1278003002a395a006d03504de000c0418cbb19d20034391824f002b06a4606400d8396080c81a9031086e09bc0258015001a006c3a386df1c4640241658137069a0e5c0c480cb02a601bc07480851615020e81a9031086e09bc025870d0e161b7c3b68721205a102203fc07f2061020602780f480ff1004053800480fb000c617400b8016096400240798aa607640e783650ae101de139843919d60262030c15700ee) (ReplayFast.packedGroup 4 0x1d6c8a084d306fa1cec3e886b90e1a0e5c3e680770a96080c76a8c5b0b36192c32782cd0ce9004600080250022315400d81a3000a30bc00a801916c62cc45c98269003e08ec1508c5b00f6037462f40258002004462a801b03460014617802f002a027459881d1054200942bd82a718bd00461b380110002030c00d8019034600146178b31015a09a411d401180222e4a00dc019003601cc00d808b0662014400d801904d1006e032801b0002068c0028c2f054201ec62f80f5010200ec0238c5517260eec73b8e4e8037000400a81a3000a30bc00c8003003a02dc62a804f0102317c1508c6118ae00f409c8c5a803300040d18005185e0074630801918aa006c62f8027172601b462b80ad00de3a64342820716620e5c7dd8076804f006403f8c548037000400c8c55065e068c00a82a1000a30bc03d815918ae006c62d40198002068c00a82a1000a30bc00e8c61009e00645c9802718be17442a7807b18ae12ac1ce8cc9085e0702013c2df0051006600081a3000a30bc00a82a1003a31840258b3103a2009462f8435004e2f7401a80188053033462b4027861600cc3428c5a803300040d180150542012c0128005185e0a14027817b0031009600081a3000a30bc59881d1050a013c00e8c610ba2153c319807b18ae009420b85f904aa)) (q (ReplayFast.packedGroup 2 0x28401c8e53001a016c134400b8002031400240098002008c00281d918be076c5ee800b18aa10dc00880130012016c8368b93001e0e8c7fa849d1f6205d41468f4b18ad004600081a70009000e00080150032004403981a3000a30bc001801b1662010400e8c6118ae12ac7e28d7b08ea082427f8b63003e) (ReplayFast.packedGroup 1 0x8c590006001c0008009000a008c0ec8fb1004100260048001000a002c5ee800d16c600dc729801700c63152006c00100162f740118b31000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28152 : (runProg 6 (evenMask 217) (s28152,get4 s28152 0) p28152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h21 h34 h50 h74 h77 h85 h89 h98 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u13 := (R (R (R (R (R Z7424 u21 21) u34 34) u77 77) u85 85) u98 98)
  have u25 := (R (R (R (R (R Z7633 u21 21) u34 34) u85 85) u89 89) u98 98)
  have u9 := (R u25 (R u13 (R u1 Z423 1) 13) 25)
  have good : Claims4 f s28152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4014,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1142 u85 85),Z5067,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2083,Z7393,Z2083,Z2083⟩,Z3006⟩,⟨⟨Z189,Z4222,Z189,Z189⟩,⟨Z1406,Z5356,Z1406,Z1406⟩,⟨(R u48 Z2255 48),(R (R Z7682 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3207 u128 128)⟩,⟨⟨Z389,Z4446,Z389,Z389⟩,⟨(R u32 Z1581 32),(R (R Z6721 u34 34) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2407 48),Z3464⟩,⟨⟨(R u74 Z714 74),Z4658,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1945 u34 34) u54 54),Z7064,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,(R u113 Z2724 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1200 u85 85),Z5136,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2165,(R (R Z7530 u34 34) u98 98),Z2165,Z2165⟩,Z3047⟩,⟨⟨Z247,Z4274,Z247,Z247⟩,⟨(R u32 Z1432 32),Z5402,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u13 Z2302 13),(R (R Z7752 u34 34) u98 98),(R u13 Z2302 13),(R u13 Z2302 13)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u74 Z501 74),Z4502,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1643 96),Z6777,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2457 48),Z3559⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4710,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1995,(R (R Z7128 u34 34) u98 98),Z1995,Z1995⟩,Z2815,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4136,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1238 96),Z5189,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2211,Z7598,Z2211,Z2211⟩,(R Z3101 u128 128)⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5564,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R Z2343 u77 77),Z3335⟩,⟨⟨Z550,Z4562,Z550,Z550⟩,⟨Z1796,(R (R Z6845 u34 34) u98 98),Z1796,Z1796⟩,(R u113 Z2515 113),Z3644⟩,⟨⟨Z967,Z4777,Z967,Z967⟩,⟨Z2019,Z7168,Z2019,Z2019⟩,(R (R (R Z2866 u52 52) u54 54) u64 64),Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4174,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u74 Z1347 74),Z5265,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2233,(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),Z2233,Z2233⟩,Z3147⟩,⟨⟨Z348,Z4386,Z348,Z348⟩,⟨(R u96 Z1549 96),Z5704,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2376 112),Z3430⟩,⟨⟨(R u74 Z595 74),Z4614,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u116 Z1863 116),(R (R Z6949 u34 34) u98 98),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2659 116),Z3675⟩,⟨⟨Z1029,Z4899,Z1029,Z1029⟩,⟨(R u48 Z2041 48),(R (R Z7335 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2959,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1173,Z5080,Z1173,Z1173⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7491 u34 34) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z193,Z4232,Z193,Z193⟩,⟨(R Z1410 u89 89),Z5374,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7733 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z403 u80 80),Z4466,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1601 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2411 48),Z3501⟩,⟨⟨Z724,Z4670,Z724,Z724⟩,⟨Z1954,Z7091,Z1954,Z1954⟩,(R u118 Z2780 118),Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1209 32),Z5155,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2178 74),Z7551,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3051⟩,⟨⟨Z263,Z4282,Z263,Z263⟩,⟨(R u96 Z1446 96),Z5413,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u13 Z2310 13),(R (R Z7766 u34 34) u98 98),(R u13 Z2310 13),(R u13 Z2310 13)⟩,Z3317⟩,⟨⟨(R u74 Z509 74),Z4518,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1649 96),Z6804,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3572⟩,⟨⟨(R u50 Z898 50),Z4722,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z2002,(R (R Z7134 u34 34) u98 98),Z2002,Z2002⟩,Z2827,Z3831⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1245 96),Z5200,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2218,Z7608,Z2218,Z2218⟩,Z3115⟩,⟨⟨Z310,Z4346,Z310,Z310⟩,⟨(R u32 Z1521 32),Z5575,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R Z2347 u77 77),Z3384⟩,⟨⟨Z560,Z4570,Z560,Z560⟩,⟨Z1815,Z6854,Z1815,Z1815⟩,(R (R u113 Z2521 113) u114 114),Z3651⟩,⟨⟨Z988,Z4822,Z988,Z988⟩,⟨Z2023,(R (R Z7310 u34 34) u98 98),Z2023,Z2023⟩,(R u116 Z2872 116),Z3870⟩⟩,⟨⟨⟨Z158,Z4184,Z158,Z158⟩,⟨(R Z1355 u89 89),Z5291,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2237,(R (R Z7657 u21 21) u85 85),Z2237,Z2237⟩,Z3153⟩,⟨⟨Z352,Z4394,Z352,Z352⟩,⟨(R u96 Z1559 96),Z5777,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2386 112),Z3436⟩,⟨⟨(R Z616 u80 80),Z4624,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1873,(R (R Z6979 u21 21) u85 85),Z1873,Z1873⟩,(R u116 Z2672 116),Z3701⟩,⟨⟨(R u116 Z1035 116),Z4931,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u48 Z2050 48),(R (R Z7342 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2965,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1191,Z5108,Z1191,Z1191⟩,⟨Z2133,(R (R Z7504 u21 21) u85 85),Z2133,Z2133⟩,Z3029⟩,⟨⟨(R u1 Z201 1),Z4246,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1418 32),Z5390,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2279 112),(R (R Z7739 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3250⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4478,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1605 96),Z6765,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2431 112),Z3510⟩,⟨⟨Z768,Z4686,Z768,Z768⟩,⟨(R u118 Z1966 118),Z7103,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u118 (R Z2785 u114 114) 118),Z3763⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4110,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u32 Z1216 32),Z5165,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2198,(R (R Z7569 u21 21) u85 85),Z2198,Z2198⟩,(R (R Z3078 u52 52) u64 64)⟩,⟨⟨Z286,Z4294,Z286,Z286⟩,⟨(R u96 Z1456 96),Z5522,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u13 Z2315 13),Z7775,(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3322⟩,⟨⟨Z519,Z4534,Z519,Z519⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z6819 u21 21) u34 34) u85 85) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2477 112),Z3613⟩,⟨⟨(R Z932 u114 114),Z4737,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z2009,Z7141,Z2009,Z2009⟩,Z2836,Z3855⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5206,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2225,Z7629,Z2225,Z2225⟩,Z3132⟩,⟨⟨Z326,Z4358,Z326,Z326⟩,⟨(R u32 Z1531 32),Z5680,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2351 48),Z3393⟩,⟨⟨Z564,Z4584,Z564,Z564⟩,⟨(R Z1840 u34 34),Z6878,(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R u116 (R u113 Z2604 113) 116),Z3660⟩,⟨⟨Z992,Z4858,Z992,Z992⟩,⟨Z2027,(R (R Z7322 u34 34) u98 98),Z2027,Z2027⟩,(R u113 Z2921 113),Z3874⟩⟩,⟨⟨⟨Z162,Z4198,Z162,Z162⟩,⟨(R u25 Z1375 25),Z5309,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2241,(R (R Z7663 u21 21) u85 85),Z2241,Z2241⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z375 u16 16),Z4410,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u32 Z1573 32),Z5833,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2390 112),Z3446⟩,⟨⟨(R u13 Z632 13),Z4634,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨Z1899,(R (R Z6994 u34 34) u98 98),Z1899,Z1899⟩,(R u116 (R Z2676 u114 114) 116),Z3707⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4971,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u112 Z2065 112),(R (R Z7358 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2985,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u85 85),Z5122,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2139,(R (R Z7511 u21 21) u85 85),Z2139,Z2139⟩,Z3035⟩,⟨⟨(R u65 Z221 65),Z4258,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1425 32),Z5396,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R (R Z7746 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3254⟩,⟨⟨(R u74 Z491 74),Z4486,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1624,Z6770,Z1624,Z1624⟩,(R u112 Z2435 112),Z3540⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4694,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1984,(R (R Z7114 u21 21) u85 85),Z1984,Z1984⟩,Z2797,Z3823⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4124,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1229 96),Z5174,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,(R (R Z7593 u34 34) u98 98),Z2205,Z2205⟩,(R u116 Z3087 116)⟩,⟨⟨Z293,Z4310,Z293,Z293⟩,⟨Z1466,Z5537,Z1466,Z1466⟩,Z2332,Z3326⟩,⟨⟨(R Z538 u9 9),Z4546,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1783,(R (R Z6839 u34 34) u98 98),Z1783,Z1783⟩,(R u113 Z2511 113),Z3617⟩,⟨⟨Z941,Z4761,Z941,Z941⟩,⟨Z2015,Z7154,Z2015,Z2015⟩,Z2840,Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u25 Z1312 25),Z5247,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2229,(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),Z2229,Z2229⟩,Z3139⟩,⟨⟨Z335,Z4376,Z335,Z335⟩,⟨(R u32 Z1535 32),Z5689,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2362 48),Z3399⟩,⟨⟨(R Z590 u16 16),Z4600,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1851,Z6892,Z1851,Z1851⟩,(R u113 Z2614 113),Z3668⟩,⟨⟨(R u116 Z1019 116),Z4881,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2032 48),Z7328,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 Z2933 113),Z3878⟩⟩,⟨⟨⟨Z184,Z4212,Z184,Z184⟩,⟨Z1395,Z5334,Z1395,Z1395⟩,⟨(R u48 Z2248 48),(R (R Z7669 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3190⟩,⟨⟨Z380,Z4426,Z380,Z380⟩,⟨(R u32 Z1577 32),Z5849,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2403 48),Z3456⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4646,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨Z1923,(R (R Z7056 u21 21) u85 85),Z1923,Z1923⟩,(R u118 (R u113 Z2712 113) 118),Z3713⟩,⟨⟨Z1138,Z5030,Z1138,Z1138⟩,⟨(R u112 Z2073 112),Z7368,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2996 u114 114),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4018,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,Z5069,Z1148,Z1148⟩,⟨Z2084,Z7395,Z2084,Z2084⟩,Z3009⟩,⟨⟨Z190,Z4226,Z190,Z190⟩,⟨(R Z1407 u89 89),Z5359,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z7683 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3211⟩,⟨⟨Z392,Z4450,Z392,Z392⟩,⟨(R u32 Z1582 32),Z6732,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2408 48),Z3465⟩,⟨⟨(R u74 Z715 74),Z4662,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1948 u54 54),Z7066,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u118 Z2774 118),Z3721⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,Z5137,Z1201,Z1201⟩,⟨(R u74 Z2166 74),Z7539,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3048⟩,⟨⟨Z260,Z4276,Z260,Z260⟩,⟨(R u96 Z1440 96),Z5404,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2303,(R (R Z7753 u34 34) u98 98),Z2303,Z2303⟩,(R Z3260 u128 128)⟩,⟨⟨(R u74 Z504 74),Z4506,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1644 96),Z6793,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2458 48),Z3560⟩,⟨⟨Z883,Z4714,Z883,Z883⟩,⟨Z1996,(R (R Z7129 u34 34) u98 98),Z1996,Z1996⟩,Z2821,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1241 96),Z5192,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2212,Z7601,Z2212,Z2212⟩,Z3105⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5565,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R Z2344 u77 77),Z3337⟩,⟨⟨Z554,Z4564,Z554,Z554⟩,⟨Z1812,(R (R Z6846 u34 34) u98 98),Z1812,Z1812⟩,(R u113 Z2517 113),Z3645⟩,⟨⟨Z984,Z4789,Z984,Z984⟩,⟨Z2020,Z7170,Z2020,Z2020⟩,(R u118 (R u116 Z2867 116) 118),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4176,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u74 Z1350 74),Z5267,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2234,(R (R Z7652 u21 21) u85 85),Z2234,Z2234⟩,Z3150⟩,⟨⟨Z349,Z4388,Z349,Z349⟩,⟨(R u96 Z1556 96),Z5746,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2377 112),Z3432⟩,⟨⟨Z600,Z4616,Z600,Z600⟩,⟨(R u116 Z1864 116),(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u116 Z2662 116),Z3680⟩,⟨⟨(R u116 Z1030 116),Z4917,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2044 48),(R (R Z7336 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2962,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4034,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1174 u21 21),Z5081,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2110,Z7499,Z2110,Z2110⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z194,Z4234,Z194,Z194⟩,⟨(R Z1412 u89 89),Z5376,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7734 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z404 u80 80),Z4470,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1602 96),(R (R Z6738 u34 34) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2428 112),Z3503⟩,⟨⟨(R u13 Z735 13),Z4674,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u118 Z1958 118),(R (R Z7097 u34 34) u98 98),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u118 (R Z2781 u114 114) 118),Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1210 32),Z5156,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u74 Z2181 74),Z7562,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3052⟩,⟨⟨Z265,Z4284,Z265,Z265⟩,⟨(R u96 Z1450 96),Z5414,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R (R Z7767 u34 34) u98 98),Z2312,Z2312⟩,Z3319⟩,⟨⟨(R u74 Z510 74),Z4522,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1652 96),(R (R Z6808 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2472 112),Z3574⟩,⟨⟨(R u50 Z899 50),Z4726,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z2004,(R (R Z7135 u34 34) u98 98),Z2004,Z2004⟩,Z2833,Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4150,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1247 96),Z5201,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2219,Z7611,Z2219,Z2219⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z320,Z4348,Z320,Z320⟩,⟨(R u32 Z1522 32),Z5582,(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2348,Z3385⟩,⟨⟨Z561,Z4574,Z561,Z561⟩,⟨Z1817,Z6859,Z1817,Z1817⟩,(R u50 (R u49 Z2531 49) 50),Z3654⟩,⟨⟨Z989,Z4824,Z989,Z989⟩,⟨Z2024,Z7312,Z2024,Z2024⟩,(R u118 (R u116 Z2878 116) 118),Z3871⟩⟩,⟨⟨⟨Z159,Z4186,Z159,Z159⟩,⟨Z1360,Z5294,Z1360,Z1360⟩,⟨Z2238,(R (R Z7658 u21 21) u85 85),Z2238,Z2238⟩,Z3156⟩,⟨⟨Z353,Z4398,Z353,Z353⟩,⟨(R u96 Z1560 96),Z5784,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2387 112),Z3437⟩,⟨⟨(R u13 Z621 13),Z4626,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6981 u21 21) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u116 Z2673 116),Z3703⟩,⟨⟨Z1036,Z4948,Z1036,Z1036⟩,⟨(R u112 Z2058 112),(R (R Z7353 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u50 Z2966 50),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1192,Z5109,Z1192,Z1192⟩,⟨Z2134,(R (R Z7505 u21 21) u85 85),Z2134,Z2134⟩,Z3030⟩,⟨⟨(R u13 (R u1 Z205 1) 13),Z4248,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u32 Z1419 32),Z5391,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R (R Z7741 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3251⟩,⟨⟨(R u65 Z447 65),Z4480,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1606 96),Z6766,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2432 112),Z3512⟩,⟨⟨Z770,Z4688,Z770,Z770⟩,⟨(R u118 Z1970 118),(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2787,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1218 32),Z5166,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2199,(R (R Z7571 u21 21) u85 85),Z2199,Z2199⟩,(R u116 Z3080 116)⟩,⟨⟨Z287,Z4298,Z287,Z287⟩,⟨(R u96 Z1457 96),Z5525,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,Z7781,Z2326,Z2326⟩,Z3323⟩,⟨⟨Z522,Z4536,Z522,Z522⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6820 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2478 112),Z3614⟩,⟨⟨(R Z933 u114 114),Z4743,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z2010,Z7143,Z2010,Z2010⟩,Z2837,Z3856⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4158,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5223,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2226,Z7630,Z2226,Z2226⟩,Z3134⟩,⟨⟨Z330,Z4366,Z330,Z330⟩,⟨(R u32 Z1532 32),Z5685,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2359 48),Z3394⟩,⟨⟨Z565,Z4586,Z565,Z565⟩,⟨(R Z1843 u52 52),Z6887,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 (R u113 Z2605 113) 116),Z3663⟩,⟨⟨(R Z1014 u52 52),Z4861,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2028,Z7323,Z2028,Z2028⟩,(R u113 Z2924 113),Z3875⟩⟩,⟨⟨⟨Z165,Z4202,Z165,Z165⟩,⟨(R u25 Z1376 25),Z5328,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2242,(R (R Z7664 u21 21) u85 85),Z2242,Z2242⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4414,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 Z1574 32),Z5839,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2399,Z3447⟩,⟨⟨(R u13 Z633 13),Z4638,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨Z1919,(R (R Z6999 u34 34) u98 98),Z1919,Z1919⟩,(R u116 (R Z2677 u114 114) 116),Z3708⟩,⟨⟨Z1133,Z4996,Z1133,Z1133⟩,⟨(R u112 Z2067 112),(R (R Z7359 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2988,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4066,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u85 85),Z5128,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2142,(R (R Z7523 u34 34) u98 98),Z2142,Z2142⟩,Z3037⟩,⟨⟨(R u65 Z227 65),Z4262,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1426 32),Z5397,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R (R Z7747 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3255⟩,⟨⟨(R u74 Z497 74),Z4490,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1629 32),Z6771,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2436 112),Z3542⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4698,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1989,(R (R Z7115 u21 21) u85 85),Z1989,Z1989⟩,Z2807,Z3824⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,⟨(R u96 Z1232 96),Z5176,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2207,(R (R Z7594 u34 34) u98 98),Z2207,Z2207⟩,(R u116 Z3092 116)⟩,⟨⟨Z294,Z4314,Z294,Z294⟩,⟨(R u25 (R u13 Z1485 13) 25),Z5541,(R u25 (R u13 Z1485 13) 25),(R u25 (R u13 Z1485 13) 25)⟩,Z2333,Z3327⟩,⟨⟨Z544,Z4548,Z544,Z544⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6840 u34 34) u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u113 Z2512 113),Z3618⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4762,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2016,Z7155,Z2016,Z2016⟩,(R (R (R Z2861 u52 52) u54 54) u64 64),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u25 Z1314 25),Z5248,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2230,(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),Z2230,Z2230⟩,Z3141⟩,⟨⟨Z336,Z4378,Z336,Z336⟩,⟨(R u96 Z1546 96),Z5691,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2363 48),Z3424⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4602,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u116 Z1852 116),Z6898,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 Z2615 113),Z3670⟩,⟨⟨(R u116 Z1022 116),Z4885,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2035 48),Z7330,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2936 113),Z3879⟩⟩,⟨⟨⟨Z185,Z4214,Z185,Z185⟩,⟨Z1403,Z5338,Z1403,Z1403⟩,⟨(R u48 Z2249 48),(R (R Z7670 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3191⟩,⟨⟨Z382,Z4430,Z382,Z382⟩,⟨(R u32 Z1578 32),Z5852,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2404 48),Z3460⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4650,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨Z1924,(R (R Z7058 u34 34) u98 98),Z1924,Z1924⟩,(R u118 (R u113 Z2713 113) 118),Z3715⟩,⟨⟨(R u118 Z1139 118),Z5052,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2074 112),Z7374,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z2997 u114 114),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4022,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1154,Z5072,Z1154,Z1154⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7397,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3018⟩,⟨⟨Z191,Z4228,Z191,Z191⟩,⟨(R Z1408 u89 89),Z5361,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z7684 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3222⟩,⟨⟨Z398,Z4454,Z398,Z398⟩,⟨(R u96 Z1599 96),Z6734,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2409 48),Z3467⟩,⟨⟨(R u74 Z716 74),Z4666,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z7083 u21 21) u85 85),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R u118 Z2775 118),Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4082,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1203 32),Z5151,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u74 Z2169 74),Z7542,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3049⟩,⟨⟨Z261,Z4278,Z261,Z261⟩,⟨(R u96 Z1444 96),Z5406,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u13 Z2304 13),(R (R Z7763 u34 34) u98 98),(R u13 Z2304 13),(R u13 Z2304 13)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u74 Z506 74),Z4510,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1645 96),(R (R Z6796 u34 34) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2461 48),Z3561⟩,⟨⟨Z894,Z4716,Z894,Z894⟩,⟨Z1999,(R (R Z7130 u34 34) u98 98),Z1999,Z1999⟩,Z2822,Z3829⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4142,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1242 96),Z5194,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2214,Z7603,Z2214,Z2214⟩,Z3108⟩,⟨⟨Z308,Z4338,Z308,Z308⟩,⟨Z1519,Z5570,Z1519,Z1519⟩,(R Z2345 u77 77),Z3339⟩,⟨⟨Z557,Z4566,Z557,Z557⟩,⟨Z1813,(R (R Z6847 u34 34) u98 98),Z1813,Z1813⟩,(R u113 Z2519 113),Z3647⟩,⟨⟨Z985,Z4791,Z985,Z985⟩,⟨Z2021,Z7307,Z2021,Z2021⟩,(R u118 Z2869 118),Z3868⟩⟩,⟨⟨⟨Z141,Z4178,Z141,Z141⟩,⟨(R u74 Z1352 74),Z5273,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2235,(R (R Z7653 u21 21) u85 85),Z2235,Z2235⟩,Z3151⟩,⟨⟨Z350,Z4390,Z350,Z350⟩,⟨(R u96 Z1557 96),Z5766,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2378 112),Z3433⟩,⟨⟨Z601,Z4618,Z601,Z601⟩,⟨(R Z1866 u98 98),(R (R Z6974 u21 21) u85 85),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u116 Z2663 116),Z3684⟩,⟨⟨(R u116 Z1031 116),Z4923,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2047 48),(R (R Z7339 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u50 Z2963 50),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,Z5086,Z1181,Z1181⟩,⟨Z2122,(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98),Z2122,Z2122⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u1 Z195 1),Z4238,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,Z5378,Z1413,Z1413⟩,⟨(R u112 Z2274 112),(R (R Z7737 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3248⟩,⟨⟨(R Z405 u80 80),Z4474,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1603 96),Z6739,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2429 112),Z3505⟩,⟨⟨(R Z749 u16 16),Z4678,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1959,Z7098,Z1959,Z1959⟩,(R u118 (R Z2782 u114 114) 118),Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1212 32),Z5158,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2183 u98 98),Z7563,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3075 u64 64)⟩,⟨⟨Z267,Z4286,Z267,Z267⟩,⟨(R u96 Z1451 96),Z5417,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u13 Z2313 13),(R (R Z7768 u34 34) u98 98),(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3320⟩,⟨⟨Z512,Z4526,Z512,Z512⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6815,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u112 Z2473 112),Z3575⟩,⟨⟨(R u50 Z903 50),Z4730,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z2006,(R (R Z7136 u34 34) u98 98),Z2006,Z2006⟩,Z2834,Z3852⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u25 Z1255 25),Z5202,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2223,Z7616,Z2223,Z2223⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z322,Z4350,Z322,Z322⟩,⟨(R u32 Z1523 32),Z5603,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2349 48),Z3388⟩,⟨⟨Z562,Z4578,Z562,Z562⟩,⟨Z1818,Z6860,Z1818,Z1818⟩,(R u116 (R u113 Z2602 113) 116),Z3656⟩,⟨⟨Z990,Z4839,Z990,Z990⟩,⟨Z2025,Z7316,Z2025,Z2025⟩,(R u118 (R u116 Z2879 116) 118),Z3872⟩⟩,⟨⟨⟨Z160,Z4190,Z160,Z160⟩,⟨(R u25 Z1362 25),Z5296,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2239,(R (R Z7659 u21 21) u85 85),Z2239,Z2239⟩,Z3157⟩,⟨⟨Z354,Z4402,Z354,Z354⟩,⟨(R u96 Z1561 96),Z5800,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2388 112),Z3439⟩,⟨⟨(R u13 Z622 13),Z4628,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6992 u34 34) u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u116 Z2674 116),Z3704⟩,⟨⟨Z1095,Z4950,Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R (R Z7354 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2973,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5113,Z1193,Z1193⟩,⟨Z2135,(R (R Z7508 u21 21) u85 85),Z2135,Z2135⟩,Z3031⟩,⟨⟨(R u1 Z207 1),Z4250,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1420 32),Z5393,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R (R Z7744 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3252⟩,⟨⟨(R u74 Z486 74),Z4482,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1607 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2433 112),Z3515⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4690,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1972 u98 98),(R (R Z7110 u21 21) u85 85),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2795,Z3820⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4118,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1219 32),Z5168,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,(R (R Z7577 u21 21) u85 85),Z2203,Z2203⟩,Z3081⟩,⟨⟨Z288,Z4302,Z288,Z288⟩,⟨(R u96 Z1458 96),Z5534,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2327,Z7792,Z2327,Z2327⟩,Z3324⟩,⟨⟨Z531,Z4538,Z531,Z531⟩,⟨Z1765,(R (R Z6826 u21 21) u85 85),Z1765,Z1765⟩,(R u112 Z2481 112),Z3615⟩,⟨⟨(R Z934 u114 114),Z4744,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z2013,Z7145,Z2013,Z2013⟩,Z2838,Z3857⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4160,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨Z2227,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),Z2227,Z2227⟩,Z3135⟩,⟨⟨Z333,Z4370,Z333,Z333⟩,⟨(R u32 Z1533 32),Z5686,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2360 48),Z3395⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z4588,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6889 u21 21) u85 85),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u113 Z2612 113),Z3665⟩,⟨⟨(R Z1015 u52 52),Z4864,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2029,Z7324,Z2029,Z2029⟩,(R u113 Z2927 113),Z3876⟩⟩,⟨⟨⟨Z173,Z4206,Z173,Z173⟩,⟨Z1380,Z5330,Z1380,Z1380⟩,⟨(R u48 Z2243 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4418,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u32 Z1575 32),Z5841,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2401,Z3452⟩,⟨⟨(R u13 Z634 13),Z4642,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1920,(R (R Z7000 u34 34) u98 98),Z1920,Z1920⟩,(R u116 (R Z2678 u114 114) 116),Z3710⟩,⟨⟨(R u118 Z1134 118),Z5014,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2070 112),(R (R Z7360 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2993 u114 114),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4070,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1197 u85 85),Z5131,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2159 u10 10),(R (R Z7527 u34 34) u98 98),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3044⟩,⟨⟨(R u65 Z233 65),Z4266,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1430 32),Z5399,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R (R Z7750 u34 34) u98 98),Z2295,Z2295⟩,Z3256⟩,⟨⟨(R u74 Z498 74),Z4494,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1636 32),Z6775,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2437 112),Z3555⟩,⟨⟨(R Z775 u80 80),Z4702,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1990,(R (R Z7116 u21 21) u85 85),Z1990,Z1990⟩,(R (R Z2810 u51 51) u53 53),Z3825⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1235 96),Z5177,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2208,(R (R Z7595 u34 34) u98 98),Z2208,Z2208⟩,(R u116 Z3093 116)⟩,⟨⟨Z295,Z4322,Z295,Z295⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5547,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,Z2335,Z3328⟩,⟨⟨Z545,Z4550,Z545,Z545⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6841 u34 34) u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2513 113),Z3619⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4764,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2017,Z7156,Z2017,Z2017⟩,(R (R (R Z2862 u52 52) u54 54) u64 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4168,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u25 Z1316 25),Z5251,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2231,(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),Z2231,Z2231⟩,Z3143⟩,⟨⟨Z346,Z4382,Z346,Z346⟩,⟨(R u96 Z1547 96),Z5692,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2364 48),Z3427⟩,⟨⟨(R u74 Z593 74),Z4606,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1853,(R (R Z6920 u21 21) u85 85),Z1853,Z1853⟩,(R u113 Z2616 113),Z3672⟩,⟨⟨(R u116 Z1024 116),Z4887,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2038 48),(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2946,Z3880⟩⟩,⟨⟨⟨Z187,Z4216,Z187,Z187⟩,⟨Z1404,Z5339,Z1404,Z1404⟩,⟨(R u48 Z2253 48),(R (R Z7671 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u118 Z3193 118)⟩,⟨⟨Z383,Z4438,Z383,Z383⟩,⟨(R u32 Z1579 32),Z5858,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2405 48),Z3462⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨Z1928,Z7059,Z1928,Z1928⟩,(R u113 Z2718 113),Z3716⟩,⟨⟨(R u118 Z1140 118),Z5060,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2076 112),Z7375,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2999,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4026,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1167,Z5076,Z1167,Z1167⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7489 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z192,Z4230,Z192,Z192⟩,⟨(R Z1409 u89 89),Z5362,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z7686 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z401 u80 80),Z4458,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1600 96),Z6735,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2410 48),Z3500⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4668,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u118 Z1953 118),(R (R Z7085 u34 34) u98 98),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u118 Z2776 118),Z3758⟩⟩,⟨⟨⟨Z35,Z4090,Z35,Z35⟩,⟨(R u32 Z1206 32),Z5153,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u74 Z2172 74),Z7545,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3050⟩,⟨⟨Z262,Z4280,Z262,Z262⟩,⟨(R u96 Z1445 96),Z5407,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u13 Z2308 13),(R (R Z7764 u34 34) u98 98),(R u13 Z2308 13),(R u13 Z2308 13)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u74 Z507 74),Z4514,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1648 96),Z6802,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2465 48),Z3566⟩,⟨⟨Z897,Z4718,Z897,Z897⟩,⟨Z2001,(R (R Z7133 u34 34) u98 98),Z2001,Z2001⟩,Z2823,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1244 96),Z5198,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2217,Z7605,Z2217,Z2217⟩,Z3109⟩,⟨⟨Z309,Z4340,Z309,Z309⟩,⟨(R u32 Z1520 32),Z5571,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2346 u77 77),Z3351⟩,⟨⟨Z559,Z4568,Z559,Z559⟩,⟨Z1814,Z6852,Z1814,Z1814⟩,(R u113 Z2520 113),Z3649⟩,⟨⟨Z986,Z4795,Z986,Z986⟩,⟨Z2022,(R (R Z7308 u21 21) u85 85),Z2022,Z2022⟩,(R u118 Z2870 118),Z3869⟩⟩,⟨⟨⟨Z156,Z4182,Z156,Z156⟩,⟨(R u74 Z1353 74),Z5275,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2236,(R (R Z7656 u21 21) u85 85),Z2236,Z2236⟩,Z3152⟩,⟨⟨Z351,Z4392,Z351,Z351⟩,⟨(R u96 Z1558 96),Z5772,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2385 112),Z3434⟩,⟨⟨(R u74 Z606 74),Z4622,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1871,(R (R Z6978 u21 21) u85 85),Z1871,Z1871⟩,(R u116 Z2671 116),Z3699⟩,⟨⟨(R u116 Z1034 116),Z4929,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u48 Z2048 48),(R (R Z7341 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u50 Z2964 50),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,Z5087,Z1184,Z1184⟩,⟨Z2131,(R (R Z7503 u21 21) u85 85),Z2131,Z2131⟩,Z3026⟩,⟨⟨(R u13 (R u1 Z199 1) 13),Z4242,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u32 Z1414 32),Z5380,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2275 112),(R (R Z7738 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3249⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4476,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1604 96),Z6745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2430 112),Z3506⟩,⟨⟨Z767,Z4682,Z767,Z767⟩,⟨(R u118 Z1960 118),Z7099,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u118 (R Z2783 u114 114) 118),Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4106,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1215 32),Z5163,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),Z2189,Z2189⟩,(R (R Z3077 u52 52) u64 64)⟩,⟨⟨Z276,Z4290,Z276,Z276⟩,⟨(R u96 Z1452 96),Z5521,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u13 Z2314 13),Z7769,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3321⟩,⟨⟨Z518,Z4530,Z518,Z518⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6816,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2474 112),Z3578⟩,⟨⟨Z920,Z4734,Z920,Z920⟩,⟨Z2007,Z7138,Z2007,Z2007⟩,Z2835,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5204,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2224,Z7617,Z2224,Z2224⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z323,Z4354,Z323,Z323⟩,⟨(R u32 Z1530 32),Z5662,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2350 48),Z3392⟩,⟨⟨Z563,Z4582,Z563,Z563⟩,⟨Z1827,Z6861,Z1827,Z1827⟩,(R u116 (R u113 Z2603 113) 116),Z3658⟩,⟨⟨Z991,Z4847,Z991,Z991⟩,⟨Z2026,Z7318,Z2026,Z2026⟩,(R u118 Z2882 118),Z3873⟩⟩,⟨⟨⟨Z161,Z4194,Z161,Z161⟩,⟨(R u25 Z1374 25),Z5308,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2240,(R (R Z7660 u21 21) u85 85),Z2240,Z2240⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R Z374 u16 16),Z4406,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1572,Z5819,Z1572,Z1572⟩,(R u112 Z2389 112),Z3445⟩,⟨⟨(R u13 Z628 13),Z4630,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6993 u34 34) u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u116 (R Z2675 u114 114) 116),Z3706⟩,⟨⟨Z1107,Z4960,Z1107,Z1107⟩,⟨(R u112 Z2064 112),(R (R Z7355 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2984,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,Z5116,Z1194,Z1194⟩,⟨Z2136,(R (R Z7510 u21 21) u85 85),Z2136,Z2136⟩,Z3032⟩,⟨⟨(R u13 (R u1 Z212 1) 13),Z4254,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R u32 Z1424 32),Z5395,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),(R (R Z7745 u34 34) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3253⟩,⟨⟨(R u74 Z488 74),Z4484,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1608 96),(R (R Z6769 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2434 112),Z3527⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4692,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1977,(R (R Z7111 u21 21) u85 85),Z1977,Z1977⟩,Z2796,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1221 32),Z5172,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,(R (R Z7589 u34 34) u98 98),Z2204,Z2204⟩,(R u116 Z3086 116)⟩,⟨⟨Z289,Z4306,Z289,Z289⟩,⟨Z1463,Z5536,Z1463,Z1463⟩,⟨Z2329,Z7849,Z2329,Z2329⟩,Z3325⟩,⟨⟨(R Z536 u9 9),Z4542,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1770,(R (R Z6827 u21 21) u85 85),Z1770,Z1770⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3616⟩,⟨⟨Z936,Z4745,Z936,Z936⟩,⟨Z2014,Z7148,Z2014,Z2014⟩,Z2839,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4162,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u25 Z1309 25),Z5242,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2228,(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),Z2228,Z2228⟩,Z3137⟩,⟨⟨Z334,Z4374,Z334,Z334⟩,⟨(R u32 Z1534 32),Z5687,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2361 48),Z3397⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4590,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u116 Z1850 116),(R (R Z6891 u34 34) u98 98),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u113 Z2613 113),Z3666⟩,⟨⟨Z1018,Z4866,Z1018,Z1018⟩,⟨Z2030,Z7325,Z2030,Z2030⟩,(R u113 Z2930 113),Z3877⟩⟩,⟨⟨⟨Z179,Z4210,Z179,Z179⟩,⟨Z1385,Z5333,Z1385,Z1385⟩,⟨(R u48 Z2247 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z379 u16 16),Z4422,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u32 Z1576 32),Z5848,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2402 48),Z3454⟩,⟨⟨(R u13 Z638 13),Z4644,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨Z1922,Z7055,Z1922,Z1922⟩,(R u118 (R u113 Z2708 113) 118),Z3712⟩,⟨⟨(R u118 Z1137 118),Z5019,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2071 112),Z7362,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z2994 u114 114),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4074,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1198 u85 85),Z5134,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R Z7529 u34 34) u98 98),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3046⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4270,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1431 32),Z5401,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2301,(R (R Z7751 u34 34) u98 98),Z2301,Z2301⟩,(R Z3258 u128 128)⟩,⟨⟨(R u74 Z500 74),Z4498,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z6776,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u48 Z2456 48),Z3557⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4706,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1993,(R (R Z7117 u21 21) u85 85),Z1993,Z1993⟩,(R (R Z2813 u51 51) u53 53),Z3826⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1236 96),Z5188,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,(R (R Z7596 u34 34) u98 98),Z2209,Z2209⟩,(R u116 Z3098 116)⟩,⟨⟨Z296,Z4326,Z296,Z296⟩,⟨(R (R Z1514 u85 85) u89 89),Z5549,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2338,Z3333⟩,⟨⟨Z548,Z4558,Z548,Z548⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6844 u34 34) u98 98),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 Z2514 113),Z3620⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4766,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2018,Z7167,Z2018,Z2018⟩,(R (R Z2865 u52 52) u64 64),Z3862⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4170,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1333 u10 10),Z5263,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2232,(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),Z2232,Z2232⟩,Z3145⟩,⟨⟨Z347,Z4384,Z347,Z347⟩,⟨(R u96 Z1548 96),Z5703,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2375 112),Z3428⟩,⟨⟨(R u74 Z594 74),Z4610,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u116 Z1854 116),(R (R Z6922 u34 34) u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u113 Z2617 113),Z3674⟩,⟨⟨(R u116 Z1025 116),Z4892,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2039 48),(R (R Z7334 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2958,Z3881⟩⟩,⟨⟨⟨Z188,Z4218,Z188,Z188⟩,⟨Z1405,Z5353,Z1405,Z1405⟩,⟨(R u48 Z2254 48),(R (R Z7672 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u118 Z3201 118)⟩,⟨⟨Z386,Z4442,Z386,Z386⟩,⟨(R u32 Z1580 32),Z5871,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2406 48),Z3463⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4654,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1933,Z7060,Z1933,Z1933⟩,(R u113 Z2719 113),Z3718⟩,⟨⟨(R u118 Z1141 118),Z5066,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2079,Z7381,Z2079,Z2079⟩,Z3005,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28152 ok28152)
